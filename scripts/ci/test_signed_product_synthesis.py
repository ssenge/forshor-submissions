"""Matrix: signed-product leaf beside a synthesis method.

A signed-product leaf prices the run as it is, so the run's own `expected` and `synthesis` blocks stay on the full-board panel beside the
leaf, and the leaf starts from them: `leaf.params.baseExpected` is true, `leaf.tKind` is `expected`, and `leaf.params.baseT` and
`baseQubits` equal the expected block's `T` and `qubits`. The published results are read back under exactly these conditions, so this file
pins them on the producer's side without the reader:

* GateAdmitsTheTenCells: the source gate admits each of the ten leaf + synthesis-method files (reference run + global method; hybrid +
  global or step-4 method, measured or coherent).
* PanelInvariant: `panel_violations` states the conditions; the recorded producer panels of the ten cells (and three leaf-free controls,
  `freeing_data/leaf_synthesis_panels.json`) satisfy them with the exact fields, and every mutation of a recorded panel is caught.
* LiveProducer (opt in, `FORSHOR_LIVE_MATRIX=1`, needs the vendored engine, about two minutes): prices the ten cells through the real
  verification + publication route (ForShor's build and the STO mirror stood in for) and checks the same invariant on the fresh request
  and that its numbers equal the recorded ones.
Each test names the production change that would fail it."""
import copy
import gzip
import json
import os
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from scripts.ci import policy_source as ps  # noqa: E402

PANELS = json.loads((HERE / "freeing_data" / "leaf_synthesis_panels.json").read_text())
SIGNED_PRODUCT = "signed_product"
SYNTHESIS_METHODS = ("rotation-mixed-fallback", "rotation-direct")
# The ten cells: id -> (readout, hybrid, global-or-step field). `fb`, `mx`, `dir` are the methods.
CELLS = {
    "LS-ref-meas-mx": ("semiclassical", False, "synthesis := some .mixedFallback"),
    "SP-RM20": ("semiclassical", False, "synthesis := some .fallback"),
    "LS-hyb-meas-mx": ("semiclassical", True, "synthesis := some .mixedFallback"),
    "LS-hyb-meas-fb": ("semiclassical", True, "synthesis := some .fallback"),
    "LS-hyb-meas-dir": ("semiclassical", True, "synthesis := some .direct"),
    "SP-H26": ("semiclassical", True, "synthesis := some .fallback"),
    "SP-H08": ("semiclassical", True, "step4 := some .fallback"),
    "SP-H09": ("semiclassical", True, "step4 := some .direct"),
    "LS-hyb-coh-mx": ("coherent", True, "synthesis := some .mixedFallback"),
    "SP-HC04": ("coherent", True, "step4 := some .fallback"),
}
CONTROLS = ("LS-ctl-ref-meas-mx", "LS-ctl-hyb-meas-mx", "LS-ctl-ref-coh-mx")
FRAMEWORK = "ForShor.ShorVerification.Framework."
IMPORTS = ["ForShor.ShorVerification.Framework.ToomCookTable", FRAMEWORK + "Policy", "ForShor.ShorVerification.Submission.Decide"]


def source(readout, hybrid, field, leaf=True, board="PolicySubmission"):
    imports = IMPORTS + ([FRAMEWORK + "ComparatorChoice"] if hybrid else []) + [FRAMEWORK + "FullRunDesign"] + ([FRAMEWORK + "PhaseLeaf"] if leaf else [])
    lines = [f"def submittedDesign : Shor.SubmissionDesign := {{ readout := .{readout} }}"]
    if hybrid:
        lines.append("def submittedComparator : Shor.ComparatorChoice := .hrsPPHybrid")
    lines.append("def submittedFullRunDesign : Shor.FullRunDesign :=\n  { %s }" % field)
    if leaf:
        lines.append("def submittedPhaseLeaf : Shor.PhaseLeaf := .signedProduct")
    return "".join(f"import {i}\n" for i in imports) + f"namespace {board}\n" + "".join(l + "\n" for l in lines) \
        + f"def points := #[1, 2, 3]\nend {board}\n"


def close(a, b):
    return abs(a - b) <= 1e-12 * max(1.0, abs(a), abs(b))


def panel_violations(entry):
    """The conditions a published signed-product leaf must meet beside (or without) the run's expected / synthesis price. Returns the list
    of violated condition names; empty when the panel is consistent. `entry` is one priced (board, delta) of a publish request, reduced
    to {board, row, leaf, expected, synthesis}."""
    bad = []
    leaf, expected, synthesis, row = entry.get("leaf"), entry.get("expected"), entry.get("synthesis"), entry["row"]
    if synthesis is not None and expected is None:
        bad.append("synthesis-without-expected")
    if expected is not None and any(m in SYNTHESIS_METHODS for m in expected["methods"]) and synthesis is None:
        bad.append("method-expected-without-synthesis")
    if leaf is None:
        return bad
    if leaf["form"] != SIGNED_PRODUCT:
        if expected is not None or synthesis is not None:
            bad.append("terms-leaf-beside-expected")          # a leaf that carries a method's terms itself has no separate price beside it
        return bad
    p = leaf["params"]
    if (p.get("baseExpected") is True) != (expected is not None):
        bad.append("baseExpected-not-the-panel's-expected")
    if expected is not None:
        if leaf["tKind"] != "expected":
            bad.append("leaf-tKind-not-expected")
        if not close(p["baseT"], expected["T"]):
            bad.append("baseT-not-expected-T")
        if p["baseQubits"] != expected["qubits"]:
            bad.append("baseQubits-not-expected-qubits")
    if (row.get("tKind") == "expected") != (leaf["tKind"] == "expected"):
        bad.append("row-tKind-not-leaf-tKind")
    if not close(row["T"], leaf["rankedT"]):
        bad.append("row-T-not-leaf-rankedT")
    if entry["board"] == "full" and leaf.get("qubits") is not None and row["qubits"] != leaf["qubits"]:
        bad.append("row-qubits-not-leaf-qubits")
    if not close(leaf["rankedT"], p["baseT"] + p["shellDeltaT"]):
        bad.append("rankedT-not-base-plus-shell")
    if leaf.get("qubits") is not None and leaf["qubits"] != p["baseQubits"] + p["extraQubits"]:
        bad.append("qubits-not-base-plus-extra")
    return bad


def full_of(cell):
    return next(e for e in PANELS[cell] if e["board"] == "full")


class GateAdmitsTheTenCells(unittest.TestCase):
    def test_each_leaf_beside_a_synthesis_method_file_is_admitted(self):
        # Fails if the source gate starts refusing the signed-product leaf beside a global or step-4 synthesis method (reference or
        # hybrid, measured or coherent): the producer would then no longer publish a combination the results page is built to show.
        for cell, (readout, hybrid, field) in CELLS.items():
            ps.validate(source(readout, hybrid, field))

    def test_the_same_files_without_the_leaf_are_admitted_too(self):
        # Fails if the gate's verdict on the method alone depends on the leaf line (the controls of the ten cells).
        for cell, (readout, hybrid, field) in CELLS.items():
            ps.validate(source(readout, hybrid, field, leaf=False))


class PanelInvariant(unittest.TestCase):
    def test_the_ten_cells_are_published_with_the_leaf_beside_expected_and_synthesis(self):
        # Fails if the producer stops publishing the run's expected and synthesis blocks beside a signed-product leaf, or the leaf stops
        # starting from them: baseExpected true, tKind expected, baseT and baseQubits equal to the expected block's, ranked T = base + shell.
        self.assertEqual(len(CELLS), 10)
        for cell in CELLS:
            entry = full_of(cell)
            leaf, expected = entry["leaf"], entry["expected"]
            self.assertEqual(leaf["form"], SIGNED_PRODUCT, cell)
            self.assertIsNotNone(entry["synthesis"], cell)
            self.assertIs(leaf["params"]["baseExpected"], True, cell)
            self.assertEqual((leaf["tKind"], expected["tKind"], entry["row"]["tKind"]), ("expected",) * 3, cell)
            self.assertAlmostEqual(leaf["params"]["baseT"] / expected["T"], 1.0, places=12, msg=cell)
            self.assertEqual(leaf["params"]["baseQubits"], expected["qubits"], cell)
            self.assertEqual(panel_violations(entry), [], cell)
            self.assertTrue(any(m in SYNTHESIS_METHODS or m.startswith("rotation-") for m in expected["methods"]), cell)

    def test_the_phase_product_panel_of_each_cell_states_no_expected_base(self):
        # Fails if a PhaseProduct-board leaf claims an expected base (it has no expected price: its T is deterministic).
        for cell in CELLS:
            entry = next(e for e in PANELS[cell] if e["board"] == "pp")
            self.assertIsNot(entry["leaf"]["params"].get("baseExpected"), True, cell)
            self.assertEqual(panel_violations(entry), [], cell)

    def test_the_leaf_free_controls_satisfy_the_invariant(self):
        # Fails if a run with a synthesis method and no leaf stops being consistent on its own (expected with synthesis, no leaf).
        for cell in CONTROLS:
            for entry in PANELS[cell]:
                self.assertIsNone(entry["leaf"], cell)
                self.assertEqual(panel_violations(entry), [], cell)

    def test_every_mutation_of_a_recorded_panel_is_caught_by_name(self):
        # Fails if the invariant stops detecting an inconsistent pairing of the leaf with the expected / synthesis blocks.
        def edit(cell, fn):
            entry = copy.deepcopy(full_of(cell))
            fn(entry)
            return panel_violations(entry)
        mutations = {
            "baseExpected-not-the-panel's-expected": lambda e: e["leaf"]["params"].update(baseExpected=False),
            "leaf-tKind-not-expected": lambda e: e["leaf"].update(tKind="deterministic"),
            "baseT-not-expected-T": lambda e: e["leaf"]["params"].update(baseT=e["leaf"]["params"]["baseT"] * 1.001),
            "baseQubits-not-expected-qubits": lambda e: e["leaf"]["params"].update(baseQubits=e["leaf"]["params"]["baseQubits"] + 1),
            "row-T-not-leaf-rankedT": lambda e: e["row"].update(T=e["row"]["T"] + 1e6),
            "row-tKind-not-leaf-tKind": lambda e: e["row"].update(tKind=None),
            "rankedT-not-base-plus-shell": lambda e: e["leaf"]["params"].update(shellDeltaT=e["leaf"]["params"]["shellDeltaT"] + 1e6),
            "qubits-not-base-plus-extra": lambda e: e["leaf"]["params"].update(extraQubits=e["leaf"]["params"]["extraQubits"] + 1),
            "synthesis-without-expected": lambda e: e.update(expected=None),
            "method-expected-without-synthesis": lambda e: e.update(synthesis=None),
        }
        for cell in ("LS-ref-meas-mx", "LS-hyb-meas-mx", "LS-hyb-coh-mx", "SP-H08"):
            for name, fn in mutations.items():
                if name == "method-expected-without-synthesis" and not any(m in SYNTHESIS_METHODS for m in full_of(cell)["expected"]["methods"]):
                    continue
                self.assertIn(name, edit(cell, fn), (cell, name))
        # A leaf that claims an expected base on a panel with no expected price, and a terms-carrying (non signed-product) leaf beside one.
        entry = copy.deepcopy(full_of("LS-hyb-meas-mx"))
        entry["expected"] = entry["synthesis"] = None
        self.assertIn("baseExpected-not-the-panel's-expected", panel_violations(entry))
        entry = copy.deepcopy(full_of("LS-hyb-meas-mx"))
        entry["leaf"]["form"] = "cma"
        self.assertIn("terms-leaf-beside-expected", panel_violations(entry))

    def test_a_leaf_alone_is_still_consistent(self):
        # Fails if the invariant is turned into a requirement that every signed-product leaf sits beside an expected price.
        entry = copy.deepcopy(full_of("LS-hyb-meas-mx"))
        entry["expected"] = entry["synthesis"] = None
        entry["leaf"]["params"]["baseExpected"] = False
        entry["leaf"]["tKind"] = "deterministic"
        entry["row"]["tKind"] = None
        self.assertEqual(panel_violations(entry), [])


@unittest.skipUnless(os.environ.get("FORSHOR_LIVE_MATRIX") == "1", "opt in with FORSHOR_LIVE_MATRIX=1 (prices through the vendored engine)")
class LiveProducer(unittest.TestCase):
    """The ten cells through the producer's own verification + publication route. Stood in for: ForShor's build (the recorded compiled
    export of the base run plus the design / leaf keys the file declares), the STO mirror and the publisher's network calls."""
    BASES = {(0, False): "leaf_prints/policy/C-X-none", (1, False): "leaf_prints/policy/S-X-none",
             (1, True): "hybrid_e2e_B_measured", (0, True): "hybrid_e2e_A_coherent"}
    METHOD = {"fallback": "fallback", "mixedFallback": "mixed_fallback", "direct": "direct"}

    @classmethod
    def setUpClass(cls):
        from unittest import mock
        data = ROOT / "evaluation" / "export_v2" / "pytests" / "data"
        paths = [str(ROOT / "evaluation"), str(ROOT), str(ROOT / "evaluation/export_v2/pytests"), str(ROOT / "scripts/ci"),
                 str(ROOT / "evaluation/starter/pack/harness"), str(ROOT / "scripts")]
        saved = list(sys.path)
        sys.path[:0] = paths
        cls.addClassCleanup(lambda: sys.path.__setitem__(slice(None), saved))
        import intake_v2
        from export_v2 import canon, epoch, evidence, readout_overlay
        cls.intake, cls.data = intake_v2, data
        model = None
        try:
            model = epoch.model_of()
        except Exception:                                        # a shallow checkout has no `git log` of the engine
            pass
        if model is None or canon.epoch_of(model) != readout_overlay.EPOCH:
            # a copied or shallow checkout reads another last-engine-commit than the one the epoch names: use the epoch's own value
            real = epoch.model_of
            patcher = mock.patch.object(epoch, "model_of", lambda **kw: real(**{**kw, "engine_revision": "677cc2e05ab178afff8dc632ff56058a8196a116"}))
            patcher.start()
            cls.addClassCleanup(patcher.stop)
            model = epoch.model_of()
        mirror = {"harness": "check_banded_policy", "widths": "exact", "verdict": "accepted", "recordSha256": "b" * 64,
                  "claim": "policy-algebra-and-exact-widths",
                  "ran": {"lean": model["lean"], "stoCommit": model["sto"]["commit"], "forshorPin": model["forshor"]["pin"]}}
        cls.login, cls.sent = "matrix", []
        at = "2026-12-08T12:00:00Z"
        state = {"epoch": canon.epoch_of(model), "model": model, "baseGeneration": "1", "nextNumbers": {cls.login: 1},
                 "completedEvaluations": {}, "submissionIds": [], "publication": {"updatedAt": at, "snapshotId": "s" * 64}}

        def request_json(url, token, payload=None):
            if url.endswith("/v2/state"):
                return state
            cls.sent.append(payload)
            return {"snapshotId": "n" * 64, "published": True}
        prep = json.loads(gzip.decompress((data / "b2_preparation_template.json.gz").read_bytes()))
        for target, name, value in ((intake_v2, "request_json", request_json), (intake_v2, "_now", lambda: at),
                                    (evidence, "stomirror_from_envelope", lambda *a, **k: (mirror, None)),
                                    (evidence.EvidenceStore, "stomirror", lambda self, *a, **k: (mirror, None)),
                                    (evidence, "run_mirror", lambda *a, **k: {"record": {"verdict": "accepted"}}),
                                    (intake_v2, "b2_preparation_result", lambda P: copy.deepcopy(prep))):
            patcher = mock.patch.object(target, name, value)
            patcher.start()
            cls.addClassCleanup(patcher.stop)
        text = gzip.decompress((data / "leaf_prints/policy/S-X-none.Template.lean.gz").read_bytes()).decode()
        cls.body = text[text.index("/-!"):text.index("negation := .oneQubit") + len("negation := .oneQubit")]

    def gz(self, name):
        d = json.loads(gzip.decompress((self.data / (name + ".json.gz")).read_bytes()))
        return d["document"] if isinstance(d, dict) and "document" in d and "bands" not in d else d

    def priced(self, cell):
        import tempfile
        readout, hybrid, field = CELLS[cell]
        measured = readout == "semiclassical"
        imports = "".join(f"import {i}\n" for i in IMPORTS + ([FRAMEWORK + "ComparatorChoice"] if hybrid else []) + [FRAMEWORK + "PhaseLeaf", FRAMEWORK + "FullRunDesign"])
        lines = (("def submittedDesign : Shor.SubmissionDesign := { readout := .semiclassical }\n" if measured else "")
                 + ("def submittedComparator : Shor.ComparatorChoice := .hrsPPHybrid\n" if hybrid else "")
                 + "def submittedPhaseLeaf : Shor.PhaseLeaf := .signedProduct\n"
                 + "def submittedFullRunDesign : Shor.FullRunDesign :=\n  { %s }\n" % field)
        text = f"{imports}\n{self.body}\n\n{lines}\nend PolicySubmission\n"
        ps.validate(text)
        name, value = (s.strip() for s in field.split(":=", 1))
        method = self.METHOD[value.split(".")[-1]]
        design = {"synthesis": {"global": method}} if name == "synthesis" else {}
        pp = {name: {"backend": method}} if name.startswith("step") else {}
        doc = copy.deepcopy(self.gz(self.BASES[(int(measured), hybrid)]))
        doc["submitted_phase_leaf"] = {"form": SIGNED_PRODUCT, "schema": "forshor.phase-leaf/v1"}
        doc["submitted_full_run"] = {"schema": "forshor.full-run-selection/v1",
                                     "design": {"schema": "forshor.design-local/v1", "qft": {}, **({"phase_product": pp} if pp else {}), **design}}
        self.intake.forshor_build = lambda *a, **k: copy.deepcopy(doc)
        tmp = Path(tempfile.mkdtemp())
        v = self.intake.verify_submission(None, lean_policy=text, login=self.login, tree=tmp, workdir=tmp / "w", forshor_tree=tmp,
                                          qualify_readout=True, log=lambda s: None)
        del self.sent[:]
        self.intake.publish_verification(v, login=self.login, pull=43, url="http://p", token="t", workdir=tmp / "pub", head_sha="c" * 40,
                                         run_id="7", archive_commit="e" * 40, qualified_in_run=True, log=lambda s: None,
                                         archive_write=lambda *a, **k: {"path": "p", "commit": "e" * 40, "added": True, "duplicates": [],
                                                                        "primitiveFrom": None, "boards": None})
        return copy.deepcopy(self.sent[-1])

    def test_the_producer_accepts_each_cell_and_publishes_the_pairing_the_reader_requires(self):
        # Fails if the producer refuses one of the ten cells, or publishes it with the leaf not tied to the expected / synthesis blocks, or
        # with numbers other than the recorded ones.
        for cell in CELLS:
            request = self.priced(cell)
            for p in request["priced"]:
                if p["delta"] != "1e-2":
                    continue
                fr = p["panel"].get("fullRun") if p["board"] == "full" else None
                leaf = p["panel"].get("leaf") if p["board"] == "pp" else (fr or {}).get("leaf")
                entry = {"board": p["board"], "row": p["row"], "leaf": leaf,
                         "expected": (fr or {}).get("expected"), "synthesis": (fr or {}).get("synthesis")}
                self.assertEqual(panel_violations(entry), [], (cell, p["board"]))
                recorded = next(e for e in PANELS[cell] if e["board"] == p["board"])
                self.assertEqual((p["row"]["T"], p["row"]["qubits"]), (recorded["row"]["T"], recorded["row"]["qubits"]), (cell, p["board"]))
                if p["board"] == "full":
                    self.assertEqual(entry["leaf"]["params"]["baseExpected"], True, cell)
                    self.assertEqual((entry["leaf"]["params"]["baseT"], entry["leaf"]["params"]["baseQubits"]),
                                     (entry["expected"]["T"], entry["expected"]["qubits"]), cell)


if __name__ == "__main__":
    unittest.main()
