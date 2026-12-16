import ForShor.ShorVerification.Framework.PhaseLeaf
import ForShor.ShorVerification.Framework.ToomCookTable
import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Submission.Decide

namespace TreePolicySubmission

open Shor Operations

abbrev band0K : ℕ := 8
def band0Pts : List Point := [Point.frac 0, Point.int 2, Point.int (-2), Point.frac 2, Point.frac (-2), Point.int 1, Point.frac (-1), Point.frac 3, Point.frac (-3), Point.int (-3), Point.frac 4, Point.frac (-4), Point.int 4, Point.int (-4), Point.int 0]
def band0Ops : Prog band0K :=
  [valid_ops.phaseProduct 7,
   valid_ops.addScaled 4 6 false 2,
   valid_ops.addScaled 5 7 false 2,
   valid_ops.addScaled 2 4 false 2,
   valid_ops.addScaled 3 5 false 2,
   valid_ops.addScaled 4 0 true 0,
   valid_ops.addScaled 5 1 true 0,
   valid_ops.addScaled 6 4 false 2,
   valid_ops.addScaled 7 5 false 2,
   valid_ops.shiftL 2 2,
   valid_ops.addScaled 2 0 false 0,
   valid_ops.shiftL 3 2,
   valid_ops.addScaled 3 1 false 0,
   valid_ops.addScaled 2 3 false 1,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 3 true 2,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 3 false 1,
   valid_ops.addScaled 2 6 true 2,
   valid_ops.addScaled 3 7 true 2,
   valid_ops.addScaled 6 2 false 2,
   valid_ops.addScaled 7 3 false 2,
   valid_ops.addScaled 7 6 false 1,
   valid_ops.phaseProduct 7,
   valid_ops.addScaled 7 6 true 2,
   valid_ops.phaseProduct 7,
   valid_ops.addScaled 7 6 false 1,
   valid_ops.addScaled 6 2 true 2,
   valid_ops.addScaled 7 3 true 2,
   valid_ops.addScaled 2 0 true 0,
   valid_ops.shiftR 2 2,
   valid_ops.addScaled 3 1 true 0,
   valid_ops.shiftR 3 2,
   valid_ops.addScaled 6 4 true 2,
   valid_ops.addScaled 7 5 true 2,
   valid_ops.addScaled 2 0 true 1,
   valid_ops.addScaled 3 1 true 1,
   valid_ops.addScaled 4 6 true 1,
   valid_ops.addScaled 5 7 true 1,
   valid_ops.shiftL 0 3,
   valid_ops.addScaled 0 2 false 0,
   valid_ops.shiftL 1 3,
   valid_ops.addScaled 1 3 false 0,
   valid_ops.addScaled 2 4 false 0,
   valid_ops.addScaled 3 5 false 0,
   valid_ops.addScaled 3 2 false 0,
   valid_ops.phaseProduct 3,
   valid_ops.addScaled 3 2 true 1,
   valid_ops.phaseProduct 3,
   valid_ops.addScaled 3 2 false 0,
   valid_ops.addScaled 2 0 false 3,
   valid_ops.addScaled 3 1 false 3,
   valid_ops.shiftL 6 6,
   valid_ops.addScaled 6 2 false 0,
   valid_ops.shiftL 7 6,
   valid_ops.addScaled 7 3 false 0,
   valid_ops.shiftL 2 3,
   valid_ops.addScaled 2 6 false 0,
   valid_ops.shiftL 3 3,
   valid_ops.addScaled 3 7 false 0,
   valid_ops.addScaled 6 4 false 3,
   valid_ops.addScaled 7 5 false 3,
   valid_ops.addScaled 3 2 true 0,
   valid_ops.shiftL 2 2,
   valid_ops.addScaled 2 3 false 0,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 3 false 0,
   valid_ops.shiftR 2 1,
   valid_ops.shiftL 3 1,
   valid_ops.addScaled 3 2 true 0,
   valid_ops.phaseProduct 3,
   valid_ops.addScaled 6 7 false 0,
   valid_ops.addScaled 3 2 false 1,
   valid_ops.addScaled 2 6 true 0,
   valid_ops.shiftR 2 3,
   valid_ops.addScaled 6 7 true 2,
   valid_ops.addScaled 3 6 false 1,
   valid_ops.addScaled 3 6 false 3,
   valid_ops.phaseProduct 3,
   valid_ops.addScaled 3 6 true 0,
   valid_ops.addScaled 6 2 true 0,
   valid_ops.addScaled 3 6 true 3,
   valid_ops.shiftR 3 5,
   valid_ops.addScaled 2 3 true 0,
   valid_ops.addScaled 6 7 false 2,
   valid_ops.addScaled 7 3 true 0,
   valid_ops.addScaled 6 7 true 0,
   valid_ops.addScaled 2 0 true 3,
   valid_ops.addScaled 3 1 true 3,
   valid_ops.addScaled 0 2 true 0,
   valid_ops.shiftR 0 3,
   valid_ops.addScaled 1 3 true 0,
   valid_ops.shiftR 1 3,
   valid_ops.addScaled 6 4 true 3,
   valid_ops.addScaled 7 5 true 3,
   valid_ops.addScaled 6 4 true 0,
   valid_ops.shiftR 6 6,
   valid_ops.addScaled 7 5 true 0,
   valid_ops.shiftR 7 6,
   valid_ops.addScaled 4 6 true 1,
   valid_ops.addScaled 5 7 true 1,
   valid_ops.addScaled 2 0 true 1,
   valid_ops.addScaled 3 1 true 1,
   valid_ops.addScaled 2 0 false 4,
   valid_ops.addScaled 3 1 false 4,
   valid_ops.addScaled 4 6 false 4,
   valid_ops.addScaled 5 7 false 4,
   valid_ops.shiftL 2 4,
   valid_ops.addScaled 2 0 false 0,
   valid_ops.shiftL 3 4,
   valid_ops.addScaled 3 1 false 0,
   valid_ops.addScaled 6 4 false 4,
   valid_ops.addScaled 7 5 false 4,
   valid_ops.addScaled 6 2 false 4,
   valid_ops.addScaled 7 3 false 4,
   valid_ops.addScaled 7 6 false 2,
   valid_ops.phaseProduct 7,
   valid_ops.addScaled 7 6 true 3,
   valid_ops.phaseProduct 7,
   valid_ops.addScaled 7 6 false 2,
   valid_ops.addScaled 6 2 true 4,
   valid_ops.addScaled 7 3 true 4,
   valid_ops.addScaled 2 6 false 4,
   valid_ops.addScaled 3 7 false 4,
   valid_ops.addScaled 2 3 false 2,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 3 true 3,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 3 false 2,
   valid_ops.addScaled 2 0 true 0,
   valid_ops.shiftR 2 4,
   valid_ops.addScaled 3 1 true 0,
   valid_ops.shiftR 3 4,
   valid_ops.addScaled 6 4 true 4,
   valid_ops.addScaled 7 5 true 4,
   valid_ops.addScaled 4 0 false 0,
   valid_ops.addScaled 5 1 false 0,
   valid_ops.addScaled 2 4 true 4,
   valid_ops.addScaled 3 5 true 4,
   valid_ops.addScaled 4 6 true 4,
   valid_ops.addScaled 5 7 true 4,
   valid_ops.phaseProduct 0]
theorem band0Hpts : band0Pts.length = q band0K := rfl
def band0 : ShorLoweringSetup where
  k := band0K
  hk := by decide
  pts := band0Pts
  hpts := band0Hpts
  good := goodToomCookPoints_of_distinct band0Hpts (by decide +kernel)
  ops := band0Ops
  consumes := by decide +kernel
  returns := by decide +kernel


abbrev band1K : ℕ := 5
def band1Pts : List Point := [Point.int 0, Point.frac 0, Point.frac 2, Point.frac (-2), Point.frac 3, Point.int (-1), Point.int 1, Point.int 2, Point.int (-2)]
def band1Ops : Prog band1K :=
  [valid_ops.phaseProduct 0,
   valid_ops.phaseProduct 4,
   valid_ops.shiftL 0 1,
   valid_ops.addScaled 0 1 false 0,
   valid_ops.addScaled 4 2 false 2,
   valid_ops.addScaled 4 0 false 3,
   valid_ops.shiftL 2 1,
   valid_ops.addScaled 2 1 false 0,
   valid_ops.addScaled 4 3 false 1,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 2 3 false 1,
   valid_ops.addScaled 3 1 false 2,
   valid_ops.addScaled 4 3 true 2,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 4 2 false 1,
   valid_ops.addScaled 2 0 false 0,
   valid_ops.shiftR 2 1,
   valid_ops.addScaled 4 2 false 0,
   valid_ops.addScaled 4 0 false 5,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 4 0 true 2,
   valid_ops.addScaled 4 0 true 5,
   valid_ops.addScaled 4 2 true 3,
   valid_ops.addScaled 4 3 false 2,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 3 1 true 2,
   valid_ops.addScaled 4 1 false 1,
   valid_ops.addScaled 4 3 false 1,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 4 2 true 0,
   valid_ops.shiftL 2 2,
   valid_ops.addScaled 2 0 true 1,
   valid_ops.addScaled 0 1 true 0,
   valid_ops.shiftR 0 1,
   valid_ops.addScaled 0 4 false 4,
   valid_ops.addScaled 1 3 false 2,
   valid_ops.addScaled 2 3 false 2,
   valid_ops.addScaled 2 0 false 0,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 1 true 2,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 1 false 1,
   valid_ops.addScaled 1 3 true 2,
   valid_ops.addScaled 2 0 true 0,
   valid_ops.shiftR 2 2,
   valid_ops.addScaled 0 4 true 4]
theorem band1Hpts : band1Pts.length = q band1K := rfl
def band1 : ShorLoweringSetup where
  k := band1K
  hk := by decide
  pts := band1Pts
  hpts := band1Hpts
  good := goodToomCookPoints_of_distinct band1Hpts (by decide +kernel)
  ops := band1Ops
  consumes := by decide +kernel
  returns := by decide +kernel


abbrev band2K : ℕ := 3
def band2Pts : List Point := [Point.frac 0, Point.frac (-2), Point.int (-1), Point.int 1, Point.int 0]
def band2Ops : Prog band2K :=
  [valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 1 true 1,
   valid_ops.addScaled 2 0 false 2,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 1 false 0,
   valid_ops.addScaled 2 0 true 2,
   valid_ops.addScaled 2 0 false 0,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 1 false 1,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 1 true 0,
   valid_ops.addScaled 2 0 true 0,
   valid_ops.phaseProduct 0]
theorem band2Hpts : band2Pts.length = q band2K := rfl
def band2 : ShorLoweringSetup where
  k := band2K
  hk := by decide
  pts := band2Pts
  hpts := band2Hpts
  good := goodToomCookPoints_of_distinct band2Hpts (by decide +kernel)
  ops := band2Ops
  consumes := by decide +kernel
  returns := by decide +kernel


abbrev band3K : ℕ := 3
def band3Pts : List Point := [Point.int 0, Point.int (-2), Point.int (-1), Point.int 1, Point.frac 0]
def band3Ops : Prog band3K :=
  [valid_ops.phaseProduct 0,
   valid_ops.addScaled 0 1 true 1,
   valid_ops.addScaled 0 2 false 2,
   valid_ops.phaseProduct 0,
   valid_ops.addScaled 0 1 false 0,
   valid_ops.addScaled 0 2 true 2,
   valid_ops.addScaled 0 2 false 0,
   valid_ops.phaseProduct 0,
   valid_ops.addScaled 0 1 false 1,
   valid_ops.phaseProduct 0,
   valid_ops.addScaled 0 1 true 0,
   valid_ops.addScaled 0 2 true 0,
   valid_ops.phaseProduct 2]
theorem band3Hpts : band3Pts.length = q band3K := rfl
def band3 : ShorLoweringSetup where
  k := band3K
  hk := by decide
  pts := band3Pts
  hpts := band3Hpts
  good := goodToomCookPoints_of_distinct band3Hpts (by decide +kernel)
  ops := band3Ops
  consumes := by decide +kernel
  returns := by decide +kernel


abbrev band4K : ℕ := 2
def band4Pts : List Point := [Point.int 0, Point.frac 0, Point.int 1]
def band4Ops : Prog band4K :=
  [valid_ops.phaseProduct 0,
   valid_ops.phaseProduct 1,
   valid_ops.addScaled 0 1 false 0,
   valid_ops.phaseProduct 0,
   valid_ops.addScaled 0 1 true 0]
theorem band4Hpts : band4Pts.length = q band4K := rfl
def band4 : ShorLoweringSetup where
  k := band4K
  hk := by decide
  pts := band4Pts
  hpts := band4Hpts
  good := goodToomCookPoints_of_distinct band4Hpts (by decide +kernel)
  ops := band4Ops
  consumes := by decide +kernel
  returns := by decide +kernel


abbrev band5K : ℕ := 5
def band5Pts : List Point := [Point.int 0, Point.frac 0, Point.int 2, Point.frac 2, Point.frac (-2), Point.frac 3, Point.frac (-3), Point.int (-1), Point.int 1]
def band5Ops : Prog band5K :=
  [valid_ops.phaseProduct 0,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 3 4 false 1,
   valid_ops.shiftL 2 2,
   valid_ops.addScaled 2 1 false 1,
   valid_ops.addScaled 2 3 false 3,
   valid_ops.addScaled 2 0 false 0,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 0 true 0,
   valid_ops.addScaled 2 3 true 3,
   valid_ops.addScaled 4 1 true 1,
   valid_ops.addScaled 3 4 true 1,
   valid_ops.addScaled 2 3 false 1,
   valid_ops.addScaled 4 2 false 0,
   valid_ops.addScaled 4 0 false 4,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 4 3 true 2,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 3 1 false 0,
   valid_ops.addScaled 3 1 false 2,
   valid_ops.addScaled 4 0 false 0,
   valid_ops.addScaled 2 3 false 1,
   valid_ops.shiftR 2 2,
   valid_ops.addScaled 4 2 false 0,
   valid_ops.addScaled 4 0 false 6,
   valid_ops.shiftL 2 2,
   valid_ops.addScaled 2 4 false 0,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 3 true 2,
   valid_ops.addScaled 2 3 true 1,
   valid_ops.phaseProduct 2,
   valid_ops.addScaled 2 4 true 0,
   valid_ops.addScaled 2 1 false 3,
   valid_ops.addScaled 2 3 false 1,
   valid_ops.shiftR 2 2,
   valid_ops.addScaled 4 0 true 6,
   valid_ops.addScaled 4 2 true 2,
   valid_ops.addScaled 4 0 true 4,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 3 1 true 3,
   valid_ops.addScaled 4 3 false 1,
   valid_ops.phaseProduct 4,
   valid_ops.addScaled 4 0 true 0,
   valid_ops.addScaled 4 3 true 0,
   valid_ops.addScaled 4 2 true 0,
   valid_ops.addScaled 3 1 true 0]
theorem band5Hpts : band5Pts.length = q band5K := rfl
def band5 : ShorLoweringSetup where
  k := band5K
  hk := by decide
  pts := band5Pts
  hpts := band5Hpts
  good := goodToomCookPoints_of_distinct band5Hpts (by decide +kernel)
  ops := band5Ops
  consumes := by decide +kernel
  returns := by decide +kernel


def bands : ShorPolicySubmission where
  bands := [(4096, band0), (4086, band1), (4076, band2), (4066, band3), (4056, band4), (4046, band5)]
  sorted := by decide
  widthRule := .exact
  negation := .oneQubit

def branch0 : ShorLoweringTree := .node 2 5 (fun _ => .leaf)

def branch1 : ShorLoweringTree := .node 3 5 (fun _ => .leaf)

def branch2 : ShorLoweringTree := .node 4 3 (fun _ => .leaf)

def branch3 : ShorLoweringTree := .node 2 5 (fun i => if i.val = 1 then branch2 else .leaf)

def branch4 : ShorLoweringTree := .node 1 9 ![branch0, branch0, branch1, branch1, branch3, branch1, branch0, branch1, branch1]

def branch5 : ShorLoweringTree := .node 3 5 (fun i => if i.val = 3 then branch2 else .leaf)

def branch6 : ShorLoweringTree := .node 1 9 ![branch1, branch0, branch3, branch3, branch5, branch0, branch1, branch3, branch3]

def branch7 : ShorLoweringTree := .node 3 5 (fun i => if i.val = 1 then branch2 else .leaf)

def branch8 : ShorLoweringTree := .node 3 5 ![.leaf, branch2, .leaf, branch2, .leaf]

def branch9 : ShorLoweringTree := .node 1 9 ![branch0, branch0, branch7, branch7, branch8, branch0, branch0, branch7, branch7]

def branch10 : ShorLoweringTree := .node 2 5 ![.leaf, .leaf, branch2, branch2, .leaf]

def branch11 : ShorLoweringTree := .node 5 9 ![branch1, branch1, branch10, branch8, branch3, branch0, branch0, branch1, branch1]

def branch12 : ShorLoweringTree := .node 2 5 ![.leaf, branch2, .leaf, branch2, .leaf]

def branch13 : ShorLoweringTree := .node 1 9 ![branch1, branch0, branch8, branch3, branch12, branch1, branch1, branch12, branch12]

def branch14 : ShorLoweringTree := .node 2 5 ![.leaf, branch2, branch2, branch2, .leaf]

def branch15 : ShorLoweringTree := .node 1 9 ![branch0, branch0, branch8, branch8, branch14, branch1, branch7, branch12, branch12]

def branch16 : ShorLoweringTree := .node 1 9 ![branch0, branch1, branch8, branch8, branch14, branch1, branch7, branch8, branch8]

def branch17 : ShorLoweringTree := .node 1 9 ![branch0, branch0, branch1, branch1, branch3, branch1, branch0, branch7, branch7]

def branch18 : ShorLoweringTree := .node 0 15 ![branch4, branch6, branch6, branch6, branch6, branch9, branch9, branch11, branch11, branch13, branch15, branch15, branch16, branch16, branch17]

def tree : ShorLoweringTree := branch18

def policy : ShorTreeSubmission where
  bands := bands
  tree := tree
  wellFormed := by decide +kernel

def submittedPhaseLeaf : Shor.PhaseLeaf := .rotations .mixedFallback

end TreePolicySubmission
