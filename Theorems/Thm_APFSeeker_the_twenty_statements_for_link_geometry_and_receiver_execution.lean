/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_twenty_statements_for_link_geometry_and_receiver_execution
title: Twenty in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Twenty142.lean and its original source and build records.
statement: Establishes twenty results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheTwentyForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Native142

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open Seeker.Geometry142 (link)

private theorem c0_0_0_0 (s : Bool) :
    value (link s) 0 ⟨0,0,0⟩ = (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) := by
  rfl

private theorem c1_0_m1_0 (s : Bool) :
    value (link s) 1 ⟨0,-1,0⟩ = (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) := by
  exact atNamed (link s) 0 ⟨0,-1,0⟩ ⟨0,-2,0⟩ ⟨0,0,0⟩
    zeroJ (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 0 ⟨0,-2,0⟩ (by decide +kernel)) (c0_0_0_0 s)
    (by cases s <;> decide +kernel)

private theorem c1_0_1_0 (s : Bool) :
    value (link s) 1 ⟨0,1,0⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (link s) 0 ⟨0,1,0⟩ ⟨0,0,0⟩ ⟨0,2,0⟩
    (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (c0_0_0_0 s) (outside (link s) 0 ⟨0,2,0⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c2_0_m1_m1 (s : Bool) :
    value (link s) 2 ⟨0,-1,-1⟩ = (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) := by
  exact atNamed (link s) 1 ⟨0,-1,-1⟩ ⟨0,-1,-2⟩ ⟨0,-1,0⟩
    zeroJ (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 1 ⟨0,-1,-2⟩ (by decide +kernel)) (c1_0_m1_0 s)
    (by cases s <;> decide +kernel)

private theorem c2_0_m1_1 (s : Bool) :
    value (link s) 2 ⟨0,-1,1⟩ = (⟨0,4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (link s) 1 ⟨0,-1,1⟩ ⟨0,-1,0⟩ ⟨0,-1,2⟩
    (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) zeroJ (⟨0,4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (c1_0_m1_0 s) (outside (link s) 1 ⟨0,-1,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c2_0_1_m1 (s : Bool) :
    value (link s) 2 ⟨0,1,-1⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) := by
  exact atNamed (link s) 1 ⟨0,1,-1⟩ ⟨0,1,-2⟩ ⟨0,1,0⟩
    zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 1 ⟨0,1,-2⟩ (by decide +kernel)) (c1_0_1_0 s)
    (by cases s <;> decide +kernel)

private theorem c2_0_1_1 (s : Bool) :
    value (link s) 2 ⟨0,1,1⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (link s) 1 ⟨0,1,1⟩ ⟨0,1,0⟩ ⟨0,1,2⟩
    (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (c1_0_1_0 s) (outside (link s) 1 ⟨0,1,2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c3_m1_m1_m1 (s : Bool) :
    value (link s) 3 ⟨-1,-1,-1⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) := by
  exact atNamed (link s) 2 ⟨-1,-1,-1⟩ ⟨-2,-1,-1⟩ ⟨0,-1,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 2 ⟨-2,-1,-1⟩ (by decide +kernel)) (c2_0_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c3_m1_m1_1 (s : Bool) :
    value (link s) 3 ⟨-1,-1,1⟩ = (⟨0,0,0,0⟩,⟨0,4,4,0⟩) := by
  exact atNamed (link s) 2 ⟨-1,-1,1⟩ ⟨-2,-1,1⟩ ⟨0,-1,1⟩
    zeroJ (⟨0,4,4,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,4,4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 2 ⟨-2,-1,1⟩ (by decide +kernel)) (c2_0_m1_1 s)
    (by cases s <;> decide +kernel)

private theorem c3_m1_1_m1 (s : Bool) :
    value (link s) 3 ⟨-1,1,-1⟩ = (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) := by
  exact atNamed (link s) 2 ⟨-1,1,-1⟩ ⟨-2,1,-1⟩ ⟨0,1,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) (⟨0,0,0,0⟩,⟨0,4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 2 ⟨-2,1,-1⟩ (by decide +kernel)) (c2_0_1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c3_m1_1_1 (s : Bool) :
    value (link s) 3 ⟨-1,1,1⟩ = (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) := by
  exact atNamed (link s) 2 ⟨-1,1,1⟩ ⟨-2,1,1⟩ ⟨0,1,1⟩
    zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 2 ⟨-2,1,1⟩ (by decide +kernel)) (c2_0_1_1 s)
    (by cases s <;> decide +kernel)

private theorem c3_1_m1_m1 (s : Bool) :
    value (link s) 3 ⟨1,-1,-1⟩ = (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (link s) 2 ⟨1,-1,-1⟩ ⟨0,-1,-1⟩ ⟨2,-1,-1⟩
    (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) zeroJ (⟨4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (c2_0_m1_m1 s) (outside (link s) 2 ⟨2,-1,-1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c3_1_m1_1 (s : Bool) :
    value (link s) 3 ⟨1,-1,1⟩ = (⟨0,4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (link s) 2 ⟨1,-1,1⟩ ⟨0,-1,1⟩ ⟨2,-1,1⟩
    (⟨0,4,4,0⟩,⟨0,0,0,0⟩) zeroJ (⟨0,4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (c2_0_m1_1 s) (outside (link s) 2 ⟨2,-1,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c3_1_1_m1 (s : Bool) :
    value (link s) 3 ⟨1,1,-1⟩ = (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (link s) 2 ⟨1,1,-1⟩ ⟨0,1,-1⟩ ⟨2,1,-1⟩
    (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) zeroJ (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (c2_0_1_m1 s) (outside (link s) 2 ⟨2,1,-1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c3_1_1_1 (s : Bool) :
    value (link s) 3 ⟨1,1,1⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (link s) 2 ⟨1,1,1⟩ ⟨0,1,1⟩ ⟨2,1,1⟩
    (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) zeroJ (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (c2_0_1_1 s) (outside (link s) 2 ⟨2,1,1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c4_m1_m2_m1 (s : Bool) :
    value (link s) 4 ⟨-1,-2,-1⟩ = (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) := by
  exact atNamed (link s) 3 ⟨-1,-2,-1⟩ ⟨-1,-3,-1⟩ ⟨-1,-1,-1⟩
    zeroJ (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 3 ⟨-1,-3,-1⟩ (by decide +kernel)) (c3_m1_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c4_m1_m2_1 (s : Bool) :
    value (link s) 4 ⟨-1,-2,1⟩ = (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) := by
  exact atNamed (link s) 3 ⟨-1,-2,1⟩ ⟨-1,-3,1⟩ ⟨-1,-1,1⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,4,4,0⟩) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 3 ⟨-1,-3,1⟩ (by decide +kernel)) (c3_m1_m1_1 s)
    (by cases s <;> decide +kernel)

private theorem c4_m1_0_m1 (s : Bool) :
    value (link s) 4 ⟨-1,0,-1⟩ = (⟨0,-4,-4,0⟩,⟨4,0,0,4⟩) := by
  exact atNamed (link s) 3 ⟨-1,0,-1⟩ ⟨-1,-1,-1⟩ ⟨-1,1,-1⟩
    (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) (⟨0,-4,-4,0⟩,⟨4,0,0,4⟩)
    (by decide +kernel) (by decide +kernel) (c3_m1_m1_m1 s) (c3_m1_1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c4_m1_0_1 (s : Bool) :
    value (link s) 4 ⟨-1,0,1⟩ = (⟨-4,0,0,4⟩,⟨0,4,-4,0⟩) := by
  exact atNamed (link s) 3 ⟨-1,0,1⟩ ⟨-1,-1,1⟩ ⟨-1,1,1⟩
    (⟨0,0,0,0⟩,⟨0,4,4,0⟩) (⟨0,0,0,0⟩,⟨-4,0,0,-4⟩) (⟨-4,0,0,4⟩,⟨0,4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (c3_m1_m1_1 s) (c3_m1_1_1 s)
    (by cases s <;> decide +kernel)

private theorem c4_1_m2_m1 (s : Bool) :
    value (link s) 4 ⟨1,-2,-1⟩ = (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) := by
  exact atNamed (link s) 3 ⟨1,-2,-1⟩ ⟨1,-3,-1⟩ ⟨1,-1,-1⟩
    zeroJ (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 3 ⟨1,-3,-1⟩ (by decide +kernel)) (c3_1_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c4_1_m2_1 (s : Bool) :
    value (link s) 4 ⟨1,-2,1⟩ = (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) := by
  exact atNamed (link s) 3 ⟨1,-2,1⟩ ⟨1,-3,1⟩ ⟨1,-1,1⟩
    zeroJ (⟨0,4,4,0⟩,⟨0,0,0,0⟩) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 3 ⟨1,-3,1⟩ (by decide +kernel)) (c3_1_m1_1 s)
    (by cases s <;> decide +kernel)

private theorem c4_1_0_m1 (s : Bool) :
    value (link s) 4 ⟨1,0,-1⟩ = (⟨4,0,0,-4⟩,⟨-4,0,0,-4⟩) := by
  exact atNamed (link s) 3 ⟨1,0,-1⟩ ⟨1,-1,-1⟩ ⟨1,1,-1⟩
    (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) (⟨4,0,0,-4⟩,⟨-4,0,0,-4⟩)
    (by decide +kernel) (by decide +kernel) (c3_1_m1_m1 s) (c3_1_1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c4_1_0_1 (s : Bool) :
    value (link s) 4 ⟨1,0,1⟩ = (⟨0,4,4,0⟩,⟨0,4,-4,0⟩) := by
  exact atNamed (link s) 3 ⟨1,0,1⟩ ⟨1,-1,1⟩ ⟨1,1,1⟩
    (⟨0,4,4,0⟩,⟨0,0,0,0⟩) (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (⟨0,4,4,0⟩,⟨0,4,-4,0⟩)
    (by decide +kernel) (by decide +kernel) (c3_1_m1_1 s) (c3_1_1_1 s)
    (by cases s <;> decide +kernel)

private theorem c5_m1_m2_m2 (s : Bool) :
    value (link s) 5 ⟨-1,-2,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) := by
  exact atNamed (link s) 4 ⟨-1,-2,-2⟩ ⟨-1,-2,-3⟩ ⟨-1,-2,-1⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 4 ⟨-1,-2,-3⟩ (by decide +kernel)) (c4_m1_m2_m1 s)
    (by cases s <;> decide +kernel)

private theorem c5_m1_m2_0 (s : Bool) :
    value (link s) 5 ⟨-1,-2,0⟩ = (if s then (⟨0,-4,-4,0⟩,⟨4,0,0,-4⟩) else (⟨-4,0,0,4⟩,⟨0,-4,-4,0⟩)) := by
  exact atNamed (link s) 4 ⟨-1,-2,0⟩ ⟨-1,-2,-1⟩ ⟨-1,-2,1⟩
    (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨0,-4,-4,0⟩,⟨4,0,0,-4⟩) else (⟨-4,0,0,4⟩,⟨0,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (c4_m1_m2_m1 s) (c4_m1_m2_1 s)
    (by cases s <;> decide +kernel)

private theorem c5_m1_0_m2 (s : Bool) :
    value (link s) 5 ⟨-1,0,-2⟩ = (⟨0,0,0,0⟩,⟨0,-8,0,0⟩) := by
  exact atNamed (link s) 4 ⟨-1,0,-2⟩ ⟨-1,0,-3⟩ ⟨-1,0,-1⟩
    zeroJ (⟨0,-4,-4,0⟩,⟨4,0,0,4⟩) (⟨0,0,0,0⟩,⟨0,-8,0,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 4 ⟨-1,0,-3⟩ (by decide +kernel)) (c4_m1_0_m1 s)
    (by cases s <;> decide +kernel)

private theorem c5_m1_0_0 (s : Bool) :
    value (link s) 5 ⟨-1,0,0⟩ = (⟨0,0,-8,0⟩,⟨0,0,0,8⟩) := by
  exact atNamed (link s) 4 ⟨-1,0,0⟩ ⟨-1,0,-1⟩ ⟨-1,0,1⟩
    (⟨0,-4,-4,0⟩,⟨4,0,0,4⟩) (⟨-4,0,0,4⟩,⟨0,4,-4,0⟩) (⟨0,0,-8,0⟩,⟨0,0,0,8⟩)
    (by decide +kernel) (by decide +kernel) (c4_m1_0_m1 s) (c4_m1_0_1 s)
    (by cases s <;> decide +kernel)

private theorem c5_1_m2_m2 (s : Bool) :
    value (link s) 5 ⟨1,-2,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) := by
  exact atNamed (link s) 4 ⟨1,-2,-2⟩ ⟨1,-2,-3⟩ ⟨1,-2,-1⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 4 ⟨1,-2,-3⟩ (by decide +kernel)) (c4_1_m2_m1 s)
    (by cases s <;> decide +kernel)

private theorem c5_1_m2_0 (s : Bool) :
    value (link s) 5 ⟨1,-2,0⟩ = (if s then (⟨0,4,4,0⟩,⟨4,0,0,-4⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩)) := by
  exact atNamed (link s) 4 ⟨1,-2,0⟩ ⟨1,-2,-1⟩ ⟨1,-2,1⟩
    (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨0,4,4,0⟩,⟨4,0,0,-4⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (c4_1_m2_m1 s) (c4_1_m2_1 s)
    (by cases s <;> decide +kernel)

private theorem c5_1_0_m2 (s : Bool) :
    value (link s) 5 ⟨1,0,-2⟩ = (⟨0,0,0,0⟩,⟨4,4,-4,-4⟩) := by
  exact atNamed (link s) 4 ⟨1,0,-2⟩ ⟨1,0,-3⟩ ⟨1,0,-1⟩
    zeroJ (⟨4,0,0,-4⟩,⟨-4,0,0,-4⟩) (⟨0,0,0,0⟩,⟨4,4,-4,-4⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 4 ⟨1,0,-3⟩ (by decide +kernel)) (c4_1_0_m1 s)
    (by cases s <;> decide +kernel)

private theorem c5_1_0_0 (s : Bool) :
    value (link s) 5 ⟨1,0,0⟩ = (⟨4,-4,4,-4⟩,⟨4,4,4,4⟩) := by
  exact atNamed (link s) 4 ⟨1,0,0⟩ ⟨1,0,-1⟩ ⟨1,0,1⟩
    (⟨4,0,0,-4⟩,⟨-4,0,0,-4⟩) (⟨0,4,4,0⟩,⟨0,4,-4,0⟩) (⟨4,-4,4,-4⟩,⟨4,4,4,4⟩)
    (by decide +kernel) (by decide +kernel) (c4_1_0_m1 s) (c4_1_0_1 s)
    (by cases s <;> decide +kernel)

private theorem c6_m2_m2_m2 (s : Bool) :
    value (link s) 6 ⟨-2,-2,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) := by
  exact atNamed (link s) 5 ⟨-2,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨-1,-2,-2⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 5 ⟨-3,-2,-2⟩ (by decide +kernel)) (c5_m1_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c6_m2_m2_0 (s : Bool) :
    value (link s) 6 ⟨-2,-2,0⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) := by
  exact atNamed (link s) 5 ⟨-2,-2,0⟩ ⟨-3,-2,0⟩ ⟨-1,-2,0⟩
    zeroJ (if s then (⟨0,-4,-4,0⟩,⟨4,0,0,-4⟩) else (⟨-4,0,0,4⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 5 ⟨-3,-2,0⟩ (by decide +kernel)) (c5_m1_m2_0 s)
    (by cases s <;> decide +kernel)

private theorem c6_m2_0_m2 (s : Bool) :
    value (link s) 6 ⟨-2,0,-2⟩ = (⟨0,0,0,0⟩,⟨-8,0,0,0⟩) := by
  exact atNamed (link s) 5 ⟨-2,0,-2⟩ ⟨-3,0,-2⟩ ⟨-1,0,-2⟩
    zeroJ (⟨0,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,0,0,0⟩,⟨-8,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (outside (link s) 5 ⟨-3,0,-2⟩ (by decide +kernel)) (c5_m1_0_m2 s)
    (by cases s <;> decide +kernel)

private theorem c6_m2_0_0 (s : Bool) :
    value (link s) 6 ⟨-2,0,0⟩ = zeroJ := by
  exact atNamed (link s) 5 ⟨-2,0,0⟩ ⟨-3,0,0⟩ ⟨-1,0,0⟩
    zeroJ (⟨0,0,-8,0⟩,⟨0,0,0,8⟩) zeroJ
    (by decide +kernel) (by decide +kernel) (outside (link s) 5 ⟨-3,0,0⟩ (by decide +kernel)) (c5_m1_0_0 s)
    (by cases s <;> decide +kernel)

private theorem c6_0_m2_m2 (s : Bool) :
    value (link s) 6 ⟨0,-2,-2⟩ = (if s then (⟨-4,0,0,4⟩,⟨-4,0,0,4⟩) else (⟨0,4,4,0⟩,⟨0,4,4,0⟩)) := by
  exact atNamed (link s) 5 ⟨0,-2,-2⟩ ⟨-1,-2,-2⟩ ⟨1,-2,-2⟩
    (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) (if s then (⟨-4,0,0,4⟩,⟨-4,0,0,4⟩) else (⟨0,4,4,0⟩,⟨0,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (c5_m1_m2_m2 s) (c5_1_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c6_0_m2_0 (s : Bool) :
    value (link s) 6 ⟨0,-2,0⟩ = zeroJ := by
  exact atNamed (link s) 5 ⟨0,-2,0⟩ ⟨-1,-2,0⟩ ⟨1,-2,0⟩
    (if s then (⟨0,-4,-4,0⟩,⟨4,0,0,-4⟩) else (⟨-4,0,0,4⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,4,4,0⟩,⟨4,0,0,-4⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩)) zeroJ
    (by decide +kernel) (by decide +kernel) (c5_m1_m2_0 s) (c5_1_m2_0 s)
    (by cases s <;> decide +kernel)

private theorem c6_0_0_m2 (s : Bool) :
    value (link s) 6 ⟨0,0,-2⟩ = (⟨8,0,0,0⟩,⟨4,-4,-4,4⟩) := by
  exact atNamed (link s) 5 ⟨0,0,-2⟩ ⟨-1,0,-2⟩ ⟨1,0,-2⟩
    (⟨0,0,0,0⟩,⟨0,-8,0,0⟩) (⟨0,0,0,0⟩,⟨4,4,-4,-4⟩) (⟨8,0,0,0⟩,⟨4,-4,-4,4⟩)
    (by decide +kernel) (by decide +kernel) (c5_m1_0_m2 s) (c5_1_0_m2 s)
    (by cases s <;> decide +kernel)

private theorem c6_0_0_0 (s : Bool) :
    value (link s) 6 ⟨0,0,0⟩ = (⟨0,0,-16,0⟩,⟨8,-8,8,-8⟩) := by
  exact atNamed (link s) 5 ⟨0,0,0⟩ ⟨-1,0,0⟩ ⟨1,0,0⟩
    (⟨0,0,-8,0⟩,⟨0,0,0,8⟩) (⟨4,-4,4,-4⟩,⟨4,4,4,4⟩) (⟨0,0,-16,0⟩,⟨8,-8,8,-8⟩)
    (by decide +kernel) (by decide +kernel) (c5_m1_0_0 s) (c5_1_0_0 s)
    (by cases s <;> decide +kernel)

private theorem c6_2_m2_m2 (s : Bool) :
    value (link s) 6 ⟨2,-2,-2⟩ = (if s then (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 5 ⟨2,-2,-2⟩ ⟨1,-2,-2⟩ ⟨3,-2,-2⟩
    (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) zeroJ (if s then (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c5_1_m2_m2 s) (outside (link s) 5 ⟨3,-2,-2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c6_2_m2_0 (s : Bool) :
    value (link s) 6 ⟨2,-2,0⟩ = (if s then (⟨0,8,8,0⟩,⟨0,0,0,0⟩) else (⟨8,0,0,-8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 5 ⟨2,-2,0⟩ ⟨1,-2,0⟩ ⟨3,-2,0⟩
    (if s then (⟨0,4,4,0⟩,⟨4,0,0,-4⟩) else (⟨4,0,0,-4⟩,⟨0,-4,-4,0⟩)) zeroJ (if s then (⟨0,8,8,0⟩,⟨0,0,0,0⟩) else (⟨8,0,0,-8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c5_1_m2_0 s) (outside (link s) 5 ⟨3,-2,0⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c6_2_0_m2 (s : Bool) :
    value (link s) 6 ⟨2,0,-2⟩ = (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩) := by
  exact atNamed (link s) 5 ⟨2,0,-2⟩ ⟨1,0,-2⟩ ⟨3,0,-2⟩
    (⟨0,0,0,0⟩,⟨4,4,-4,-4⟩) zeroJ (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (c5_1_0_m2 s) (outside (link s) 5 ⟨3,0,-2⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c6_2_0_0 (s : Bool) :
    value (link s) 6 ⟨2,0,0⟩ = zeroJ := by
  exact atNamed (link s) 5 ⟨2,0,0⟩ ⟨1,0,0⟩ ⟨3,0,0⟩
    (⟨4,-4,4,-4⟩,⟨4,4,4,4⟩) zeroJ zeroJ
    (by decide +kernel) (by decide +kernel) (c5_1_0_0 s) (outside (link s) 5 ⟨3,0,0⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c7_m2_m3_m2 (s : Bool) :
    value (link s) 7 ⟨-2,-3,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) := by
  exact atNamed (link s) 6 ⟨-2,-3,-2⟩ ⟨-2,-4,-2⟩ ⟨-2,-2,-2⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 6 ⟨-2,-4,-2⟩ (by decide +kernel)) (c6_m2_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c7_m2_m3_0 (s : Bool) :
    value (link s) 7 ⟨-2,-3,0⟩ = (if s then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩)) := by
  exact atNamed (link s) 6 ⟨-2,-3,0⟩ ⟨-2,-4,0⟩ ⟨-2,-2,0⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 6 ⟨-2,-4,0⟩ (by decide +kernel)) (c6_m2_m2_0 s)
    (by cases s <;> decide +kernel)

private theorem c7_m2_m1_m2 (s : Bool) :
    value (link s) 7 ⟨-2,-1,-2⟩ = (if s then (⟨4,0,0,-4⟩,⟨0,8,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,8,0,0⟩)) := by
  exact atNamed (link s) 6 ⟨-2,-1,-2⟩ ⟨-2,-2,-2⟩ ⟨-2,0,-2⟩
    (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) (⟨0,0,0,0⟩,⟨-8,0,0,0⟩) (if s then (⟨4,0,0,-4⟩,⟨0,8,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,8,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c6_m2_m2_m2 s) (c6_m2_0_m2 s)
    (by cases s <;> decide +kernel)

private theorem c7_m2_m1_0 (s : Bool) :
    value (link s) 7 ⟨-2,-1,0⟩ = (if s then (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 6 ⟨-2,-1,0⟩ ⟨-2,-2,0⟩ ⟨-2,0,0⟩
    (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) zeroJ (if s then (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c6_m2_m2_0 s) (c6_m2_0_0 s)
    (by cases s <;> decide +kernel)

private theorem c7_0_m3_m2 (s : Bool) :
    value (link s) 7 ⟨0,-3,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨-4,4,4,4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩)) := by
  exact atNamed (link s) 6 ⟨0,-3,-2⟩ ⟨0,-4,-2⟩ ⟨0,-2,-2⟩
    zeroJ (if s then (⟨-4,0,0,4⟩,⟨-4,0,0,4⟩) else (⟨0,4,4,0⟩,⟨0,4,4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨-4,4,4,4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 6 ⟨0,-4,-2⟩ (by decide +kernel)) (c6_0_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c7_0_m3_0 (s : Bool) :
    value (link s) 7 ⟨0,-3,0⟩ = zeroJ := by
  exact atNamed (link s) 6 ⟨0,-3,0⟩ ⟨0,-4,0⟩ ⟨0,-2,0⟩
    zeroJ zeroJ zeroJ
    (by decide +kernel) (by decide +kernel) (outside (link s) 6 ⟨0,-4,0⟩ (by decide +kernel)) (c6_0_m2_0 s)
    (by cases s <;> decide +kernel)

private theorem c7_0_m1_m2 (s : Bool) :
    value (link s) 7 ⟨0,-1,-2⟩ = (if s then (⟨-4,-4,-4,4⟩,⟨4,-4,4,4⟩) else (⟨-4,4,4,4⟩,⟨4,-4,4,4⟩)) := by
  exact atNamed (link s) 6 ⟨0,-1,-2⟩ ⟨0,-2,-2⟩ ⟨0,0,-2⟩
    (if s then (⟨-4,0,0,4⟩,⟨-4,0,0,4⟩) else (⟨0,4,4,0⟩,⟨0,4,4,0⟩)) (⟨8,0,0,0⟩,⟨4,-4,-4,4⟩) (if s then (⟨-4,-4,-4,4⟩,⟨4,-4,4,4⟩) else (⟨-4,4,4,4⟩,⟨4,-4,4,4⟩))
    (by decide +kernel) (by decide +kernel) (c6_0_m2_m2 s) (c6_0_0_m2 s)
    (by cases s <;> decide +kernel)

private theorem c7_0_m1_0 (s : Bool) :
    value (link s) 7 ⟨0,-1,0⟩ = (⟨0,0,0,0⟩,⟨-8,-8,-24,-8⟩) := by
  exact atNamed (link s) 6 ⟨0,-1,0⟩ ⟨0,-2,0⟩ ⟨0,0,0⟩
    zeroJ (⟨0,0,-16,0⟩,⟨8,-8,8,-8⟩) (⟨0,0,0,0⟩,⟨-8,-8,-24,-8⟩)
    (by decide +kernel) (by decide +kernel) (c6_0_m2_0 s) (c6_0_0_0 s)
    (by cases s <;> decide +kernel)

private theorem c7_2_m3_m2 (s : Bool) :
    value (link s) 7 ⟨2,-3,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) := by
  exact atNamed (link s) 6 ⟨2,-3,-2⟩ ⟨2,-4,-2⟩ ⟨2,-2,-2⟩
    zeroJ (if s then (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩)) (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 6 ⟨2,-4,-2⟩ (by decide +kernel)) (c6_2_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c7_2_m3_0 (s : Bool) :
    value (link s) 7 ⟨2,-3,0⟩ = (if s then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩)) := by
  exact atNamed (link s) 6 ⟨2,-3,0⟩ ⟨2,-4,0⟩ ⟨2,-2,0⟩
    zeroJ (if s then (⟨0,8,8,0⟩,⟨0,0,0,0⟩) else (⟨8,0,0,-8⟩,⟨0,0,0,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 6 ⟨2,-4,0⟩ (by decide +kernel)) (c6_2_m2_0 s)
    (by cases s <;> decide +kernel)

private theorem c7_2_m1_m2 (s : Bool) :
    value (link s) 7 ⟨2,-1,-2⟩ = (if s then (⟨0,4,4,0⟩,⟨-4,4,4,-4⟩) else (⟨4,0,0,-4⟩,⟨-4,4,4,-4⟩)) := by
  exact atNamed (link s) 6 ⟨2,-1,-2⟩ ⟨2,-2,-2⟩ ⟨2,0,-2⟩
    (if s then (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩)) (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩) (if s then (⟨0,4,4,0⟩,⟨-4,4,4,-4⟩) else (⟨4,0,0,-4⟩,⟨-4,4,4,-4⟩))
    (by decide +kernel) (by decide +kernel) (c6_2_m2_m2 s) (c6_2_0_m2 s)
    (by cases s <;> decide +kernel)

private theorem c7_2_m1_0 (s : Bool) :
    value (link s) 7 ⟨2,-1,0⟩ = (if s then (⟨-8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨0,8,8,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 6 ⟨2,-1,0⟩ ⟨2,-2,0⟩ ⟨2,0,0⟩
    (if s then (⟨0,8,8,0⟩,⟨0,0,0,0⟩) else (⟨8,0,0,-8⟩,⟨0,0,0,0⟩)) zeroJ (if s then (⟨-8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨0,8,8,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c6_2_m2_0 s) (c6_2_0_0 s)
    (by cases s <;> decide +kernel)

private theorem c8_m2_m3_m3 (s : Bool) :
    value (link s) 8 ⟨-2,-3,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) := by
  exact atNamed (link s) 7 ⟨-2,-3,-3⟩ ⟨-2,-3,-4⟩ ⟨-2,-3,-2⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 7 ⟨-2,-3,-4⟩ (by decide +kernel)) (c7_m2_m3_m2 s)
    (by cases s <;> decide +kernel)

private theorem c8_m2_m3_m1 (s : Bool) :
    value (link s) 8 ⟨-2,-3,-1⟩ = (if s then (⟨4,0,0,-4⟩,⟨0,8,8,0⟩) else (⟨0,-4,-4,0⟩,⟨8,0,0,-8⟩)) := by
  exact atNamed (link s) 7 ⟨-2,-3,-1⟩ ⟨-2,-3,-2⟩ ⟨-2,-3,0⟩
    (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩)) (if s then (⟨4,0,0,-4⟩,⟨0,8,8,0⟩) else (⟨0,-4,-4,0⟩,⟨8,0,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (c7_m2_m3_m2 s) (c7_m2_m3_0 s)
    (by cases s <;> decide +kernel)

private theorem c8_m2_m1_m3 (s : Bool) :
    value (link s) 8 ⟨-2,-1,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨12,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,0⟩)) := by
  exact atNamed (link s) 7 ⟨-2,-1,-3⟩ ⟨-2,-1,-4⟩ ⟨-2,-1,-2⟩
    zeroJ (if s then (⟨4,0,0,-4⟩,⟨0,8,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,8,0,0⟩)) (if s then (⟨0,0,0,0⟩,⟨12,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 7 ⟨-2,-1,-4⟩ (by decide +kernel)) (c7_m2_m1_m2 s)
    (by cases s <;> decide +kernel)

private theorem c8_m2_m1_m1 (s : Bool) :
    value (link s) 8 ⟨-2,-1,-1⟩ = (if s then (⟨-4,0,0,-4⟩,⟨0,-8,-8,0⟩) else (⟨-8,-4,-4,0⟩,⟨-8,0,0,8⟩)) := by
  exact atNamed (link s) 7 ⟨-2,-1,-1⟩ ⟨-2,-1,-2⟩ ⟨-2,-1,0⟩
    (if s then (⟨4,0,0,-4⟩,⟨0,8,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,8,0,0⟩)) (if s then (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) (if s then (⟨-4,0,0,-4⟩,⟨0,-8,-8,0⟩) else (⟨-8,-4,-4,0⟩,⟨-8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (c7_m2_m1_m2 s) (c7_m2_m1_0 s)
    (by cases s <;> decide +kernel)

private theorem c8_0_m3_m3 (s : Bool) :
    value (link s) 8 ⟨0,-3,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩)) := by
  exact atNamed (link s) 7 ⟨0,-3,-3⟩ ⟨0,-3,-4⟩ ⟨0,-3,-2⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨-4,4,4,4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 7 ⟨0,-3,-4⟩ (by decide +kernel)) (c7_0_m3_m2 s)
    (by cases s <;> decide +kernel)

private theorem c8_0_m3_m1 (s : Bool) :
    value (link s) 8 ⟨0,-3,-1⟩ = (if s then (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 7 ⟨0,-3,-1⟩ ⟨0,-3,-2⟩ ⟨0,-3,0⟩
    (if s then (⟨0,0,0,0⟩,⟨-4,4,4,4⟩) else (⟨0,0,0,0⟩,⟨4,4,4,-4⟩)) zeroJ (if s then (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c7_0_m3_m2 s) (c7_0_m3_0 s)
    (by cases s <;> decide +kernel)

private theorem c8_0_m1_m3 (s : Bool) :
    value (link s) 8 ⟨0,-1,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨-8,-8,0,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,8,0⟩)) := by
  exact atNamed (link s) 7 ⟨0,-1,-3⟩ ⟨0,-1,-4⟩ ⟨0,-1,-2⟩
    zeroJ (if s then (⟨-4,-4,-4,4⟩,⟨4,-4,4,4⟩) else (⟨-4,4,4,4⟩,⟨4,-4,4,4⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,-8,0,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,8,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 7 ⟨0,-1,-4⟩ (by decide +kernel)) (c7_0_m1_m2 s)
    (by cases s <;> decide +kernel)

private theorem c8_0_m1_m1 (s : Bool) :
    value (link s) 8 ⟨0,-1,-1⟩ = (if s then (⟨0,0,-8,8⟩,⟨-8,8,-8,24⟩) else (⟨0,8,0,8⟩,⟨-8,8,-8,24⟩)) := by
  exact atNamed (link s) 7 ⟨0,-1,-1⟩ ⟨0,-1,-2⟩ ⟨0,-1,0⟩
    (if s then (⟨-4,-4,-4,4⟩,⟨4,-4,4,4⟩) else (⟨-4,4,4,4⟩,⟨4,-4,4,4⟩)) (⟨0,0,0,0⟩,⟨-8,-8,-24,-8⟩) (if s then (⟨0,0,-8,8⟩,⟨-8,8,-8,24⟩) else (⟨0,8,0,8⟩,⟨-8,8,-8,24⟩))
    (by decide +kernel) (by decide +kernel) (c7_0_m1_m2 s) (c7_0_m1_0 s)
    (by cases s <;> decide +kernel)

private theorem c8_2_m3_m3 (s : Bool) :
    value (link s) 8 ⟨2,-3,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) := by
  exact atNamed (link s) 7 ⟨2,-3,-3⟩ ⟨2,-3,-4⟩ ⟨2,-3,-2⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 7 ⟨2,-3,-4⟩ (by decide +kernel)) (c7_2_m3_m2 s)
    (by cases s <;> decide +kernel)

private theorem c8_2_m3_m1 (s : Bool) :
    value (link s) 8 ⟨2,-3,-1⟩ = (if s then (⟨0,4,4,0⟩,⟨8,0,0,-8⟩) else (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩)) := by
  exact atNamed (link s) 7 ⟨2,-3,-1⟩ ⟨2,-3,-2⟩ ⟨2,-3,0⟩
    (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩)) (if s then (⟨0,4,4,0⟩,⟨8,0,0,-8⟩) else (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩))
    (by decide +kernel) (by decide +kernel) (c7_2_m3_m2 s) (c7_2_m3_0 s)
    (by cases s <;> decide +kernel)

private theorem c8_2_m1_m3 (s : Bool) :
    value (link s) 8 ⟨2,-1,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨4,8,0,-4⟩) else (⟨0,0,0,0⟩,⟨8,4,-4,-8⟩)) := by
  exact atNamed (link s) 7 ⟨2,-1,-3⟩ ⟨2,-1,-4⟩ ⟨2,-1,-2⟩
    zeroJ (if s then (⟨0,4,4,0⟩,⟨-4,4,4,-4⟩) else (⟨4,0,0,-4⟩,⟨-4,4,4,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨4,8,0,-4⟩) else (⟨0,0,0,0⟩,⟨8,4,-4,-8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 7 ⟨2,-1,-4⟩ (by decide +kernel)) (c7_2_m1_m2 s)
    (by cases s <;> decide +kernel)

private theorem c8_2_m1_m1 (s : Bool) :
    value (link s) 8 ⟨2,-1,-1⟩ = (if s then (⟨-4,0,8,4⟩,⟨-8,0,0,8⟩) else (⟨0,-4,4,0⟩,⟨0,8,8,0⟩)) := by
  exact atNamed (link s) 7 ⟨2,-1,-1⟩ ⟨2,-1,-2⟩ ⟨2,-1,0⟩
    (if s then (⟨0,4,4,0⟩,⟨-4,4,4,-4⟩) else (⟨4,0,0,-4⟩,⟨-4,4,4,-4⟩)) (if s then (⟨-8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨0,8,8,0⟩,⟨0,0,0,0⟩)) (if s then (⟨-4,0,8,4⟩,⟨-8,0,0,8⟩) else (⟨0,-4,4,0⟩,⟨0,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (c7_2_m1_m2 s) (c7_2_m1_0 s)
    (by cases s <;> decide +kernel)

private theorem c9_m3_m3_m3 (s : Bool) :
    value (link s) 9 ⟨-3,-3,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) := by
  exact atNamed (link s) 8 ⟨-3,-3,-3⟩ ⟨-4,-3,-3⟩ ⟨-2,-3,-3⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 8 ⟨-4,-3,-3⟩ (by decide +kernel)) (c8_m2_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c9_m3_m3_m1 (s : Bool) :
    value (link s) 9 ⟨-3,-3,-1⟩ = (if s then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩)) := by
  exact atNamed (link s) 8 ⟨-3,-3,-1⟩ ⟨-4,-3,-1⟩ ⟨-2,-3,-1⟩
    zeroJ (if s then (⟨4,0,0,-4⟩,⟨0,8,8,0⟩) else (⟨0,-4,-4,0⟩,⟨8,0,0,-8⟩)) (if s then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 8 ⟨-4,-3,-1⟩ (by decide +kernel)) (c8_m2_m3_m1 s)
    (by cases s <;> decide +kernel)

private theorem c9_m3_m1_m3 (s : Bool) :
    value (link s) 9 ⟨-3,-1,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-12,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,-8,0,4⟩)) := by
  exact atNamed (link s) 8 ⟨-3,-1,-3⟩ ⟨-4,-1,-3⟩ ⟨-2,-1,-3⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨12,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-12,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,-8,0,4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 8 ⟨-4,-1,-3⟩ (by decide +kernel)) (c8_m2_m1_m3 s)
    (by cases s <;> decide +kernel)

private theorem c9_m3_m1_m1 (s : Bool) :
    value (link s) 9 ⟨-3,-1,-1⟩ = (if s then (⟨0,0,0,0⟩,⟨-12,0,0,4⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,0⟩)) := by
  exact atNamed (link s) 8 ⟨-3,-1,-1⟩ ⟨-4,-1,-1⟩ ⟨-2,-1,-1⟩
    zeroJ (if s then (⟨-4,0,0,-4⟩,⟨0,-8,-8,0⟩) else (⟨-8,-4,-4,0⟩,⟨-8,0,0,8⟩)) (if s then (⟨0,0,0,0⟩,⟨-12,0,0,4⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 8 ⟨-4,-1,-1⟩ (by decide +kernel)) (c8_m2_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c9_m1_m3_m3 (s : Bool) :
    value (link s) 9 ⟨-1,-3,-3⟩ = (if s then (⟨0,-4,-4,0⟩,⟨4,-4,-4,-4⟩) else (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩)) := by
  exact atNamed (link s) 8 ⟨-1,-3,-3⟩ ⟨-2,-3,-3⟩ ⟨0,-3,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩)) (if s then (⟨0,-4,-4,0⟩,⟨4,-4,-4,-4⟩) else (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩))
    (by decide +kernel) (by decide +kernel) (c8_m2_m3_m3 s) (c8_0_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c9_m1_m3_m1 (s : Bool) :
    value (link s) 9 ⟨-1,-3,-1⟩ = (if s then (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩) else (⟨0,4,4,0⟩,⟨-4,4,4,4⟩)) := by
  exact atNamed (link s) 8 ⟨-1,-3,-1⟩ ⟨-2,-3,-1⟩ ⟨0,-3,-1⟩
    (if s then (⟨4,0,0,-4⟩,⟨0,8,8,0⟩) else (⟨0,-4,-4,0⟩,⟨8,0,0,-8⟩)) (if s then (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩)) (if s then (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩) else (⟨0,4,4,0⟩,⟨-4,4,4,4⟩))
    (by decide +kernel) (by decide +kernel) (c8_m2_m3_m1 s) (c8_0_m3_m1 s)
    (by cases s <;> decide +kernel)

private theorem c9_m1_m1_m3 (s : Bool) :
    value (link s) 9 ⟨-1,-1,-3⟩ = (if s then (⟨0,12,4,0⟩,⟨-8,8,0,0⟩) else (⟨4,8,0,-4⟩,⟨0,8,0,-8⟩)) := by
  exact atNamed (link s) 8 ⟨-1,-1,-3⟩ ⟨-2,-1,-3⟩ ⟨0,-1,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨12,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨8,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,-8,0,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,8,0⟩)) (if s then (⟨0,12,4,0⟩,⟨-8,8,0,0⟩) else (⟨4,8,0,-4⟩,⟨0,8,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (c8_m2_m1_m3 s) (c8_0_m1_m3 s)
    (by cases s <;> decide +kernel)

private theorem c9_m1_m1_m1 (s : Bool) :
    value (link s) 9 ⟨-1,-1,-1⟩ = (if s then (⟨4,0,0,-12⟩,⟨8,8,16,16⟩) else (⟨-8,-12,-12,0⟩,⟨8,16,24,16⟩)) := by
  exact atNamed (link s) 8 ⟨-1,-1,-1⟩ ⟨-2,-1,-1⟩ ⟨0,-1,-1⟩
    (if s then (⟨-4,0,0,-4⟩,⟨0,-8,-8,0⟩) else (⟨-8,-4,-4,0⟩,⟨-8,0,0,8⟩)) (if s then (⟨0,0,-8,8⟩,⟨-8,8,-8,24⟩) else (⟨0,8,0,8⟩,⟨-8,8,-8,24⟩)) (if s then (⟨4,0,0,-12⟩,⟨8,8,16,16⟩) else (⟨-8,-12,-12,0⟩,⟨8,16,24,16⟩))
    (by decide +kernel) (by decide +kernel) (c8_m2_m1_m1 s) (c8_0_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c9_1_m3_m3 (s : Bool) :
    value (link s) 9 ⟨1,-3,-3⟩ = (if s then (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩) else (⟨4,4,4,-4⟩,⟨0,4,4,0⟩)) := by
  exact atNamed (link s) 8 ⟨1,-3,-3⟩ ⟨0,-3,-3⟩ ⟨2,-3,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨4,4,4,-4⟩) else (⟨0,0,0,0⟩,⟨4,-4,-4,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) (if s then (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩) else (⟨4,4,4,-4⟩,⟨0,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (c8_0_m3_m3 s) (c8_2_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c9_1_m3_m1 (s : Bool) :
    value (link s) 9 ⟨1,-3,-1⟩ = (if s then (⟨-4,-4,-4,4⟩,⟨0,-4,-4,0⟩) else (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩)) := by
  exact atNamed (link s) 8 ⟨1,-3,-1⟩ ⟨0,-3,-1⟩ ⟨2,-3,-1⟩
    (if s then (⟨-4,-4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,4⟩,⟨0,0,0,0⟩)) (if s then (⟨0,4,4,0⟩,⟨8,0,0,-8⟩) else (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩)) (if s then (⟨-4,-4,-4,4⟩,⟨0,-4,-4,0⟩) else (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩))
    (by decide +kernel) (by decide +kernel) (c8_0_m3_m1 s) (c8_2_m3_m1 s)
    (by cases s <;> decide +kernel)

private theorem c9_1_m1_m3 (s : Bool) :
    value (link s) 9 ⟨1,-1,-3⟩ = (if s then (⟨8,-8,0,0⟩,⟨8,-4,-4,0⟩) else (⟨0,-8,0,8⟩,⟨4,-8,-8,4⟩)) := by
  exact atNamed (link s) 8 ⟨1,-1,-3⟩ ⟨0,-1,-3⟩ ⟨2,-1,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨-8,-8,0,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨4,8,0,-4⟩) else (⟨0,0,0,0⟩,⟨8,4,-4,-8⟩)) (if s then (⟨8,-8,0,0⟩,⟨8,-4,-4,0⟩) else (⟨0,-8,0,8⟩,⟨4,-8,-8,4⟩))
    (by decide +kernel) (by decide +kernel) (c8_0_m1_m3 s) (c8_2_m1_m3 s)
    (by cases s <;> decide +kernel)

private theorem c9_1_m1_m1 (s : Bool) :
    value (link s) 9 ⟨1,-1,-1⟩ = (if s then (⟨-8,-8,-32,0⟩,⟨-4,8,16,4⟩) else (⟨-8,0,-24,0⟩,⟨8,-4,4,-8⟩)) := by
  exact atNamed (link s) 8 ⟨1,-1,-1⟩ ⟨0,-1,-1⟩ ⟨2,-1,-1⟩
    (if s then (⟨0,0,-8,8⟩,⟨-8,8,-8,24⟩) else (⟨0,8,0,8⟩,⟨-8,8,-8,24⟩)) (if s then (⟨-4,0,8,4⟩,⟨-8,0,0,8⟩) else (⟨0,-4,4,0⟩,⟨0,8,8,0⟩)) (if s then (⟨-8,-8,-32,0⟩,⟨-4,8,16,4⟩) else (⟨-8,0,-24,0⟩,⟨8,-4,4,-8⟩))
    (by decide +kernel) (by decide +kernel) (c8_0_m1_m1 s) (c8_2_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c9_3_m3_m3 (s : Bool) :
    value (link s) 9 ⟨3,-3,-3⟩ = (if s then (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 8 ⟨3,-3,-3⟩ ⟨2,-3,-3⟩ ⟨4,-3,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,0,0,4⟩)) zeroJ (if s then (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c8_2_m3_m3 s) (outside (link s) 8 ⟨4,-3,-3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c9_3_m3_m1 (s : Bool) :
    value (link s) 9 ⟨3,-3,-1⟩ = (if s then (⟨0,12,12,0⟩,⟨0,0,0,0⟩) else (⟨12,0,0,-12⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 8 ⟨3,-3,-1⟩ ⟨2,-3,-1⟩ ⟨4,-3,-1⟩
    (if s then (⟨0,4,4,0⟩,⟨8,0,0,-8⟩) else (⟨4,0,0,-4⟩,⟨0,-8,-8,0⟩)) zeroJ (if s then (⟨0,12,12,0⟩,⟨0,0,0,0⟩) else (⟨12,0,0,-12⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c8_2_m3_m1 s) (outside (link s) 8 ⟨4,-3,-1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c9_3_m1_m3 (s : Bool) :
    value (link s) 9 ⟨3,-1,-3⟩ = (if s then (⟨-8,4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,8,8,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 8 ⟨3,-1,-3⟩ ⟨2,-1,-3⟩ ⟨4,-1,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨4,8,0,-4⟩) else (⟨0,0,0,0⟩,⟨8,4,-4,-8⟩)) zeroJ (if s then (⟨-8,4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,8,8,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c8_2_m1_m3 s) (outside (link s) 8 ⟨4,-1,-3⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c9_3_m1_m1 (s : Bool) :
    value (link s) 9 ⟨3,-1,-1⟩ = (if s then (⟨-4,-8,0,4⟩,⟨0,0,0,0⟩) else (⟨-8,-4,4,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 8 ⟨3,-1,-1⟩ ⟨2,-1,-1⟩ ⟨4,-1,-1⟩
    (if s then (⟨-4,0,8,4⟩,⟨-8,0,0,8⟩) else (⟨0,-4,4,0⟩,⟨0,8,8,0⟩)) zeroJ (if s then (⟨-4,-8,0,4⟩,⟨0,0,0,0⟩) else (⟨-8,-4,4,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c8_2_m1_m1 s) (outside (link s) 8 ⟨4,-1,-1⟩ (by decide +kernel))
    (by cases s <;> decide +kernel)

private theorem c10_m3_m4_m3 (s : Bool) :
    value (link s) 10 ⟨-3,-4,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) := by
  exact atNamed (link s) 9 ⟨-3,-4,-3⟩ ⟨-3,-5,-3⟩ ⟨-3,-3,-3⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 9 ⟨-3,-5,-3⟩ (by decide +kernel)) (c9_m3_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c10_m3_m4_m1 (s : Bool) :
    value (link s) 10 ⟨-3,-4,-1⟩ = (if s then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩)) := by
  exact atNamed (link s) 9 ⟨-3,-4,-1⟩ ⟨-3,-5,-1⟩ ⟨-3,-3,-1⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩)) (if s then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 9 ⟨-3,-5,-1⟩ (by decide +kernel)) (c9_m3_m3_m1 s)
    (by cases s <;> decide +kernel)

private theorem c10_m3_m2_m3 (s : Bool) :
    value (link s) 10 ⟨-3,-2,-3⟩ = (if s then (⟨-4,0,0,4⟩,⟨12,0,0,-4⟩) else (⟨0,4,4,0⟩,⟨-4,-8,0,4⟩)) := by
  exact atNamed (link s) 9 ⟨-3,-2,-3⟩ ⟨-3,-3,-3⟩ ⟨-3,-1,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-12,-4,0⟩) else (⟨0,0,0,0⟩,⟨-4,-8,0,4⟩)) (if s then (⟨-4,0,0,4⟩,⟨12,0,0,-4⟩) else (⟨0,4,4,0⟩,⟨-4,-8,0,4⟩))
    (by decide +kernel) (by decide +kernel) (c9_m3_m3_m3 s) (c9_m3_m1_m3 s)
    (by cases s <;> decide +kernel)

private theorem c10_m3_m2_m1 (s : Bool) :
    value (link s) 10 ⟨-3,-2,-1⟩ = (if s then (⟨0,12,12,0⟩,⟨0,-12,-4,0⟩) else (⟨12,0,0,-12⟩,⟨-8,4,4,0⟩)) := by
  exact atNamed (link s) 9 ⟨-3,-2,-1⟩ ⟨-3,-3,-1⟩ ⟨-3,-1,-1⟩
    (if s then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩)) (if s then (⟨0,0,0,0⟩,⟨-12,0,0,4⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,0⟩)) (if s then (⟨0,12,12,0⟩,⟨0,-12,-4,0⟩) else (⟨12,0,0,-12⟩,⟨-8,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (c9_m3_m3_m1 s) (c9_m3_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c10_m1_m4_m3 (s : Bool) :
    value (link s) 10 ⟨-1,-4,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨-4,-8,-8,4⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩)) := by
  exact atNamed (link s) 9 ⟨-1,-4,-3⟩ ⟨-1,-5,-3⟩ ⟨-1,-3,-3⟩
    zeroJ (if s then (⟨0,-4,-4,0⟩,⟨4,-4,-4,-4⟩) else (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩)) (if s then (⟨0,0,0,0⟩,⟨-4,-8,-8,4⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 9 ⟨-1,-5,-3⟩ (by decide +kernel)) (c9_m1_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c10_m1_m4_m1 (s : Bool) :
    value (link s) 10 ⟨-1,-4,-1⟩ = (if s then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) := by
  exact atNamed (link s) 9 ⟨-1,-4,-1⟩ ⟨-1,-5,-1⟩ ⟨-1,-3,-1⟩
    zeroJ (if s then (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩) else (⟨0,4,4,0⟩,⟨-4,4,4,4⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 9 ⟨-1,-5,-1⟩ (by decide +kernel)) (c9_m1_m3_m1 s)
    (by cases s <;> decide +kernel)

private theorem c10_m1_m2_m3 (s : Bool) :
    value (link s) 10 ⟨-1,-2,-3⟩ = (if s then (⟨4,0,0,-4⟩,⟨-20,8,0,4⟩) else (⟨0,-4,-4,0⟩,⟨12,8,-8,-4⟩)) := by
  exact atNamed (link s) 9 ⟨-1,-2,-3⟩ ⟨-1,-3,-3⟩ ⟨-1,-1,-3⟩
    (if s then (⟨0,-4,-4,0⟩,⟨4,-4,-4,-4⟩) else (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩)) (if s then (⟨0,12,4,0⟩,⟨-8,8,0,0⟩) else (⟨4,8,0,-4⟩,⟨0,8,0,-8⟩)) (if s then (⟨4,0,0,-4⟩,⟨-20,8,0,4⟩) else (⟨0,-4,-4,0⟩,⟨12,8,-8,-4⟩))
    (by decide +kernel) (by decide +kernel) (c9_m1_m3_m3 s) (c9_m1_m1_m3 s)
    (by cases s <;> decide +kernel)

private theorem c10_m1_m2_m1 (s : Bool) :
    value (link s) 10 ⟨-1,-2,-1⟩ = (if s then (⟨0,-4,-4,0⟩,⟨8,12,28,16⟩) else (⟨-4,0,0,4⟩,⟨8,-20,4,-24⟩)) := by
  exact atNamed (link s) 9 ⟨-1,-2,-1⟩ ⟨-1,-3,-1⟩ ⟨-1,-1,-1⟩
    (if s then (⟨-4,0,0,4⟩,⟨-4,-4,-4,4⟩) else (⟨0,4,4,0⟩,⟨-4,4,4,4⟩)) (if s then (⟨4,0,0,-12⟩,⟨8,8,16,16⟩) else (⟨-8,-12,-12,0⟩,⟨8,16,24,16⟩)) (if s then (⟨0,-4,-4,0⟩,⟨8,12,28,16⟩) else (⟨-4,0,0,4⟩,⟨8,-20,4,-24⟩))
    (by decide +kernel) (by decide +kernel) (c9_m1_m3_m1 s) (c9_m1_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c10_1_m4_m3 (s : Bool) :
    value (link s) 10 ⟨1,-4,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨8,4,4,-8⟩) else (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩)) := by
  exact atNamed (link s) 9 ⟨1,-4,-3⟩ ⟨1,-5,-3⟩ ⟨1,-3,-3⟩
    zeroJ (if s then (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩) else (⟨4,4,4,-4⟩,⟨0,4,4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨8,4,4,-8⟩) else (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 9 ⟨1,-5,-3⟩ (by decide +kernel)) (c9_1_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c10_1_m4_m1 (s : Bool) :
    value (link s) 10 ⟨1,-4,-1⟩ = (if s then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨8,4,4,-8⟩)) := by
  exact atNamed (link s) 9 ⟨1,-4,-1⟩ ⟨1,-5,-1⟩ ⟨1,-3,-1⟩
    zeroJ (if s then (⟨-4,-4,-4,4⟩,⟨0,-4,-4,0⟩) else (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩)) (if s then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨8,4,4,-8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 9 ⟨1,-5,-1⟩ (by decide +kernel)) (c9_1_m3_m1 s)
    (by cases s <;> decide +kernel)

private theorem c10_1_m2_m3 (s : Bool) :
    value (link s) 10 ⟨1,-2,-3⟩ = (if s then (⟨-4,0,0,4⟩,⟨4,-16,0,4⟩) else (⟨0,4,4,0⟩,⟨-12,8,16,-4⟩)) := by
  exact atNamed (link s) 9 ⟨1,-2,-3⟩ ⟨1,-3,-3⟩ ⟨1,-1,-3⟩
    (if s then (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩) else (⟨4,4,4,-4⟩,⟨0,4,4,0⟩)) (if s then (⟨8,-8,0,0⟩,⟨8,-4,-4,0⟩) else (⟨0,-8,0,8⟩,⟨4,-8,-8,4⟩)) (if s then (⟨-4,0,0,4⟩,⟨4,-16,0,4⟩) else (⟨0,4,4,0⟩,⟨-12,8,16,-4⟩))
    (by decide +kernel) (by decide +kernel) (c9_1_m3_m3 s) (c9_1_m1_m3 s)
    (by cases s <;> decide +kernel)

private theorem c10_1_m2_m1 (s : Bool) :
    value (link s) 10 ⟨1,-2,-1⟩ = (if s then (⟨0,-4,-4,0⟩,⟨0,-4,-28,-16⟩) else (⟨-4,0,0,4⟩,⟨-8,12,-4,32⟩)) := by
  exact atNamed (link s) 9 ⟨1,-2,-1⟩ ⟨1,-3,-1⟩ ⟨1,-1,-1⟩
    (if s then (⟨-4,-4,-4,4⟩,⟨0,-4,-4,0⟩) else (⟨-4,4,4,4⟩,⟨-4,0,0,4⟩)) (if s then (⟨-8,-8,-32,0⟩,⟨-4,8,16,4⟩) else (⟨-8,0,-24,0⟩,⟨8,-4,4,-8⟩)) (if s then (⟨0,-4,-4,0⟩,⟨0,-4,-28,-16⟩) else (⟨-4,0,0,4⟩,⟨-8,12,-4,32⟩))
    (by decide +kernel) (by decide +kernel) (c9_1_m3_m1 s) (c9_1_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c10_3_m4_m3 (s : Bool) :
    value (link s) 10 ⟨3,-4,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) := by
  exact atNamed (link s) 9 ⟨3,-4,-3⟩ ⟨3,-5,-3⟩ ⟨3,-3,-3⟩
    zeroJ (if s then (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩)) (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 9 ⟨3,-5,-3⟩ (by decide +kernel)) (c9_3_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c10_3_m4_m1 (s : Bool) :
    value (link s) 10 ⟨3,-4,-1⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) else (⟨0,0,0,0⟩,⟨-12,0,0,12⟩)) := by
  exact atNamed (link s) 9 ⟨3,-4,-1⟩ ⟨3,-5,-1⟩ ⟨3,-3,-1⟩
    zeroJ (if s then (⟨0,12,12,0⟩,⟨0,0,0,0⟩) else (⟨12,0,0,-12⟩,⟨0,0,0,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) else (⟨0,0,0,0⟩,⟨-12,0,0,12⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 9 ⟨3,-5,-1⟩ (by decide +kernel)) (c9_3_m3_m1 s)
    (by cases s <;> decide +kernel)

private theorem c10_3_m2_m3 (s : Bool) :
    value (link s) 10 ⟨3,-2,-3⟩ = (if s then (⟨4,0,0,-4⟩,⟨4,8,0,-4⟩) else (⟨0,-4,-4,0⟩,⟨4,-8,-8,4⟩)) := by
  exact atNamed (link s) 9 ⟨3,-2,-3⟩ ⟨3,-3,-3⟩ ⟨3,-1,-3⟩
    (if s then (⟨4,0,0,-4⟩,⟨0,0,0,0⟩) else (⟨0,-4,-4,0⟩,⟨0,0,0,0⟩)) (if s then (⟨-8,4,4,0⟩,⟨0,0,0,0⟩) else (⟨-4,8,8,-4⟩,⟨0,0,0,0⟩)) (if s then (⟨4,0,0,-4⟩,⟨4,8,0,-4⟩) else (⟨0,-4,-4,0⟩,⟨4,-8,-8,4⟩))
    (by decide +kernel) (by decide +kernel) (c9_3_m3_m3 s) (c9_3_m1_m3 s)
    (by cases s <;> decide +kernel)

private theorem c10_3_m2_m1 (s : Bool) :
    value (link s) 10 ⟨3,-2,-1⟩ = (if s then (⟨0,12,12,0⟩,⟨-8,4,4,0⟩) else (⟨12,0,0,-12⟩,⟨8,4,-4,-8⟩)) := by
  exact atNamed (link s) 9 ⟨3,-2,-1⟩ ⟨3,-3,-1⟩ ⟨3,-1,-1⟩
    (if s then (⟨0,12,12,0⟩,⟨0,0,0,0⟩) else (⟨12,0,0,-12⟩,⟨0,0,0,0⟩)) (if s then (⟨-4,-8,0,4⟩,⟨0,0,0,0⟩) else (⟨-8,-4,4,8⟩,⟨0,0,0,0⟩)) (if s then (⟨0,12,12,0⟩,⟨-8,4,4,0⟩) else (⟨12,0,0,-12⟩,⟨8,4,-4,-8⟩))
    (by decide +kernel) (by decide +kernel) (c9_3_m3_m1 s) (c9_3_m1_m1 s)
    (by cases s <;> decide +kernel)

private theorem c11_m3_m4_m4 (s : Bool) :
    value (link s) 11 ⟨-3,-4,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) := by
  exact atNamed (link s) 10 ⟨-3,-4,-4⟩ ⟨-3,-4,-5⟩ ⟨-3,-4,-3⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 10 ⟨-3,-4,-5⟩ (by decide +kernel)) (c10_m3_m4_m3 s)
    (by cases s <;> decide +kernel)

private theorem c11_m3_m4_m2 (s : Bool) :
    value (link s) 11 ⟨-3,-4,-2⟩ = (if s then (⟨-4,0,0,4⟩,⟨0,-12,-12,0⟩) else (⟨0,4,4,0⟩,⟨-12,0,0,12⟩)) := by
  exact atNamed (link s) 10 ⟨-3,-4,-2⟩ ⟨-3,-4,-3⟩ ⟨-3,-4,-1⟩
    (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨12,0,0,-12⟩) else (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩)) (if s then (⟨-4,0,0,4⟩,⟨0,-12,-12,0⟩) else (⟨0,4,4,0⟩,⟨-12,0,0,12⟩))
    (by decide +kernel) (by decide +kernel) (c10_m3_m4_m3 s) (c10_m3_m4_m1 s)
    (by cases s <;> decide +kernel)

private theorem c11_m3_m2_m4 (s : Bool) :
    value (link s) 11 ⟨-3,-2,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨-4,-12,-4,4⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,0⟩)) := by
  exact atNamed (link s) 10 ⟨-3,-2,-4⟩ ⟨-3,-2,-5⟩ ⟨-3,-2,-3⟩
    zeroJ (if s then (⟨-4,0,0,4⟩,⟨12,0,0,-4⟩) else (⟨0,4,4,0⟩,⟨-4,-8,0,4⟩)) (if s then (⟨0,0,0,0⟩,⟨-4,-12,-4,4⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 10 ⟨-3,-2,-5⟩ (by decide +kernel)) (c10_m3_m2_m3 s)
    (by cases s <;> decide +kernel)

private theorem c11_m3_m2_m2 (s : Bool) :
    value (link s) 11 ⟨-3,-2,-2⟩ = (if s then (⟨-4,12,4,4⟩,⟨-12,12,12,4⟩) else (⟨8,0,0,0⟩,⟨16,8,0,-16⟩)) := by
  exact atNamed (link s) 10 ⟨-3,-2,-2⟩ ⟨-3,-2,-3⟩ ⟨-3,-2,-1⟩
    (if s then (⟨-4,0,0,4⟩,⟨12,0,0,-4⟩) else (⟨0,4,4,0⟩,⟨-4,-8,0,4⟩)) (if s then (⟨0,12,12,0⟩,⟨0,-12,-4,0⟩) else (⟨12,0,0,-12⟩,⟨-8,4,4,0⟩)) (if s then (⟨-4,12,4,4⟩,⟨-12,12,12,4⟩) else (⟨8,0,0,0⟩,⟨16,8,0,-16⟩))
    (by decide +kernel) (by decide +kernel) (c10_m3_m2_m3 s) (c10_m3_m2_m1 s)
    (by cases s <;> decide +kernel)

private theorem c11_m1_m4_m4 (s : Bool) :
    value (link s) 11 ⟨-1,-4,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) := by
  exact atNamed (link s) 10 ⟨-1,-4,-4⟩ ⟨-1,-4,-5⟩ ⟨-1,-4,-3⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨-4,-8,-8,4⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 10 ⟨-1,-4,-5⟩ (by decide +kernel)) (c10_m1_m4_m3 s)
    (by cases s <;> decide +kernel)

private theorem c11_m1_m4_m2 (s : Bool) :
    value (link s) 11 ⟨-1,-4,-2⟩ = (if s then (⟨8,-4,-4,-8⟩,⟨4,8,8,-4⟩) else (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩)) := by
  exact atNamed (link s) 10 ⟨-1,-4,-2⟩ ⟨-1,-4,-3⟩ ⟨-1,-4,-1⟩
    (if s then (⟨0,0,0,0⟩,⟨-4,-8,-8,4⟩) else (⟨0,0,0,0⟩,⟨-8,4,4,8⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) (if s then (⟨8,-4,-4,-8⟩,⟨4,8,8,-4⟩) else (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩))
    (by decide +kernel) (by decide +kernel) (c10_m1_m4_m3 s) (c10_m1_m4_m1 s)
    (by cases s <;> decide +kernel)

private theorem c11_m1_m2_m4 (s : Bool) :
    value (link s) 11 ⟨-1,-2,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨12,20,4,-4⟩) else (⟨0,0,0,0⟩,⟨8,-16,-8,8⟩)) := by
  exact atNamed (link s) 10 ⟨-1,-2,-4⟩ ⟨-1,-2,-5⟩ ⟨-1,-2,-3⟩
    zeroJ (if s then (⟨4,0,0,-4⟩,⟨-20,8,0,4⟩) else (⟨0,-4,-4,0⟩,⟨12,8,-8,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨12,20,4,-4⟩) else (⟨0,0,0,0⟩,⟨8,-16,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 10 ⟨-1,-2,-5⟩ (by decide +kernel)) (c10_m1_m2_m3 s)
    (by cases s <;> decide +kernel)

private theorem c11_m1_m2_m2 (s : Bool) :
    value (link s) 11 ⟨-1,-2,-2⟩ = (if s then (⟨-4,-20,-4,-4⟩,⟨12,-12,12,-28⟩) else (⟨-8,8,0,-8⟩,⟨-24,-8,-24,0⟩)) := by
  exact atNamed (link s) 10 ⟨-1,-2,-2⟩ ⟨-1,-2,-3⟩ ⟨-1,-2,-1⟩
    (if s then (⟨4,0,0,-4⟩,⟨-20,8,0,4⟩) else (⟨0,-4,-4,0⟩,⟨12,8,-8,-4⟩)) (if s then (⟨0,-4,-4,0⟩,⟨8,12,28,16⟩) else (⟨-4,0,0,4⟩,⟨8,-20,4,-24⟩)) (if s then (⟨-4,-20,-4,-4⟩,⟨12,-12,12,-28⟩) else (⟨-8,8,0,-8⟩,⟨-24,-8,-24,0⟩))
    (by decide +kernel) (by decide +kernel) (c10_m1_m2_m3 s) (c10_m1_m2_m1 s)
    (by cases s <;> decide +kernel)

private theorem c11_1_m4_m4 (s : Bool) :
    value (link s) 11 ⟨1,-4,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩)) := by
  exact atNamed (link s) 10 ⟨1,-4,-4⟩ ⟨1,-4,-5⟩ ⟨1,-4,-3⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨8,4,4,-8⟩) else (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 10 ⟨1,-4,-5⟩ (by decide +kernel)) (c10_1_m4_m3 s)
    (by cases s <;> decide +kernel)

private theorem c11_1_m4_m2 (s : Bool) :
    value (link s) 11 ⟨1,-4,-2⟩ = (if s then (⟨-4,8,8,4⟩,⟨8,4,4,-8⟩) else (⟨8,4,4,-8⟩,⟨4,-8,-8,-4⟩)) := by
  exact atNamed (link s) 10 ⟨1,-4,-2⟩ ⟨1,-4,-3⟩ ⟨1,-4,-1⟩
    (if s then (⟨0,0,0,0⟩,⟨8,4,4,-8⟩) else (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨-4,8,8,4⟩) else (⟨0,0,0,0⟩,⟨8,4,4,-8⟩)) (if s then (⟨-4,8,8,4⟩,⟨8,4,4,-8⟩) else (⟨8,4,4,-8⟩,⟨4,-8,-8,-4⟩))
    (by decide +kernel) (by decide +kernel) (c10_1_m4_m3 s) (c10_1_m4_m1 s)
    (by cases s <;> decide +kernel)

private theorem c11_1_m2_m4 (s : Bool) :
    value (link s) 11 ⟨1,-2,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨-20,-4,4,4⟩) else (⟨0,0,0,0⟩,⟨8,16,0,-16⟩)) := by
  exact atNamed (link s) 10 ⟨1,-2,-4⟩ ⟨1,-2,-5⟩ ⟨1,-2,-3⟩
    zeroJ (if s then (⟨-4,0,0,4⟩,⟨4,-16,0,4⟩) else (⟨0,4,4,0⟩,⟨-12,8,16,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨-20,-4,4,4⟩) else (⟨0,0,0,0⟩,⟨8,16,0,-16⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 10 ⟨1,-2,-5⟩ (by decide +kernel)) (c10_1_m2_m3 s)
    (by cases s <;> decide +kernel)

private theorem c11_1_m2_m2 (s : Bool) :
    value (link s) 11 ⟨1,-2,-2⟩ = (if s then (⟨12,4,-4,4⟩,⟨-4,-4,-20,28⟩) else (⟨-8,-8,8,16⟩,⟨8,8,32,8⟩)) := by
  exact atNamed (link s) 10 ⟨1,-2,-2⟩ ⟨1,-2,-3⟩ ⟨1,-2,-1⟩
    (if s then (⟨-4,0,0,4⟩,⟨4,-16,0,4⟩) else (⟨0,4,4,0⟩,⟨-12,8,16,-4⟩)) (if s then (⟨0,-4,-4,0⟩,⟨0,-4,-28,-16⟩) else (⟨-4,0,0,4⟩,⟨-8,12,-4,32⟩)) (if s then (⟨12,4,-4,4⟩,⟨-4,-4,-20,28⟩) else (⟨-8,-8,8,16⟩,⟨8,8,32,8⟩))
    (by decide +kernel) (by decide +kernel) (c10_1_m2_m3 s) (c10_1_m2_m1 s)
    (by cases s <;> decide +kernel)

private theorem c11_3_m4_m4 (s : Bool) :
    value (link s) 11 ⟨3,-4,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) := by
  exact atNamed (link s) 10 ⟨3,-4,-4⟩ ⟨3,-4,-5⟩ ⟨3,-4,-3⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 10 ⟨3,-4,-5⟩ (by decide +kernel)) (c10_3_m4_m3 s)
    (by cases s <;> decide +kernel)

private theorem c11_3_m4_m2 (s : Bool) :
    value (link s) 11 ⟨3,-4,-2⟩ = (if s then (⟨0,-4,-4,0⟩,⟨-12,0,0,12⟩) else (⟨-4,0,0,4⟩,⟨0,12,12,0⟩)) := by
  exact atNamed (link s) 10 ⟨3,-4,-2⟩ ⟨3,-4,-3⟩ ⟨3,-4,-1⟩
    (if s then (⟨0,0,0,0⟩,⟨-4,0,0,4⟩) else (⟨0,0,0,0⟩,⟨0,4,4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-12,-12,0⟩) else (⟨0,0,0,0⟩,⟨-12,0,0,12⟩)) (if s then (⟨0,-4,-4,0⟩,⟨-12,0,0,12⟩) else (⟨-4,0,0,4⟩,⟨0,12,12,0⟩))
    (by decide +kernel) (by decide +kernel) (c10_3_m4_m3 s) (c10_3_m4_m1 s)
    (by cases s <;> decide +kernel)

private theorem c11_3_m2_m4 (s : Bool) :
    value (link s) 11 ⟨3,-2,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨12,-4,-4,-4⟩) else (⟨0,0,0,0⟩,⟨-8,-8,0,8⟩)) := by
  exact atNamed (link s) 10 ⟨3,-2,-4⟩ ⟨3,-2,-5⟩ ⟨3,-2,-3⟩
    zeroJ (if s then (⟨4,0,0,-4⟩,⟨4,8,0,-4⟩) else (⟨0,-4,-4,0⟩,⟨4,-8,-8,4⟩)) (if s then (⟨0,0,0,0⟩,⟨12,-4,-4,-4⟩) else (⟨0,0,0,0⟩,⟨-8,-8,0,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 10 ⟨3,-2,-5⟩ (by decide +kernel)) (c10_3_m2_m3 s)
    (by cases s <;> decide +kernel)

private theorem c11_3_m2_m2 (s : Bool) :
    value (link s) 11 ⟨3,-2,-2⟩ = (if s then (⟨-4,4,4,-4⟩,⟨4,20,12,-4⟩) else (⟨8,0,-8,-8⟩,⟨16,-8,-8,-8⟩)) := by
  exact atNamed (link s) 10 ⟨3,-2,-2⟩ ⟨3,-2,-3⟩ ⟨3,-2,-1⟩
    (if s then (⟨4,0,0,-4⟩,⟨4,8,0,-4⟩) else (⟨0,-4,-4,0⟩,⟨4,-8,-8,4⟩)) (if s then (⟨0,12,12,0⟩,⟨-8,4,4,0⟩) else (⟨12,0,0,-12⟩,⟨8,4,-4,-8⟩)) (if s then (⟨-4,4,4,-4⟩,⟨4,20,12,-4⟩) else (⟨8,0,-8,-8⟩,⟨16,-8,-8,-8⟩))
    (by decide +kernel) (by decide +kernel) (c10_3_m2_m3 s) (c10_3_m2_m1 s)
    (by cases s <;> decide +kernel)

private theorem c12_m2_m4_m4 (s : Bool) :
    value (link s) 12 ⟨-2,-4,-4⟩ = (if s then (⟨0,4,4,0⟩,⟨4,8,8,-4⟩) else (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩)) := by
  exact atNamed (link s) 11 ⟨-2,-4,-4⟩ ⟨-3,-4,-4⟩ ⟨-1,-4,-4⟩
    (if s then (⟨0,0,0,0⟩,⟨4,0,0,-4⟩) else (⟨0,0,0,0⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) (if s then (⟨0,4,4,0⟩,⟨4,8,8,-4⟩) else (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩))
    (by decide +kernel) (by decide +kernel) (c11_m3_m4_m4 s) (c11_m1_m4_m4 s)
    (by cases s <;> decide +kernel)

private theorem c12_m2_m4_m2 (s : Bool) :
    value (link s) 12 ⟨-2,-4,-2⟩ = (if s then (⟨8,0,0,-8⟩,⟨16,-8,-8,-16⟩) else (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩)) := by
  exact atNamed (link s) 11 ⟨-2,-4,-2⟩ ⟨-3,-4,-2⟩ ⟨-1,-4,-2⟩
    (if s then (⟨-4,0,0,4⟩,⟨0,-12,-12,0⟩) else (⟨0,4,4,0⟩,⟨-12,0,0,12⟩)) (if s then (⟨8,-4,-4,-8⟩,⟨4,8,8,-4⟩) else (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩)) (if s then (⟨8,0,0,-8⟩,⟨16,-8,-8,-16⟩) else (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩))
    (by decide +kernel) (by decide +kernel) (c11_m3_m4_m2 s) (c11_m1_m4_m2 s)
    (by cases s <;> decide +kernel)

private theorem c12_m2_m2_m4 (s : Bool) :
    value (link s) 12 ⟨-2,-2,-4⟩ = (if s then (⟨12,-4,-4,-4⟩,⟨20,-12,-4,-4⟩) else (⟨-8,-8,0,8⟩,⟨-16,-8,8,8⟩)) := by
  exact atNamed (link s) 11 ⟨-2,-2,-4⟩ ⟨-3,-2,-4⟩ ⟨-1,-2,-4⟩
    (if s then (⟨0,0,0,0⟩,⟨-4,-12,-4,4⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨12,20,4,-4⟩) else (⟨0,0,0,0⟩,⟨8,-16,-8,8⟩)) (if s then (⟨12,-4,-4,-4⟩,⟨20,-12,-4,-4⟩) else (⟨-8,-8,0,8⟩,⟨-16,-8,8,8⟩))
    (by decide +kernel) (by decide +kernel) (c11_m3_m2_m4 s) (c11_m1_m2_m4 s)
    (by cases s <;> decide +kernel)

private theorem c12_m2_m2_m2 (s : Bool) :
    value (link s) 12 ⟨-2,-2,-2⟩ = (if s then (⟨-16,0,0,16⟩,⟨-16,-32,-32,-16⟩) else (⟨0,16,16,0⟩,⟨-16,32,0,16⟩)) := by
  exact atNamed (link s) 11 ⟨-2,-2,-2⟩ ⟨-3,-2,-2⟩ ⟨-1,-2,-2⟩
    (if s then (⟨-4,12,4,4⟩,⟨-12,12,12,4⟩) else (⟨8,0,0,0⟩,⟨16,8,0,-16⟩)) (if s then (⟨-4,-20,-4,-4⟩,⟨12,-12,12,-28⟩) else (⟨-8,8,0,-8⟩,⟨-24,-8,-24,0⟩)) (if s then (⟨-16,0,0,16⟩,⟨-16,-32,-32,-16⟩) else (⟨0,16,16,0⟩,⟨-16,32,0,16⟩))
    (by decide +kernel) (by decide +kernel) (c11_m3_m2_m2 s) (c11_m1_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c12_0_m4_m4 (s : Bool) :
    value (link s) 12 ⟨0,-4,-4⟩ = (if s then (⟨-4,-8,-8,4⟩,⟨-8,-4,-4,8⟩) else (⟨-8,4,4,8⟩,⟨-4,8,8,4⟩)) := by
  exact atNamed (link s) 11 ⟨0,-4,-4⟩ ⟨-1,-4,-4⟩ ⟨1,-4,-4⟩
    (if s then (⟨0,0,0,0⟩,⟨-8,4,4,8⟩) else (⟨0,0,0,0⟩,⟨4,8,8,-4⟩)) (if s then (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩)) (if s then (⟨-4,-8,-8,4⟩,⟨-8,-4,-4,8⟩) else (⟨-8,4,4,8⟩,⟨-4,8,8,4⟩))
    (by decide +kernel) (by decide +kernel) (c11_m1_m4_m4 s) (c11_1_m4_m4 s)
    (by cases s <;> decide +kernel)

private theorem c12_0_m4_m2 (s : Bool) :
    value (link s) 12 ⟨0,-4,-2⟩ = zeroJ := by
  exact atNamed (link s) 11 ⟨0,-4,-2⟩ ⟨-1,-4,-2⟩ ⟨1,-4,-2⟩
    (if s then (⟨8,-4,-4,-8⟩,⟨4,8,8,-4⟩) else (⟨-4,-8,-8,4⟩,⟨8,-4,-4,-8⟩)) (if s then (⟨-4,8,8,4⟩,⟨8,4,4,-8⟩) else (⟨8,4,4,-8⟩,⟨4,-8,-8,-4⟩)) zeroJ
    (by decide +kernel) (by decide +kernel) (c11_m1_m4_m2 s) (c11_1_m4_m2 s)
    (by cases s <;> decide +kernel)

private theorem c12_0_m2_m4 (s : Bool) :
    value (link s) 12 ⟨0,-2,-4⟩ = (if s then (⟨-20,12,4,4⟩,⟨-4,20,4,-4⟩) else (⟨16,8,-8,-8⟩,⟨16,-8,-16,0⟩)) := by
  exact atNamed (link s) 11 ⟨0,-2,-4⟩ ⟨-1,-2,-4⟩ ⟨1,-2,-4⟩
    (if s then (⟨0,0,0,0⟩,⟨12,20,4,-4⟩) else (⟨0,0,0,0⟩,⟨8,-16,-8,8⟩)) (if s then (⟨0,0,0,0⟩,⟨-20,-4,4,4⟩) else (⟨0,0,0,0⟩,⟨8,16,0,-16⟩)) (if s then (⟨-20,12,4,4⟩,⟨-4,20,4,-4⟩) else (⟨16,8,-8,-8⟩,⟨16,-8,-16,0⟩))
    (by decide +kernel) (by decide +kernel) (c11_m1_m2_m4 s) (c11_1_m2_m4 s)
    (by cases s <;> decide +kernel)

private theorem c12_0_m2_m2 (s : Bool) :
    value (link s) 12 ⟨0,-2,-2⟩ = (if s then (⟨8,-8,24,8⟩,⟨8,8,24,24⟩) else (⟨0,-16,0,-32⟩,⟨0,-16,16,-16⟩)) := by
  exact atNamed (link s) 11 ⟨0,-2,-2⟩ ⟨-1,-2,-2⟩ ⟨1,-2,-2⟩
    (if s then (⟨-4,-20,-4,-4⟩,⟨12,-12,12,-28⟩) else (⟨-8,8,0,-8⟩,⟨-24,-8,-24,0⟩)) (if s then (⟨12,4,-4,4⟩,⟨-4,-4,-20,28⟩) else (⟨-8,-8,8,16⟩,⟨8,8,32,8⟩)) (if s then (⟨8,-8,24,8⟩,⟨8,8,24,24⟩) else (⟨0,-16,0,-32⟩,⟨0,-16,16,-16⟩))
    (by decide +kernel) (by decide +kernel) (c11_m1_m2_m2 s) (c11_1_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c12_2_m4_m4 (s : Bool) :
    value (link s) 12 ⟨2,-4,-4⟩ = (if s then (⟨8,4,4,-8⟩,⟨4,0,0,-4⟩) else (⟨4,-8,-8,-4⟩,⟨0,-4,-4,0⟩)) := by
  exact atNamed (link s) 11 ⟨2,-4,-4⟩ ⟨1,-4,-4⟩ ⟨3,-4,-4⟩
    (if s then (⟨0,0,0,0⟩,⟨4,-8,-8,-4⟩) else (⟨0,0,0,0⟩,⟨-8,-4,-4,8⟩)) (if s then (⟨0,0,0,0⟩,⟨0,4,4,0⟩) else (⟨0,0,0,0⟩,⟨4,0,0,-4⟩)) (if s then (⟨8,4,4,-8⟩,⟨4,0,0,-4⟩) else (⟨4,-8,-8,-4⟩,⟨0,-4,-4,0⟩))
    (by decide +kernel) (by decide +kernel) (c11_1_m4_m4 s) (c11_3_m4_m4 s)
    (by cases s <;> decide +kernel)

private theorem c12_2_m4_m2 (s : Bool) :
    value (link s) 12 ⟨2,-4,-2⟩ = (if s then (⟨-8,16,16,8⟩,⟨0,8,8,0⟩) else (⟨16,8,8,-16⟩,⟨8,0,0,-8⟩)) := by
  exact atNamed (link s) 11 ⟨2,-4,-2⟩ ⟨1,-4,-2⟩ ⟨3,-4,-2⟩
    (if s then (⟨-4,8,8,4⟩,⟨8,4,4,-8⟩) else (⟨8,4,4,-8⟩,⟨4,-8,-8,-4⟩)) (if s then (⟨0,-4,-4,0⟩,⟨-12,0,0,12⟩) else (⟨-4,0,0,4⟩,⟨0,12,12,0⟩)) (if s then (⟨-8,16,16,8⟩,⟨0,8,8,0⟩) else (⟨16,8,8,-16⟩,⟨8,0,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (c11_1_m4_m2 s) (c11_3_m4_m2 s)
    (by cases s <;> decide +kernel)

private theorem c12_2_m2_m4 (s : Bool) :
    value (link s) 12 ⟨2,-2,-4⟩ = (if s then (⟨4,-20,-4,4⟩,⟨-4,-12,-4,4⟩) else (⟨-16,8,16,0⟩,⟨-8,8,8,0⟩)) := by
  exact atNamed (link s) 11 ⟨2,-2,-4⟩ ⟨1,-2,-4⟩ ⟨3,-2,-4⟩
    (if s then (⟨0,0,0,0⟩,⟨-20,-4,4,4⟩) else (⟨0,0,0,0⟩,⟨8,16,0,-16⟩)) (if s then (⟨0,0,0,0⟩,⟨12,-4,-4,-4⟩) else (⟨0,0,0,0⟩,⟨-8,-8,0,8⟩)) (if s then (⟨4,-20,-4,4⟩,⟨-4,-12,-4,4⟩) else (⟨-16,8,16,0⟩,⟨-8,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (c11_1_m2_m4 s) (c11_3_m2_m4 s)
    (by cases s <;> decide +kernel)

private theorem c12_2_m2_m2 (s : Bool) :
    value (link s) 12 ⟨2,-2,-2⟩ = (if s then (⟨16,0,-32,-16⟩,⟨16,0,0,-16⟩) else (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩)) := by
  exact atNamed (link s) 11 ⟨2,-2,-2⟩ ⟨1,-2,-2⟩ ⟨3,-2,-2⟩
    (if s then (⟨12,4,-4,4⟩,⟨-4,-4,-20,28⟩) else (⟨-8,-8,8,16⟩,⟨8,8,32,8⟩)) (if s then (⟨-4,4,4,-4⟩,⟨4,20,12,-4⟩) else (⟨8,0,-8,-8⟩,⟨16,-8,-8,-8⟩)) (if s then (⟨16,0,-32,-16⟩,⟨16,0,0,-16⟩) else (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩))
    (by decide +kernel) (by decide +kernel) (c11_1_m2_m2 s) (c11_3_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c13_m2_m5_m4 (s : Bool) :
    value (link s) 13 ⟨-2,-5,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) := by
  exact atNamed (link s) 12 ⟨-2,-5,-4⟩ ⟨-2,-6,-4⟩ ⟨-2,-4,-4⟩
    zeroJ (if s then (⟨0,4,4,0⟩,⟨4,8,8,-4⟩) else (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩)) (if s then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 12 ⟨-2,-6,-4⟩ (by decide +kernel)) (c12_m2_m4_m4 s)
    (by cases s <;> decide +kernel)

private theorem c13_m2_m5_m2 (s : Bool) :
    value (link s) 13 ⟨-2,-5,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-16,-16,0⟩) else (⟨0,0,0,0⟩,⟨-16,0,0,16⟩)) := by
  exact atNamed (link s) 12 ⟨-2,-5,-2⟩ ⟨-2,-6,-2⟩ ⟨-2,-4,-2⟩
    zeroJ (if s then (⟨8,0,0,-8⟩,⟨16,-8,-8,-16⟩) else (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-16,-16,0⟩) else (⟨0,0,0,0⟩,⟨-16,0,0,16⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 12 ⟨-2,-6,-2⟩ (by decide +kernel)) (c12_m2_m4_m2 s)
    (by cases s <;> decide +kernel)

private theorem c13_m2_m3_m4 (s : Bool) :
    value (link s) 13 ⟨-2,-3,-4⟩ = (if s then (⟨8,8,8,-8⟩,⟨0,-24,-8,0⟩) else (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩)) := by
  exact atNamed (link s) 12 ⟨-2,-3,-4⟩ ⟨-2,-4,-4⟩ ⟨-2,-2,-4⟩
    (if s then (⟨0,4,4,0⟩,⟨4,8,8,-4⟩) else (⟨4,0,0,-4⟩,⟨8,-4,-4,-8⟩)) (if s then (⟨12,-4,-4,-4⟩,⟨20,-12,-4,-4⟩) else (⟨-8,-8,0,8⟩,⟨-16,-8,8,8⟩)) (if s then (⟨8,8,8,-8⟩,⟨0,-24,-8,0⟩) else (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (c12_m2_m4_m4 s) (c12_m2_m2_m4 s)
    (by cases s <;> decide +kernel)

private theorem c13_m2_m3_m2 (s : Bool) :
    value (link s) 13 ⟨-2,-3,-2⟩ = (if s then (⟨16,-16,-16,-16⟩,⟨-48,16,-16,48⟩) else (⟨-16,-16,-16,16⟩,⟨32,32,32,0⟩)) := by
  exact atNamed (link s) 12 ⟨-2,-3,-2⟩ ⟨-2,-4,-2⟩ ⟨-2,-2,-2⟩
    (if s then (⟨8,0,0,-8⟩,⟨16,-8,-8,-16⟩) else (⟨0,-8,-8,0⟩,⟨-8,-16,-16,8⟩)) (if s then (⟨-16,0,0,16⟩,⟨-16,-32,-32,-16⟩) else (⟨0,16,16,0⟩,⟨-16,32,0,16⟩)) (if s then (⟨16,-16,-16,-16⟩,⟨-48,16,-16,48⟩) else (⟨-16,-16,-16,16⟩,⟨32,32,32,0⟩))
    (by decide +kernel) (by decide +kernel) (c12_m2_m4_m2 s) (c12_m2_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c13_0_m5_m4 (s : Bool) :
    value (link s) 13 ⟨0,-5,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩)) := by
  exact atNamed (link s) 12 ⟨0,-5,-4⟩ ⟨0,-6,-4⟩ ⟨0,-4,-4⟩
    zeroJ (if s then (⟨-4,-8,-8,4⟩,⟨-8,-4,-4,8⟩) else (⟨-8,4,4,8⟩,⟨-4,8,8,4⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 12 ⟨0,-6,-4⟩ (by decide +kernel)) (c12_0_m4_m4 s)
    (by cases s <;> decide +kernel)

private theorem c13_0_m5_m2 (s : Bool) :
    value (link s) 13 ⟨0,-5,-2⟩ = zeroJ := by
  exact atNamed (link s) 12 ⟨0,-5,-2⟩ ⟨0,-6,-2⟩ ⟨0,-4,-2⟩
    zeroJ zeroJ zeroJ
    (by decide +kernel) (by decide +kernel) (outside (link s) 12 ⟨0,-6,-2⟩ (by decide +kernel)) (c12_0_m4_m2 s)
    (by cases s <;> decide +kernel)

private theorem c13_0_m3_m4 (s : Bool) :
    value (link s) 13 ⟨0,-3,-4⟩ = (if s then (⟨0,-16,-16,0⟩,⟨0,16,0,0⟩) else (⟨-16,0,0,16⟩,⟨8,-8,-8,8⟩)) := by
  exact atNamed (link s) 12 ⟨0,-3,-4⟩ ⟨0,-4,-4⟩ ⟨0,-2,-4⟩
    (if s then (⟨-4,-8,-8,4⟩,⟨-8,-4,-4,8⟩) else (⟨-8,4,4,8⟩,⟨-4,8,8,4⟩)) (if s then (⟨-20,12,4,4⟩,⟨-4,20,4,-4⟩) else (⟨16,8,-8,-8⟩,⟨16,-8,-16,0⟩)) (if s then (⟨0,-16,-16,0⟩,⟨0,16,0,0⟩) else (⟨-16,0,0,16⟩,⟨8,-8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (c12_0_m4_m4 s) (c12_0_m2_m4 s)
    (by cases s <;> decide +kernel)

private theorem c13_0_m3_m2 (s : Bool) :
    value (link s) 13 ⟨0,-3,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨16,-16,48,-16⟩) else (⟨0,0,0,0⟩,⟨-16,-16,-16,-48⟩)) := by
  exact atNamed (link s) 12 ⟨0,-3,-2⟩ ⟨0,-4,-2⟩ ⟨0,-2,-2⟩
    zeroJ (if s then (⟨8,-8,24,8⟩,⟨8,8,24,24⟩) else (⟨0,-16,0,-32⟩,⟨0,-16,16,-16⟩)) (if s then (⟨0,0,0,0⟩,⟨16,-16,48,-16⟩) else (⟨0,0,0,0⟩,⟨-16,-16,-16,-48⟩))
    (by decide +kernel) (by decide +kernel) (c12_0_m4_m2 s) (c12_0_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c13_2_m5_m4 (s : Bool) :
    value (link s) 13 ⟨2,-5,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) := by
  exact atNamed (link s) 12 ⟨2,-5,-4⟩ ⟨2,-6,-4⟩ ⟨2,-4,-4⟩
    zeroJ (if s then (⟨8,4,4,-8⟩,⟨4,0,0,-4⟩) else (⟨4,-8,-8,-4⟩,⟨0,-4,-4,0⟩)) (if s then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 12 ⟨2,-6,-4⟩ (by decide +kernel)) (c12_2_m4_m4 s)
    (by cases s <;> decide +kernel)

private theorem c13_2_m5_m2 (s : Bool) :
    value (link s) 13 ⟨2,-5,-2⟩ = (if s then (⟨0,0,0,0⟩,⟨0,16,16,0⟩) else (⟨0,0,0,0⟩,⟨16,0,0,-16⟩)) := by
  exact atNamed (link s) 12 ⟨2,-5,-2⟩ ⟨2,-6,-2⟩ ⟨2,-4,-2⟩
    zeroJ (if s then (⟨-8,16,16,8⟩,⟨0,8,8,0⟩) else (⟨16,8,8,-16⟩,⟨8,0,0,-8⟩)) (if s then (⟨0,0,0,0⟩,⟨0,16,16,0⟩) else (⟨0,0,0,0⟩,⟨16,0,0,-16⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 12 ⟨2,-6,-2⟩ (by decide +kernel)) (c12_2_m4_m2 s)
    (by cases s <;> decide +kernel)

private theorem c13_2_m3_m4 (s : Bool) :
    value (link s) 13 ⟨2,-3,-4⟩ = (if s then (⟨-8,8,8,8⟩,⟨-8,-16,0,8⟩) else (⟨8,8,8,-8⟩,⟨-8,16,16,-8⟩)) := by
  exact atNamed (link s) 12 ⟨2,-3,-4⟩ ⟨2,-4,-4⟩ ⟨2,-2,-4⟩
    (if s then (⟨8,4,4,-8⟩,⟨4,0,0,-4⟩) else (⟨4,-8,-8,-4⟩,⟨0,-4,-4,0⟩)) (if s then (⟨4,-20,-4,4⟩,⟨-4,-12,-4,4⟩) else (⟨-16,8,16,0⟩,⟨-8,8,8,0⟩)) (if s then (⟨-8,8,8,8⟩,⟨-8,-16,0,8⟩) else (⟨8,8,8,-8⟩,⟨-8,16,16,-8⟩))
    (by decide +kernel) (by decide +kernel) (c12_2_m4_m4 s) (c12_2_m2_m4 s)
    (by cases s <;> decide +kernel)

private theorem c13_2_m3_m2 (s : Bool) :
    value (link s) 13 ⟨2,-3,-2⟩ = (if s then (⟨-16,-16,-16,16⟩,⟨16,-16,-48,-16⟩) else (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩)) := by
  exact atNamed (link s) 12 ⟨2,-3,-2⟩ ⟨2,-4,-2⟩ ⟨2,-2,-2⟩
    (if s then (⟨-8,16,16,8⟩,⟨0,8,8,0⟩) else (⟨16,8,8,-16⟩,⟨8,0,0,-8⟩)) (if s then (⟨16,0,-32,-16⟩,⟨16,0,0,-16⟩) else (⟨-16,0,0,48⟩,⟨0,-16,-16,0⟩)) (if s then (⟨-16,-16,-16,16⟩,⟨16,-16,-48,-16⟩) else (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩))
    (by decide +kernel) (by decide +kernel) (c12_2_m4_m2 s) (c12_2_m2_m2 s)
    (by cases s <;> decide +kernel)

private theorem c14_m2_m5_m5 (s : Bool) :
    value (link s) 14 ⟨-2,-5,-5⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) := by
  exact atNamed (link s) 13 ⟨-2,-5,-5⟩ ⟨-2,-5,-6⟩ ⟨-2,-5,-4⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 13 ⟨-2,-5,-6⟩ (by decide +kernel)) (c13_m2_m5_m4 s)
    (by cases s <;> decide +kernel)

private theorem c14_m2_m5_m3 (s : Bool) :
    value (link s) 14 ⟨-2,-5,-3⟩ = (if s then (⟨0,8,8,0⟩,⟨-16,0,0,16⟩) else (⟨8,0,0,-8⟩,⟨0,16,16,0⟩)) := by
  exact atNamed (link s) 13 ⟨-2,-5,-3⟩ ⟨-2,-5,-4⟩ ⟨-2,-5,-2⟩
    (if s then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-16,-16,0⟩) else (⟨0,0,0,0⟩,⟨-16,0,0,16⟩)) (if s then (⟨0,8,8,0⟩,⟨-16,0,0,16⟩) else (⟨8,0,0,-8⟩,⟨0,16,16,0⟩))
    (by decide +kernel) (by decide +kernel) (c13_m2_m5_m4 s) (c13_m2_m5_m2 s)
    (by cases s <;> decide +kernel)

private theorem c14_m2_m3_m5 (s : Bool) :
    value (link s) 14 ⟨-2,-3,-5⟩ = (if s then (⟨0,0,0,0⟩,⟨-16,8,8,0⟩) else (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩)) := by
  exact atNamed (link s) 13 ⟨-2,-3,-5⟩ ⟨-2,-3,-6⟩ ⟨-2,-3,-4⟩
    zeroJ (if s then (⟨8,8,8,-8⟩,⟨0,-24,-8,0⟩) else (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨-16,8,8,0⟩) else (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 13 ⟨-2,-3,-6⟩ (by decide +kernel)) (c13_m2_m3_m4 s)
    (by cases s <;> decide +kernel)

private theorem c14_m2_m3_m3 (s : Bool) :
    value (link s) 14 ⟨-2,-3,-3⟩ = (if s then (⟨32,8,8,-16⟩,⟨32,32,32,0⟩) else (⟨0,-24,-8,0⟩,⟨16,-48,-16,-16⟩)) := by
  exact atNamed (link s) 13 ⟨-2,-3,-3⟩ ⟨-2,-3,-4⟩ ⟨-2,-3,-2⟩
    (if s then (⟨8,8,8,-8⟩,⟨0,-24,-8,0⟩) else (⟨8,-8,-8,-8⟩,⟨-16,8,8,0⟩)) (if s then (⟨16,-16,-16,-16⟩,⟨-48,16,-16,48⟩) else (⟨-16,-16,-16,16⟩,⟨32,32,32,0⟩)) (if s then (⟨32,8,8,-16⟩,⟨32,32,32,0⟩) else (⟨0,-24,-8,0⟩,⟨16,-48,-16,-16⟩))
    (by decide +kernel) (by decide +kernel) (c13_m2_m3_m4 s) (c13_m2_m3_m2 s)
    (by cases s <;> decide +kernel)

private theorem c14_0_m5_m5 (s : Bool) :
    value (link s) 14 ⟨0,-5,-5⟩ = (if s then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩)) := by
  exact atNamed (link s) 13 ⟨0,-5,-5⟩ ⟨0,-5,-6⟩ ⟨0,-5,-4⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 13 ⟨0,-5,-6⟩ (by decide +kernel)) (c13_0_m5_m4 s)
    (by cases s <;> decide +kernel)

private theorem c14_0_m5_m3 (s : Bool) :
    value (link s) 14 ⟨0,-5,-3⟩ = (if s then (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (link s) 13 ⟨0,-5,-3⟩ ⟨0,-5,-4⟩ ⟨0,-5,-2⟩
    (if s then (⟨0,0,0,0⟩,⟨-8,0,0,8⟩) else (⟨0,0,0,0⟩,⟨0,8,8,0⟩)) zeroJ (if s then (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (c13_0_m5_m4 s) (c13_0_m5_m2 s)
    (by cases s <;> decide +kernel)

private theorem c14_0_m3_m5 (s : Bool) :
    value (link s) 14 ⟨0,-3,-5⟩ = (if s then (⟨0,0,0,0⟩,⟨16,-16,-16,0⟩) else (⟨0,0,0,0⟩,⟨-24,-8,8,24⟩)) := by
  exact atNamed (link s) 13 ⟨0,-3,-5⟩ ⟨0,-3,-6⟩ ⟨0,-3,-4⟩
    zeroJ (if s then (⟨0,-16,-16,0⟩,⟨0,16,0,0⟩) else (⟨-16,0,0,16⟩,⟨8,-8,-8,8⟩)) (if s then (⟨0,0,0,0⟩,⟨16,-16,-16,0⟩) else (⟨0,0,0,0⟩,⟨-24,-8,8,24⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 13 ⟨0,-3,-6⟩ (by decide +kernel)) (c13_0_m3_m4 s)
    (by cases s <;> decide +kernel)

private theorem c14_0_m3_m3 (s : Bool) :
    value (link s) 14 ⟨0,-3,-3⟩ = (if s then (⟨-16,-16,-16,0⟩,⟨-16,-16,-16,-48⟩) else (⟨-8,8,-8,8⟩,⟨-16,16,-48,16⟩)) := by
  exact atNamed (link s) 13 ⟨0,-3,-3⟩ ⟨0,-3,-4⟩ ⟨0,-3,-2⟩
    (if s then (⟨0,-16,-16,0⟩,⟨0,16,0,0⟩) else (⟨-16,0,0,16⟩,⟨8,-8,-8,8⟩)) (if s then (⟨0,0,0,0⟩,⟨16,-16,48,-16⟩) else (⟨0,0,0,0⟩,⟨-16,-16,-16,-48⟩)) (if s then (⟨-16,-16,-16,0⟩,⟨-16,-16,-16,-48⟩) else (⟨-8,8,-8,8⟩,⟨-16,16,-48,16⟩))
    (by decide +kernel) (by decide +kernel) (c13_0_m3_m4 s) (c13_0_m3_m2 s)
    (by cases s <;> decide +kernel)

private theorem c14_2_m5_m5 (s : Bool) :
    value (link s) 14 ⟨2,-5,-5⟩ = (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) := by
  exact atNamed (link s) 13 ⟨2,-5,-5⟩ ⟨2,-5,-6⟩ ⟨2,-5,-4⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 13 ⟨2,-5,-6⟩ (by decide +kernel)) (c13_2_m5_m4 s)
    (by cases s <;> decide +kernel)

private theorem c14_2_m5_m3 (s : Bool) :
    value (link s) 14 ⟨2,-5,-3⟩ = (if s then (⟨0,8,8,0⟩,⟨16,0,0,-16⟩) else (⟨8,0,0,-8⟩,⟨0,-16,-16,0⟩)) := by
  exact atNamed (link s) 13 ⟨2,-5,-3⟩ ⟨2,-5,-4⟩ ⟨2,-5,-2⟩
    (if s then (⟨0,0,0,0⟩,⟨8,0,0,-8⟩) else (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨0,16,16,0⟩) else (⟨0,0,0,0⟩,⟨16,0,0,-16⟩)) (if s then (⟨0,8,8,0⟩,⟨16,0,0,-16⟩) else (⟨8,0,0,-8⟩,⟨0,-16,-16,0⟩))
    (by decide +kernel) (by decide +kernel) (c13_2_m5_m4 s) (c13_2_m5_m2 s)
    (by cases s <;> decide +kernel)

private theorem c14_2_m3_m5 (s : Bool) :
    value (link s) 14 ⟨2,-3,-5⟩ = (if s then (⟨0,0,0,0⟩,⟨-24,16,16,8⟩) else (⟨0,0,0,0⟩,⟨24,16,0,-24⟩)) := by
  exact atNamed (link s) 13 ⟨2,-3,-5⟩ ⟨2,-3,-6⟩ ⟨2,-3,-4⟩
    zeroJ (if s then (⟨-8,8,8,8⟩,⟨-8,-16,0,8⟩) else (⟨8,8,8,-8⟩,⟨-8,16,16,-8⟩)) (if s then (⟨0,0,0,0⟩,⟨-24,16,16,8⟩) else (⟨0,0,0,0⟩,⟨24,16,0,-24⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 13 ⟨2,-3,-6⟩ (by decide +kernel)) (c13_2_m3_m4 s)
    (by cases s <;> decide +kernel)

private theorem c14_2_m3_m3 (s : Bool) :
    value (link s) 14 ⟨2,-3,-3⟩ = (if s then (⟨8,0,0,8⟩,⟨-32,-32,-32,64⟩) else (⟨-8,0,16,8⟩,⟨-16,48,80,16⟩)) := by
  exact atNamed (link s) 13 ⟨2,-3,-3⟩ ⟨2,-3,-4⟩ ⟨2,-3,-2⟩
    (if s then (⟨-8,8,8,8⟩,⟨-8,-16,0,8⟩) else (⟨8,8,8,-8⟩,⟨-8,16,16,-8⟩)) (if s then (⟨-16,-16,-16,16⟩,⟨16,-16,-48,-16⟩) else (⟨-16,16,16,16⟩,⟨-32,0,0,64⟩)) (if s then (⟨8,0,0,8⟩,⟨-32,-32,-32,64⟩) else (⟨-8,0,16,8⟩,⟨-16,48,80,16⟩))
    (by decide +kernel) (by decide +kernel) (c13_2_m3_m4 s) (c13_2_m3_m2 s)
    (by cases s <;> decide +kernel)

private theorem c15_m1_m5_m5 (s : Bool) :
    value (link s) 15 ⟨-1,-5,-5⟩ = (if s then (⟨8,0,0,-8⟩,⟨8,0,0,-8⟩) else (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩)) := by
  exact atNamed (link s) 14 ⟨-1,-5,-5⟩ ⟨-2,-5,-5⟩ ⟨0,-5,-5⟩
    (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) (if s then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩)) (if s then (⟨8,0,0,-8⟩,⟨8,0,0,-8⟩) else (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩))
    (by decide +kernel) (by decide +kernel) (c14_m2_m5_m5 s) (c14_0_m5_m5 s)
    (by cases s <;> decide +kernel)

private theorem c15_m1_m5_m3 (s : Bool) :
    value (link s) 15 ⟨-1,-5,-3⟩ = (if s then (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩)) := by
  exact atNamed (link s) 14 ⟨-1,-5,-3⟩ ⟨-2,-5,-3⟩ ⟨0,-5,-3⟩
    (if s then (⟨0,8,8,0⟩,⟨-16,0,0,16⟩) else (⟨8,0,0,-8⟩,⟨0,16,16,0⟩)) (if s then (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) (if s then (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (c14_m2_m5_m3 s) (c14_0_m5_m3 s)
    (by cases s <;> decide +kernel)

private theorem c15_m1_m3_m5 (s : Bool) :
    value (link s) 15 ⟨-1,-3,-5⟩ = (if s then (⟨-8,-16,0,8⟩,⟨-16,-16,0,16⟩) else (⟨-8,16,16,-8⟩,⟨-8,24,24,-8⟩)) := by
  exact atNamed (link s) 14 ⟨-1,-3,-5⟩ ⟨-2,-3,-5⟩ ⟨0,-3,-5⟩
    (if s then (⟨0,0,0,0⟩,⟨-16,8,8,0⟩) else (⟨0,0,0,0⟩,⟨16,8,-8,-16⟩)) (if s then (⟨0,0,0,0⟩,⟨16,-16,-16,0⟩) else (⟨0,0,0,0⟩,⟨-24,-8,8,24⟩)) (if s then (⟨-8,-16,0,8⟩,⟨-16,-16,0,16⟩) else (⟨-8,16,16,-8⟩,⟨-8,24,24,-8⟩))
    (by decide +kernel) (by decide +kernel) (c14_m2_m3_m5 s) (c14_0_m3_m5 s)
    (by cases s <;> decide +kernel)

private theorem c15_m1_m3_m3 (s : Bool) :
    value (link s) 15 ⟨-1,-3,-3⟩ = (if s then (⟨0,40,8,16⟩,⟨-32,0,-64,16⟩) else (⟨48,-8,8,-16⟩,⟨8,24,8,56⟩)) := by
  exact atNamed (link s) 14 ⟨-1,-3,-3⟩ ⟨-2,-3,-3⟩ ⟨0,-3,-3⟩
    (if s then (⟨32,8,8,-16⟩,⟨32,32,32,0⟩) else (⟨0,-24,-8,0⟩,⟨16,-48,-16,-16⟩)) (if s then (⟨-16,-16,-16,0⟩,⟨-16,-16,-16,-48⟩) else (⟨-8,8,-8,8⟩,⟨-16,16,-48,16⟩)) (if s then (⟨0,40,8,16⟩,⟨-32,0,-64,16⟩) else (⟨48,-8,8,-16⟩,⟨8,24,8,56⟩))
    (by decide +kernel) (by decide +kernel) (c14_m2_m3_m3 s) (c14_0_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c15_1_m5_m5 (s : Bool) :
    value (link s) 15 ⟨1,-5,-5⟩ = (if s then (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩) else (⟨0,8,8,0⟩,⟨0,8,8,0⟩)) := by
  exact atNamed (link s) 14 ⟨1,-5,-5⟩ ⟨0,-5,-5⟩ ⟨2,-5,-5⟩
    (if s then (⟨0,0,0,0⟩,⟨0,8,8,0⟩) else (⟨0,0,0,0⟩,⟨8,0,0,-8⟩)) (if s then (⟨0,0,0,0⟩,⟨0,-8,-8,0⟩) else (⟨0,0,0,0⟩,⟨-8,0,0,8⟩)) (if s then (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩) else (⟨0,8,8,0⟩,⟨0,8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (c14_0_m5_m5 s) (c14_2_m5_m5 s)
    (by cases s <;> decide +kernel)

private theorem c15_1_m5_m3 (s : Bool) :
    value (link s) 15 ⟨1,-5,-3⟩ = (if s then (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩)) := by
  exact atNamed (link s) 14 ⟨1,-5,-3⟩ ⟨0,-5,-3⟩ ⟨2,-5,-3⟩
    (if s then (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,8⟩,⟨0,0,0,0⟩)) (if s then (⟨0,8,8,0⟩,⟨16,0,0,-16⟩) else (⟨8,0,0,-8⟩,⟨0,-16,-16,0⟩)) (if s then (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩))
    (by decide +kernel) (by decide +kernel) (c14_0_m5_m3 s) (c14_2_m5_m3 s)
    (by cases s <;> decide +kernel)

private theorem c15_1_m3_m5 (s : Bool) :
    value (link s) 15 ⟨1,-3,-5⟩ = (if s then (⟨16,16,0,-16⟩,⟨16,24,8,-16⟩) else (⟨8,-24,-24,8⟩,⟨16,-24,-24,0⟩)) := by
  exact atNamed (link s) 14 ⟨1,-3,-5⟩ ⟨0,-3,-5⟩ ⟨2,-3,-5⟩
    (if s then (⟨0,0,0,0⟩,⟨16,-16,-16,0⟩) else (⟨0,0,0,0⟩,⟨-24,-8,8,24⟩)) (if s then (⟨0,0,0,0⟩,⟨-24,16,16,8⟩) else (⟨0,0,0,0⟩,⟨24,16,0,-24⟩)) (if s then (⟨16,16,0,-16⟩,⟨16,24,8,-16⟩) else (⟨8,-24,-24,8⟩,⟨16,-24,-24,0⟩))
    (by decide +kernel) (by decide +kernel) (c14_0_m3_m5 s) (c14_2_m3_m5 s)
    (by cases s <;> decide +kernel)

private theorem c15_1_m3_m3 (s : Bool) :
    value (link s) 15 ⟨1,-3,-3⟩ = (if s then (⟨0,-32,32,-16⟩,⟨-24,32,64,40⟩) else (⟨-24,-8,-24,-40⟩,⟨40,16,32,-72⟩)) := by
  exact atNamed (link s) 14 ⟨1,-3,-3⟩ ⟨0,-3,-3⟩ ⟨2,-3,-3⟩
    (if s then (⟨-16,-16,-16,0⟩,⟨-16,-16,-16,-48⟩) else (⟨-8,8,-8,8⟩,⟨-16,16,-48,16⟩)) (if s then (⟨8,0,0,8⟩,⟨-32,-32,-32,64⟩) else (⟨-8,0,16,8⟩,⟨-16,48,80,16⟩)) (if s then (⟨0,-32,32,-16⟩,⟨-24,32,64,40⟩) else (⟨-24,-8,-24,-40⟩,⟨40,16,32,-72⟩))
    (by decide +kernel) (by decide +kernel) (c14_0_m3_m3 s) (c14_2_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c16_m1_m6_m5 (s : Bool) :
    value (link s) 16 ⟨-1,-6,-5⟩ = (if s then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩)) := by
  exact atNamed (link s) 15 ⟨-1,-6,-5⟩ ⟨-1,-7,-5⟩ ⟨-1,-5,-5⟩
    zeroJ (if s then (⟨8,0,0,-8⟩,⟨8,0,0,-8⟩) else (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 15 ⟨-1,-7,-5⟩ (by decide +kernel)) (c15_m1_m5_m5 s)
    (by cases s <;> decide +kernel)

private theorem c16_m1_m6_m3 (s : Bool) :
    value (link s) 16 ⟨-1,-6,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩)) := by
  exact atNamed (link s) 15 ⟨-1,-6,-3⟩ ⟨-1,-7,-3⟩ ⟨-1,-5,-3⟩
    zeroJ (if s then (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩)) (if s then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 15 ⟨-1,-7,-3⟩ (by decide +kernel)) (c15_m1_m5_m3 s)
    (by cases s <;> decide +kernel)

private theorem c16_m1_m4_m5 (s : Bool) :
    value (link s) 16 ⟨-1,-4,-5⟩ = (if s then (⟨8,8,8,-8⟩,⟨-24,0,16,8⟩) else (⟨8,-8,-8,-8⟩,⟨16,24,8,-32⟩)) := by
  exact atNamed (link s) 15 ⟨-1,-4,-5⟩ ⟨-1,-5,-5⟩ ⟨-1,-3,-5⟩
    (if s then (⟨8,0,0,-8⟩,⟨8,0,0,-8⟩) else (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩)) (if s then (⟨-8,-16,0,8⟩,⟨-16,-16,0,16⟩) else (⟨-8,16,16,-8⟩,⟨-8,24,24,-8⟩)) (if s then (⟨8,8,8,-8⟩,⟨-24,0,16,8⟩) else (⟨8,-8,-8,-8⟩,⟨16,24,8,-32⟩))
    (by decide +kernel) (by decide +kernel) (c15_m1_m5_m5 s) (c15_m1_m3_m5 s)
    (by cases s <;> decide +kernel)

private theorem c16_m1_m4_m3 (s : Bool) :
    value (link s) 16 ⟨-1,-4,-3⟩ = (if s then (⟨8,-8,-8,-8⟩,⟨0,72,24,80⟩) else (⟨-8,-8,-8,8⟩,⟨72,-16,64,-24⟩)) := by
  exact atNamed (link s) 15 ⟨-1,-4,-3⟩ ⟨-1,-5,-3⟩ ⟨-1,-3,-3⟩
    (if s then (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩)) (if s then (⟨0,40,8,16⟩,⟨-32,0,-64,16⟩) else (⟨48,-8,8,-16⟩,⟨8,24,8,56⟩)) (if s then (⟨8,-8,-8,-8⟩,⟨0,72,24,80⟩) else (⟨-8,-8,-8,8⟩,⟨72,-16,64,-24⟩))
    (by decide +kernel) (by decide +kernel) (c15_m1_m5_m3 s) (c15_m1_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c16_1_m6_m5 (s : Bool) :
    value (link s) 16 ⟨1,-6,-5⟩ = (if s then (⟨0,0,0,0⟩,⟨-8,8,8,8⟩) else (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩)) := by
  exact atNamed (link s) 15 ⟨1,-6,-5⟩ ⟨1,-7,-5⟩ ⟨1,-5,-5⟩
    zeroJ (if s then (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩) else (⟨0,8,8,0⟩,⟨0,8,8,0⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,8,8,8⟩) else (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 15 ⟨1,-7,-5⟩ (by decide +kernel)) (c15_1_m5_m5 s)
    (by cases s <;> decide +kernel)

private theorem c16_1_m6_m3 (s : Bool) :
    value (link s) 16 ⟨1,-6,-3⟩ = (if s then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨8,8,8,-8⟩)) := by
  exact atNamed (link s) 15 ⟨1,-6,-3⟩ ⟨1,-7,-3⟩ ⟨1,-5,-3⟩
    zeroJ (if s then (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨8,8,8,-8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 15 ⟨1,-7,-3⟩ (by decide +kernel)) (c15_1_m5_m3 s)
    (by cases s <;> decide +kernel)

private theorem c16_1_m4_m5 (s : Bool) :
    value (link s) 16 ⟨1,-4,-5⟩ = (if s then (⟨-8,-8,-8,8⟩,⟨0,-40,-24,16⟩) else (⟨-8,8,8,8⟩,⟨-40,16,32,24⟩)) := by
  exact atNamed (link s) 15 ⟨1,-4,-5⟩ ⟨1,-5,-5⟩ ⟨1,-3,-5⟩
    (if s then (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩) else (⟨0,8,8,0⟩,⟨0,8,8,0⟩)) (if s then (⟨16,16,0,-16⟩,⟨16,24,8,-16⟩) else (⟨8,-24,-24,8⟩,⟨16,-24,-24,0⟩)) (if s then (⟨-8,-8,-8,8⟩,⟨0,-40,-24,16⟩) else (⟨-8,8,8,8⟩,⟨-40,16,32,24⟩))
    (by decide +kernel) (by decide +kernel) (c15_1_m5_m5 s) (c15_1_m3_m5 s)
    (by cases s <;> decide +kernel)

private theorem c16_1_m4_m3 (s : Bool) :
    value (link s) 16 ⟨1,-4,-3⟩ = (if s then (⟨8,-8,-8,-8⟩,⟨-8,-32,-80,-72⟩) else (⟨-8,-8,-8,8⟩,⟨-48,8,-72,96⟩)) := by
  exact atNamed (link s) 15 ⟨1,-4,-3⟩ ⟨1,-5,-3⟩ ⟨1,-3,-3⟩
    (if s then (⟨0,-8,-8,0⟩,⟨0,-8,-8,0⟩) else (⟨-8,0,0,8⟩,⟨-8,0,0,8⟩)) (if s then (⟨0,-32,32,-16⟩,⟨-24,32,64,40⟩) else (⟨-24,-8,-24,-40⟩,⟨40,16,32,-72⟩)) (if s then (⟨8,-8,-8,-8⟩,⟨-8,-32,-80,-72⟩) else (⟨-8,-8,-8,8⟩,⟨-48,8,-72,96⟩))
    (by decide +kernel) (by decide +kernel) (c15_1_m5_m3 s) (c15_1_m3_m3 s)
    (by cases s <;> decide +kernel)

private theorem c17_m1_m6_m6 (s : Bool) :
    value (link s) 17 ⟨-1,-6,-6⟩ = (if s then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩)) := by
  exact atNamed (link s) 16 ⟨-1,-6,-6⟩ ⟨-1,-6,-7⟩ ⟨-1,-6,-5⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩)) (if s then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 16 ⟨-1,-6,-7⟩ (by decide +kernel)) (c16_m1_m6_m5 s)
    (by cases s <;> decide +kernel)

private theorem c17_m1_m6_m4 (s : Bool) :
    value (link s) 17 ⟨-1,-6,-4⟩ = (if s then (⟨-8,8,8,8⟩,⟨-8,-8,-8,8⟩) else (⟨8,-8,-8,-8⟩,⟨8,8,8,-8⟩)) := by
  exact atNamed (link s) 16 ⟨-1,-6,-4⟩ ⟨-1,-6,-5⟩ ⟨-1,-6,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩)) (if s then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩)) (if s then (⟨-8,8,8,8⟩,⟨-8,-8,-8,8⟩) else (⟨8,-8,-8,-8⟩,⟨8,8,8,-8⟩))
    (by decide +kernel) (by decide +kernel) (c16_m1_m6_m5 s) (c16_m1_m6_m3 s)
    (by cases s <;> decide +kernel)

private theorem c17_m1_m4_m6 (s : Bool) :
    value (link s) 17 ⟨-1,-4,-6⟩ = (if s then (⟨0,0,0,0⟩,⟨8,32,16,-24⟩) else (⟨0,0,0,0⟩,⟨32,-24,-40,-16⟩)) := by
  exact atNamed (link s) 16 ⟨-1,-4,-6⟩ ⟨-1,-4,-7⟩ ⟨-1,-4,-5⟩
    zeroJ (if s then (⟨8,8,8,-8⟩,⟨-24,0,16,8⟩) else (⟨8,-8,-8,-8⟩,⟨16,24,8,-32⟩)) (if s then (⟨0,0,0,0⟩,⟨8,32,16,-24⟩) else (⟨0,0,0,0⟩,⟨32,-24,-40,-16⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 16 ⟨-1,-4,-7⟩ (by decide +kernel)) (c16_m1_m4_m5 s)
    (by cases s <;> decide +kernel)

private theorem c17_m1_m4_m4 (s : Bool) :
    value (link s) 17 ⟨-1,-4,-4⟩ = (if s then (⟨8,-16,0,8⟩,⟨80,-8,72,-32⟩) else (⟨-16,8,24,0⟩,⟨-24,-80,-32,-56⟩)) := by
  exact atNamed (link s) 16 ⟨-1,-4,-4⟩ ⟨-1,-4,-5⟩ ⟨-1,-4,-3⟩
    (if s then (⟨8,8,8,-8⟩,⟨-24,0,16,8⟩) else (⟨8,-8,-8,-8⟩,⟨16,24,8,-32⟩)) (if s then (⟨8,-8,-8,-8⟩,⟨0,72,24,80⟩) else (⟨-8,-8,-8,8⟩,⟨72,-16,64,-24⟩)) (if s then (⟨8,-16,0,8⟩,⟨80,-8,72,-32⟩) else (⟨-16,8,24,0⟩,⟨-24,-80,-32,-56⟩))
    (by decide +kernel) (by decide +kernel) (c16_m1_m4_m5 s) (c16_m1_m4_m3 s)
    (by cases s <;> decide +kernel)

private theorem c17_1_m6_m6 (s : Bool) :
    value (link s) 17 ⟨1,-6,-6⟩ = (if s then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩)) := by
  exact atNamed (link s) 16 ⟨1,-6,-6⟩ ⟨1,-6,-7⟩ ⟨1,-6,-5⟩
    zeroJ (if s then (⟨0,0,0,0⟩,⟨-8,8,8,8⟩) else (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩)) (if s then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 16 ⟨1,-6,-7⟩ (by decide +kernel)) (c16_1_m6_m5 s)
    (by cases s <;> decide +kernel)

private theorem c17_1_m6_m4 (s : Bool) :
    value (link s) 17 ⟨1,-6,-4⟩ = (if s then (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩) else (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩)) := by
  exact atNamed (link s) 16 ⟨1,-6,-4⟩ ⟨1,-6,-5⟩ ⟨1,-6,-3⟩
    (if s then (⟨0,0,0,0⟩,⟨-8,8,8,8⟩) else (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩)) (if s then (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩) else (⟨0,0,0,0⟩,⟨8,8,8,-8⟩)) (if s then (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩) else (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩))
    (by decide +kernel) (by decide +kernel) (c16_1_m6_m5 s) (c16_1_m6_m3 s)
    (by cases s <;> decide +kernel)

private theorem c17_1_m4_m6 (s : Bool) :
    value (link s) 17 ⟨1,-4,-6⟩ = (if s then (⟨0,0,0,0⟩,⟨-48,-8,8,32⟩) else (⟨0,0,0,0⟩,⟨8,48,32,-24⟩)) := by
  exact atNamed (link s) 16 ⟨1,-4,-6⟩ ⟨1,-4,-7⟩ ⟨1,-4,-5⟩
    zeroJ (if s then (⟨-8,-8,-8,8⟩,⟨0,-40,-24,16⟩) else (⟨-8,8,8,8⟩,⟨-40,16,32,24⟩)) (if s then (⟨0,0,0,0⟩,⟨-48,-8,8,32⟩) else (⟨0,0,0,0⟩,⟨8,48,32,-24⟩))
    (by decide +kernel) (by decide +kernel) (outside (link s) 16 ⟨1,-4,-7⟩ (by decide +kernel)) (c16_1_m4_m5 s)
    (by cases s <;> decide +kernel)

private theorem c17_1_m4_m4 (s : Bool) :
    value (link s) 17 ⟨1,-4,-4⟩ = (if s then (⟨32,-8,-24,-16⟩,⟨-24,0,-80,72⟩) else (⟨-24,-32,-16,40⟩,⟨0,40,88,80⟩)) := by
  exact atNamed (link s) 16 ⟨1,-4,-4⟩ ⟨1,-4,-5⟩ ⟨1,-4,-3⟩
    (if s then (⟨-8,-8,-8,8⟩,⟨0,-40,-24,16⟩) else (⟨-8,8,8,8⟩,⟨-40,16,32,24⟩)) (if s then (⟨8,-8,-8,-8⟩,⟨-8,-32,-80,-72⟩) else (⟨-8,-8,-8,8⟩,⟨-48,8,-72,96⟩)) (if s then (⟨32,-8,-24,-16⟩,⟨-24,0,-80,72⟩) else (⟨-24,-32,-16,40⟩,⟨0,40,88,80⟩))
    (by decide +kernel) (by decide +kernel) (c16_1_m4_m5 s) (c16_1_m4_m3 s)
    (by cases s <;> decide +kernel)

private theorem c18_0_m6_m6 (s : Bool) :
    value (link s) 18 ⟨0,-6,-6⟩ = (if s then (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩) else (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩)) := by
  exact atNamed (link s) 17 ⟨0,-6,-6⟩ ⟨-1,-6,-6⟩ ⟨1,-6,-6⟩
    (if s then (⟨0,0,0,0⟩,⟨8,-8,-8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,8,8,8⟩)) (if s then (⟨0,0,0,0⟩,⟨8,8,8,-8⟩) else (⟨0,0,0,0⟩,⟨-8,-8,-8,8⟩)) (if s then (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩) else (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩))
    (by decide +kernel) (by decide +kernel) (c17_m1_m6_m6 s) (c17_1_m6_m6 s)
    (by cases s <;> decide +kernel)

private theorem c18_0_m6_m4 (s : Bool) :
    value (link s) 18 ⟨0,-6,-4⟩ = zeroJ := by
  exact atNamed (link s) 17 ⟨0,-6,-4⟩ ⟨-1,-6,-4⟩ ⟨1,-6,-4⟩
    (if s then (⟨-8,8,8,8⟩,⟨-8,-8,-8,8⟩) else (⟨8,-8,-8,-8⟩,⟨8,8,8,-8⟩)) (if s then (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩) else (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩)) zeroJ
    (by decide +kernel) (by decide +kernel) (c17_m1_m6_m4 s) (c17_1_m6_m4 s)
    (by cases s <;> decide +kernel)

private theorem c18_0_m4_m6 (s : Bool) :
    value (link s) 18 ⟨0,-4,-6⟩ = (if s then (⟨-32,8,24,16⟩,⟨-8,48,32,-8⟩) else (⟨24,32,16,-40⟩,⟨48,-8,-24,-32⟩)) := by
  exact atNamed (link s) 17 ⟨0,-4,-6⟩ ⟨-1,-4,-6⟩ ⟨1,-4,-6⟩
    (if s then (⟨0,0,0,0⟩,⟨8,32,16,-24⟩) else (⟨0,0,0,0⟩,⟨32,-24,-40,-16⟩)) (if s then (⟨0,0,0,0⟩,⟨-48,-8,8,32⟩) else (⟨0,0,0,0⟩,⟨8,48,32,-24⟩)) (if s then (⟨-32,8,24,16⟩,⟨-8,48,32,-8⟩) else (⟨24,32,16,-40⟩,⟨48,-8,-24,-32⟩))
    (by decide +kernel) (by decide +kernel) (c17_m1_m4_m6 s) (c17_1_m4_m6 s)
    (by cases s <;> decide +kernel)

private theorem c18_0_m4_m4 (s : Bool) :
    value (link s) 18 ⟨0,-4,-4⟩ = (if s then (⟨16,64,32,80⟩,⟨32,16,48,64⟩) else (⟨64,-16,80,-32⟩,⟨16,-32,64,-48⟩)) := by
  exact atNamed (link s) 17 ⟨0,-4,-4⟩ ⟨-1,-4,-4⟩ ⟨1,-4,-4⟩
    (if s then (⟨8,-16,0,8⟩,⟨80,-8,72,-32⟩) else (⟨-16,8,24,0⟩,⟨-24,-80,-32,-56⟩)) (if s then (⟨32,-8,-24,-16⟩,⟨-24,0,-80,72⟩) else (⟨-24,-32,-16,40⟩,⟨0,40,88,80⟩)) (if s then (⟨16,64,32,80⟩,⟨32,16,48,64⟩) else (⟨64,-16,80,-32⟩,⟨16,-32,64,-48⟩))
    (by decide +kernel) (by decide +kernel) (c17_m1_m4_m4 s) (c17_1_m4_m4 s)
    (by cases s <;> decide +kernel)

private theorem c19_0_m5_m6 (s : Bool) :
    value (link s) 19 ⟨0,-5,-6⟩ = (if s then (⟨16,16,16,-16⟩,⟨16,16,16,-16⟩) else (⟨-16,-16,-16,16⟩,⟨16,-16,-16,-16⟩)) := by
  exact atNamed (link s) 18 ⟨0,-5,-6⟩ ⟨0,-6,-6⟩ ⟨0,-4,-6⟩
    (if s then (⟨8,8,8,-8⟩,⟨8,-8,-8,-8⟩) else (⟨-8,-8,-8,8⟩,⟨-8,8,8,8⟩)) (if s then (⟨-32,8,24,16⟩,⟨-8,48,32,-8⟩) else (⟨24,32,16,-40⟩,⟨48,-8,-24,-32⟩)) (if s then (⟨16,16,16,-16⟩,⟨16,16,16,-16⟩) else (⟨-16,-16,-16,16⟩,⟨16,-16,-16,-16⟩))
    (by decide +kernel) (by decide +kernel) (c18_0_m6_m6 s) (c18_0_m4_m6 s)
    (by cases s <;> decide +kernel)

private theorem c19_0_m5_m4 (s : Bool) :
    value (link s) 19 ⟨0,-5,-4⟩ = (if s then (⟨0,0,0,0⟩,⟨32,32,96,32⟩) else (⟨0,0,0,0⟩,⟨32,-32,32,-96⟩)) := by
  exact atNamed (link s) 18 ⟨0,-5,-4⟩ ⟨0,-6,-4⟩ ⟨0,-4,-4⟩
    zeroJ (if s then (⟨16,64,32,80⟩,⟨32,16,48,64⟩) else (⟨64,-16,80,-32⟩,⟨16,-32,64,-48⟩)) (if s then (⟨0,0,0,0⟩,⟨32,32,96,32⟩) else (⟨0,0,0,0⟩,⟨32,-32,32,-96⟩))
    (by decide +kernel) (by decide +kernel) (c18_0_m6_m4 s) (c18_0_m4_m4 s)
    (by cases s <;> decide +kernel)

private theorem c20_0_m5_m5 (s : Bool) :
    value (link s) 20 ⟨0,-5,-5⟩ = (if s then (⟨0,32,32,0⟩,⟨32,-32,32,-96⟩) else (⟨0,0,0,0⟩,⟨-32,-32,-96,-32⟩)) := by
  exact atNamed (link s) 19 ⟨0,-5,-5⟩ ⟨0,-5,-6⟩ ⟨0,-5,-4⟩
    (if s then (⟨16,16,16,-16⟩,⟨16,16,16,-16⟩) else (⟨-16,-16,-16,16⟩,⟨16,-16,-16,-16⟩)) (if s then (⟨0,0,0,0⟩,⟨32,32,96,32⟩) else (⟨0,0,0,0⟩,⟨32,-32,32,-96⟩)) (if s then (⟨0,32,32,0⟩,⟨32,-32,32,-96⟩) else (⟨0,0,0,0⟩,⟨-32,-32,-96,-32⟩))
    (by decide +kernel) (by decide +kernel) (c19_0_m5_m6 s) (c19_0_m5_m4 s)
    (by cases s <;> decide +kernel)

theorem twentyValue (s : Bool) :
    value (link s) 20 probe = if s then (⟨0,32,32,0⟩,⟨32,-32,32,-96⟩) else (⟨0,0,0,0⟩,⟨-32,-32,-96,-32⟩) :=
  c20_0_m5_m5 s

theorem twentyOpen (s : Bool) :
    openFirstAt probe true (state 20 (link s)) ↔ s = true := by
  rw [openIff, twentyValue]
  cases s <;> simp [firstOpen]

end Seeker.Native142
