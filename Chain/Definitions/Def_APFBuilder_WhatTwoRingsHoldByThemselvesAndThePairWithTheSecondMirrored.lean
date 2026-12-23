/-
name: APFBuilder_WhatTwoRingsHoldByThemselvesAndThePairWithTheSecondMirrored
title: What two rings hold by themselves, and the pair with the second mirrored
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), after Auditor 275; research, carried under
 record 196.
status: definitions only.
statement: in words.
 1. num: a ring's two outputs as one number, in the first heading. mirrored: a number with its second part turned over in each heading.
 2. between: ring 1's number read against ring 0. crossed: rings 1 and 2 read against ring 0, with the second mirrored.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_WhatTwoRingsHoldTogetherReadAgainstAThirdOnThePhysicalObjects
import Theorems.Thm_APFBuilder_two_rings_read_against_a_third_hold_a_signed_value_that_either_rings_own_step_turns_the_one_quarter_and_with_no_third_ring_there_is_none_but_nought

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open APFPaper1.Continuation APFB06 APFPaper6.TurnRule3 APFPaper6.TwoWays APFAuditor.Home275

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd)

/-- A ring's two outputs as one number, in the first heading. -/
def num {n : ℕ} (o : Outs n) (r : Fin n) : Num4 := ⟨z (o (r, false)), z (o (r, true)), 0, 0⟩

/-- A number with its second part turned over, in each heading: its mirror. -/
def mirrored (a : Num4) : Num4 := ⟨a.r, -a.x, a.y, -a.z⟩

section Ways

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- What two rings hold by themselves: the number of ring 1 read against ring 0, on the physical objects. -/
def between (s : APFB01.PhysicalState (CtM m eps C 1)) : Num4 := num (fun o => rdM m eps C hC 1 o s) 0

/-- Rings 1 and 2 read against ring 0, with the second of them mirrored. -/
def crossed (s : APFB01.PhysicalState (CtM m eps C 2)) : Joint2 :=
  pairOf (num (fun o => rdM m eps C hC 2 o s) 0) (mirrored (num (fun o => rdM m eps C hC 2 o s) 1))

end Ways

end APFBuilder.OccupantRebuilt
