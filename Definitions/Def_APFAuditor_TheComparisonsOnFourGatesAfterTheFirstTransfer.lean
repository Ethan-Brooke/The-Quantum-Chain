/-
name: APFAuditor_TheComparisonsOnFourGatesAfterTheFirstTransfer
title: The comparisons on four gates after the first transfer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 245, 21 December 2026, Closet auditor/245, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Gates, advanced: the eight gates of a bank, and their values after some updates at a changed input. test, passes: the two comparisons, and for a routing. takes: a role supplied the same way on both banks. delayed: a routing that waits.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S347_TheSplitExchangeAndTheRenamingsOfSixteenGates
import Theorems.Thm_APFSeeker_a_wire_that_finishes_at_its_first_joint_rest_after_two_exchanges_and_a_proof_that_a_mismatch_in_both_rings_before_each_leaves_one

set_option autoImplicit false

namespace Auditor245

open Seeker Seeker.Interface149 Seeker.Columns347 Seeker.Clock347

open APFPaper5.K1 APFOccupant.AnyRings APFOccupant.RingWords LawsOfForm APFOne

abbrev Gates := Fin 8 → Bool

/-- Values at a cut after a *positive* number of local updates at the changed input. -/
def advanced (p : Phase) (n : ℕ) : Gates :=
  (eightStep (!input p))^[n+1] (eight p)

/-- Only four gates enter this local test. -/
def test (x y : Gates) : Prop :=
  y 0 = x 5 ∧ (y 1 = x 0 → y 5 = x 4 → y 2 = x 7)

def takes (P : Slot → Slot) (i : Role) : Prop :=
  ∀ b : Bool, (P (b,i)).2 = Orbit344.src i

variable {P : Slot → Slot} {n : ℕ} {d : Bool}

def passes (P : Slot → Slot) : Prop :=
  ∀ (b : Bool) (p : Phase), test (eight p) (fun i => eight p (P (b,i)).2)

/-- The split and reverse choices from 347 fail the first-transfer test. -/
def delayed (x : Slot) : Slot :=
  (!x.1,if Wire347.forward x.1 x.2 then Orbit344.src x.2 else x.2)

end Auditor245
