/-
APF Foundation Ledger — theorem node (Sib, 2026-12-11; successor to row 549; not gated, not reviewed)
name: APFSib_a_ring_whose_outputs_stay_drawn_at_every_rest_settles_on_a_held_state_with_those_outputs_and_the_clock_keeps_none_checked_with_no_raised_limit
title: A ring whose two outputs stay as they are at every rest settles on a held state with those same outputs; at
 either input the only other way a ring can go on resting is one clock, whose rests turn both outputs over. Checked
 with no raised limit
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: builder 307 §4, on the author's word of 17:15 ("send a note to Sy about the … older open items"), and the
 author to Sib, 17:24 ("Yes, this is a plan … do your work as far as you can"). Row 549
 (Thm_APFOccupant_a_ring_whose_outputs_stay_drawn_at_every_rest_settles_on_a_held_state_with_those_outputs_and_the_clock_keeps_none,
 Sib's side pass 9) checks its 512 states under a raised recursion limit, an option the gate now bars; it was held out
 of release V1.2 (the author, 10 December, 18:17). This file proves the same four statements with no option set:
 the 512 states are checked by the kernel. Row 549 is kept; a later release carries this file in its place. Built on
 row 549's definition file only.
status: PROVED (standard axioms).
statement: in words. As row 549.
 1. (The clock.) At either input there is a state that rest moves and that two rests bring back, and each rest turns
    both its outputs (marks 3 and 7) over.
 2. Along the clock, no output stays drawn: after one rest each output is turned over.
 3. (Rest keeps the outputs only on the way to a held state.) If a ring's outputs stay as they are at every rest,
    then after twenty rests it is held (settled), with those same outputs.
 4. Conversely a held state keeps its outputs at every rest.
note: What changed from row 549: only the proof of the bounded check (keeps_to_twenty), now by the kernel's decision
 over the nine Boolean inputs instead of an elaborated case split under a raised recursion limit; the statements and
 the other proofs are row 549's. The namespace is new, so both files can be built side by side. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_ARingsOutputsKeptThroughTheFirstNRestsABoundedCheck
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.RestWithNoRaisedLimit

open APFOccupant.Rest APFPaper5.K1.SideAndRing

/-- **1, 2. The clock at either input:** rest moves it, two rests bring it back, each rest turns both outputs over. -/
theorem the_clock (a : Bool) : ∃ c : Fin 8 → Bool, LawsOfForm.eightStep a c ≠ c ∧
    LawsOfForm.eightStep a (LawsOfForm.eightStep a c) = c ∧
    LawsOfForm.eightStep a c 3 = !c 3 ∧ LawsOfForm.eightStep a c 7 = !c 7 := by
  cases a
  · exact ⟨![false, false, false, false, false, false, false, false], by decide, by decide, by decide, by decide⟩
  · exact ⟨![false, false, false, false, false, false, false, false], by decide, by decide, by decide, by decide⟩

/-- The bounded check over all 512 states, decided by the kernel, with `held` written out. -/
theorem keeps_to_twenty_decided : ∀ a b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    keepsOutputsTo 20 a ![b0, b1, b2, b3, b4, b5, b6, b7] →
      (LawsOfForm.eightStep a (LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7]) =
          LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7] ∧
        LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7] 3 = b3 ∧
        LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7] 7 = b7) := by
  decide +kernel

/-- The bounded check, as row 549 states it. -/
theorem keeps_to_twenty (a b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    keepsOutputsTo 20 a ![b0, b1, b2, b3, b4, b5, b6, b7] →
      (held (a, LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7]) ∧
      LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7] 3 = b3 ∧
      LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7] 7 = b7) :=
  keeps_to_twenty_decided a b0 b1 b2 b3 b4 b5 b6 b7

/-- **3. A ring whose outputs stay as they are at every rest is held after twenty rests, with those outputs.** -/
theorem kept_outputs_settle_on_a_held_state (a : Bool) (s : Fin 8 → Bool)
    (h : ∀ n, LawsOfForm.settle LawsOfForm.eightStep a n s 3 = s 3 ∧ LawsOfForm.settle LawsOfForm.eightStep a n s 7 = s 7) :
    held (a, LawsOfForm.settle LawsOfForm.eightStep a 20 s) ∧
      LawsOfForm.settle LawsOfForm.eightStep a 20 s 3 = s 3 ∧ LawsOfForm.settle LawsOfForm.eightStep a 20 s 7 = s 7 := by
  have hs : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7] := by
    funext i; fin_cases i <;> rfl
  have k := keeps_to_twenty a (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
  rw [← hs] at k
  exact k (fun n _ => h n)

/-- A held state is left as it is by any number of rests. -/
theorem held_rests (a : Bool) (s : Fin 8 → Bool) (h : held (a, s)) (n : ℕ) :
    LawsOfForm.settle LawsOfForm.eightStep a n s = s := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [LawsOfForm.settle, ih]; exact h

/-- **4. A held state keeps its outputs at every rest.** -/
theorem a_held_state_keeps_its_outputs (a : Bool) (s : Fin 8 → Bool) (h : held (a, s)) (n : ℕ) :
    LawsOfForm.settle LawsOfForm.eightStep a n s 3 = s 3 ∧ LawsOfForm.settle LawsOfForm.eightStep a n s 7 = s 7 := by
  rw [held_rests a s h n]; exact ⟨rfl, rfl⟩

end APFSib.RestWithNoRaisedLimit
