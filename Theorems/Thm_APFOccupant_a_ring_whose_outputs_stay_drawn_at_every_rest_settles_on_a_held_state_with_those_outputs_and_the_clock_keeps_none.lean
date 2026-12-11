/-
APF Foundation Ledger — theorem node DRAFT (Sib, side pass 9, 2026-12-09; carried into the master tree by the builder, 2026-12-09 14:35; not gated, not reviewed)
name: APFOccupant_a_ring_whose_outputs_stay_drawn_at_every_rest_settles_on_a_held_state_with_those_outputs_and_the_clock_keeps_none
title: A ring whose two outputs stay as they are at every rest settles on a held state with those same outputs; at
 either input the only other way a ring can go on resting is one clock, whose rests turn both outputs over
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 9 (MSG 282), package sha256
 1e315b9dd45b4fe0d71adaf76b6cf5924a08e5ba2bcc134e5a9f44aca9e0e3bc, file sha256 93ef317353bd9b1ab47afb8f5d92f94997966ee3f3426a54bd26891f54150ad0; the builder carried it into the master tree on the author's word to this seat, 2026-12-09 14:30 Pacific ("Confirmed proceed", confirming the rulings Sib relays in MSG 282 and 284, and her ask to carry side passes 8 and 9). The code below this header is hers, unchanged but for import paths moved from the candidate tree to the master. Her definition and
 its instance moved to the definition node APFOccupant_ARingsOutputsKeptThroughTheFirstNRestsABoundedCheck. Call 19 read of realized records is ruled in record 143.
status: PROVED.
statement: in words.
 1. (The clock.) At either input there is a state that rest moves and that two rests bring back, and each rest turns
    both its outputs (marks 3 and 7) over.
 2. Along the clock, no output stays drawn: after one rest each output is turned over.
 3. (Rest keeps the outputs only on the way to a held state.) If a ring's outputs stay as they are at every rest,
    then after twenty rests it is held (settled), with those same outputs.
 4. Conversely a held state keeps its outputs at every rest.
note: What it is for. Call 19 reads "held" (18 November) as settled. Under record 124 (a kept record is a mark that stays
 drawn), read of a ring's outputs, a state whose outputs keep their records at rest is, as far as any record can tell,
 a held state with those records (3 and 4); the clock is the only way a ring can rest without settling, and it keeps
 no record (1 and 2). Whether this lets call 19 go is the author's reading. Checked by case over all 512 states. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_ARingsOutputsKeptThroughTheFirstNRestsABoundedCheck
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
set_option autoImplicit false
namespace APFOccupant.Rest
open APFPaper5.K1.SideAndRing

/-- **1, 2. The clock at either input:** rest moves it, two rests bring it back, each rest turns both outputs over. -/
theorem the_clock (a : Bool) : ∃ c : Fin 8 → Bool, LawsOfForm.eightStep a c ≠ c ∧
    LawsOfForm.eightStep a (LawsOfForm.eightStep a c) = c ∧
    LawsOfForm.eightStep a c 3 = !c 3 ∧ LawsOfForm.eightStep a c 7 = !c 7 := by
  cases a
  · exact ⟨![false, false, false, false, false, false, false, false], by decide, by decide, by decide, by decide⟩
  · exact ⟨![false, false, false, false, false, false, false, false], by decide, by decide, by decide, by decide⟩

set_option maxRecDepth 4000 in
/-- The bounded check, by case over all 512 states. -/
theorem keeps_to_twenty (a b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    keepsOutputsTo 20 a ![b0, b1, b2, b3, b4, b5, b6, b7] →
      (held (a, LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7]) ∧
      LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7] 3 = b3 ∧
      LawsOfForm.settle LawsOfForm.eightStep a 20 ![b0, b1, b2, b3, b4, b5, b6, b7] 7 = b7) := by
  cases a <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
    (unfold held; decide)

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

end APFOccupant.Rest
