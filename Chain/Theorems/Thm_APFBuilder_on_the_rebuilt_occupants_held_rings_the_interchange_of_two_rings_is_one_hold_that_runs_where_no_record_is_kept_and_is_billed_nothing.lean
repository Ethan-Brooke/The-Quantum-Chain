/-
name: APFBuilder_on_the_rebuilt_occupants_held_rings_the_interchange_of_two_rings_is_one_hold_that_runs_where_no_record_is_kept_and_is_billed_nothing
title: On the rebuilt occupant's held rings the interchange of two rings is one hold that runs where no record is kept and is billed nothing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on Auditor 297's question whether the rules on file carry the interchange of one occupant's two headings; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. it_changes_only_which_ring: it changes which ring has which outputs and nothing else.
 2. it_runs: it runs from every state in which no record is kept.
 3. with_records_kept: with records kept, it runs exactly when it changes none of the readings whose records are kept.
 4. it_is_billed_nothing: it keeps no record and its bill is nought.
note: A hold in the sense of row 4011: ring r takes ring s's outputs, knocked or not. Row 752 gives it as a heading turn and two knocks of one ring. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheInterchangeOfTwoRingsAsAHoldOfTheContext

set_option autoImplicit false

namespace APFBuilder.InterchangeOnTheOccupant

open APFPaper1.Continuation APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

theorem it_changes_only_which_ring {g : ℕ} (j k : Fin (g + 1)) (x : Outs (g + 1)) :
    (interchange j k).act x = fun p => x (Equiv.swap j k p.1, p.2) := by
  funext p; simp [interchange, Hold.act, mono]

/-- It runs wherever nothing is kept, and what was kept, nothing, is still kept. -/
theorem it_runs {g : ℕ} (j k : Fin (g + 1)) (x : Outs (g + 1)) :
    step g g (Fr.hold (interchange j k)) (x, ∅) ((interchange j k).act x, ∅) :=
  ⟨rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- With records kept, it runs exactly when it changes none of the readings whose records are kept. -/
theorem with_records_kept {g : ℕ} (j k : Fin (g + 1)) (x : Outs (g + 1)) (s : Finset (Rd g)) :
    step g g (Fr.hold (interchange j k)) (x, s) ((interchange j k).act x, s) ↔
      ∀ o ∈ s, readAgainst ((interchange j k).act x) o = readAgainst x o := by simp [step]

/-- It keeps no record and is billed nothing. -/
theorem it_is_billed_nothing (eps : NNReal) {g : ℕ} (j k : Fin (g + 1)) :
    keptFrag g g g (Fr.hold (interchange j k)) = ∅ ∧
    calibration eps g (resource g ⟨g, Word.cons (Fr.hold (interchange j k)) (Word.nil g)⟩) = 0 := by
  refine ⟨rfl, ?_⟩
  have e : resource g ⟨g, Word.cons (Fr.hold (interchange j k)) (Word.nil g)⟩ = ∅ := by
    simp [resource, keptByFragments, keptFrag]
  rw [e]; simp [calibration]

end APFBuilder.InterchangeOnTheOccupant
