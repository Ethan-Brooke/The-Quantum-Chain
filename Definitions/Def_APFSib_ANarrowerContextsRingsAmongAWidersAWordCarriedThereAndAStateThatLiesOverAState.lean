/-
name: APFSib_ANarrowerContextsRingsAmongAWidersAWordCarriedThereAndAStateThatLiesOverAState
title: A narrower context's rings among a wider's, a word carried there, and a state that lies over a state
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one context made finer, Closet 41e7d450f, 22 December 2026, on the author's "Yes" to him of 11:51, to proving the copying step;
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. only, withRef, via, atEnd: what a reading says of the chosen rings, those rings with ring 0 for ring 0, and an output named among the wider's.
 2. along, carry: a hold done on the chosen rings with the others left alone, and a word of the narrower context carried to the wider.
 3. Over: a state of the wider context lies over one of the narrower when it reads the same there and has kept the same records.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed

set_option autoImplicit false

namespace APFSib.OneContextMadeFiner

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments

/-- What a reading of many rings says of the chosen ones. -/
def only {a b : ℕ} (ι : Fin a ↪ Fin b) (o : Outs b) : Outs a := fun p => o (ι p.1, p.2)

/-- The chosen rings, with ring 0 for ring 0. -/
def withRef {g g' : ℕ} (f : Fin g ↪ Fin g') : Fin (g + 1) ↪ Fin (g' + 1) :=
  ⟨Fin.cases 0 fun r => (f r).succ, by
    intro r s h
    refine Fin.cases (motive := fun r => Fin.cases (motive := fun _ => Fin (g' + 1)) 0 (fun r => (f r).succ) r =
      Fin.cases (motive := fun _ => Fin (g' + 1)) 0 (fun r => (f r).succ) s → r = s) ?_ (fun r => ?_) r h <;>
      refine Fin.cases ?_ (fun s => ?_) s <;> intro h
    · rfl
    · exact absurd h (Fin.succ_ne_zero _).symm
    · exact absurd h (Fin.succ_ne_zero _)
    · exact congrArg Fin.succ (f.injective (Fin.succ_injective _ h))⟩

/-- A listed output of the narrower context, as one of the wider. -/
def via {g g' : ℕ} (f : Fin g ↪ Fin g') (o : Rd g) : Rd g' := (f o.1, o.2)

/-- A hold done on the chosen rings, the others left alone. -/
noncomputable def along {a b : ℕ} (ι : Fin a ↪ Fin b) (h : Hold a) : Hold b :=
  ⟨h.σ.viaFintypeEmbedding ι, fun s => if e : ∃ r, ι r = s then h.b e.choose else false,
    fun s => if e : ∃ r, ι r = s then h.c e.choose else false⟩

/-- A word of the narrower context, carried to the wider. -/
noncomputable def carry {g' : ℕ} : {g k : ℕ} → (Fin g ↪ Fin g') → Word Fr g k → Word Fr g' g'
  | _, _, _, Word.nil _ => Word.nil g'
  | _, _, f, Word.cons (Fr.hold h) w => Word.cons (Fr.hold (along (withRef f) h)) (carry f w)
  | _, _, f, Word.cons (Fr.draw o) w => Word.cons (Fr.draw (via f o)) (carry f w)

/-- The rings chosen, at the word's end. -/
def atEnd {g' : ℕ} : {g k : ℕ} → (Fin g ↪ Fin g') → Word Fr g k → (Fin k ↪ Fin g')
  | _, _, f, Word.nil _ => f
  | _, _, f, Word.cons (Fr.hold _) w => atEnd f w
  | _, _, f, Word.cons (Fr.draw _) w => atEnd f w

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

/-- The wider context's state lies over the narrower's: the chosen rings and ring 0 have the same outputs, and the records
kept are the same records. -/
def Over {g g' : ℕ} (f : Fin g ↪ Fin g') (x : StM m g) (y : StM m g') : Prop :=
  only (withRef f) (m.outs g' y.1) = m.outs g x.1 ∧ y.2 = x.2.image (via f)

end APFSib.OneContextMadeFiner
