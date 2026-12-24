/-
name: APFSEO_A_common_quarter_turn_of_two_raw_rings_leaves_their_relative_phase_as_it_is_whatever_holds_follow_and_the_two_channels_are_fixed_by_that_phase_up_to_the_first_rings_own
title: A common quarter turn of two raw rings leaves their relative phase as it is, whatever holds follow, and the two channels are fixed by that phase up to the first rings own
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "A reference carried by the raw form" (Closet apf-seo/mobius-raw-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. co_rotate, relative_phase, after_any_word: the common turn does not show in the relative reading.
 2. turn_relative, cross_relative: the second ring's turn is a quarter turn of it, and the crossing its mirror.
 3. recover_up_to_phase, weights, cannot_recover_all: sizes are kept, and the whole pair is not had from the relative phase alone.
 4. reference_collapse: the four references become two.
note: An APF SEO side study. It asks for no change of count. The weights are squared sizes, and no chance is read from them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoRawRingsAndThePhaseOfOneAgainstTheOther
import Theorems.Thm_APFSEO_The_crossing_is_an_exchange_and_two_single_turns_of_each_ring_every_part_of_a_run_is_itself_run_from_the_seat_with_an_empty_book_and_the_scores_are_as_before
import Definitions.Def_APFSEO_TheCrossingAsFiveOrdinaryHolds

set_option autoImplicit false

namespace RawRotation

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1FromTheTable APFSib.K1Experiments

open RingExperiment MobiusStudy TwoRingStudy Complex

/-- The common rotation can advance by any number of steps. -/
theorem co_rotate (o : PairState) (n : ℕ) :
    relative (cknock^[n] o) = relative o := reading_after_any_common_knocks o n

theorem relative_phase (o : PairState) :
    phases (relative o) 0 = phases o 1 * star (phases o 0) :=
  (read_against_one_more_ring_the_common_knock_changes_nothing o).2.1 0

/-- A relative phase is unchanged by the common rotation, even with
    an arbitrary word of interventions still to come. -/
theorem after_any_word (l : List (Hold 2)) (o : PairState) (n : ℕ) :
    relative (doneTo l (cknock^[n] o)) = relative (doneTo l o) := by
  have commute (h : Hold 2) (x : PairState) :
      h.act (cknock^[n] x) = cknock^[n] (h.act x) :=
    (Function.Commute.iterate_right (show Function.Commute h.act cknock from
      holds_respect_the_common_knock h) n) x
  induction l generalizing o with
  | nil => exact co_rotate o n
  | cons h l ih =>
    change relative (doneTo l (h.act (cknock^[n] o))) = relative (doneTo l (h.act o))
    rw [commute,ih]

private theorem by_bits (P : PairState → Prop)
    (step : ∀ a b c d : Bool, P (fun p => if p.1 = 0 then
      (if p.2 then b else a) else (if p.2 then d else c))) (o : PairState) : P o := by
  have e : o = (fun p => if p.1 = 0 then (if p.2 then o (0,true) else o (0,false))
    else (if p.2 then o (1,true) else o (1,false))) := by
    funext ⟨i,t⟩
    fin_cases i <;> cases t <;> rfl
  rw [e]
  apply step

theorem turn_relative (o : PairState) : relative (turn.act o) = cknock (relative o) := by
  apply by_bits (fun p => relative (turn.act p) = cknock (relative p)) _ o
  intro a b c d
  funext ⟨i,t⟩
  fin_cases i
  cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> rfl

theorem cross_relative (o : PairState) : relative (cross.act o) = mirror (relative o) := by
  apply by_bits (fun p => relative (cross.act p) = mirror (relative p)) _ o
  intro a b c d
  funext ⟨i,t⟩
  fin_cases i
  cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> rfl

/-- The two previously distinct reference pairs coincide when only
    their relative readings count. -/
theorem reference_collapse :
    relative same = agree ∧ relative (cknock same) = agree ∧
    relative TwoRingStudy.opposite = opposed ∧
    relative (cknock TwoRingStudy.opposite) = opposed := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext ⟨i,b⟩ <;> fin_cases i <;> cases b <;> rfl

private theorem unit (o : PairState) : phases o 0 * star (phases o 0) = 1 := by
  unfold phases
  cases o (0,false) <;> cases o (0,true) <;> simp [ph]

theorem unit_phase (o : PairState) : normSq (phases o 0) = 1 := by
  unfold phases
  cases o (0,false) <;> cases o (0,true) <;> simp [ph]

/-- The old complex vector is determined up to the first ring's unit phase. -/
theorem recover_up_to_phase (o : PairState) :
    readPair o = phases o 0 • representative (relative o) := by
  unfold representative readPair
  rw [relative_phase, ← map_smul]
  apply congrArg decode
  apply Prod.ext
  · simp [direct]
  · change phases o 1 = phases o 0 * (phases o 1 * star (phases o 0))
    rw [mul_left_comm,unit,mul_one]

theorem weights (o : PairState) :
    normSq (readPair o).1 = normSq (representative (relative o)).1 ∧
    normSq (readPair o).2 = normSq (representative (relative o)).2 := by
  rw [recover_up_to_phase]
  simp [unit_phase]

/-- A single phase-independent reader cannot recover the original absolute pair. -/
theorem cannot_recover_all :
    ¬ ∃ f : Rel → Ket, ∀ o : PairState, f (relative o) = readPair o := by
  rintro ⟨f,h⟩
  have e := (h same).symm.trans ((congrArg f (reference_collapse.1.trans
    reference_collapse.2.1.symm)).trans (h (cknock same)))
  have a := congrArg (fun v : Ket => v.1.re) e
  norm_num [readPair,decode,direct,phases,ph,same,cknock] at a

end RawRotation
