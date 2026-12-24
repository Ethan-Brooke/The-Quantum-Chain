/-
name: APFVoid_With_the_two_gates_of_096_drawn_as_readings_of_one_ring_an_opposite_pair_and_nothing_are_one_form_by_the_comparison_of_merged_families_and_the_raw_rows_are_not
title: With the two gates of 096 drawn as readings of one ring an opposite pair and nothing are one form by the comparison of merged families, and the raw rows are not
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 opposite, openSide, unequal, balanced, form, byCancellation, withReference, erase, zero, flip.
note: That the reference must go by the merged form is not derived, and oriented multiplicity is not taken of any record. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoGateOutputsOfAPhaseOn096AsAReadingOfOneRing
import Theorems.Thm_APFBuilder_With_each_mark_by_a_side_of_its_own_and_sides_unnamed_two_families_are_one_form_exactly_when_all_questions_are_paid_alike_so_one_drawing_one_number_and_the_grid_follow
import Theorems.Thm_APFVoid_One_comparison_of_nothing_with_a_turned_pair_at_four_epsilon_settles_that_a_vacancy_advances_once_and_then_families_of_one_signed_count_have_the_same_futures_on_096
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_on_096_is_what_each_question_that_may_be_asked_is_paid_and_at_four_epsilon_the_unreduced_histories_tell_the_size_of_a_family_as_well
import Definitions.Def_APFBuilder_ARowWithEachThingBesideASideOfItsOwnWhenItIsItsOwnReverseAndTwoFamiliesAsOneForm
import Definitions.Def_APFVoid_AnOrderOfTriesThatFitsTwoFamiliesAndAnAdvanceByWhichOneSignedCountIsOneFuture

set_option autoImplicit false

noncomputable section

namespace Astra.Draw054

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open APFBuilder.FamiliesAsForms LawsOfForm

open Width053 (ref sig ends)

open Exchange053 (word)

open Line096 (Try)

open Test053 (fits)

open LevelTrial096 (portsOf)

theorem opposite (p : Phase) : gates (p+2) = fun i => !gates p i := by
  funext i
  obtain ⟨j,b⟩ := i
  fin_cases p <;> cases b <;> rfl

theorem openSide (p : Phase) (q : Equiv.Perm ℕ) :
    eval (fun _ => true) (subst (fun k => .var (q k)) (raw [p,p+2]))=true ∧
    eval (fun _ => true) (raw [])=false := by
  rw [LawsOfForm.Proof.eval_subst]
  change eval (fun _ => true) (raw [p,p+2]) = true ∧ _
  fin_cases p <;> exact ⟨rfl,rfl⟩

theorem unequal (p : Phase) (q : Equiv.Perm ℕ) :
    ¬ LawsOfForm.Algebra (subst (fun k => .var (q k)) (raw [p,p+2])) (raw []) := by
  intro h
  have e := LawsOfForm.Proof.sound h (fun _ => true)
  rw [(openSide p q).1,(openSide p q).2] at e
  contradiction

theorem balanced (p : Phase) :
    ItsOwnReverse (oneWithTheOtherTurnedOver (draw [p,p+2]) (draw [])) := by
  change ItsOwnReverse (laidOut (draw [p,p+2]))
  apply (its_own_reverse_exactly_when _ (laid_out_is_shut _)).mpr
  fin_cases p <;> decide +kernel

variable {n : ℕ} (T : Outs n → List (Hold n))

theorem form (P Q : List (Outs n)) :
    OneForm T P Q ↔ follows 1 T P=follows 1 T Q := by
  rw [funext_iff]
  exact one_form_exactly_when_every_question_is_paid_alike 1 one_ne_zero T P Q

theorem byCancellation (P Q : List (Outs n)) :
    OneForm T P Q ↔ ∀ x t, ReturnPass096.blank (Lone096.done (t++Ask050.run T P x)) ↔
        ReturnPass096.blank (Lone096.done (t++Ask050.run T Q x)) :=
  (form T P Q).trans (Link050.every 1 T one_pos P Q)

theorem withReference (hn : 0<n) (P Q : List (Outs n)) :
    (∀ x, Divide047.atEnd (Ask050.run T P x)=Divide047.atEnd (Ask050.run T Q x)) ↔
      OneForm T P Q ∧ P.length=Q.length := by
  rw [form,Link050.full 1 T one_pos hn]

theorem erase (hT : ∀ o, Tests (T o) o) (A B : List (Outs n)) (o : Outs n) :
    OneForm T (A ++ o :: (fun i => !o i) :: B) (A ++ B) :=
  (form T _ _).mpr (Link050.remove 1 T hT A B o)

theorem zero (Uo : Outs 1 → List (Hold 1)) (hU : ∀ o, Tests (Uo o) o) (p : Phase) :
    OneForm Uo (draw [p,p+2]) (draw []) := by
  change OneForm Uo [gates p, gates (p+2)] []
  rw [opposite]
  exact erase Uo hU [] [] (gates p)

/-- Both ends are reversed in a Builder question. -/
theorem flip (hT : ∀ o, Tests (T o) o) (o : Outs n) :
    OneForm T [o] [fun i => !o i] := by
  apply (one_form_exactly_when_every_question_is_paid_alike 1 one_ne_zero T _ _).mpr
  intro x
  rw [paidAt_eq 1 T hT,paidAt_eq 1 T hT,endsAfter_num,endsAfter_num]
  simp [famNum,the_reverse_reads_minus,twoEnded,Matrix.mulVec_neg]

end Astra.Draw054
