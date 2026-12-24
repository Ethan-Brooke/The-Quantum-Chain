/-
name: APFBuilder_A_merged_familys_place_on_the_carrier_is_its_form_beside_every_other_family_with_no_score_in_it_and_two_ways_that_cancel_leave_nothing_however_many_there_were
title: A merged familys place on the carrier is its form beside every other family with no score in it, and two ways that cancel leave nothing however many there were
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, what a merged family is on the carrier, said in forms (Closet builder/673), 23 December 2026. Research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 a_family_on_the_carrier_is_its_form, the_form_keeps_the_counts, of_one_raw_state, two_ways_that_cancel_leave_nothing, the_score_goes_by_the_form, K2_with_its_carrier_in_forms.
note: The comparison of merged families is the convention of record 272. Nothing is said of what a physical merger must forget. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TwoFamiliesThatAreOneFormBesideEveryOtherFamily

set_option autoImplicit false

namespace APFBuilder.FamilyHalf

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K1FromTheTable APFBuilder.K1Closed APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm Matrix

open APFBuilder.RawCarrier APFBuilder.FamiliesAsForms

variable {n : ℕ}

variable (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include he in
/-- **1. A family's place on the carrier is its form:** neither tells more than the other. -/
theorem a_family_on_the_carrier_is_its_form (P P' : List (Outs n)) : carried e T P = carried e T P' ↔ OneFormBesideEvery T P P' :=
  (one_on_the_carrier e T P P').trans (forall_congr' fun E => forall_congr' fun S => (its_own_reverse_exactly_when_paid_alike e he.ne' (endsOf T E S P) (endsOf T E S P')).symm)

include hT in
/-- **2. The form keeps the signed counts and no more.** No price is in this. -/
theorem the_form_keeps_the_counts (P P' : List (Outs n)) : OneFormBesideEvery T P P' ↔ ∀ i, oriented P i = oriented P' i :=
  (a_family_on_the_carrier_is_its_form 1 one_pos T P P').symm.trans (the_carrier_keeps_the_counts 1 one_pos T hT P P')

include hT in
/-- **3. Of one raw state it is record 270's form.** -/
theorem of_one_raw_state (m : Made) (x y : Raw m n) : OneFormBesideEvery T [rawReading m n x] [rawReading m n y] ↔ rawForm m n x = rawForm m n y :=
  (a_family_on_the_carrier_is_its_form 1 one_pos T _ _).symm.trans (one_raw_state_on_the_carrier 1 one_pos T hT m x y)

include hT in
/-- **4. Two ways that cancel leave nothing, and nothing tells how many there were** (record 273), said of forms: a family with a member and its reverse put in is one form with the family without them,
however many times it is done. -/
theorem two_ways_that_cancel_leave_nothing (P : List (Outs n)) (o : Outs n) (k : ℕ) :
    OneFormBesideEvery T (P ++ (List.replicate k [o, fun p => !o p]).flatten) P := by
  refine (the_form_keeps_the_counts T hT _ _).2 fun i => ?_
  induction k with
  | zero => simp
  | succ k ih =>
      have add : ∀ A B : List (Outs n), oriented (A ++ B) i = oriented A i + oriented B i := fun A B => by simp [oriented]
      rw [List.replicate_succ, List.flatten_cons, add, add]
      rw [add] at ih
      have z : oriented [o, fun p => !o p] i = 0 := by cases h : o i <;> simp [oriented, h]
      rw [z]; linarith

include he in
/-- **5. The score goes by the form.** If two families are one form, every completed score of them is alike; and if every completed score is alike, they are one form. -/
theorem the_score_goes_by_the_form (P P' : List (Outs n)) :
    OneFormBesideEvery T P P' ↔ ∀ (E : List (Outs n)) (S : List (List (RMove n))), runScore e T E S P = runScore e T E S P' :=
  (a_family_on_the_carrier_is_its_form e he T P P').symm.trans (one_on_the_carrier e T P P')

section

variable [ru : AfterARecord] (m : Made) (q : NNReal) (C : ℕ → NNReal) (hC : ∀ g, q * (2 * g : ℕ) ≤ C g)

include hC hT in
/-- **K2 with its carrier said of families in forms:** a family's place on the carrier is its form, of one raw state it is the raw form, and then K2 with its carrier as on the tree. -/
theorem K2_with_its_carrier_in_forms (hq : 0 < q) (hn : 2 ≤ n) :
    ((∀ P P' : List (Outs n), carried (q : ℝ) T P = carried (q : ℝ) T P' ↔ OneFormBesideEvery T P P') ∧
      ∀ x y : Raw m n, OneFormBesideEvery T [rawReading m n x] [rawReading m n y] ↔ rawForm m n x = rawForm m n y) ∧
    type_of% (K2_with_its_carrier T hT m q C hC hq hn) :=
  ⟨⟨a_family_on_the_carrier_is_its_form _ (by exact_mod_cast hq) T, of_one_raw_state T hT m⟩, K2_with_its_carrier T hT m q C hC hq hn⟩

end

end APFBuilder.FamilyHalf
