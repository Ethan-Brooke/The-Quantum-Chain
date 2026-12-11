/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFContract_the_composition_contract_with_factorization_and_B01_one_representative_is_one_object_its_clauses_are_independent_and_it_composes_with_the_ends_at_one_tally_and_one_number
title: The composition contract: with all-test factorization and B01, one representative is one object; its
 clauses are independent; and it composes with the ends at one tally and at one number
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; FOUNDATION_INPUTS is installed at 2026-12-08.1, and
 no declared form of an input is consumed here)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 21:32 Pacific: "lets do the occupant diff - thats
 approved. take piece 2 as proposed also". Piece 2 is the Auditor's target 2 (route assessment of 2026-12-08):
 a small reusable composition contract; "Compose with B01 only after those facts are supplied. Keep unspecified
 physical detail symbolic." Relayed through the author's word; not a ruling. Imported: the contract's
 definitions (this seat, same day); row 514 (statement 7, K3's end at a place with call 3 said of the number),
 and through it row 415 (statement 5, the families' end at one tally) and Sib's definitions of 1 December.
status: PROVED. No definition is added.
statement: in words.
 1. With all-test factorization and B01 on the original side, two objects of one representative are one object.
 2. Factorization and separation together: one representative exactly when one test profile (the operational
    quotient in small).
 3. Under B01, separation holds of every representation; with factorization as well, the representation is
    one to one.
 4. Under the contract, the representation carries every run of words; objects of one representative keep one
    representative under every run, and have one task and, for every word, one bill.
 5. Control: without factorization, the action correspondence, task, bill and B01 can hold, and two objects of
    one representative differ.
 6. Control: the action correspondence can fail alone.
 7. Control: the task, and the bill, can each fail alone.
 8. Control: without B01, separation can fail with factorization holding.
 9. Tests that read the representative family through its counts one and two ways at a time are all-test
    factorization through the family.
 10. The contract composes with the families' end at one tally: with B01 on the original side and its tests
     reading the representative family through its counts, two objects whose families hold one tally are one
     object. The proof runs through the end theorem itself, on the test profiles.
 11. The same with K3's end at a place, at one number, with call 3 said of the number (row 514, statement 7).
note: What it shows. The ends at one tally and at one number can be used of an original side once three things
 are shown of it: B01 for its own tests; each of its tests reading its representative family through the counts
 (with call 3's sign at the end at a place); and, for anything carried along words, the action correspondence and
 the preserved task and bill. Statements 5 to 8 show each clause can fail while the others hold. What it does
 not show. That any original occupant meets any clause: that is the Auditor's target 1, Sib's. That the
 original's tests are the ends' records (call 6) or that B01 read for records holds of them (call 7); both stay
 rulings. Nothing here is derived from FOUNDATION_INPUTS. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFContract_ARepresentationOfTheOriginalSideItsWordsTestsTaskAndBillAndTheClausesOfTheCompositionContract
import Theorems.Thm_APFPaper5_K3_call_2s_setting_is_a_theorem_of_the_number_the_other_way_on_a_ways_line_is_the_way_of_minus_its_number_so_K3s_end_at_a_place_holds_with_call_3_said_of_the_number
import Mathlib.Tactic.Choose

set_option autoImplicit false

namespace APFContract.Composition

open APFContract
open APFSib.UnitWays
open APFOne.FamilyOnTheRing
open APFPaper6.TurnRule3

variable {O W T τ β R : Type*}

/-- **1. With all-test factorization and B01 on the original side, two objects of one representative are one
object.** -/
theorem with_factorization_and_B01_two_objects_of_one_representative_are_one
    (S : Original O W T τ β) (Rp : Representation O W τ β R)
    (hf : AllTestFactorization S Rp) (hB : B01Original S) (o o' : O) (h : Rp.rep o = Rp.rep o') : o = o' := by
  apply hB
  funext t
  obtain ⟨f, hf⟩ := hf t
  simp only [Profile, hf, h]

/-- **2. Factorization and separation together: one representative exactly when one test profile.** This is the
operational quotient in small: the representation and the test profile tell the same objects apart. -/
theorem factorization_and_separation_say_one_representative_exactly_when_one_profile
    (S : Original O W T τ β) (Rp : Representation O W τ β R)
    (hf : AllTestFactorization S Rp) (hs : Separation S Rp) (o o' : O) :
    Rp.rep o = Rp.rep o' ↔ Profile S o = Profile S o' := by
  refine ⟨fun h => ?_, hs o o'⟩
  funext t
  obtain ⟨f, hf⟩ := hf t
  simp only [Profile, hf, h]

/-- **3. Under B01 separation holds of every representation; with factorization as well, the representation
tells objects apart.** -/
theorem under_B01_separation_holds_and_with_factorization_the_representation_is_one_to_one
    (S : Original O W T τ β) (Rp : Representation O W τ β R) (hB : B01Original S) :
    Separation S Rp ∧ (AllTestFactorization S Rp → Function.Injective Rp.rep) := by
  refine ⟨fun o o' h => by rw [hB o o' h], fun hf o o' h => ?_⟩
  exact with_factorization_and_B01_two_objects_of_one_representative_are_one S Rp hf hB o o' h

/-- **4. Under the contract, the representation carries every run of words, and objects of one representative
keep one representative under every run, and have one task and, for every word, one bill.** -/
theorem under_the_contract_runs_of_words_are_carried_and_one_representative_keeps_one_task_and_bill
    (S : Original O W T τ β) (Rp : Representation O W τ β R) (hc : Contract S Rp) :
    (∀ (ws : List W) (o : O), Rp.rep (ws.foldr S.act o) = ws.foldr Rp.actR (Rp.rep o)) ∧
    ∀ o o', Rp.rep o = Rp.rep o' →
      (∀ ws : List W, Rp.rep (ws.foldr S.act o) = Rp.rep (ws.foldr S.act o')) ∧
      S.task o = S.task o' ∧ ∀ w, S.bill w o = S.bill w o' := by
  obtain ⟨ha, -, ht, hb⟩ := hc
  have run : ∀ (ws : List W) (o : O), Rp.rep (ws.foldr S.act o) = ws.foldr Rp.actR (Rp.rep o) := by
    intro ws o
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.foldr_cons, List.foldr_cons, ha w, ih]
  refine ⟨run, fun o o' h => ⟨fun ws => by rw [run, run, h], by rw [ht o, ht o', h], fun w => by rw [hb w o, hb w o', h]⟩⟩

/-- **5. Control: without all-test factorization the rest can hold, B01 with it, and two objects of one
representative differ.** -/
theorem control_without_factorization_one_representative_need_not_be_one_object :
    ∃ (S : Original Bool Unit Unit Unit Unit) (Rp : Representation Bool Unit Unit Unit Unit),
      ActionCorrespondence S Rp ∧ TaskPreserved S Rp ∧ BillPreserved S Rp ∧ B01Original S ∧
      ¬ AllTestFactorization S Rp ∧ Rp.rep true = Rp.rep false := by
  refine ⟨⟨fun _ o => o, fun _ o => o, fun _ => (), fun _ _ => ()⟩,
    ⟨fun _ => (), fun _ r => r, fun _ => (), fun _ _ => ()⟩,
    fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, rfl⟩
  · intro o o' h
    simpa [Profile] using congrFun h ()
  · intro hf
    obtain ⟨f, hf⟩ := hf ()
    have h1 := hf true
    have h2 := hf false
    simp only at h1 h2
    rw [← h1] at h2
    exact Bool.noConfusion h2

/-- **6. Control: the action correspondence is a clause of its own.** Factorization, task, bill and B01 hold,
and the representation's action is not the original's. -/
theorem control_the_action_correspondence_can_fail_alone :
    ∃ (S : Original Bool Unit Unit Unit Unit) (Rp : Representation Bool Unit Unit Unit Bool),
      AllTestFactorization S Rp ∧ TaskPreserved S Rp ∧ BillPreserved S Rp ∧ B01Original S ∧
      ¬ ActionCorrespondence S Rp := by
  refine ⟨⟨fun _ o => o, fun _ o => o, fun _ => (), fun _ _ => ()⟩,
    ⟨fun o => o, fun _ r => !r, fun _ => (), fun _ _ => ()⟩,
    fun _ => ⟨fun r => r, fun _ => rfl⟩, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro o o' h
    simpa [Profile] using congrFun h ()
  · intro ha
    have := ha () true
    simp at this

/-- **7. Control: the task and the bill are clauses of their own.** -/
theorem control_the_task_and_the_bill_can_each_fail_alone :
    (∃ (S : Original Bool Unit Unit Bool Unit) (Rp : Representation Bool Unit Bool Unit Bool),
      ActionCorrespondence S Rp ∧ AllTestFactorization S Rp ∧ BillPreserved S Rp ∧ B01Original S ∧
      ¬ TaskPreserved S Rp) ∧
    (∃ (S : Original Bool Unit Unit Unit Bool) (Rp : Representation Bool Unit Unit Bool Bool),
      ActionCorrespondence S Rp ∧ AllTestFactorization S Rp ∧ TaskPreserved S Rp ∧ B01Original S ∧
      ¬ BillPreserved S Rp) := by
  refine ⟨⟨⟨fun _ o => o, fun _ o => o, fun o => o, fun _ _ => ()⟩,
      ⟨fun o => o, fun _ r => r, fun _ => false, fun _ _ => ()⟩,
      fun _ _ => rfl, fun _ => ⟨fun r => r, fun _ => rfl⟩, fun _ _ => rfl, ?_, ?_⟩,
    ⟨⟨fun _ o => o, fun _ o => o, fun _ => (), fun _ o => o⟩,
      ⟨fun o => o, fun _ r => r, fun _ => (), fun _ _ => false⟩,
      fun _ _ => rfl, fun _ => ⟨fun r => r, fun _ => rfl⟩, fun _ => rfl, ?_, ?_⟩⟩
  · intro o o' h
    simpa [Profile] using congrFun h ()
  · intro ht
    have := ht true
    simp at this
  · intro o o' h
    simpa [Profile] using congrFun h ()
  · intro hb
    have := hb () true
    simp at this

/-- **8. Control: without B01, separation is a clause of its own.** With no tests, factorization holds and two
objects of one profile have different representatives. -/
theorem control_without_B01_separation_can_fail_with_factorization :
    ∃ (S : Original Bool Unit Empty Unit Unit) (Rp : Representation Bool Unit Unit Unit Bool),
      AllTestFactorization S Rp ∧ ¬ Separation S Rp := by
  refine ⟨⟨fun _ o => o, fun t _ => t.elim, fun _ => (), fun _ _ => ()⟩,
    ⟨fun o => o, fun _ r => r, fun _ => (), fun _ _ => ()⟩, fun t => t.elim, ?_⟩
  intro hs
  have := hs true false (funext fun t => t.elim)
  simp at this

/-- **9. Tests that read the representative family through its counts one and two ways at a time are all-test
factorization through the family.** -/
theorem tests_through_the_counts_of_the_family_are_all_test_factorization
    (S : Original O W T τ β) (Rp : Representation O W τ β Family)
    (hc : ∀ t, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      ∀ o, S.test t o = g (countOne P m (Rp.rep o)) (countTwo P (Rp.rep o))) :
    AllTestFactorization S Rp := by
  intro t
  obtain ⟨P, m, g, hg⟩ := hc t
  exact ⟨fun fam => g (countOne P m fam) (countTwo P fam), hg⟩

/-- **10. The contract composes with the families' end at one tally.** Where the original side meets B01 and
each of its tests reads the representative family through its counts one and two ways at a time, two objects
whose families hold one tally are one object. The proof runs through the end theorem itself
(`APFOne.TheFamilyOnTheRing.so_where_a_familys_records_are_its_counts_by_B01_two_families_on_the_ring_of_one_tally_are_one`),
on the test profiles. -/
theorem the_contract_composes_with_the_families_end_at_one_tally
    (S : Original O W T τ β) (Rp : Representation O W τ β Family) (hB : B01Original S)
    (hc : ∀ t, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      ∀ o, S.test t o = g (countOne P m (Rp.rep o)) (countTwo P (Rp.rep o)))
    (o o' : O) (h : tallyOf (Rp.rep o) = tallyOf (Rp.rep o')) : o = o' := by
  choose P m g hg using hc
  have e := APFOne.TheFamilyOnTheRing.so_where_a_familys_records_are_its_counts_by_B01_two_families_on_the_ring_of_one_tally_are_one
    (fun fam => fun t => g t (countOne (P t) (m t) fam) (countTwo (P t) fam)) (fun t p => p t)
    (fun p p' hp => funext hp) (fun t => ⟨P t, m t, g t, fun _ => rfl⟩) (Rp.rep o) (Rp.rep o') h
  apply hB
  funext t
  simp only [Profile, hg]
  exact congrFun e t

/-- **11. The contract composes with K3's end at a place at one number,** with call 3 said of the number (row
514, statement 7). Where the original side meets B01 and each of its tests reads the representative family
through its counts by a table in which a way whose number is minus another's counts as minus it, in either
slot, two objects whose families have one number are one object. -/
theorem the_contract_composes_with_the_end_at_a_place_at_one_number
    (S : Original O W T τ β) (Rp : Representation O W τ β Family) (hB : B01Original S)
    (hc : ∀ t, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w u v : UWay, numU u = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ → P u v = -P w v) ∧
      (∀ w u v : UWay, numU u = ⟨-(numU w).r, -(numU w).x, -(numU w).y, -(numU w).z⟩ → P v u = -P v w) ∧
      ∀ o, S.test t o = g (countOne P m (Rp.rep o)) (countTwo P (Rp.rep o)))
    (o o' : O) (h : numT (tallyOf (Rp.rep o)) = numT (tallyOf (Rp.rep o'))) : o = o' := by
  choose P m g h1 h2 hg using hc
  have e := APFPaper5.K3.Call2SettingFromTheNumber.k3s_end_at_a_place_with_call_3_said_of_the_number
    (fun fam => fun t => g t (countOne (P t) (m t) fam) (countTwo (P t) fam)) (fun t p => p t)
    (fun p p' hp => funext hp) (fun t => ⟨P t, m t, g t, h1 t, h2 t, fun _ => rfl⟩) (Rp.rep o) (Rp.rep o') h
  apply hB
  funext t
  simp only [Profile, hg]
  exact congrFun e t

end APFContract.Composition
