/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFB06_joint_by_the_tie_in_small_worlds_one_joint_record_holds_two_places_alike_leaves_each_raw_and_is_the_one_cheapest_way_and_three_can_be_joint_with_no_pair_joint
title: In small supplied worlds: one joint record holds two places alike, leaves each raw with its two sides at a tie, and is the one cheapest set of records that holds them alike; two places each with its own record are not joint; two pair records close on a third relation; and three places can be joint by the tie with no pair of them joint
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-26 21:41 and 21:46 Pacific (see Def_APFB06_JointByTheTie). A
 direction. No ruling. RULING_jointness_stops_at_pairs_2026-11-14 (the author, 2026-11-14 20:48 HST:
 "Jointness stops at pairs - resides quadratic form need for quantum? Oh wow"). B06 in FOUNDATION_INPUTS
 2026-11-20.2 (epsilon for each record kept). B07b's form, BWUniqueMinimum (a unique minimum where there
 is no tie).
status: Every statement is about the SUPPLIED worlds of Def_APFB06_JointByTheTieWorldsOfTwoPlacesAndOfThree.
 Nothing is derived from the inputs. Statements 12 to 15 are against the author's position of 2026-11-14
 that jointness stops at pairs only if that position is read as a property of joint by the tie; it is
 his to say whether it is (call 23 of this seat's note of pass 224).
statement: in words.
 1. The joint record holds the two places alike.
 2. Under it each place is raw.
 3. The two places are wholly joint by the tie.
 4. Turning both places over keeps the joint record; turning one over does not.
 5. The joint record speaks of no one place alone.
 6. The tie: each way of giving place 0 a side is one record more, the two cost the same, and either
    gives place 1 the same side with no further record.
 7. The joint record alone is the one cheapest set of records that holds the two alike: any set that
    holds them alike keeps at least one record, and one that keeps one keeps exactly the joint record.
 8. Two places each with a record of its own side are not joint by the tie.
 9. Three places by pairs: each place is raw, and the first and third are held alike though no kept
    record speaks of both.
 10. Three places by pairs are joint by the tie, the group's reading being whether the first and third
     differ.
 11. Three places by parity: each place is raw.
 12. Three places by parity: no pair of them has its difference held.
 13. Three places by parity: whether they differ an odd number of times is held.
 14. Three places by parity are wholly joint by the tie.
 15. No set of records, each speaking only of a proper part of the three, holds their parity while
     leaving every proper part fully open.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFB06_JointByTheTieWorldsOfTwoPlacesAndOfThree
import Theorems.Thm_APFB06_joint_by_the_tie_a_raw_member_leaves_a_tie_a_relation_held_with_every_part_open_needs_a_record_of_the_whole_and_held_differences_close
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open APFPaper1.RecordOccupant

namespace APFB06.ByTheTie.TwoPlaces

theorem mem_allowed_Kjoint (x : X) : x ∈ allowed allows Kjoint ↔ x 0 = x 1 := by
  constructor
  · intro h
    exact h none (Finset.mem_singleton_self _)
  · intro h r hr
    rw [Finset.mem_singleton.mp hr]
    exact h

/-- 1. The joint record holds the two places alike. -/
theorem the_joint_record_holds_the_two_places_alike :
    ReadingHeld allows Kjoint (differ reads 0 1) false := by
  refine ⟨⟨fun _ => true, (mem_allowed_Kjoint _).2 rfl⟩, fun x hx => ?_⟩
  have h := (mem_allowed_Kjoint x).1 hx
  show xor (x 0) (x 1) = false
  rw [h, Bool.xor_self]

/-- 2. Under it each place is raw. -/
theorem each_place_is_raw_under_the_joint_record (i : Fin 2) : NoSide reads allows Kjoint i :=
  ⟨⟨fun _ => true, (mem_allowed_Kjoint _).2 rfl, rfl⟩,
    ⟨fun _ => false, (mem_allowed_Kjoint _).2 rfl, rfl⟩⟩

/-- 3. The two places are wholly joint by the tie. -/
theorem the_two_places_are_wholly_joint_by_the_tie :
    WhollyJointByTheTie reads allows Kjoint Finset.univ (differ reads 0 1) := by
  refine ⟨⟨fun x y h => ?_, ⟨fun _ => true, fun i => decide (i = 0), by decide⟩,
    ⟨false, the_joint_record_holds_the_two_places_alike⟩,
    fun d _ => each_place_is_raw_under_the_joint_record d⟩, fun F hF f => ?_⟩
  · show xor (reads 0 x) (reads 1 x) = xor (reads 0 y) (reads 1 y)
    rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)]
  · obtain ⟨m, -, hm⟩ := Finset.exists_of_ssubset hF
    fin_cases m
    · refine ⟨fun _ => f 1, (mem_allowed_Kjoint _).2 rfl, fun e he => ?_⟩
      fin_cases e
      · exact absurd he hm
      · rfl
    · refine ⟨fun _ => f 0, (mem_allowed_Kjoint _).2 rfl, fun e he => ?_⟩
      fin_cases e
      · rfl
      · exact absurd he hm

/-- 4. Turning both places over keeps the joint record; turning one over does not. -/
theorem turning_both_over_keeps_the_joint_record_and_turning_one_over_does_not :
    (∀ x ∈ allowed allows Kjoint, turnOver x ∈ allowed allows Kjoint) ∧
      (∀ (i : Fin 2) (x : X), reads i (turnOver x) = !reads i x) ∧
      ∀ i : Fin 2, ∃ x ∈ allowed allows Kjoint, turnOne i x ∉ allowed allows Kjoint := by
  refine ⟨fun x hx => ?_, fun _ _ => rfl, fun i => ⟨fun _ => true, (mem_allowed_Kjoint _).2 rfl, ?_⟩⟩
  · rw [mem_allowed_Kjoint] at hx ⊢
    show (!x 0) = !x 1
    rw [hx]
  · rw [mem_allowed_Kjoint]
    fin_cases i <;> decide

/-- 5. The joint record speaks of no one place alone. -/
theorem the_joint_record_speaks_of_no_one_place_alone (i : Fin 2) :
    ¬ SpeaksOnlyOf reads allows Kjoint {i} := by
  intro h
  have hsp := h none (Finset.mem_singleton_self _) (fun _ => true) (turnOne (i + 1) fun _ => true)
  fin_cases i
  · have := hsp (fun e he => by rw [Finset.mem_singleton.mp he]; rfl) rfl
    simp [allows, turnOne] at this
  · have := hsp (fun e he => by rw [Finset.mem_singleton.mp he]; rfl) rfl
    simp [allows, turnOne] at this

theorem pin_pins (i : Fin 2) (b : Bool) : Pins reads allows i (pin i b) b := fun _ => Iff.rfl

/-- 6. The tie: each way of giving place 0 a side is one record more, the two cost the same, and either
gives place 1 the same side with no further record. -/
theorem the_two_ways_of_giving_a_place_a_side_tie_and_either_gives_the_other_place_its_side
    (ε : ℝ) (hε : 0 < ε) :
    (insert (pin 0 true) Kjoint).card = 2 ∧ (insert (pin 0 false) Kjoint).card = 2 ∧
      ε * ((insert (pin 0 true) Kjoint).card : ℝ) = ε * ((insert (pin 0 false) Kjoint).card : ℝ) ∧
      ε * (Kjoint.card : ℝ) < ε * ((insert (pin 0 true) Kjoint).card : ℝ) ∧
      ∀ b : Bool, HasSide reads allows (insert (pin 0 b) Kjoint) 1 b := by
  obtain ⟨-, -, ct, cf, heq, hlt⟩ :=
    a_raw_member_leaves_two_ways_of_giving_it_a_side_at_one_record_more_each reads allows Kjoint 0
      (pin 0) (pin_pins 0) (each_place_is_raw_under_the_joint_record 0) ε hε
  have h1 : Kjoint.card = 1 := rfl
  refine ⟨by rw [ct, h1], by rw [cf, h1], heq, hlt, fun b => ⟨⟨fun _ => b, ?_⟩, fun x hx => ?_⟩⟩
  · rw [mem_allowed_insert, mem_allowed_Kjoint]
    exact ⟨rfl, rfl⟩
  · rw [mem_allowed_insert, mem_allowed_Kjoint] at hx
    show x 1 = b
    rw [← hx.2]
    exact hx.1

/-- 7. The joint record alone is the one cheapest set of records that holds the two alike. -/
theorem the_joint_record_alone_is_the_one_cheapest_set_of_records_that_holds_the_two_alike
    (K : Finset Rec) (h : ReadingHeld allows K (differ reads 0 1) false) :
    1 ≤ K.card ∧ (K.card = 1 → K = Kjoint) := by
  have hne : K.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := h.2 (fun i => decide (i = 0)) (fun r hr => absurd hr (Finset.notMem_empty r))
    exact absurd this (by decide)
  refine ⟨Finset.card_pos.mpr hne, fun h1 => ?_⟩
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h1
  rcases r with _ | ⟨i, b⟩
  · rfl
  · exfalso
    have key := h.2 (fun j => if j = i then b else !b) (fun r hr => by
      rw [Finset.mem_singleton.mp hr]
      show (if i = i then b else !b) = b
      rw [if_pos rfl])
    revert key
    fin_cases i <;> cases b <;> decide

/-- 8. Two places each with a record of its own side are not joint by the tie. -/
theorem two_places_each_with_a_record_of_its_own_side_are_not_joint_by_the_tie (b0 b1 : Bool) :
    ¬ JointByTheTie reads allows (Kapart b0 b1) Finset.univ (differ reads 0 1) := by
  have hmem : ∀ x : X, x ∈ allowed allows (Kapart b0 b1) ↔ x 0 = b0 ∧ x 1 = b1 := by
    intro x
    constructor
    · intro h
      exact ⟨h (some (0, b0)) (by simp [Kapart]), h (some (1, b1)) (by simp [Kapart])⟩
    · rintro ⟨h0, h1⟩ r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact h0
      · rw [Finset.mem_singleton.mp hr]
        exact h1
  have hz : (fun j : Fin 2 => if j = 0 then b0 else b1) ∈ allowed allows (Kapart b0 b1) :=
    (hmem _).2 ⟨rfl, rfl⟩
  refine a_group_whose_members_each_have_a_side_is_not_joint_by_the_tie reads allows (Kapart b0 b1)
    Finset.univ _ (fun j => if j = 0 then b0 else b1) (fun d _ => ⟨⟨_, hz⟩, fun x hx => ?_⟩)
    Finset.univ_nonempty
  obtain ⟨h0, h1⟩ := (hmem x).1 hx
  fin_cases d
  · exact h0
  · exact h1

end APFB06.ByTheTie.TwoPlaces

namespace APFB06.ByTheTie.ThreePlaces

theorem mem_allowed_KP (x : X3) : x ∈ allowed allowsP KP ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  constructor
  · intro h
    exact ⟨h true (by simp [KP]), h false (by simp [KP])⟩
  · rintro ⟨h01, h12⟩ r _
    cases r
    · exact h12
    · exact h01

/-- 9. Three places by pairs: each place is raw, and the first and third are held alike though no kept
record speaks of both. -/
theorem by_pairs_each_place_is_raw_and_the_first_and_third_are_held_alike :
    (∀ i : Fin 3, NoSide reads3 allowsP KP i) ∧
      ReadingHeld allowsP KP (differ reads3 0 2) false ∧
      ∀ r ∈ KP, ¬ ∀ x y : X3, (x 0 = y 0 ∧ x 2 = y 2) → allowsP r x → allowsP r y := by
  have ht : (fun _ => true) ∈ allowed allowsP KP := (mem_allowed_KP _).2 ⟨rfl, rfl⟩
  have hf : (fun _ => false) ∈ allowed allowsP KP := (mem_allowed_KP _).2 ⟨rfl, rfl⟩
  have h01 : ReadingHeld allowsP KP (differ reads3 0 1) false :=
    ⟨⟨_, ht⟩, fun x hx => by
      have := ((mem_allowed_KP x).1 hx).1
      show xor (x 0) (x 1) = false
      rw [this, Bool.xor_self]⟩
  have h12 : ReadingHeld allowsP KP (differ reads3 1 2) false :=
    ⟨⟨_, ht⟩, fun x hx => by
      have := ((mem_allowed_KP x).1 hx).2
      show xor (x 1) (x 2) = false
      rw [this, Bool.xor_self]⟩
  refine ⟨fun i => ⟨⟨_, ht, rfl⟩, ⟨_, hf, rfl⟩⟩, held_differences_close reads3 allowsP KP 0 1 2 false false
    h01 h12, fun r _ h => ?_⟩
  cases r
  · have := h (fun _ => true) ![true, false, true] ⟨rfl, rfl⟩ rfl
    simp [allowsP] at this
  · have := h (fun _ => true) ![true, false, true] ⟨rfl, rfl⟩ rfl
    simp [allowsP] at this

/-- 10. Three places by pairs are joint by the tie, the group's reading being whether the first and
third differ. -/
theorem by_pairs_the_three_are_joint_by_the_tie :
    JointByTheTie reads3 allowsP KP Finset.univ (differ reads3 0 2) := by
  obtain ⟨hraw, hheld, -⟩ := by_pairs_each_place_is_raw_and_the_first_and_third_are_held_alike
  refine ⟨fun x y h => ?_, ⟨fun _ => true, ![true, true, false], by decide⟩, ⟨false, hheld⟩,
    fun d _ => hraw d⟩
  show xor (reads3 0 x) (reads3 2 x) = xor (reads3 0 y) (reads3 2 y)
  rw [h 0 (Finset.mem_univ _), h 2 (Finset.mem_univ _)]

theorem mem_allowed_KQ (x : X3) : x ∈ allowed allowsQ KQ ↔ parity3 x = false := by
  constructor
  · intro h
    exact h () (Finset.mem_singleton_self _)
  · intro h r _
    exact h

/-- 11. Three places by parity: each place is raw. -/
theorem by_parity_each_place_is_raw (i : Fin 3) : NoSide reads3 allowsQ KQ i := by
  refine ⟨⟨fun j => decide (j ≠ i + 1), ?_, ?_⟩, ⟨fun _ => false, (mem_allowed_KQ _).2 rfl, rfl⟩⟩
  · rw [mem_allowed_KQ]
    fin_cases i <;> decide
  · fin_cases i <;> decide

/-- 12. Three places by parity: no pair of them has its difference held. -/
theorem by_parity_no_pair_has_its_difference_held (i j : Fin 3) (hij : i ≠ j) :
    ¬ ∃ b, ReadingHeld allowsQ KQ (differ reads3 i j) b := by
  rintro ⟨b, -, hb⟩
  have h0 := hb (fun _ => false) ((mem_allowed_KQ _).2 rfl)
  have h1 := hb (fun k => decide (k ≠ j)) ((mem_allowed_KQ _).2 (by
    fin_cases j <;> decide))
  have e1 : differ reads3 i j (fun k => decide (k ≠ j)) = true := by simp [differ, reads3, hij]
  have e0 : differ reads3 i j (fun _ => false) = false := rfl
  rw [e1] at h1
  rw [e0] at h0
  rw [← h0] at h1
  exact Bool.noConfusion h1

/-- 13. Three places by parity: whether they differ an odd number of times is held. -/
theorem by_parity_the_parity_of_the_three_is_held : ReadingHeld allowsQ KQ parity3 false :=
  ⟨⟨fun _ => false, (mem_allowed_KQ _).2 rfl⟩, fun x hx => (mem_allowed_KQ x).1 hx⟩

/-- 14. Three places by parity are wholly joint by the tie. -/
theorem by_parity_the_three_are_wholly_joint_by_the_tie :
    WhollyJointByTheTie reads3 allowsQ KQ Finset.univ parity3 := by
  refine ⟨⟨fun x y h => ?_, ⟨fun _ => false, ![true, false, false], by decide⟩,
    ⟨false, by_parity_the_parity_of_the_three_is_held⟩, fun d _ => by_parity_each_place_is_raw d⟩,
    fun F hF f => ?_⟩
  · show xor (xor (reads3 0 x) (reads3 1 x)) (reads3 2 x) =
      xor (xor (reads3 0 y) (reads3 1 y)) (reads3 2 y)
    rw [h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _), h 2 (Finset.mem_univ _)]
  · obtain ⟨m, -, hm⟩ := Finset.exists_of_ssubset hF
    fin_cases m
    · refine ⟨![xor (f 1) (f 2), f 1, f 2], (mem_allowed_KQ _).2 ?_, fun e he => ?_⟩
      · show xor (xor (xor (f 1) (f 2)) (f 1)) (f 2) = false
        cases f 1 <;> cases f 2 <;> rfl
      · fin_cases e
        · exact absurd he hm
        · rfl
        · rfl
    · refine ⟨![f 0, xor (f 0) (f 2), f 2], (mem_allowed_KQ _).2 ?_, fun e he => ?_⟩
      · show xor (xor (f 0) (xor (f 0) (f 2))) (f 2) = false
        cases f 0 <;> cases f 2 <;> rfl
      · fin_cases e
        · rfl
        · exact absurd he hm
        · rfl
    · refine ⟨![f 0, f 1, xor (f 0) (f 1)], (mem_allowed_KQ _).2 ?_, fun e he => ?_⟩
      · show xor (xor (f 0) (f 1)) (xor (f 0) (f 1)) = false
        rw [Bool.xor_self]
      · fin_cases e
        · rfl
        · rfl
        · exact absurd he hm

/-- 15. No set of records, each speaking only of a proper part of the three, holds their parity while
leaving every proper part fully open. -/
theorem no_records_each_of_a_proper_part_hold_the_parity_of_three_with_every_proper_part_open
    {R : Type*} (allows' : R → X3 → Prop) (K : Finset R)
    (hparts : ∀ r ∈ K, ∃ F : Finset (Fin 3), F ⊂ Finset.univ ∧ SpeaksOnlyOf reads3 allows' {r} F) :
    ¬ ((∃ b, ReadingHeld allows' K parity3 b) ∧
        ∀ F : Finset (Fin 3), F ⊂ Finset.univ → AllSidesOpen reads3 allows' K F) := by
  rintro ⟨hheld, hopen⟩
  exact a_held_reading_of_a_group_with_every_proper_part_open_needs_a_record_of_the_whole_group reads3
    allows' K Finset.univ parity3 (fun f => ⟨f, fun _ _ => rfl⟩)
    (by_parity_the_three_are_wholly_joint_by_the_tie.1.1)
    (by_parity_the_three_are_wholly_joint_by_the_tie.1.2.1) hheld hopen hparts

end APFB06.ByTheTie.ThreePlaces
