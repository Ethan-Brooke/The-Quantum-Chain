/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_a_map_of_a_ways_field_that_adds_leaves_what_is_held_drawn_at_its_place_on_its_side_is_the_same_done_twice_and_leaves_something_where_its_side_is_open_is_the_making
title: E-B3, row 8, on named conditions: a map of one way's field that adds, after which what is held is drawn at its place on its side, that done twice is done once, and that leaves something wherever its side is open at its place, is the world's making there; each condition is needed, and the making loses the weight of what is not on its side
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 06:09 Pacific: "E-B3: row 8, the makings, derived from B06's
 record sentence on named conditions. The builder types it, and Sib checks the law-of-calling lead against T5."
 FOUNDATION_INPUTS 2026-11-20.2, B06: "To draw a distinction is to keep its record: each distinction has one
 record, the same in every protocol, and a protocol draws the distinction exactly when it keeps that record."
 The bridge of 2026-11-25: a kept record is a mark that stays drawn. The author's ruling of 2026-11-20 13:28 HST:
 straight after a side is gained, the other side of that mark cannot be gained (typed in pass 111 at one place:
 what is held is then wholly on the heading gained). The grid world's making (makeAt), which runs where its side
 is open (SideOpen). This seat's tee-up of 05:57, section 5. Sib's MSG_134 (06:19): calling gives the "twice is
 once" half, on the reading that a making draws its record's mark beside the state.
status: Theorems about the SUPPLIED world of record. The four conditions are NAMED, read as follows, and none is
 derived here from the inputs:
 (1) ADDS. A condition, as in pass 167.
 (2) DRAWN AT ITS PLACE ON ITS SIDE. After the map, what is held is at its place and wholly on its side. Read from
     B06's record sentence with the bridge (a making draws the distinction, and a drawn mark stays drawn), the
     ruling of 13:28 (wholly on the heading gained), and the world's reading that a making leaves the way at its
     place.
 (3) TWICE IS ONCE. The lead: the basement's law of calling, read through the bridge (Sib's T5 checks it).
 (4) LEAVES SOMETHING WHERE ITS SIDE IS OPEN. The world's reading that a making runs where its side is open there,
     and that after it the side is held.
statement: in words.
 1. Four facts of the making: it adds; done twice it is done once; it is drawn at its place on its side; and it is
    nought exactly where its side is not open at its place.
 2. THE THEOREM. Any map of a way's field that meets conditions (1) to (4) at a place and a side is the making
    there, at every field.
 3. The making meets the four conditions.
 4. Each condition is needed: the identity meets all but (2); twice the making meets all but (3); the map to nought
    meets all but (4); and a map that is the identity on drawn fields and twice the making elsewhere meets all but
    (1). None of these is the making.
 5. The making sends a field that is not nought to nought, so it does not keep the weight.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here says that B06
 forces the conditions: they are named, and conditions (2) to (4) are readings. The theorem fixes the making's
 scale on the side it keeps to one; it says nothing of the ticks. Nothing here says a weight, a state, a share
 or a ratio is a probability.
-/
import Definitions.Def_APFOne_AWordsActionAtAPlaceTheWordThenAMakingThereAndTwoWordsFromTheOrigin
import Definitions.Def_APFPaper6_AWaysNumberAsAMemberOfARing
import Definitions.Def_APFPaper6_MarkAndMaking

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

namespace APFOne.MakingDerived

/-! ## 1. Four facts of the making -/

theorem the_zero_number_has_nought_parts : (0 : Num4) = ⟨0, 0, 0, 0⟩ := rfl

theorem a_part_of_a_sum_is_the_sum_of_the_parts (s : Bool) (a b : Num4) :
    partOn s (a + b) = partOn s a + partOn s b := by
  cases s <;> rfl

theorem a_part_of_a_part_is_the_part (s : Bool) (a : Num4) : partOn s (partOn s a) = partOn s a := by
  cases s <;> rfl

theorem the_part_of_nought_is_nought (s : Bool) : partOn s 0 = 0 := by
  cases s <;> rfl

theorem a_part_is_nought_where_its_side_is_not_open (s : Bool) (a : Num4) (h : ¬ SideOpen s a) :
    partOn s a = 0 := by
  cases s <;> simp only [SideOpen, not_or, not_not] at h <;> obtain ⟨h1, h2⟩ := h <;>
    simp only [partOn, h1, h2] <;> rfl

theorem a_part_is_not_nought_where_its_side_is_open (s : Bool) (a : Num4) (h : SideOpen s a) :
    partOn s a ≠ 0 := by
  intro h0
  cases s <;> simp only [SideOpen] at h <;> simp only [partOn] at h0 <;>
    rw [the_zero_number_has_nought_parts] at h0 <;> injection h0 with e1 e2 e3 e4 <;> omega

theorem only_at_a_place_of_nought_is_nought (q : V3) : onlyAt q (0 : Num4) = 0 := by
  funext p
  simp only [onlyAt]
  split_ifs <;> rfl

theorem only_at_a_place_of_a_sum (q : V3) (a b : Num4) : onlyAt q (a + b) = onlyAt q a + onlyAt q b := by
  funext p
  simp only [onlyAt, Pi.add_apply]
  split_ifs
  · rfl
  · rfl

theorem only_at_a_place_read_there (q : V3) (a : Num4) : onlyAt q a q = a := by
  simp [onlyAt]

theorem the_making_adds (q : V3) (s : Bool) (ψ φ : V3 → Num4) :
    APFOne.AtAPlace.makeAt q s (ψ + φ) = APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s φ := by
  simp only [APFOne.AtAPlace.makeAt, Pi.add_apply, a_part_of_a_sum_is_the_sum_of_the_parts,
    only_at_a_place_of_a_sum]

theorem the_making_done_twice_is_done_once (q : V3) (s : Bool) (ψ : V3 → Num4) :
    APFOne.AtAPlace.makeAt q s (APFOne.AtAPlace.makeAt q s ψ) = APFOne.AtAPlace.makeAt q s ψ := by
  simp only [APFOne.AtAPlace.makeAt, only_at_a_place_read_there, a_part_of_a_part_is_the_part]

theorem the_making_is_nought_where_its_side_is_not_open (q : V3) (s : Bool) (ψ : V3 → Num4)
    (h : ¬ SideOpen s (ψ q)) : APFOne.AtAPlace.makeAt q s ψ = 0 := by
  simp only [APFOne.AtAPlace.makeAt, a_part_is_nought_where_its_side_is_not_open s _ h,
    only_at_a_place_of_nought_is_nought]

theorem the_making_is_not_nought_where_its_side_is_open (q : V3) (s : Bool) (ψ : V3 → Num4)
    (h : SideOpen s (ψ q)) : APFOne.AtAPlace.makeAt q s ψ ≠ 0 := by
  intro h0
  have h1 := congrFun h0 q
  simp only [APFOne.AtAPlace.makeAt, only_at_a_place_read_there, Pi.zero_apply] at h1
  exact a_part_is_not_nought_where_its_side_is_open s _ h h1

theorem where_the_making_is_not_nought_its_side_is_open (q : V3) (s : Bool) (ψ : V3 → Num4)
    (h : APFOne.AtAPlace.makeAt q s ψ ≠ 0) : SideOpen s (ψ q) := by
  by_contra hn
  exact h (the_making_is_nought_where_its_side_is_not_open q s ψ hn)

/-! ## 2. The theorem -/

theorem a_map_that_meets_the_four_conditions_is_the_making (q : V3) (s : Bool)
    (M : (V3 → Num4) → (V3 → Num4))
    (hadd : ∀ ψ φ, M (ψ + φ) = M ψ + M φ)
    (hdrawn : ∀ ψ, APFOne.AtAPlace.makeAt q s (M ψ) = M ψ)
    (honce : ∀ ψ, M (M ψ) = M ψ)
    (hopen : ∀ ψ, SideOpen s (ψ q) → M ψ ≠ 0) :
    ∀ ψ, M ψ = APFOne.AtAPlace.makeAt q s ψ := by
  let A : (V3 → Num4) →+ (V3 → Num4) := AddMonoidHom.mk' M hadd
  let P : (V3 → Num4) →+ (V3 → Num4) := AddMonoidHom.mk' (APFOne.AtAPlace.makeAt q s) (the_making_adds q s)
  have hA : ∀ ψ, A ψ = M ψ := fun _ => rfl
  have hP : ∀ ψ, P ψ = APFOne.AtAPlace.makeAt q s ψ := fun _ => rfl
  -- on a field the making leaves as it is, the map is the identity
  have hfix : ∀ u, APFOne.AtAPlace.makeAt q s u = u → M u = u := by
    intro u hu
    by_contra hne
    have hv : APFOne.AtAPlace.makeAt q s (M u - u) = M u - u := by
      rw [← hP, map_sub, hP, hP, hdrawn, hu]
    have hMv : M (M u - u) = 0 := by
      rw [← hA, map_sub, hA, hA, honce, sub_self]
    have hv0 : M u - u ≠ 0 := sub_ne_zero.mpr hne
    have hopen' : SideOpen s ((M u - u) q) := by
      apply where_the_making_is_not_nought_its_side_is_open
      rw [hv]
      exact hv0
    exact hopen _ hopen' hMv
  intro ψ
  have hsplit : ψ = APFOne.AtAPlace.makeAt q s ψ + (ψ - APFOne.AtAPlace.makeAt q s ψ) := by abel
  have hrest : M (ψ - APFOne.AtAPlace.makeAt q s ψ) = 0 := by
    by_contra hw
    have hww : M (M (ψ - APFOne.AtAPlace.makeAt q s ψ)) = M (ψ - APFOne.AtAPlace.makeAt q s ψ) :=
      honce _
    have hPrest : APFOne.AtAPlace.makeAt q s (ψ - APFOne.AtAPlace.makeAt q s ψ) = 0 := by
      rw [← hP, map_sub, hP, hP, the_making_done_twice_is_done_once, sub_self]
    have hMφ : M ((ψ - APFOne.AtAPlace.makeAt q s ψ) - M (ψ - APFOne.AtAPlace.makeAt q s ψ)) = 0 := by
      rw [← hA, map_sub, hA, hA, hww, sub_self]
    have hPφ : APFOne.AtAPlace.makeAt q s
        ((ψ - APFOne.AtAPlace.makeAt q s ψ) - M (ψ - APFOne.AtAPlace.makeAt q s ψ)) =
        -M (ψ - APFOne.AtAPlace.makeAt q s ψ) := by
      rw [← hP, map_sub, hP, hP, hPrest, hdrawn, zero_sub]
    have hopen' : SideOpen s
        (((ψ - APFOne.AtAPlace.makeAt q s ψ) - M (ψ - APFOne.AtAPlace.makeAt q s ψ)) q) := by
      apply where_the_making_is_not_nought_its_side_is_open
      rw [hPφ]
      exact neg_ne_zero.mpr hw
    exact hopen _ hopen' hMφ
  calc M ψ = M (APFOne.AtAPlace.makeAt q s ψ + (ψ - APFOne.AtAPlace.makeAt q s ψ)) := by rw [← hsplit]
    _ = M (APFOne.AtAPlace.makeAt q s ψ) + M (ψ - APFOne.AtAPlace.makeAt q s ψ) := hadd _ _
    _ = APFOne.AtAPlace.makeAt q s ψ := by
      rw [hfix _ (the_making_done_twice_is_done_once q s ψ), hrest, add_zero]

/-! ## 3. The making meets the four conditions -/

theorem the_making_meets_the_four_conditions (q : V3) (s : Bool) :
    (∀ ψ φ, APFOne.AtAPlace.makeAt q s (ψ + φ) =
      APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s φ) ∧
    (∀ ψ, APFOne.AtAPlace.makeAt q s (APFOne.AtAPlace.makeAt q s ψ) = APFOne.AtAPlace.makeAt q s ψ) ∧
    (∀ ψ, APFOne.AtAPlace.makeAt q s (APFOne.AtAPlace.makeAt q s ψ) = APFOne.AtAPlace.makeAt q s ψ) ∧
    (∀ ψ, SideOpen s (ψ q) → APFOne.AtAPlace.makeAt q s ψ ≠ 0) :=
  ⟨the_making_adds q s, the_making_done_twice_is_done_once q s, the_making_done_twice_is_done_once q s,
    the_making_is_not_nought_where_its_side_is_open q s⟩

/-! ## 4. Each condition is needed -/

theorem a_field_held_on_both_sides_at_a_place (q : V3) (s : Bool) :
    SideOpen s (onlyAt q (⟨1, 1, 1, 1⟩ : Num4) q) ∧
    APFOne.AtAPlace.makeAt q s (onlyAt q ⟨1, 1, 1, 1⟩) ≠ onlyAt q ⟨1, 1, 1, 1⟩ := by
  constructor
  · rw [only_at_a_place_read_there]
    cases s <;> simp [SideOpen]
  · intro h
    have h1 := congrFun h q
    simp only [APFOne.AtAPlace.makeAt, only_at_a_place_read_there] at h1
    cases s <;> simp only [partOn] at h1 <;> injection h1 with e1 e2 e3 e4 <;> omega

theorem without_condition_two_the_identity_meets_the_rest_and_is_not_the_making (q : V3) (s : Bool) :
    (∀ ψ φ : V3 → Num4, id (ψ + φ) = id ψ + id φ) ∧ (∀ ψ : V3 → Num4, id (id ψ) = id ψ) ∧
    (∀ ψ : V3 → Num4, SideOpen s (ψ q) → id ψ ≠ 0) ∧
    ¬ (∀ ψ, id ψ = APFOne.AtAPlace.makeAt q s ψ) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro ψ h h0
    simp only [id] at h0
    rw [h0, Pi.zero_apply, the_zero_number_has_nought_parts] at h
    cases s <;> simp [SideOpen] at h
  · intro h
    exact (a_field_held_on_both_sides_at_a_place q s).2 (h _).symm

theorem twice_a_nonzero_number_is_not_nought (a : Num4) (h : a ≠ 0) : a + a ≠ 0 := by
  intro h2
  apply h
  rw [the_zero_number_has_nought_parts] at h2 ⊢
  cases a with
  | mk r x y z =>
    change (⟨r + r, x + x, y + y, z + z⟩ : Num4) = ⟨0, 0, 0, 0⟩ at h2
    injection h2 with e1 e2 e3 e4
    congr 1 <;> omega

theorem twice_a_nonzero_field_is_not_nought (ψ : V3 → Num4) (h : ψ ≠ 0) : ψ + ψ ≠ 0 := by
  intro h2
  apply h
  funext p
  by_contra hp
  exact twice_a_nonzero_number_is_not_nought (ψ p) hp (by simpa using congrFun h2 p)

theorem without_condition_three_twice_the_making_meets_the_rest_and_is_not_the_making (q : V3) (s : Bool) :
    (∀ ψ φ, APFOne.AtAPlace.makeAt q s (ψ + φ) + APFOne.AtAPlace.makeAt q s (ψ + φ) =
      (APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s ψ) +
        (APFOne.AtAPlace.makeAt q s φ + APFOne.AtAPlace.makeAt q s φ)) ∧
    (∀ ψ, APFOne.AtAPlace.makeAt q s (APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s ψ) =
      APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s ψ) ∧
    (∀ ψ, SideOpen s (ψ q) → APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s ψ ≠ 0) ∧
    ¬ (∀ ψ, APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s ψ = APFOne.AtAPlace.makeAt q s ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ φ
    rw [the_making_adds]
    abel
  · intro ψ
    rw [the_making_adds, the_making_done_twice_is_done_once]
  · intro ψ h
    exact twice_a_nonzero_field_is_not_nought _ (the_making_is_not_nought_where_its_side_is_open q s ψ h)
  · intro h
    have h1 := h (onlyAt q ⟨1, 1, 1, 1⟩)
    have h2 : APFOne.AtAPlace.makeAt q s (onlyAt q ⟨1, 1, 1, 1⟩) = 0 := by
      have := congrArg (fun f => f - APFOne.AtAPlace.makeAt q s (onlyAt q ⟨1, 1, 1, 1⟩)) h1
      simpa using this
    exact the_making_is_not_nought_where_its_side_is_open q s _
      (a_field_held_on_both_sides_at_a_place q s).1 h2

theorem without_condition_four_the_map_to_nought_meets_the_rest_and_is_not_the_making (q : V3) (s : Bool) :
    ∃ M : (V3 → Num4) → (V3 → Num4),
      (∀ ψ φ, M (ψ + φ) = M ψ + M φ) ∧ (∀ ψ, APFOne.AtAPlace.makeAt q s (M ψ) = M ψ) ∧
      (∀ ψ, M (M ψ) = M ψ) ∧ ¬ (∀ ψ, M ψ = APFOne.AtAPlace.makeAt q s ψ) := by
  refine ⟨fun _ => 0, fun _ _ => (add_zero 0).symm, fun _ => ?_, fun _ => rfl, ?_⟩
  · simp only [APFOne.AtAPlace.makeAt, Pi.zero_apply, the_part_of_nought_is_nought,
      only_at_a_place_of_nought_is_nought]
  · intro h
    exact the_making_is_not_nought_where_its_side_is_open q s _
      (a_field_held_on_both_sides_at_a_place q s).1 (h _).symm

open Classical in
theorem without_condition_one_a_map_that_does_not_add_meets_the_rest_and_is_not_the_making
    (q : V3) (s : Bool) :
    ∃ M : (V3 → Num4) → (V3 → Num4),
      (∀ ψ, APFOne.AtAPlace.makeAt q s (M ψ) = M ψ) ∧ (∀ ψ, M (M ψ) = M ψ) ∧
      (∀ ψ, SideOpen s (ψ q) → M ψ ≠ 0) ∧ ¬ (∀ ψ, M ψ = APFOne.AtAPlace.makeAt q s ψ) := by
  refine ⟨fun ψ => if APFOne.AtAPlace.makeAt q s ψ = ψ then ψ
      else APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s ψ, ?_, ?_, ?_, ?_⟩
  · intro ψ
    by_cases h : APFOne.AtAPlace.makeAt q s ψ = ψ
    · simp only [h, if_true]
    · simp only [h, if_false, the_making_adds, the_making_done_twice_is_done_once]
  · intro ψ
    by_cases h : APFOne.AtAPlace.makeAt q s ψ = ψ
    · simp only [h, if_true]
    · have hd : APFOne.AtAPlace.makeAt q s (APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s ψ) =
          APFOne.AtAPlace.makeAt q s ψ + APFOne.AtAPlace.makeAt q s ψ := by
        rw [the_making_adds, the_making_done_twice_is_done_once]
      simp only [h, if_false, hd, if_true]
  · intro ψ ho
    have hP := the_making_is_not_nought_where_its_side_is_open q s ψ ho
    by_cases h : APFOne.AtAPlace.makeAt q s ψ = ψ
    · simp only [h, if_true]
      rw [← h]
      exact hP
    · simp only [h, if_false]
      exact twice_a_nonzero_field_is_not_nought _ hP
  · intro hall
    have hne := (a_field_held_on_both_sides_at_a_place q s).2
    have h1 := hall (onlyAt q ⟨1, 1, 1, 1⟩)
    simp only [hne, if_false] at h1
    have h2 : APFOne.AtAPlace.makeAt q s (onlyAt q ⟨1, 1, 1, 1⟩) = 0 := by
      have := congrArg (fun f => f - APFOne.AtAPlace.makeAt q s (onlyAt q ⟨1, 1, 1, 1⟩)) h1
      simpa using this
    exact the_making_is_not_nought_where_its_side_is_open q s _
      (a_field_held_on_both_sides_at_a_place q s).1 h2

/-! ## 5. The making does not keep the weight -/

theorem the_making_sends_a_field_that_is_not_nought_to_nought (q : V3) (s : Bool) :
    onlyAt q (partOn (!s) ⟨1, 0, 1, 0⟩) ≠ 0 ∧
    APFOne.AtAPlace.makeAt q s (onlyAt q (partOn (!s) ⟨1, 0, 1, 0⟩)) = 0 := by
  constructor
  · intro h
    have h1 := congrFun h q
    rw [only_at_a_place_read_there] at h1
    cases s <;> simp only [Bool.not_true, Bool.not_false, partOn, Pi.zero_apply] at h1 <;>
      rw [the_zero_number_has_nought_parts] at h1 <;> injection h1 with e1 e2 e3 e4 <;> omega
  · apply the_making_is_nought_where_its_side_is_not_open
    rw [only_at_a_place_read_there]
    cases s <;> simp [SideOpen, partOn]

end APFOne.MakingDerived
