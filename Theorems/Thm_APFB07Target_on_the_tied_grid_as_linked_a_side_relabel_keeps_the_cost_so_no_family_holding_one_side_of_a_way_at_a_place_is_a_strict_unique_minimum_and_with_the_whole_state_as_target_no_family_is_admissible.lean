/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-02; not gated, not reviewed,
 not released)
name: APFB07Target_on_the_tied_grid_as_linked_a_side_relabel_keeps_the_cost_so_no_family_holding_one_side_of_a_way_at_a_place_is_a_strict_unique_minimum_and_with_the_whole_state_as_target_no_family_is_admissible
title: On the tied grid as linked (option 2 as typed): relabelling the two sides of a way at a place keeps every family's cost and capacity, so no family that holds exactly one of them is a strict unique minimum under any admissibility the relabel keeps; and with the whole state as target, as bound, no family settles it, so none is admissible
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's note of 2026-12-02 22:20 and MSG_sib_020, section 2, her question: if the cost
 does not see a turn, B07b's own theorem would bar any two-valued reading that a turn exchanges; does that bite
 on tiedLinked? The author's words of 22:14 relayed in MSG_sib_019 ("proc3eed as advised ..."), call B (a): the
 tie rule typed in general over B07b's own symmetries. The spine's APFB07b.IsMinimum and
 unique_minimum_has_no_side (Def_APF_B07b_DeclaredInput, read on the one tree; not imported here, so the
 minimum is written out in its words). tiedLinked, jointPlaces, linkedCost, InCapacityL, AdmissibleL and
 SettlesExactly (Def_APFB07Target_TheTiedGridAsALinkedInterface..., Def_APFB07Target_TheLinkCharge...,
 Def_APFB07Target_A2OverFamilies...).
status: Every statement is about the SUPPLIED typing of option 2 on the tied grid. Nothing is added to it. The
 relabel is the side exchange that the tie rule reads off a way's turn (Thm_APFOne_by_the_tie_rule_..., theorem
 1); here it acts on the families' keys, not on states.
statement: in words. Let the relabel at way w and place p exchange the keys (w, p, true) and (w, p, false).
 1. It keeps every key's way and place.
 2. It keeps a family's joint places.
 3. It keeps a family's linked cost.
 4. It keeps a family's being in capacity.
 5. Among families that hold exactly one of the two keys, under any admissibility the relabel keeps, no family
    is a strict unique minimum of the cost, in the sense of B07b's IsMinimum.
 6. Under capacity alone this applies: in-capacity families holding exactly one side of a way at a place have
    no strict unique minimum.
 7. With the whole state as target, as tiedLinked is bound, no family settles the target exactly.
 8. So no family is admissible in tiedLinked as bound.
note: A turn of a way moves states only, and no record reading sees it; the families' cost does not depend on
 states. So the turn itself acts on families as the identity and exchanges no reading of them. What bites is
 the side relabel, which keeps the cost (3). B07b's proposed part (b) allows a minimum unique up to such a
 symmetry; the spine's declared form asks for a strict one. Statement 8 turns on the target, which is A2's
 reading (i), held by the author on 2 December at 22:14. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFB07Target_TheTiedGridAsALinkedInterfaceTheWaysSidesAsMembersAndThePairsRecordAsTheLinkWhereBothWaysAreHeld

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFB07Target.SideRelabel

/-- 1. The relabel keeps every key's way and place. -/
theorem the_relabel_keeps_way_and_place (w : Bool) (p : V3) (d : Bool × V3 × Bool) :
    (Equiv.swap (w, p, true) (w, p, false) d).1 = d.1 ∧
      (Equiv.swap (w, p, true) (w, p, false) d).2.1 = d.2.1 := by
  by_cases h1 : d = (w, p, true)
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h2 : d = (w, p, false)
    · subst h2; simp [Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨rfl, rfl⟩

/-- 2. The relabel keeps a family's joint places. -/
theorem the_relabel_keeps_the_joint_places (w : Bool) (p : V3) (F : Finset (Bool × V3 × Bool)) :
    jointPlaces (F.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding) = jointPlaces F := by
  have key : ∀ (b : Bool) (q : V3),
      q ∈ ((F.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding).filter (fun d => d.1 = b)).image
          (fun d => d.2.1) ↔
        q ∈ (F.filter (fun d => d.1 = b)).image (fun d => d.2.1) := by
    intro b q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_map_equiv]
    constructor
    · rintro ⟨d, ⟨hd, hb⟩, hq⟩
      refine ⟨(Equiv.swap (w, p, true) (w, p, false)).symm d, ⟨hd, ?_⟩, ?_⟩
      · rw [Equiv.symm_swap, (the_relabel_keeps_way_and_place w p d).1]; exact hb
      · rw [Equiv.symm_swap, (the_relabel_keeps_way_and_place w p d).2]; exact hq
    · rintro ⟨d, ⟨hd, hb⟩, hq⟩
      refine ⟨Equiv.swap (w, p, true) (w, p, false) d, ⟨?_, ?_⟩, ?_⟩
      · rw [Equiv.symm_swap, Equiv.swap_apply_self]; exact hd
      · rw [(the_relabel_keeps_way_and_place w p d).1]; exact hb
      · rw [(the_relabel_keeps_way_and_place w p d).2]; exact hq
  ext q
  simp only [jointPlaces, Finset.mem_inter]
  rw [key false q, key true q]

/-- 3. The relabel keeps a family's linked cost. -/
theorem the_relabel_keeps_the_linked_cost (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) (w : Bool) (p : V3)
    (F : Finset (Bool × V3 × Bool)) :
    linkedCost (tiedLinked c C) (F.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding) =
      linkedCost (tiedLinked c C) F := by
  simp only [linkedCost, cost, Finset.sum_map, tiedLinked]
  rw [the_relabel_keeps_the_joint_places]

/-- 4. The relabel keeps a family's being in capacity. -/
theorem the_relabel_keeps_capacity (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) (w : Bool) (p : V3)
    (F : Finset (Bool × V3 × Bool)) :
    InCapacityL (tiedLinked c C) (F.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding) ↔
      InCapacityL (tiedLinked c C) F := by
  have e := the_relabel_keeps_the_linked_cost c C w p F
  unfold InCapacityL
  constructor
  · rintro ⟨-, h⟩
    exact ⟨fun _ _ => le_refl _, by rwa [e] at h⟩
  · rintro ⟨-, h⟩
    exact ⟨fun _ _ => le_refl _, by rwa [e]⟩

/-- 5. Among families that hold exactly one of the two sides of way `w` at place `p`, under any
admissibility the relabel keeps, no family is a strict unique minimum of the cost (B07b's `IsMinimum`,
written out). -/
theorem no_strict_unique_minimum_holds_exactly_one_side_of_a_way_at_a_place
    (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) (w : Bool) (p : V3)
    (adm : Finset (Bool × V3 × Bool) → Prop)
    (hadm : ∀ F, adm F → adm (F.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding)) :
    ¬ ∃ G : {F : Finset (Bool × V3 × Bool) // ((w, p, true) ∈ F) ≠ ((w, p, false) ∈ F)},
      (adm G.1 ∧ ∀ H : {F : Finset (Bool × V3 × Bool) // ((w, p, true) ∈ F) ≠ ((w, p, false) ∈ F)},
          adm H.1 → ((linkedCost (tiedLinked c C) G.1 : ℕ) : ℝ) ≤ ((linkedCost (tiedLinked c C) H.1 : ℕ) : ℝ)) ∧
        ∀ H : {F : Finset (Bool × V3 × Bool) // ((w, p, true) ∈ F) ≠ ((w, p, false) ∈ F)},
          (adm H.1 ∧ ∀ K : {F : Finset (Bool × V3 × Bool) // ((w, p, true) ∈ F) ≠ ((w, p, false) ∈ F)},
              adm K.1 → ((linkedCost (tiedLinked c C) H.1 : ℕ) : ℝ) ≤
                ((linkedCost (tiedLinked c C) K.1 : ℕ) : ℝ)) → H = G := by
  rintro ⟨G, ⟨hG, hmin⟩, huniq⟩
  have hmem : ∀ a : Bool × V3 × Bool,
      a ∈ G.1.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding ↔
        Equiv.swap (w, p, true) (w, p, false) a ∈ G.1 := by
    intro a; rw [Finset.mem_map_equiv, Equiv.symm_swap]
  have hprop : ((w, p, true) ∈ G.1.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding) ≠
      ((w, p, false) ∈ G.1.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding) := by
    rw [hmem, hmem, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact fun h => G.2 h.symm
  have hsame := huniq ⟨_, hprop⟩ ⟨hadm _ hG, fun K hK => by
    rw [the_relabel_keeps_the_linked_cost]; exact hmin K hK⟩
  have hset : G.1.map (Equiv.swap (w, p, true) (w, p, false)).toEmbedding = G.1 :=
    congrArg Subtype.val hsame
  apply G.2
  rw [← hset, hmem, Equiv.swap_apply_left, hset]

/-- 6. Under capacity alone: in-capacity families holding exactly one side of a way at a place have no strict
unique minimum. -/
theorem in_capacity_no_strict_unique_minimum_holds_exactly_one_side_of_a_way_at_a_place
    (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) (w : Bool) (p : V3) :
    ¬ ∃ G : {F : Finset (Bool × V3 × Bool) // ((w, p, true) ∈ F) ≠ ((w, p, false) ∈ F)},
      (InCapacityL (tiedLinked c C) G.1 ∧
        ∀ H : {F : Finset (Bool × V3 × Bool) // ((w, p, true) ∈ F) ≠ ((w, p, false) ∈ F)},
          InCapacityL (tiedLinked c C) H.1 →
            ((linkedCost (tiedLinked c C) G.1 : ℕ) : ℝ) ≤ ((linkedCost (tiedLinked c C) H.1 : ℕ) : ℝ)) ∧
        ∀ H : {F : Finset (Bool × V3 × Bool) // ((w, p, true) ∈ F) ≠ ((w, p, false) ∈ F)},
          (InCapacityL (tiedLinked c C) H.1 ∧
            ∀ K : {F : Finset (Bool × V3 × Bool) // ((w, p, true) ∈ F) ≠ ((w, p, false) ∈ F)},
              InCapacityL (tiedLinked c C) K.1 →
                ((linkedCost (tiedLinked c C) H.1 : ℕ) : ℝ) ≤ ((linkedCost (tiedLinked c C) K.1 : ℕ) : ℝ)) →
            H = G :=
  no_strict_unique_minimum_holds_exactly_one_side_of_a_way_at_a_place c C w p _
    (fun F h => (the_relabel_keeps_capacity c C w p F).2 h)

/-- 7. With the whole state as target, as tiedLinked is bound, no family settles the target exactly: two
states with the same records and different joint fields read alike and differ. -/
theorem with_the_whole_state_as_target_no_family_settles_it (c : APFPaper6.TiedGrid.Ctx) (C : ℕ)
    (F : Finset (Bool × V3 × Bool)) : ¬ SettlesExactly (tiedLinked c C).toInterface F := by
  intro h
  have hne : ((fun _ => false, fun _ _ => (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) : APFPaper6.TiedGrid.St) ≠
      ((fun _ => false, fun _ _ => (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) : APFPaper6.TiedGrid.St) := by
    intro e
    have := congrFun (congrFun (congrArg Prod.snd e) ⟨0, 0, 0⟩) ⟨0, 0, 0⟩
    simp only [Prod.mk.injEq] at this
    exact absurd (congrArg Num4.r this.1) (by decide)
  exact hne ((h _ _).1 (fun _ _ => rfl))

/-- 8. So no family is admissible in tiedLinked as bound. -/
theorem with_the_whole_state_as_target_no_family_is_admissible (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) :
    ¬ ∃ F, AdmissibleL (tiedLinked c C) F :=
  fun ⟨F, hF⟩ => with_the_whole_state_as_target_no_family_settles_it c C F hF.1

end APFB07Target.SideRelabel
