/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFB06_joint_by_the_tie_a_raw_member_leaves_a_tie_a_relation_held_with_every_part_open_needs_a_record_of_the_whole_and_held_differences_close
title: Joint by the tie: a member with no side leaves two ways of giving it one, each one record more and so of equal cost; a reading of a group held while every proper part is fully open needs a record of the whole group; and the differences the occupant holds in a group close
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-26 21:41 and 21:46 Pacific (see Def_APFB06_JointByTheTie). A
 direction. No ruling. B06 in FOUNDATION_INPUTS 2026-11-20.2: "Every process pays epsilon for each record
 it keeps, and nothing else, where epsilon is positive and fixed by the context." B02's second sentence:
 every combination of sides of every finite family is held by some potential state.
 Thm_APFB07_ties_under_unit_cost (two options tie exactly when they add equally many records).
 The pull-back seat's noSide_of_record_keeping_flip (Thm_APFPaper1_RecordOccupant_sections_and_free_moves,
 bundle v59, sha256 15c7d42c40dac940ee5ce3dd02dcd64cee416799da1b6c7d07d24e311d818504), not in this tree;
 statement 11 below says the same and is proved again here. Thm_LawsOfForm_the_relation_of_two_variables_draws_each_of_them_twice.
status: Every statement is on named hypotheses in the vocabulary of Def_APFPaper1_RecordOccupant. Where B02
 is used it is a named hypothesis of the shape of its second sentence. The bill of B06 enters only as the
 count of records times a positive epsilon. Nothing is derived from the inputs.
statement: in words.
 1. A member is raw exactly when both ways of giving it a side, by a record that pins it, leave some
    potential state allowed.
 2. A raw member keeps neither pinning record already; each way of giving it a side is one record more,
    so under one epsilon for each record the two cost the same, and each costs more than leaving it raw.
 3. A member with a side is not raw.
 4. A family of one is fully open exactly when its member is raw.
 5. A reading of a group that tells states apart, held while every proper part of the group is fully
    open, is held by no set of records each of which speaks only of a proper part (B02 on the group).
 6. A reading of a group that tells states apart, held while every member is raw, is held by no set of
    records each of which speaks only of one distinction (B02 on finite families).
 7. Where every member has a side and some state is allowed, every reading of the group is held.
 8. So a group of members that each have a side is not joint by the tie.
 9. Held differences close: if the first and second differ by a and the second and third by b, the first
    and third are held to differ by a xor b.
 10. Where every difference in the group is held, two allowed states agree on every member or on none.
 11. A move that every kept record allows and that turns a member over leaves that member raw.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFB06_JointByTheTie
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFB06.ByTheTie

open APFPaper1.RecordOccupant

variable {X D Rec : Type*}

theorem mem_allowed_insert (allows : Rec → X → Prop) (K : Finset Rec) (r : Rec) (x : X)
    [DecidableEq Rec] : x ∈ allowed allows (insert r K) ↔ allows r x ∧ x ∈ allowed allows K := by
  simp only [allowed, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]

/-- 1. A member is raw exactly when both ways of giving it a side leave some state allowed. -/
theorem a_member_is_raw_iff_both_ways_of_giving_it_a_side_are_open [DecidableEq Rec]
    (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (d : D) (pin : Bool → Rec)
    (hpin : ∀ b, Pins reads allows d (pin b) b) :
    NoSide reads allows K d ↔
      (allowed allows (insert (pin true) K)).Nonempty ∧
        (allowed allows (insert (pin false) K)).Nonempty := by
  constructor
  · rintro ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩
    exact ⟨⟨x, (mem_allowed_insert allows K _ x).2 ⟨(hpin true x).2 hxt, hx⟩⟩,
      ⟨y, (mem_allowed_insert allows K _ y).2 ⟨(hpin false y).2 hyf, hy⟩⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    rw [mem_allowed_insert] at hx hy
    exact ⟨⟨x, hx.2, (hpin true x).1 hx.1⟩, ⟨y, hy.2, (hpin false y).1 hy.1⟩⟩

/-- 2. A raw member leaves a tie: neither pin is kept, each way of giving it a side is one record more,
the two cost the same under one epsilon for each record, and each costs more than leaving it raw. -/
theorem a_raw_member_leaves_two_ways_of_giving_it_a_side_at_one_record_more_each [DecidableEq Rec]
    (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (d : D) (pin : Bool → Rec)
    (hpin : ∀ b, Pins reads allows d (pin b) b) (hraw : NoSide reads allows K d)
    (ε : ℝ) (hε : 0 < ε) :
    pin true ∉ K ∧ pin false ∉ K ∧
      (insert (pin true) K).card = K.card + 1 ∧ (insert (pin false) K).card = K.card + 1 ∧
      ε * ((insert (pin true) K).card : ℝ) = ε * ((insert (pin false) K).card : ℝ) ∧
      ε * (K.card : ℝ) < ε * ((insert (pin true) K).card : ℝ) := by
  obtain ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩ := hraw
  have ht : pin true ∉ K := by
    intro h
    have := (hpin true y).1 (hy _ h)
    rw [hyf] at this
    exact Bool.noConfusion this
  have hf : pin false ∉ K := by
    intro h
    have := (hpin false x).1 (hx _ h)
    rw [hxt] at this
    exact Bool.noConfusion this
  have ct := Finset.card_insert_of_notMem ht
  have cf := Finset.card_insert_of_notMem hf
  refine ⟨ht, hf, ct, cf, by rw [ct, cf], ?_⟩
  rw [ct]
  push_cast
  linarith

/-- 3. A member with a side is not raw. -/
theorem a_member_with_a_side_is_not_raw (reads : D → X → Bool) (allows : Rec → X → Prop)
    (K : Finset Rec) (d : D) (b : Bool) (h : HasSide reads allows K d b) :
    ¬ NoSide reads allows K d := by
  rintro ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩
  have e1 := h.2 x hx
  have e2 := h.2 y hy
  rw [hxt] at e1
  rw [hyf] at e2
  rw [← e1] at e2
  exact Bool.noConfusion e2

/-- 4. A family of one is fully open exactly when its member is raw. -/
theorem a_family_of_one_is_fully_open_iff_its_member_is_raw (reads : D → X → Bool)
    (allows : Rec → X → Prop) (K : Finset Rec) (d : D) :
    AllSidesOpen reads allows K {d} ↔ NoSide reads allows K d := by
  constructor
  · intro h
    obtain ⟨x, hx, hxd⟩ := h (fun _ => true)
    obtain ⟨y, hy, hyd⟩ := h (fun _ => false)
    exact ⟨⟨x, hx, hxd d (Finset.mem_singleton_self d)⟩, ⟨y, hy, hyd d (Finset.mem_singleton_self d)⟩⟩
  · rintro ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩ f
    cases hfd : f d with
    | true =>
      refine ⟨x, hx, fun e he => ?_⟩
      rw [Finset.mem_singleton.mp he, hxt, hfd]
    | false =>
      refine ⟨y, hy, fun e he => ?_⟩
      rw [Finset.mem_singleton.mp he, hyf, hfd]

/-- 5. A reading of a group that tells states apart, held while every proper part is fully open, is
held by no set of records each of which speaks only of a proper part of the group. -/
theorem a_held_reading_of_a_group_with_every_proper_part_open_needs_a_record_of_the_whole_group
    (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (S : Finset D) (q : X → Bool)
    (hB02 : ∀ f : D → Bool, ∃ z : X, ∀ e ∈ S, reads e z = f e)
    (hq : ReadsOnly reads S q) (hapart : TellsApart q) (hheld : ∃ b, ReadingHeld allows K q b)
    (hopen : ∀ F : Finset D, F ⊂ S → AllSidesOpen reads allows K F) :
    ¬ ∀ r ∈ K, ∃ F : Finset D, F ⊂ S ∧ SpeaksOnlyOf reads allows {r} F := by
  intro hparts
  obtain ⟨x, y, hxy⟩ := hapart
  obtain ⟨b, _, hb⟩ := hheld
  have key : ∀ w : X, q w = b := by
    intro w
    obtain ⟨z, hz⟩ := hB02 (fun e => reads e w)
    have hzall : z ∈ allowed allows K := by
      intro r hr
      obtain ⟨F, hF, hsp⟩ := hparts r hr
      obtain ⟨u, hu, hue⟩ := hopen F hF (fun e => reads e w)
      refine hsp r (Finset.mem_singleton_self r) u z (fun e he => ?_) (hu r hr)
      rw [hue e he, hz e (hF.1 he)]
    rw [← hq z w hz]
    exact hb z hzall
  exact hxy ((key x).trans (key y).symm)

/-- 6. A reading of a group that tells states apart, held while every member is raw, is held by no set
of records each of which speaks only of one distinction. -/
theorem a_held_reading_of_a_group_with_every_member_raw_needs_a_record_that_speaks_of_no_one_distinction_alone
    [DecidableEq D] (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (S : Finset D)
    (q : X → Bool)
    (hB02 : ∀ (T : Finset D) (f : D → Bool), ∃ z : X, ∀ e ∈ T, reads e z = f e)
    (hq : ReadsOnly reads S q) (hapart : TellsApart q) (hheld : ∃ b, ReadingHeld allows K q b)
    (hraw : ∀ d ∈ S, NoSide reads allows K d) :
    ¬ ∃ about : Rec → D, ∀ r ∈ K, SpeaksOnlyOf reads allows {r} {about r} := by
  rintro ⟨about, habout⟩
  obtain ⟨x, y, hxy⟩ := hapart
  obtain ⟨b, ⟨x0, hx0⟩, hb⟩ := hheld
  have key : ∀ w : X, q w = b := by
    intro w
    obtain ⟨z, hz⟩ := hB02 (S ∪ K.image about) (fun e => if e ∈ S then reads e w else reads e x0)
    have hzS : ∀ e ∈ S, reads e z = reads e w := by
      intro e he
      rw [hz e (Finset.mem_union_left _ he), if_pos he]
    have hzall : z ∈ allowed allows K := by
      intro r hr
      have hT : about r ∈ S ∪ K.image about := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)
      have hsp := habout r hr r (Finset.mem_singleton_self r)
      by_cases ha : about r ∈ S
      · obtain ⟨⟨u, hu, hut⟩, ⟨v, hv, hvf⟩⟩ := hraw (about r) ha
        cases hw : reads (about r) w with
        | true =>
          refine hsp u z (fun e he => ?_) (hu r hr)
          rw [Finset.mem_singleton.mp he, hut, hzS _ ha, hw]
        | false =>
          refine hsp v z (fun e he => ?_) (hv r hr)
          rw [Finset.mem_singleton.mp he, hvf, hzS _ ha, hw]
      · refine hsp x0 z (fun e he => ?_) (hx0 r hr)
        rw [Finset.mem_singleton.mp he, hz _ hT, if_neg ha]
    rw [← hq z w hzS]
    exact hb z hzall
  exact hxy ((key x).trans (key y).symm)

/-- 7. Where every member has a side and some state is allowed, every reading of the group is held. -/
theorem where_every_member_has_a_side_every_reading_of_the_group_is_held (reads : D → X → Bool)
    (allows : Rec → X → Prop) (K : Finset Rec) (S : Finset D) (q : X → Bool) (side : D → Bool)
    (hside : ∀ d ∈ S, HasSide reads allows K d (side d)) (hne : (allowed allows K).Nonempty)
    (hq : ReadsOnly reads S q) : ∃ b, ReadingHeld allows K q b := by
  obtain ⟨x0, hx0⟩ := hne
  refine ⟨q x0, ⟨x0, hx0⟩, fun x hx => hq x x0 (fun e he => ?_)⟩
  rw [(hside e he).2 x hx, (hside e he).2 x0 hx0]

/-- 8. A group whose members each have a side is not joint by the tie. -/
theorem a_group_whose_members_each_have_a_side_is_not_joint_by_the_tie (reads : D → X → Bool)
    (allows : Rec → X → Prop) (K : Finset Rec) (S : Finset D) (q : X → Bool) (side : D → Bool)
    (hside : ∀ d ∈ S, HasSide reads allows K d (side d)) (hS : S.Nonempty) :
    ¬ JointByTheTie reads allows K S q := by
  rintro ⟨_, _, _, hraw⟩
  obtain ⟨d, hd⟩ := hS
  exact a_member_with_a_side_is_not_raw reads allows K d (side d) (hside d hd) (hraw d hd)

/-- 9. Held differences close. -/
theorem held_differences_close (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (d e f : D) (a b : Bool) (h1 : ReadingHeld allows K (differ reads d e) a)
    (h2 : ReadingHeld allows K (differ reads e f) b) :
    ReadingHeld allows K (differ reads d f) (xor a b) := by
  refine ⟨h1.1, fun x hx => ?_⟩
  have e1 := h1.2 x hx
  have e2 := h2.2 x hx
  simp only [differ] at e1 e2 ⊢
  rw [← e1, ← e2]
  cases reads d x <;> cases reads e x <;> cases reads f x <;> rfl

theorem two_differences_alike_say_alike_of_their_second_terms (a c a' c' : Bool)
    (h : xor a c = xor a' c') : (a = a' ↔ c = c') := by
  cases a <;> cases c <;> cases a' <;> cases c' <;> simp at h ⊢

/-- 10. Where every difference in the group is held, two allowed states agree on every member or on
none. -/
theorem where_every_difference_is_held_two_allowed_states_agree_on_every_member_or_on_none
    (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (S : Finset D)
    (hdiff : ∀ d ∈ S, ∀ e ∈ S, ∃ b, ReadingHeld allows K (differ reads d e) b)
    (x y : X) (hx : x ∈ allowed allows K) (hy : y ∈ allowed allows K) :
    (∀ e ∈ S, reads e x = reads e y) ∨ (∀ e ∈ S, reads e x ≠ reads e y) := by
  by_cases hS : S.Nonempty
  · obtain ⟨d0, hd0⟩ := hS
    have rel : ∀ e ∈ S, (reads d0 x = reads d0 y ↔ reads e x = reads e y) := by
      intro e he
      obtain ⟨b, hb⟩ := hdiff d0 hd0 e he
      exact two_differences_alike_say_alike_of_their_second_terms _ _ _ _
        ((hb.2 x hx).trans (hb.2 y hy).symm)
    by_cases h0 : reads d0 x = reads d0 y
    · exact Or.inl fun e he => (rel e he).1 h0
    · exact Or.inr fun e he hc => h0 ((rel e he).2 hc)
  · left
    intro e he
    exact absurd ⟨e, he⟩ hS

/-- 11. A move that every kept record allows and that turns a member over leaves that member raw. -/
theorem a_turn_over_that_every_kept_record_allows_leaves_the_member_raw (reads : D → X → Bool)
    (allows : Rec → X → Prop) (K : Finset Rec) (d : D) (sigma : X → X)
    (hkeep : ∀ x ∈ allowed allows K, sigma x ∈ allowed allows K)
    (hflip : ∀ x, reads d (sigma x) = !reads d x) (hne : (allowed allows K).Nonempty) :
    NoSide reads allows K d := by
  obtain ⟨x, hx⟩ := hne
  cases h : reads d x with
  | true => exact ⟨⟨x, hx, h⟩, ⟨sigma x, hkeep x hx, by rw [hflip, h]; rfl⟩⟩
  | false => exact ⟨⟨sigma x, hkeep x hx, by rw [hflip, h]; rfl⟩, ⟨x, hx, h⟩⟩

end APFB06.ByTheTie
