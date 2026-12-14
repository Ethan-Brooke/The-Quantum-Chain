/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_the_hunt_for_the_two_laws_the_round_meets_both_and_comes_back_a_link_acting_as_its_number_meets_law_2_and_meets_law_1_only_on_turns_with_the_mirror_as_the_back_crossing
title: The hunt for the two laws: the round meets both and comes back; a link acting as its number meets law 2,
 and meets law 1 only on turns with the mirror as the back crossing
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 21:31 ("Send it to sib - seeker busy"), giving this seat the hunt advised in
 Sib's REVIEW of 21:25: look for the two local laws (the hop back undoes the hop; hops commute) in what is on file,
 in record 191 (a link acts as its number) and the strip's round (record 182). A direction, not a ruling; the
 reading teed up at 21:25 is read as held. Used: row 890's round and roundBack, row 891's
 the_round_the_other_way_undoes_the_round, row 895's four_rounds_come_back_to_nothing_done, row 546's hopMap and
 turnOf (a back hop is the crossing seen through the walking back), row 933's statement 3 (on a keeping link the
 mirrored back hop is multiplication by the mirror of the number), J3 as ruled (record 143, row 550: the number
 never comes back against its mirror).
status: PROVED (standard axioms at most). No definitions.
statement: in words.
 1. The round back undoes the round, either way round.
 2. On a context of rings, the round or round back on one ring commutes with the round or round back on any ring.
 3. But four rounds are nothing done: a run of count four comes back, so record 108's condition fails.
 4. Under record 191 a hop forward is multiplication by the link's number; seen through the mirror the hop back is
    multiplication by its mirror; with no walking back, by the number again.
 5. Law 2 from record 191: any two hops, forward or back, across any links, commute, for either walking back.
 6. A number whose two parts have product nought comes back against its mirror at the second power (not J3).
 7. Law 1 on numbers (out and back is nothing, with or without the mirror) forces that, so it breaks J3 at the link.
 8. With the mirror, out and back is multiplication by the size of the number, a whole number above nought.
 9. With no walking back, out and back is a whole number only off J3.
 10. On turns, a whole number above nought is nothing.
 11. So with the mirror, out across a link and back keeps every turn: law 1 on turns.
note: What the hunt finds. The round (record 182) meets both laws exactly, carried by the calculus, but it comes back
 after four, so it is a cycle and not an axis of the grid (1 to 3). A link acting as its number (record 191) meets
 law 2 exactly, for either walking back, because numbers commute (5). Law 1 is not met on numbers at any link that
 never comes back (7): on numbers, law 1 and J3 exclude each other. Law 1 is met on turns, and only with the mirror
 as the walking back (8 to 11; with none it fails off a cycle, 9); on numbers it holds up to the positive whole
 number |c|², the shape of call 37's positive scale. So of the two laws, law 2 is on file through record 191; law 1
 needs the place read as a turn and the back crossing read as the crossing seen through the mirror. On a keeping link
 that back crossing is the walk back of the hop for the real score (row 933, statement 3), so law 1 is the step Sib
 418 found not on file, that the hop back is the walk back, said on turns; W (record 188) left at record 191's landing
 because the circle's end no longer needs it, and this would bring its content back for the grid. Not shown: that the
 grid's hops are crossings of links; the action on turns typed as the grid of statement 9 of the sixth packet. No
 count change is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_with_each_link_acting_as_its_number_the_circles_end_needs_no_walking_back_and_on_a_reversing_link_the_mirrored_back_hop_is_not_the_walk_back_of_the_hop_forward
import Theorems.Thm_APFOccupant_the_strips_round_is_a_hold_one_to_one_its_reverse_three_rounds_and_a_record_is_the_form_settled_to_one_way_at_epsilon_while_holds_beside_it_change_and_cost_nothing

set_option autoImplicit false

namespace APFSib.MobiusOccupant.TheHuntForTheTwoLaws

open APFOccupant.StripForm APFOccupant.Crossings

/-! ### The strip's round (record 182) -/

/-- 1. **The round back undoes the round, either way round** (the master's
`the_round_the_other_way_undoes_the_round`, carried by the calculus under record 182). -/
theorem the_round_back_undoes_the_round {R : Type*} [Ring R] (x : R × R) :
    roundBack (round x) = x ∧ round (roundBack x) = x :=
  APFOccupant.StripForm.the_round_the_other_way_undoes_the_round x

/-- 2. **Rounds on the rings commute.** On a context of rings, the round or the round back on one ring commutes
with the round or the round back on any ring. -/
theorem rounds_on_the_rings_commute {R : Type*} [Ring R] {n : ℕ} (a b : Fin n × Bool) (v : Fin n → R × R) :
    (fun (g : Fin n × Bool) (u : Fin n → R × R) (k : Fin n) =>
        if k = g.1 then (if g.2 then round (u k) else roundBack (u k)) else u k) a
      ((fun (g : Fin n × Bool) (u : Fin n → R × R) (k : Fin n) =>
        if k = g.1 then (if g.2 then round (u k) else roundBack (u k)) else u k) b v) =
    (fun (g : Fin n × Bool) (u : Fin n → R × R) (k : Fin n) =>
        if k = g.1 then (if g.2 then round (u k) else roundBack (u k)) else u k) b
      ((fun (g : Fin n × Bool) (u : Fin n → R × R) (k : Fin n) =>
        if k = g.1 then (if g.2 then round (u k) else roundBack (u k)) else u k) a v) := by
  funext k
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  have e1 := fun x : R × R => (the_round_back_undoes_the_round x).1
  have e2 := fun x : R × R => (the_round_back_undoes_the_round x).2
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; cases s <;> cases t <;> simp [e1, e2]
  · subst hi; cases s <;> cases t <;> simp [hj]
  · subst hj; cases s <;> cases t <;> simp [hi]
  · simp [hi, hj]

/-- 3. **But the round comes back.** Four rounds are nothing done: a run of four forward rounds, with count four,
comes back, so record 108's condition fails for the round. -/
theorem four_rounds_come_back {R : Type*} [Ring R] : (round : R × R → R × R)^[4] = id :=
  APFOccupant.StripRecord.four_rounds_come_back_to_nothing_done

/-! ### A link acting as its number (record 191) -/

/-- 4. Under record 191 a hop forward across a link is multiplication by its number. Seen through the mirror, the
hop back is multiplication by the mirror of its number; with no walking back, it is multiplication by the number
again. -/
theorem the_hops_across_a_link_acting_as_its_number {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (l : L)
    (c : GaussianInt) (hc : ∀ z, cross l z = c * z) (z : GaussianInt) :
    hopMap cross (starRingEnd GaussianInt) (l, true) z = c * z ∧
      hopMap cross (starRingEnd GaussianInt) (l, false) z = star c * z ∧
      hopMap cross (RingHom.id GaussianInt) (l, false) z = c * z := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hopMap, if_true, hc]
  · simp only [hopMap, Bool.false_eq_true, if_false, starRingEnd_apply, hc, star_mul, star_star]; ring
  · simp only [hopMap, Bool.false_eq_true, if_false, RingHom.id_apply, hc]

/-- 5. **Law 2 from record 191.** Where every link acts as its number, any two hops, forward or back, across any
links, commute, whether the back hop is seen through the mirror or not. -/
theorem where_links_act_as_their_numbers_any_two_hops_commute {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (num : L → GaussianInt) (hact : ∀ l z, cross l z = num l * z) (σ : GaussianInt →+* GaussianInt)
    (hσ : σ = starRingEnd GaussianInt ∨ σ = RingHom.id GaussianInt) (a b : L × Bool) (z : GaussianInt) :
    hopMap cross σ a (hopMap cross σ b z) = hopMap cross σ b (hopMap cross σ a z) := by
  have hm : ∀ h : L × Bool, ∃ m : GaussianInt, ∀ y, hopMap cross σ h y = m * y := by
    intro h
    obtain ⟨l, s⟩ := h
    rcases hσ with rfl | rfl
    · cases s
      · exact ⟨star (num l), fun y => ((the_hops_across_a_link_acting_as_its_number cross l (num l)
          (hact l) y).2.1)⟩
      · exact ⟨num l, fun y => ((the_hops_across_a_link_acting_as_its_number cross l (num l) (hact l) y).1)⟩
    · cases s
      · exact ⟨num l, fun y => ((the_hops_across_a_link_acting_as_its_number cross l (num l)
          (hact l) y).2.2)⟩
      · exact ⟨num l, fun y => by simp only [hopMap, if_true, hact]⟩
  obtain ⟨ma, ha⟩ := hm a
  obtain ⟨mb, hb⟩ := hm b
  rw [ha, hb, ha, hb]; ring

/-- 6. A number whose two parts have product nought comes back against its mirror at the second power, so it does
not meet J3 (record 143: the number never comes back against its mirror). -/
theorem a_number_with_parts_of_product_nought_comes_back_at_two (c : GaussianInt) (h : c.re * c.im = 0) :
    c ^ 2 = star c ^ 2 := by
  apply Zsqrtd.ext
  · simp [pow_two, Zsqrtd.re_star, Zsqrtd.im_star]
  · simp [pow_two, Zsqrtd.re_star, Zsqrtd.im_star]; nlinarith [h]

/-- 7. **Law 1 on numbers and J3 exclude each other.** At a link acting as its number `c`, if the hop back undoes
the hop on numbers, seen through the mirror (`star c * c = 1`) or not (`c * c = 1`), then `c` comes back against
its mirror at the second power: J3 fails at that link. -/
theorem law_1_on_numbers_at_a_link_breaks_J3 (c : GaussianInt) (h : star c * c = 1 ∨ c * c = 1) :
    ∃ n : ℕ, 0 < n ∧ c ^ n = star c ^ n := by
  refine ⟨2, by norm_num, a_number_with_parts_of_product_nought_comes_back_at_two c ?_⟩
  rcases h with h | h
  · have hre := congrArg Zsqrtd.re h
    simp [Zsqrtd.re_star, Zsqrtd.im_star] at hre
    rcases eq_or_ne c.re 0 with h0 | h0
    · simp [h0]
    · have : c.im = 0 := by nlinarith [sq_nonneg c.im, sq_nonneg c.re, Int.one_le_abs h0, sq_abs c.re]
      simp [this]
  · have him := congrArg Zsqrtd.im h
    simp at him
    nlinarith [him]

/-- 8. **Law 1 up to a positive whole number, with the mirror.** Seen through the mirror, out across a link and back
is multiplication by the size of its number, a whole number above nought where the number is not nought (call 37's
positive scale). -/
theorem with_the_mirror_out_and_back_is_the_size_of_the_number {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (l : L) (c : GaussianInt) (hc : ∀ z, cross l z = c * z) (hc0 : c ≠ 0) (z : GaussianInt) :
    hopMap cross (starRingEnd GaussianInt) (l, false) (hopMap cross (starRingEnd GaussianInt) (l, true) z) =
      (Zsqrtd.norm c : GaussianInt) * z ∧ 0 < Zsqrtd.norm c := by
  obtain ⟨h1, h2, -⟩ := the_hops_across_a_link_acting_as_its_number cross l c hc
    (hopMap cross (starRingEnd GaussianInt) (l, true) z)
  refine ⟨?_, ?_⟩
  · rw [h2, (the_hops_across_a_link_acting_as_its_number cross l c hc z).1, Zsqrtd.norm_eq_mul_conj]; ring
  · rcases (Zsqrtd.norm_nonneg (by norm_num) c).lt_or_eq with h | h
    · exact h
    · exact absurd ((Zsqrtd.norm_eq_zero_iff (by norm_num : (-1 : ℤ) < 0) c).1 h.symm) hc0

/-- 9. **With no walking back, law 1 fails even up to scale at a J3 link.** If out across a link and back again,
with no mirror, is multiplication by a whole number, the link does not meet J3. -/
theorem with_no_walking_back_out_and_back_is_a_whole_number_only_off_J3 (c : GaussianInt) (k : ℤ)
    (h : c * c = k) : ∃ n : ℕ, 0 < n ∧ c ^ n = star c ^ n := by
  refine ⟨2, by norm_num, a_number_with_parts_of_product_nought_comes_back_at_two c ?_⟩
  have him := congrArg Zsqrtd.im h
  simp at him
  nlinarith [him]

/-- 10. **On turns, a positive whole number is nothing.** Multiplying by a whole number above nought keeps a
number's turn. So with the mirror, the hop back undoes the hop on turns (by 8). -/
theorem a_positive_whole_number_keeps_the_turn (k : ℕ) (hk : 0 < k) (z : GaussianInt) :
    turnOf ((k : GaussianInt) * z) = turnOf z := by
  have hkc : ((k : GaussianInt) : ℂ) = (k : ℂ) := by simp
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold turnOf
  have hmul : (((k : GaussianInt) * z : GaussianInt) : ℂ) = (k : ℂ) * (z : ℂ) := by
    rw [map_mul, hkc]
  by_cases hz : (z : ℂ) = 0
  · have : (((k : GaussianInt) * z : GaussianInt) : ℂ) = 0 := by rw [hmul, hz, mul_zero]
    rw [dif_pos this, dif_pos hz]
  · have hw : (((k : GaussianInt) * z : GaussianInt) : ℂ) ≠ 0 := by
      rw [hmul]; exact mul_ne_zero hk0 hz
    rw [dif_neg hw, dif_neg hz]
    congr 1
    apply Circle.ext
    simp only [Circle.ofConjDivSelf_coe, hmul, map_mul, map_natCast]
    field_simp

/-- 11. **Law 1 on turns, with the mirror.** At a link acting as a number that is not nought, out across it and back
again, seen through the mirror, keeps every number's turn. -/
theorem with_the_mirror_out_and_back_keeps_the_turn {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (l : L) (c : GaussianInt) (hc : ∀ z, cross l z = c * z) (hc0 : c ≠ 0) (z : GaussianInt) :
    turnOf (hopMap cross (starRingEnd GaussianInt) (l, false) (hopMap cross (starRingEnd GaussianInt) (l, true) z)) =
      turnOf z := by
  obtain ⟨e, hpos⟩ := with_the_mirror_out_and_back_is_the_size_of_the_number cross l c hc hc0 z
  rw [e]
  have : ((Zsqrtd.norm c : ℤ) : GaussianInt) = ((Zsqrtd.norm c).toNat : GaussianInt) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  rw [this]
  exact a_positive_whole_number_keeps_the_turn _ (by omega) z

end APFSib.MobiusOccupant.TheHuntForTheTwoLaws
