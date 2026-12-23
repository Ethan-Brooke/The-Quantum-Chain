/-
name: APFBuilder_if_a_knock_of_one_ring_and_a_heading_turn_of_the_first_occupant_are_holds_of_what_two_hold_the_conditions_give_one_shared_turn_on_any_number_of_rings
title: If a knock of one ring and a heading turn of the first occupant are holds of what two hold, the conditions give one shared turn on any number of rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on Auditor 297's question whether the rules on file carry the interchange of one occupant's two headings; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. knockRing_knocks_one_ring, headTurn_turns_the_headings: on held rings the two moves are the ruled ones, a knock of one ring alone and a heading turn of two.
 2. the_interchange_is_a_heading_turn_and_two_knocks: the interchange that Auditor 297 asks for is a heading turn and then one ring knocked twice.
 3. a_turn_of_either_is_the_same, a_turn_of_both_is_a_half_turn: let what they hold add. If their joint's rings knocked once still hold a sum of pairs, changing the two over is a hold of it, and so are
    the first's knock of one ring and its heading turn (`HeldByTwo`), then a turn of all the rings of either is one and the same change of it, for any finite number of rings each.
 4. the_product_meets_it: the product of each pair of rings meets all of this.
 5. in_her_control_only_the_heading_turn_fails: the reading M of row 4459 meets everything but the heading turn.
 6. without_change_over_the_mirror_meets_the_rest: the mirror meets everything but the change-over, and its two turns are opposite.
 7. fixed_by_what_they_hold_is_not_enough: with two rings each, the whole raw joint has a knock that meets closure and change-over, and whatever is done to it is fixed by it, yet the two turns differ.
note: That a hold of the one is a hold of what the two hold is a premise about the world: the covariance of MSG 566, classed so by Auditor 238. It names no way round and no shared turn, and the mirror meets it. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TwoOccupantsWithAnyNumberOfRingsAndHoldsOfTheFirstThatAreHoldsOfWhatTheTwoHold
import Theorems.Thm_APFAuditor_with_two_headings_on_each_side_the_three_conditions_can_all_be_met_and_the_turns_of_the_two_differ_and_changing_one_members_headings_over_is_what_fails
import Definitions.Def_APFAuditor_FourRawBlocksOfTwoMembersWithTwoHeadingsEachAndAReadingThatMeetsTheThreeConditions

set_option autoImplicit false

namespace APFBuilder.HoldsOfOne

open APFSib.NothingMoreThanPairs APFSib.WaysToHoldTogether

variable {I : Type*} [DecidableEq I]

/-- **They are the ruled moves.** On held rings, `knockRing` knocks that ring of the first and no other. -/
theorem knockRing_knocks_one_ring (k : I) (z w : I → ZMod 4) :
    knockRing k (pairs z w) = pairs (Function.update z k (z k + 1)) w := by
  funext i j
  by_cases h : i = k
  · subst h; simp [knockRing, pairs, (they_are_the_knocks _ _).1]
  · simp [knockRing, pairs, h]

/-- On held rings, `headTurn` puts ring `k`'s place, two knocks on, on ring `j`, and ring `j`'s on ring `k`. -/
theorem headTurn_turns_the_headings (j k : I) (z w : I → ZMod 4) :
    headTurn j k (pairs z w) = pairs (fun i => if i = j then z k + 2 else if i = k then z j else z i) w := by
  have t : ∀ a b : ZMod 4, joint (a + 2, b) = -joint (a, b) := by decide
  funext i l
  by_cases h : i = j
  · simp [headTurn, pairs, h, t]
  · by_cases h' : i = k
    · subst h'; simp [headTurn, pairs, h]
    · simp [headTurn, pairs, h, h']

/-- **The interchange that Auditor 297 asks for is two ruled holds,** one after the other: the heading turn, and then
one ring knocked twice (row 752's word, on the joint). -/
theorem the_interchange_is_a_heading_turn_and_two_knocks (j k : I) (h : j ≠ k) (A : Blocks I) :
    knockRing j (knockRing j (headTurn j k A)) = fun i l => A (Equiv.swap j k i) l := by
  have t : ∀ X : Joint, turnFirst (turnFirst X) = -X := by
    intro X; funext a b; fin_cases a <;> simp [turnFirst]
  funext i l
  by_cases e : i = j
  · subst e; simp [knockRing, headTurn, t]
  · by_cases e' : i = k
    · subst e'; simp [knockRing, headTurn, e]
    · simp [knockRing, headTurn, e, e', Equiv.swap_apply_of_ne_of_ne e e']

section

variable {W : Type*} [AddCommGroup W] {K : W →+ W} {J : Blocks I →+ W}

omit [DecidableEq I] in
theorem IsHoldOf.comp {f g : Blocks I → Blocks I} (a : IsHoldOf K J f) (b : IsHoldOf K J g) :
    IsHoldOf K J (fun A => f (g A)) := by
  obtain ⟨P, hP, p⟩ := a; obtain ⟨Q, hQ, q⟩ := b
  exact ⟨P.comp Q, fun w => by simp [hQ w, hP (Q w)], fun A => by simp [p, q]⟩

theorem twice (X : Joint) : turnFirst (turnFirst X) = -X := by
  funext a b; fin_cases a <;> simp [turnFirst]

theorem rowOver_eq (k : I) (A : Blocks I) (i j : I) : rowOver k A i j = if i = k then -A i j else A i j := by
  by_cases h : i = k <;> simp [rowOver, knockRing, h, twice]

theorem turn_nought : turnFirst (0 : Joint) = 0 := by decide

theorem over_nought : over (0 : Joint) = 0 := rfl

theorem over_over (X : Joint) : over (over X) = X := rfl

theorem over_neg (X : Joint) : over (-X) = -over X := rfl

theorem colOver_eq (k : I) (A : Blocks I) (i j : I) : colOver k A i j = if j = k then -A i j else A i j := by
  by_cases h : j = k <;> simp [colOver, across, rowOver_eq, h, over_over, over_neg]

/-- One raw joint can be reached alone, up to a whole number of times. -/
theorem alone (h : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • K (J A)) (o : IsHoldOf K J across)
    (r : ∀ k, IsHoldOf K J (knockRing k)) (k : I) (X : Joint) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ Y, J (put k k Y) = n • K (J (put k k X)) := by
  obtain ⟨P, hP, p⟩ := (r k).comp (r k)
  have c0 : IsHoldOf K J (colOver k) := o.comp (((r k).comp (r k)).comp o)
  obtain ⟨Q, hQ, q⟩ := c0
  obtain ⟨n, hn, B, hB⟩ := h (put k k X)
  have pX : P (J (put k k X)) = -J (put k k X) := by
    rw [← p, ← map_neg]; congr 1; funext i j
    show rowOver k _ i j = _
    rw [rowOver_eq]; by_cases e : i = k <;> simp [put, e]
  have qX : Q (J (put k k X)) = -J (put k k X) := by
    rw [← q, ← map_neg]; congr 1; funext i j
    rw [colOver_eq]; by_cases e : j = k <;> simp [put, e]
  have b1 : J (B - rowOver k B) = (2 * n) • K (J (put k k X)) := by
    rw [map_sub, show J (rowOver k B) = P (J B) from p B, hB, map_zsmul, hP, pX, map_neg]; module
  have b2 : J ((B - rowOver k B) - colOver k (B - rowOver k B)) = (2 * (2 * n)) • K (J (put k k X)) := by
    rw [map_sub, q, b1, map_zsmul, hQ, qX, map_neg]; module
  refine ⟨2 * (2 * n), by omega, (4 : ℤ) • B k k, ?_⟩
  rw [← b2]; congr 1; funext i j
  simp only [Pi.sub_apply, colOver_eq, rowOver_eq, put]
  by_cases e : i = k
  · by_cases e' : j = k
    · subst e; subst e'; funext x y; simp; ring
    · simp [e, e']
  · by_cases e' : j = k <;> simp [e, e']

theorem on_the_diagonal (turned : ∀ w, K (K w) = -w) (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (h : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • K (J A)) (o : IsHoldOf K J across)
    (r : ∀ k, IsHoldOf K J (knockRing k)) (k : I) (X : Joint) :
    J (put k k (turnFirst X)) = J (put k k (turnSecond X)) := by
  let j : Joint →+ W := J.comp
    { toFun := put k k
      map_zero' := by funext a b; simp [put]
      map_add' := fun X Y => by funext a b; by_cases e : a = k ∧ b = k <;> simp [put, e] }
  have t : TwoHold K j := by
    refine ⟨fun X => alone h o r k X, ?_, ?_⟩
    · obtain ⟨P, hP, p⟩ := o
      refine ⟨P, hP, fun X => ?_⟩
      show J (put k k (over X)) = P (J (put k k X))
      rw [← p]; congr 1; funext a b
      by_cases e : a = k <;> by_cases e' : b = k <;> simp [put, across, e, e'] <;> rfl
    · obtain ⟨P, hP, p⟩ := (r k).comp (o.comp ((r k).comp o))
      refine ⟨P, hP, fun X => ?_⟩
      show J (put k k (both X)) = P (J (put k k X))
      rw [← p]; congr 1; funext a b
      have t : both X = turnFirst (over (turnFirst (over X))) := by
        funext x y; fin_cases x <;> fin_cases y <;> simp [both, turnFirst, turnSecond, over]
      rw [show both X = _ from t]
      by_cases e : a = k <;> by_cases e' : b = k <;> simp [put, across, knockRing, e, e', turn_nought, over_nought]
  exact a_turn_of_either turned free t X

/-- **The theorem.** Two occupants, any number of rings each. If their joint's rings hold no more than sums of pairs,
changing the two over is a hold of what they hold, and the first's own holds are holds of what they hold, then a turn of
all the rings of either is one and the same change of it. -/
theorem a_turn_of_either_is_the_same [Fintype I] (turned : ∀ w, K (K w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0) (h : HeldByTwo K J) (A : Blocks I) :
    J (first A) = J (second A) := by
  have one : ∀ i j X, J (put i j (turnFirst X)) = J (put i j (turnSecond X)) := by
    intro i j X
    by_cases e : i = j
    · subst e; exact on_the_diagonal turned free h.nothing_more h.change_over h.ring i X
    · obtain ⟨Q, -, q⟩ := h.heading j i (Ne.symm e)
      have m : ∀ Y, put i j Y = headTurn j i (put j j Y) := by
        intro Y; funext a b
        by_cases x : a = j
        · subst x; simp [put, headTurn, e, Ne.symm e]
        · by_cases y : a = i
          · subst y; simp [put, headTurn, x]
          · simp [put, headTurn, x, y]
      rw [m, m, q, q, on_the_diagonal turned free h.nothing_more h.change_over h.ring j X]
  have s : ∀ B : Blocks I, B = ∑ i, ∑ j, put i j (B i j) := by
    intro B; funext a b
    simp only [Finset.sum_apply, put]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;> simp +contextual [eq_comm]
  rw [s (first A), s (second A)]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => one i j (A i j)

/-- **Record 235:** a turn of both is a half turn of what they hold. -/
theorem a_turn_of_both_is_a_half_turn [Fintype I] (turned : ∀ w, K (K w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0) (h : HeldByTwo K J) (A : Blocks I) :
    J (first (second A)) = -J A := by
  have c : first (second A) = second (first A) := by
    funext i j a b; fin_cases a <;> fin_cases b <;> simp [first, second, turnFirst, turnSecond]
  rw [c, ← a_turn_of_either_is_the_same turned free h, ← map_neg]
  congr 1; funext i j; exact twice _

end

theorem product_first (X : Joint) : theProduct (turnFirst X) = ring (theProduct X) := by
  ext <;> simp [theProduct, turnFirst, ring] <;> ring

/-- **The product meets it,** on any number of rings. -/
theorem the_product_meets_it : HeldByTwo allRings (products (I := I)) := by
  refine ⟨fun A => ⟨1, one_ne_zero, first A, ?_⟩, ⟨⟨⟨fun w i j => w j i, rfl⟩, fun _ _ => rfl⟩, fun w => rfl, fun A => ?_⟩, fun k => ?_, fun j k h => ?_⟩
  · rw [one_smul]; funext i j; exact product_first (A i j)
  · funext i j; ext
    · rfl
    · simp [products, theProduct, across, over]; ring
  · refine ⟨⟨⟨fun w i j => if i = k then ring (w i j) else w i j, ?_⟩, fun a b => ?_⟩, fun w => ?_, fun A => ?_⟩
    · funext i j; by_cases e : i = k <;> simp [e]
    · funext i j; by_cases e : i = k <;> simp [e]
    · funext i j; by_cases e : i = k <;> simp [allRings, e]
    · funext i j; by_cases e : i = k
      · simpa [products, knockRing, e] using product_first (A k j)
      · simp [products, knockRing, e]
  · refine ⟨⟨⟨fun w i l => if i = j then -w k l else if i = k then w j l else w i l, ?_⟩, fun a b => ?_⟩, fun w => ?_, fun A => ?_⟩
    · funext i l; by_cases e : i = j <;> by_cases e' : i = k <;> simp [e, e']
    · funext i l; by_cases e : i = j <;> by_cases e' : i = k <;> simp [e, e', Ne.symm h] <;> abel
    · funext i l; by_cases e : i = j <;> by_cases e' : i = k <;> simp [allRings, e, e', Ne.symm h]
    · funext i l; by_cases e : i = j <;> by_cases e' : i = k <;> simp [products, headTurn, e, e', Ne.symm h]

open APFAuditor.Four297 (K4) in
/-- **The heading turn is the one thing missing.** Auditor 297's reading holds no more than pairs, changing the two over is a
hold of it, and so is a knock of either ring of the first alone. The heading turn is not, and the two turns differ. -/
theorem in_her_control_only_the_heading_turn_fails :
    (∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, M B = n • K4 (M A)) ∧ IsHoldOf K4 M across ∧ (∀ k, IsHoldOf K4 M (knockRing k)) ∧
    (¬ ∃ p : APFAuditor.Four297.Out → APFAuditor.Four297.Out, ∀ A, M (headTurn 0 1 A) = p (M A)) ∧ ∃ A, M (first A) ≠ M (second A) := by
  refine ⟨fun A => ?_, ?_, fun k => ?_, ?_, ?_⟩
  · refine ⟨1, one_ne_zero, fun i j => if i = 0 then turnFirst (A i j) else -turnFirst (A i j), ?_⟩
    rw [one_smul]; exact APFAuditor.Four297.exactClosure (asFour A)
  · obtain ⟨P, hP, p⟩ := APFAuditor.Four297.passes.swap
    exact ⟨P, hP, fun A => p (asFour A)⟩
  · fin_cases k
    · refine ⟨(ring.prodMap ring).prodMap (AddMonoidHom.id _), fun w => ?_, fun A => ?_⟩
      · ext <;> simp [K4, rings, ring]
      · ext <;> simp [M, asFour, APFAuditor.Four297.M, knockRing, APFAuditor.Four297.barZ, over, turnFirst, theProduct, theMirror, ring] <;> ring
    · refine ⟨(AddMonoidHom.id _).prodMap ((-ring).prodMap (-ring)), fun w => ?_, fun A => ?_⟩
      · ext <;> simp [K4, rings, ring]
      · ext <;> simp [M, asFour, APFAuditor.Four297.M, knockRing, APFAuditor.Four297.barZ, over, turnFirst, theProduct, theMirror, ring] <;> ring
  · rintro ⟨p, h⟩
    have e : M (put 0 0 (e00 + e11)) = M 0 := by decide
    have n : M (headTurn 0 1 (put 0 0 (e00 + e11))) ≠ M (headTurn 0 1 0) := by decide
    exact n (by rw [h, h, e])
  · exact ⟨fun _ _ => joint (0, 0), by decide⟩

/-- **Changing the two over is needed.** The mirror of each pair meets all the rest, and its two turns are opposite. -/
theorem without_change_over_the_mirror_meets_the_rest :
    (∀ A : Blocks I, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, mirrors B = n • allRings (mirrors A)) ∧ (∀ k : I, IsHoldOf allRings mirrors (knockRing k)) ∧
    (∀ j k : I, j ≠ k → IsHoldOf allRings mirrors (headTurn j k)) ∧ ∀ A : Blocks I, mirrors (first A) = -mirrors (second A) := by
  have t : ∀ X : Joint, theMirror (turnFirst X) = ring (theMirror X) := by
    intro X; ext <;> (simp [theMirror, turnFirst, ring]; try ring)
  refine ⟨fun A => ⟨1, one_ne_zero, first A, ?_⟩, fun k => ?_, fun j k h => ?_, fun A => ?_⟩
  · rw [one_smul]; funext i j; exact t (A i j)
  · refine ⟨⟨⟨fun w i j => if i = k then ring (w i j) else w i j, ?_⟩, fun a b => ?_⟩, fun w => ?_, fun A => ?_⟩
    · funext i j; by_cases e : i = k <;> simp [e]
    · funext i j; by_cases e : i = k <;> simp [e]
    · funext i j; by_cases e : i = k <;> simp [allRings, e]
    · funext i j; by_cases e : i = k
      · simpa [mirrors, knockRing, e] using t (A k j)
      · simp [mirrors, knockRing, e]
  · refine ⟨⟨⟨fun w i l => if i = j then -w k l else if i = k then w j l else w i l, ?_⟩, fun a b => ?_⟩, fun w => ?_, fun A => ?_⟩
    · funext i l; by_cases e : i = j <;> by_cases e' : i = k <;> simp [e, e']
    · funext i l; by_cases e : i = j <;> by_cases e' : i = k <;> simp [e, e', Ne.symm h] <;> abel
    · funext i l; by_cases e : i = j <;> by_cases e' : i = k <;> simp [allRings, e, e', Ne.symm h]
    · funext i l; by_cases e : i = j <;> by_cases e' : i = k <;> simp [mirrors, headTurn, e, e', Ne.symm h]
  · funext i j; ext <;> (simp [mirrors, first, second, theMirror, turnFirst, turnSecond]; try ring)

/-- **To be fixed by what they hold is not enough, with two rings each.** Let the two hold the whole raw joint, all of it. It has a
knock, it holds no more than sums of pairs, changing the two over is a hold of it, and whatever is done to the joint is
fixed by what they hold. Yet a turn of the one and a turn of the other differ. So the moves have to be holds of what they
hold, and it is not enough that B01 fixes what they do. -/
theorem fixed_by_what_they_hold_is_not_enough :
    (∀ A, rawKnock (rawKnock A) = -A) ∧ (∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, AddMonoidHom.id (Blocks (Fin 2)) B = n • rawKnock (AddMonoidHom.id _ A)) ∧
    IsHoldOf rawKnock (AddMonoidHom.id (Blocks (Fin 2))) across ∧
    (∀ f : Blocks (Fin 2) → Blocks (Fin 2), ∀ A B, AddMonoidHom.id (Blocks (Fin 2)) A = AddMonoidHom.id _ B → AddMonoidHom.id (Blocks (Fin 2)) (f A) = AddMonoidHom.id _ (f B)) ∧
    ∃ A : Blocks (Fin 2), first A ≠ second A := by
  refine ⟨fun A => ?_, fun A => ⟨1, one_ne_zero, rawKnock A, (one_smul ℤ _).symm⟩, ⟨⟨⟨across, rfl⟩, fun _ _ => rfl⟩, fun A => ?_, fun _ => rfl⟩,
    fun f A B h => congrArg f h, ⟨fun _ _ => joint (0, 0), by decide⟩⟩
  · funext i j a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [rawKnock]
  · show across (rawKnock A) = rawKnock (across A)
    funext i j a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [rawKnock, across, over]

end APFBuilder.HoldsOfOne
