/-
name: APFSib_if_the_rings_of_two_knocked_once_still_hold_a_sum_of_pairs_and_changing_over_and_both_knocking_reach_what_they_hold_as_holds_a_turn_of_either_is_the_same
title: If the rings of two, knocked once, still hold a sum of pairs, and changing over and both knocking reach what they hold as holds, a turn of either is the same
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10's second sentence from "and nothing more", Closet e6b81ef8f, 22 December 2026, on the author's word to him of 20:47, "Check the p10 logbook first"; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. changed_over_is_no_change: under `TwoHold`, changing the two over changes nothing that they hold.
 2. read_off_the_product, a_turn_of_either, both_is_a_half_turn: what they hold is read off the product, a knock of either is one and the same change, and a knock of both turns it over.
 3. one_number, it_is_their_own_knock: one number fixes every ring; and if a knock of one alone is a hold too, it is the rings' own knock, always forward or always back.
 4. asked_of_held_pairs: it is enough to ask the three of held pairs.
 5. the_product_passes, without_nothing_more, without_change_over, without_both_knock: the product meets them, and each is needed.
note: The three conditions are premises. `nothing_more` is a reading of P10's first sentence that is not classed. Which way round, the hand, is open, and nought passes. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHoldInRingsOnceKnockedStillASumOfPairsAndChangesThatGoWithTheKnock
import Theorems.Thm_APFSib_what_two_held_rings_hold_together_under_five_conditions_that_name_no_way_round_is_the_product_or_the_two_agreements_and_one_question_tells_them_apart
import Definitions.Def_APFSib_WhatTwoHeldRingsHoldTogetherAskedFiveThingsTheProductAndTheTwoAgreements

set_option autoImplicit false

namespace APFSib.NothingMoreThanPairs

open APFSib.WaysToHoldTogether

section

variable {W : Type*} [AddCommGroup W] {knock : W →+ W} {J : Joint →+ W}

theorem spread (J : Joint →+ W) (A : Joint) :
    J A = A 0 0 • J e00 + A 0 1 • J e01 + A 1 0 • J e10 + A 1 1 • J e11 := by
  have m : A = A 0 0 • e00 + A 0 1 • e01 + A 1 0 • e10 + A 1 1 • e11 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
  conv_lhs => rw [m]
  simp only [map_add, map_zsmul]

/-- The one step of arithmetic: no number of quarter turns is a whole number of times the thing itself. -/
theorem no_whole_number (turned : ∀ w, knock (knock w) = -w) (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (u : W) (n m : ℤ) (hn : n ≠ 0) (h : n • knock u = m • u) : u = 0 := by
  have k : n • (n • knock (knock u)) = n • (m • knock u) := by
    rw [← map_zsmul knock n (knock u), h, map_zsmul]
  rw [turned, smul_comm n m (knock u), h] at k
  have pos : 0 < n * n := mul_self_pos.mpr hn
  apply free (m * m + n * n) u (ne_of_gt (by nlinarith [mul_self_nonneg m]))
  have : (m * m + n * n) • u = m • m • u - n • n • (-u) := by module
  rw [this, ← k, sub_self]

theorem corners_alike (turned : ∀ w, knock (knock w) = -w) (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (h : TwoHold knock J) : J e01 = J e10 := by
  obtain ⟨P, hP, hJ⟩ := h.change_over
  obtain ⟨n, hn, B, hB⟩ := h.nothing_more (e01 - e10)
  have a1 : over (e01 - e10) = -(e01 - e10) := by decide
  have p1 : P (J (e01 - e10)) = -J (e01 - e10) := by rw [← hJ, a1, map_neg]
  have t : J (over B) = -(n • knock (J (e01 - e10))) := by rw [hJ, hB, map_zsmul, hP, p1, map_neg, smul_neg]
  have d : (2 * n) • knock (J (e01 - e10)) = J B - J (over B) := by rw [t, hB]; module
  have s : J B - J (over B) = (B 0 1 - B 1 0) • J (e01 - e10) := by
    rw [spread J B, spread J (over B), map_sub]; simp only [over]; module
  have z := no_whole_number turned free (J (e01 - e10)) (2 * n) (B 0 1 - B 1 0) (by omega) (by rw [← s, ← d])
  rw [map_sub, sub_eq_zero] at z; exact z

/-- **Changed over, they hold the same,** and not even the names of the rings change. -/
theorem changed_over_is_no_change (turned : ∀ w, knock (knock w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0) (h : TwoHold knock J) (A : Joint) :
    J (over A) = J A := by
  rw [spread J A, spread J (over A), corners_alike turned free h]; simp only [over]; module

theorem opposite_corners (turned : ∀ w, knock (knock w) = -w) (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (h : TwoHold knock J) : J e00 + J e11 = 0 := by
  obtain ⟨Q, hQ, hJ⟩ := h.both_knock
  obtain ⟨n, hn, B, hB⟩ := h.nothing_more (e00 + e11)
  have c := corners_alike turned free h
  have a1 : both (e00 + e11) = e00 + e11 := by decide
  have q1 : Q (J (e00 + e11)) = J (e00 + e11) := by rw [← hJ, a1]
  have t : J (both B) = n • knock (J (e00 + e11)) := by rw [hJ, hB, map_zsmul, hQ, q1]
  have s : J B + J (both B) = (B 0 0 + B 1 1) • J (e00 + e11) := by
    rw [spread J B, spread J (both B), map_add, c]; simp only [both, turnFirst, turnSecond]; simp; module
  have z := no_whole_number turned free (J (e00 + e11)) (2 * n) (B 0 0 + B 1 1) (by omega) (by rw [← s, t, hB]; module)
  rw [map_add] at z; exact z

/-- **It is read off the product.** With (x + iy) = (a - d) + i(b + c) the product of the joint, what they
hold is x times one thing and y times another, and nothing else of the joint is in it. -/
theorem read_off_the_product (turned : ∀ w, knock (knock w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0) (h : TwoHold knock J) (A : Joint) :
    J A = (A 0 0 - A 1 1) • J e00 + (A 0 1 + A 1 0) • J e01 := by
  have o := eq_neg_of_add_eq_zero_right (opposite_corners turned free h)
  rw [spread J A, o, ← corners_alike turned free h]; module

/-- **A turn of either is one and the same** change of what they hold. -/
theorem a_turn_of_either (turned : ∀ w, knock (knock w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0) (h : TwoHold knock J) (A : Joint) :
    J (turnFirst A) = J (turnSecond A) := by
  rw [read_off_the_product turned free h (turnFirst A), read_off_the_product turned free h (turnSecond A)]
  simp only [turnFirst, turnSecond]; simp; module

/-- **Record 235's words:** a quarter turn of both is a half turn of the joint. -/
theorem both_is_a_half_turn (turned : ∀ w, knock (knock w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0) (h : TwoHold knock J) (A : Joint) :
    J (both A) = -J A := by
  rw [read_off_the_product turned free h (both A), read_off_the_product turned free h A]
  simp only [both, turnFirst, turnSecond]; simp; module

/-- **One number is enough.** However many rings there are, what they hold is fixed by one number: the
second thing in `read_off_the_product` is had from the first and its knock. -/
theorem one_number (turned : ∀ w, knock (knock w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0) (h : TwoHold knock J) (some_ : J e00 ≠ 0) :
    ∃ k m n : ℤ, k ≠ 0 ∧ n ≠ 0 ∧ n • J e01 = k • knock (J e00) - m • J e00 := by
  obtain ⟨k, hk, B, hB⟩ := h.nothing_more e00
  rw [read_off_the_product turned free h B] at hB
  refine ⟨k, B 0 0 - B 1 1, B 0 1 + B 1 0, hk, ?_, by rw [← hB]; abel⟩
  intro z
  rw [z, zero_smul, add_zero] at hB
  exact some_ (no_whole_number turned free (J e00) k (B 0 0 - B 1 1) hk hB.symm)

/-- If a turn of one of them is a hold of what they hold as well, it is their rings' own knock, every time
forward or every time back. The hand is left open. -/
theorem it_is_their_own_knock (turned : ∀ w, knock (knock w) = -w)
    (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0) (h : TwoHold knock J)
    (one : ∃ L : W →+ W, Hold knock L ∧ ∀ A, J (turnFirst A) = L (J A)) :
    (∀ A, J (turnFirst A) = knock (J A)) ∨ (∀ A, J (turnFirst A) = -knock (J A)) := by
  obtain ⟨L, hL, hJ⟩ := one
  have r := read_off_the_product turned free h
  by_cases some_ : J e00 = 0
  · left
    have k : J e01 = 0 := by
      have t := hJ e00
      have a : turnFirst e00 = e10 := by decide
      rw [a, some_, map_zero, ← corners_alike turned free h] at t; exact t
    intro A; rw [r (turnFirst A), r A, some_, k]; simp
  · obtain ⟨k, m, n, hk, hn, e⟩ := one_number turned free h some_
    have l0 : L (J e00) = J e01 := by
      rw [← hJ, show turnFirst e00 = e10 by decide, corners_alike turned free h]
    have l1 : L (J e01) = -J e00 := by
      rw [corners_alike turned free h, ← hJ, show turnFirst e10 = -e00 by decide, map_neg]
    have f : n • (-J e00) = k • knock (J e01) - m • J e01 := by
      rw [← l1, ← map_zsmul, e, map_sub, map_zsmul, hL, map_zsmul, l0]
    have g : n • knock (J e01) = -(k • J e00) - m • knock (J e00) := by
      rw [← map_zsmul, e, map_sub, map_zsmul, turned, map_zsmul, smul_neg]
    have p : (2 * k * m) • knock (J e00) = (m * m + n * n - k * k) • J e00 := by
      have q1 : (n * n) • (-J e00) = k • (n • knock (J e01)) - m • (n • J e01) := by
        rw [mul_smul, f]; module
      rw [g, e] at q1
      have q2 : (2 * k * m) • knock (J e00) - (m * m + n * n - k * k) • J e00 =
          (n * n) • (-J e00) - (k • (-(k • J e00) - m • knock (J e00)) - m • (k • knock (J e00) - m • J e00)) := by module
      rw [← q1, sub_self] at q2; exact sub_eq_zero.mp q2
    have m0 : m = 0 := by
      by_contra hm
      exact some_ (no_whole_number turned free (J e00) (2 * k * m) _ (mul_ne_zero (mul_ne_zero two_ne_zero hk) hm) p)
    subst m0
    have n1 : n * n = k * k := by
      by_contra hne
      apply some_
      apply free (n * n - k * k) (J e00) (fun t => hne (by linarith))
      have := p; simp only [mul_zero, zero_smul, zero_add] at this; exact this.symm
    rw [zero_smul, sub_zero] at e
    rcases mul_self_eq_mul_self_iff.mp n1 with rfl | rfl
    · left
      have j1 : J e01 = knock (J e00) := by
        apply sub_eq_zero.mp; apply free n _ hn; rw [smul_sub, e, sub_self]
      intro A
      rw [r (turnFirst A), r A, map_add, map_zsmul, map_zsmul, j1, turned]
      simp only [turnFirst]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; module
    · right
      have j1 : J e01 = -knock (J e00) := by
        apply add_eq_zero_iff_eq_neg.mp; apply free k _ hk; rw [smul_add, ← e]; module
      intro A
      rw [r (turnFirst A), r A, map_add, map_zsmul, map_zsmul, j1, map_neg, turned]
      simp only [turnFirst]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; module

theorem four_times (A : Joint) : (4:ℤ) • A = (A 0 0 + A 0 1 + A 1 0 + A 1 1) • joint (0,0) +
    (-A 0 0 + A 0 1 - A 1 0 + A 1 1) • joint (0,1) + (-A 0 0 - A 0 1 + A 1 0 + A 1 1) • joint (1,0) +
    (A 0 0 - A 0 1 - A 1 0 + A 1 1) • joint (1,1) := by
  have j0 : joint (0,0) = ![![1,1],![1,1]] := by decide
  have j1 : joint (0,1) = ![![-1,1],![-1,1]] := by decide
  have j2 : joint (1,0) = ![![-1,-1],![1,1]] := by decide
  have j3 : joint (1,1) = ![![1,-1],![-1,1]] := by decide
  rw [j0, j1, j2, j3]
  funext i j
  fin_cases i <;> fin_cases j <;> (simp; ring)

/-- **It is enough to ask it of held pairs.** All three conditions are asked of two held rings alone. -/
theorem asked_of_held_pairs (free : ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0)
    (more : ∀ s, ∃ B, J B = knock (J (joint s)))
    (change : ∃ P : W →+ W, Hold knock P ∧ ∀ s, J (over (joint s)) = P (J (joint s)))
    (bothK : ∃ Q : W →+ W, Hold knock Q ∧ ∀ s, J (both (joint s)) = Q (J (joint s))) : TwoHold knock J := by
  have lift : ∀ f g : Joint →+ W, (∀ s, f (joint s) = g (joint s)) → ∀ A, f A = g A := by
    intro f g e A
    apply sub_eq_zero.mp; apply free 4 _ (by decide)
    rw [smul_sub, ← map_zsmul, ← map_zsmul, four_times A]
    simp only [map_add, map_zsmul, e]; abel
  let O : Joint →+ Joint := { toFun := over, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let D : Joint →+ Joint :=
    { toFun := both, map_zero' := by decide
      map_add' := fun x y => by
        funext i j; fin_cases i <;> fin_cases j <;> simp [both, turnFirst, turnSecond] <;> abel }
  obtain ⟨P, hP, eP⟩ := change
  obtain ⟨Q, hQ, eQ⟩ := bothK
  refine ⟨fun A => ⟨4, by decide, ?_⟩, ⟨P, hP, lift (J.comp O) (P.comp J) eP⟩, ⟨Q, hQ, lift (J.comp D) (Q.comp J) eQ⟩⟩
  choose B hB using more
  refine ⟨(A 0 0 + A 0 1 + A 1 0 + A 1 1) • B (0,0) + (-A 0 0 + A 0 1 - A 1 0 + A 1 1) • B (0,1) +
    (-A 0 0 - A 0 1 + A 1 0 + A 1 1) • B (1,0) + (A 0 0 - A 0 1 - A 1 0 + A 1 1) • B (1,1), ?_⟩
  rw [← map_zsmul, ← map_zsmul, four_times A]
  simp only [map_add, map_zsmul, hB]

end

theorem ring_turns_over : (∀ w, ring (ring w) = -w) ∧ ∀ (n : ℤ) (w : ℤ × ℤ), n ≠ 0 → n • w = 0 → w = 0 := by
  refine ⟨fun w => rfl, fun n w hn h => ?_⟩
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp at h1 h2
  ext
  · exact h1.resolve_left hn
  · exact h2.resolve_left hn

theorem the_product_passes : TwoHold ring theProduct where
  nothing_more A := ⟨1, one_ne_zero, ![![-(A 0 1 + A 1 0), A 0 0 - A 1 1],![0,0]], by simp [theProduct, ring]⟩
  change_over := ⟨AddMonoidHom.id _, fun _ => rfl, fun A => by ext <;> (simp [theProduct, over]; try ring)⟩
  both_knock := ⟨-AddMonoidHom.id _, fun _ => by simp, fun A => by
    ext <;> (simp [theProduct, both, turnFirst, turnSecond]; try ring)⟩

/-- Without `nothing_more`: the mirror on one ring and its own mirror on another (Seeker 339's design).
Changed over, only the names of the rings change, and even a turn of one alone reaches it as a hold. It
holds two rings that no sum of pairs can bring to their next knock, and the two turns differ. -/
theorem without_nothing_more :
    (∃ P : _ →+ _, Hold rings P ∧ ∀ A, theMirrorTwice (over A) = P (theMirrorTwice A)) ∧
    (∃ Q : _ →+ _, Hold rings Q ∧ ∀ A, theMirrorTwice (both A) = Q (theMirrorTwice A)) ∧
    (∃ L : _ →+ _, Hold rings L ∧ ∀ A, theMirrorTwice (turnFirst A) = L (theMirrorTwice A)) ∧
    (¬ ∃ n : ℤ, n ≠ 0 ∧ ∃ B, theMirrorTwice B = n • rings (theMirrorTwice e00)) ∧
    theMirrorTwice (turnFirst e00) ≠ theMirrorTwice (turnSecond e00) := by
  refine ⟨⟨(AddMonoidHom.snd _ _).prod (AddMonoidHom.fst _ _), fun _ => rfl, fun A => rfl⟩,
    ⟨AddMonoidHom.id _, fun _ => rfl, fun A => ?_⟩, ⟨ring.prodMap (-ring), fun _ => by simp [rings], fun A => ?_⟩, ?_, by decide⟩
  · ext <;> (simp [theMirrorTwice, theMirror, over, both, turnFirst, turnSecond]; try ring)
  · ext <;> (simp [theMirrorTwice, theMirror, over, turnFirst, ring]; try ring)
  · rintro ⟨n, hn, B, h⟩
    simp [theMirrorTwice, theMirror, over, rings, ring, e00] at h
    omega

/-- Without `change_over`: both sheets kept, the product on one ring and the mirror on another. -/
theorem without_change_over :
    (∀ A, ∃ B, bothSheets B = rings (bothSheets A)) ∧
    (∃ Q : _ →+ _, Hold rings Q ∧ ∀ A, bothSheets (both A) = Q (bothSheets A)) ∧
    bothSheets (turnFirst e00) ≠ bothSheets (turnSecond e00) := by
  refine ⟨fun A => ⟨turnFirst A, ?_⟩, ⟨(-AddMonoidHom.id _).prodMap (AddMonoidHom.id _), fun _ => by simp [rings],
    fun A => ?_⟩, by decide⟩
  · ext <;> simp [bothSheets, theProduct, theMirror, rings, ring, turnFirst] <;> ring
  · ext <;> simp [bothSheets, theProduct, theMirror, both, turnFirst, turnSecond] <;> ring

/-- Without `both_knock`: Void's receiver that keeps the first sign as well. -/
theorem without_both_knock :
    (∀ A, ∃ B, withTheFirstSign B = ring (withTheFirstSign A)) ∧
    (∃ P : _ →+ _, Hold ring P ∧ ∀ A, withTheFirstSign (over A) = P (withTheFirstSign A)) ∧
    (¬ ∃ Q : _ →+ _, Hold ring Q ∧ ∀ A, withTheFirstSign (both A) = Q (withTheFirstSign A)) ∧
    withTheFirstSign (turnFirst e01) ≠ withTheFirstSign (turnSecond e01) := by
  refine ⟨fun A => ⟨![![0, A 0 0 - A 1 1 + A 0 0],![0, A 0 1 + A 1 0]], by simp [withTheFirstSign, ring]⟩,
    ⟨AddMonoidHom.id _, fun _ => rfl, fun A => by ext <;> (simp [withTheFirstSign, over]; try ring)⟩, ?_, by decide⟩
  rintro ⟨Q, hQ, e⟩
  -- the two corners give 2 and -1 one way, and must give them the other way over
  have a := e e00; have b := e e11
  have a' : withTheFirstSign e00 = (2:ℤ) • (-withTheFirstSign e11) := by decide
  rw [a', map_zsmul, map_neg, ← b] at a
  exact absurd a (by decide)

end APFSib.NothingMoreThanPairs
