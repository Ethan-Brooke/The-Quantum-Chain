/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_a_carrying_that_takes_the_reverse_to_the_reverse_and_changes_a_knocked_number_by_one_common_number_goes_with_one_of_six_quarter_turns_and_each_of_the_six_is_met
title: A carrying of numbers that takes a number's reverse to the reverse, and changes the carrying of a knocked
 number by one common number from the near side, goes with one of six quarter turns, unless it carries every number
 to nought; and each of the six is met by some carrying
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 06:03 Pacific: "Yes", to this seat's question of
 2026-12-07 22:43: "Shall I type the 13:28 route next, so we can try to keep the count at 39?" A direction; not a
 ruling. NOTE 448, section 3: the route by hand. The author's ruling of 20 November 13:28 HST: "Yes and yes", the
 second yes to "Does a way's carrying go with the quarter turn?". Under the ends this ruling is cited by no module
 (NOTE 448). Record 122: the knock is the occupant's own step of re-entry, and it is the turn in place by the unit.
 The rule's numbers multiply as on file (APFPaper6.TurnRule3.qmul); their weight is the sum of the four squares.
status: PROVED, of the definitions on file. The two premises of statement 2 are hypotheses, named in the note.
statement: in words. A number has four parts; the knock is the turn in place by the unit, turnInPlace (0, 1, 0, 0);
 a number's reverse has every part reversed. A carrying is any map of numbers.
 1. The knock taken twice is the reverse.
 2. Let a carrying take every number's reverse to the reverse of what it takes the number to, and let there be one
    number L such that, for every number, the carrying of the knocked number is L times the carrying of the number,
    from the near side. Then either the carrying takes every number to nought, or L times L is minus one.
 3. The whole numbers L with L times L minus one are exactly six: the unit on the first, second or third of the
    three last parts, or its reverse. The first pair is the knock and the knock reversed.
 4. Each of the six is met: for each, some number u that is not nought makes the carrying "u times, from the near
    side" one with that L. For the knock, u is one; for the knock reversed, u is the unit on the second of the three
    last parts; for the other four, u is one plus or minus a unit on one of those parts.
note: What it shows. The ruling of 20 November 13:28, that a way's carrying goes with the quarter turn, is statement
 2's L being the knock. So 13:28 comes to three things: premise (a), that a carrying takes the reverse to the reverse
 (it follows from adding, 20 November 13:10 HST, which is among the 39); premise (b), that one common number L
 relates the carrying of a knocked number to the carrying of the number, for every number; and the choice of L among
 the six. The knock against the knock reversed is the hand, which is unseen on file. The other four, quarter turns
 about the other two axes, are met by carryings too (statement 4), so nothing here excludes them. Premise (b) is
 this seat's reading of B01 with the common knock unseen: the knocked state and the state are one object, so their
 carryings are one object, taken here as one common number between them. Neither that reading, nor that the
 common knock is unseen by every continuation, is checked against the 39 here. WHAT IT DOES NOT SHOW. That 13:28
 is derived: premise (b) and the choice among the six remain. That the count of 39 holds with the derived step
 under the chain. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_ATurnInPlace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFOne.CarryingAndTheKnock

open APFPaper6.TurnRule3 (Num4 qmul weight turnInPlace)

theorem numbers_multiply_whichever_two_are_taken_first (a b c : Num4) :
    qmul (qmul a b) c = qmul a (qmul b c) := by
  simp only [qmul]
  congr 1 <;> ring

theorem the_weight_of_a_product_is_the_product_of_the_weights (a b : Num4) :
    weight (qmul a b) = weight a * weight b := by
  simp only [weight, qmul]
  ring

theorem a_number_of_weight_nought_is_nought (a : Num4) (h : weight a = 0) : a = ⟨0, 0, 0, 0⟩ := by
  simp only [weight] at h
  have hr : a.r = 0 := by nlinarith [sq_nonneg a.r, sq_nonneg a.x, sq_nonneg a.y, sq_nonneg a.z]
  have hx : a.x = 0 := by nlinarith [sq_nonneg a.r, sq_nonneg a.x, sq_nonneg a.y, sq_nonneg a.z]
  have hy : a.y = 0 := by nlinarith [sq_nonneg a.r, sq_nonneg a.x, sq_nonneg a.y, sq_nonneg a.z]
  have hz : a.z = 0 := by nlinarith [sq_nonneg a.r, sq_nonneg a.x, sq_nonneg a.y, sq_nonneg a.z]
  cases a
  simp_all

/-- **1. The knock taken twice is the reverse.** -/
theorem the_knock_taken_twice_is_the_reverse (q : Num4) :
    turnInPlace ⟨0, 1, 0, 0⟩ (turnInPlace ⟨0, 1, 0, 0⟩ q) = ⟨-q.r, -q.x, -q.y, -q.z⟩ := by
  simp only [turnInPlace, qmul]
  congr 1 <;> ring

/-- **2. A carrying that takes the reverse to the reverse, and changes a knocked number's carrying by one common
number `L` from the near side, carries every number to nought or has `L` times `L` minus one.** -/
theorem a_carrying_that_takes_the_reverse_to_the_reverse_and_changes_a_knocked_numbers_carrying_by_one_number
    (C : Num4 → Num4) (L : Num4)
    (hrev : ∀ q : Num4, C ⟨-q.r, -q.x, -q.y, -q.z⟩ = ⟨-(C q).r, -(C q).x, -(C q).y, -(C q).z⟩)
    (hL : ∀ q : Num4, C (turnInPlace ⟨0, 1, 0, 0⟩ q) = qmul L (C q)) :
    (∀ q, C q = ⟨0, 0, 0, 0⟩) ∨ qmul L L = ⟨-1, 0, 0, 0⟩ := by
  rcases Classical.em (∀ q, C q = ⟨0, 0, 0, 0⟩) with hall | hall
  · exact Or.inl hall
  right
  obtain ⟨q, hq⟩ := Classical.not_forall.1 hall
  have e1 : C (turnInPlace ⟨0, 1, 0, 0⟩ (turnInPlace ⟨0, 1, 0, 0⟩ q)) = qmul (qmul L L) (C q) := by
    rw [hL, hL, numbers_multiply_whichever_two_are_taken_first]
  rw [the_knock_taken_twice_is_the_reverse, hrev] at e1
  have hz : qmul ⟨(qmul L L).r + 1, (qmul L L).x, (qmul L L).y, (qmul L L).z⟩ (C q) = ⟨0, 0, 0, 0⟩ := by
    have h1 := congrArg Num4.r e1
    have h2 := congrArg Num4.x e1
    have h3 := congrArg Num4.y e1
    have h4 := congrArg Num4.z e1
    simp only [qmul] at h1 h2 h3 h4 ⊢
    congr 1 <;> linarith
  have hw := the_weight_of_a_product_is_the_product_of_the_weights
    ⟨(qmul L L).r + 1, (qmul L L).x, (qmul L L).y, (qmul L L).z⟩ (C q)
  rw [hz] at hw
  have hprod : weight (⟨(qmul L L).r + 1, (qmul L L).x, (qmul L L).y, (qmul L L).z⟩ : Num4) * weight (C q) = 0 := by
    rw [← hw]
    rfl
  have hyw : weight (C q) ≠ 0 := fun h => hq (a_number_of_weight_nought_is_nought (C q) h)
  have hmw := (mul_eq_zero.1 hprod).resolve_right hyw
  have h0 := a_number_of_weight_nought_is_nought _ hmw
  have e2 : (qmul L L).r + 1 = 0 := congrArg Num4.r h0
  have e3 : (qmul L L).x = 0 := congrArg Num4.x h0
  have e4 : (qmul L L).y = 0 := congrArg Num4.y h0
  have e5 : (qmul L L).z = 0 := congrArg Num4.z h0
  rw [show qmul L L = ⟨(qmul L L).r, (qmul L L).x, (qmul L L).y, (qmul L L).z⟩ from rfl, e3, e4, e5,
    show (qmul L L).r = -1 by omega]

/-- **3. The whole numbers whose square is minus one are exactly six.** -/
theorem the_whole_numbers_whose_square_is_minus_one_are_six (L : Num4) :
    qmul L L = ⟨-1, 0, 0, 0⟩ ↔
      L = ⟨0, 1, 0, 0⟩ ∨ L = ⟨0, -1, 0, 0⟩ ∨ L = ⟨0, 0, 1, 0⟩ ∨ L = ⟨0, 0, -1, 0⟩ ∨
        L = ⟨0, 0, 0, 1⟩ ∨ L = ⟨0, 0, 0, -1⟩ := by
  constructor
  · intro h
    have h1 := congrArg Num4.r h
    have h2 := congrArg Num4.x h
    have h3 := congrArg Num4.y h
    have h4 := congrArg Num4.z h
    simp only [qmul] at h1 h2 h3 h4
    have hr : L.r = 0 := by nlinarith [sq_nonneg L.r, sq_nonneg L.x, sq_nonneg L.y, sq_nonneg L.z]
    rw [hr] at h1
    have hsum : L.x ^ 2 + L.y ^ 2 + L.z ^ 2 = 1 := by nlinarith
    have bx : -1 ≤ L.x ∧ L.x ≤ 1 := by constructor <;> nlinarith [sq_nonneg L.y, sq_nonneg L.z]
    have by' : -1 ≤ L.y ∧ L.y ≤ 1 := by constructor <;> nlinarith [sq_nonneg L.x, sq_nonneg L.z]
    have bz : -1 ≤ L.z ∧ L.z ≤ 1 := by constructor <;> nlinarith [sq_nonneg L.x, sq_nonneg L.y]
    obtain ⟨r, x, y, z⟩ := L
    simp only at hr hsum bx by' bz ⊢
    subst hr
    obtain ⟨bx1, bx2⟩ := bx
    obtain ⟨by1, by2⟩ := by'
    obtain ⟨bz1, bz2⟩ := bz
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

/-- **4. Each of the six is met by a carrying "u times, from the near side", with u not nought.** -/
theorem each_of_the_six_quarter_turns_is_met_by_some_carrying :
    ∀ L ∈ [(⟨0, 1, 0, 0⟩ : Num4), ⟨0, -1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩],
      ∃ u : Num4, u ≠ ⟨0, 0, 0, 0⟩ ∧
        ∀ q : Num4, qmul u (turnInPlace ⟨0, 1, 0, 0⟩ q) = qmul L (qmul u q) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨1, 0, 0, 0⟩, by decide, fun q => ?_⟩
    simp only [turnInPlace, qmul]; congr 1 <;> ring
  · refine ⟨⟨0, 0, 1, 0⟩, by decide, fun q => ?_⟩
    simp only [turnInPlace, qmul]; congr 1 <;> ring
  · refine ⟨⟨1, 0, 0, 1⟩, by decide, fun q => ?_⟩
    simp only [turnInPlace, qmul]; congr 1 <;> ring
  · refine ⟨⟨1, 0, 0, -1⟩, by decide, fun q => ?_⟩
    simp only [turnInPlace, qmul]; congr 1 <;> ring
  · refine ⟨⟨1, 0, -1, 0⟩, by decide, fun q => ?_⟩
    simp only [turnInPlace, qmul]; congr 1 <;> ring
  · refine ⟨⟨1, 0, 1, 0⟩, by decide, fun q => ?_⟩
    simp only [turnInPlace, qmul]; congr 1 <;> ring

end APFOne.CarryingAndTheKnock
