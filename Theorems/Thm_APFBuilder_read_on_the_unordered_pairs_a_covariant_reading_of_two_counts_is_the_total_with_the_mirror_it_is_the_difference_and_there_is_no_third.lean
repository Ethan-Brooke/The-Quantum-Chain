/-
name: APFBuilder_read_on_the_unordered_pairs_a_covariant_reading_of_two_counts_is_the_total_with_the_mirror_it_is_the_difference_and_there_is_no_third
title: Read on the unordered pairs, a covariant reading of two counts is the total; with the mirror it is the difference; and there is no third
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Sixteen ordered pairs of quarter turns fold to ten unordered ones, four of them on the edge.
 2. The total is read on the fold and keeps four values. The difference is read there only up to its sign.
 3. A reading that moves by a fixed step for each member, and tells two knocks from none, is the total or the difference
    if the change-over acts on it by any fixed rule; the total if it reads a pair and its change-over alike.
 4. One lap keeps the total, fixes two points and takes every other to its mirror across the core.
note: The strip of MSG 571. That a joint must be read on the fold is not shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheUnorderedPairsOfTwoCountsOfQuarterTurnsTheirTotalAndOneLap

set_option autoImplicit false

namespace Builder.Fold571

/-- The 16 ordered pairs fold to 10 unordered pairs. -/
theorem fold_count : (Finset.univ.image (fun p : Q × Q => s(p.1, p.2))).card = 10 := by decide

/-- Four of them lie on the fold line `a = b`, the strip's one edge. -/
theorem edge_count :
    ((Finset.univ.image (fun p : Q × Q => s(p.1, p.2))).filter Sym2.IsDiag).card = 4 := by
  decide

@[simp] theorem total_mk (a b : Q) : total s(a, b) = a + b := rfl

@[simp] theorem spread_mk (a b : Q) : spread s(a, b) = ({b - a, a - b} : Finset Q) := rfl

/-- The total keeps 4 values on the fold. -/
theorem total_values : (Finset.univ.image (fun p : Q × Q => total s(p.1, p.2))).card = 4 := by
  decide

/-- The difference up to sign keeps 3 values: one and three quarter turns merge. -/
theorem spread_values : (Finset.univ.image (fun p : Q × Q => spread s(p.1, p.2))).card = 3 := by
  decide

/-- The difference itself is not a function of the unordered pair. -/
theorem difference_not_on_fold : ¬ ∃ g : Sym2 Q → Q, ∀ a b, g s(a, b) = b - a := by
  rintro ⟨g, hg⟩
  have h1 := hg 0 1
  have h2 := hg 1 0
  rw [Sym2.eq_swap] at h1
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- A covariant reading is fixed by its value at `(0, 0)` and its two steps. -/
theorem covariant_form (f : Q → Q → Q) (p q : Q)
    (hp : ∀ a b, f (a + 1) b = f a b + p) (hq : ∀ a b, f a (b + 1) = f a b + q) (a b : Q) :
    f a b = f 0 0 + a * p + b * q := by
  have hA : ∀ (n : ℕ) (b : Q), f (n : Q) b = f 0 b + (n : Q) * p := by
    intro n b
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hp, ih]; ring
  have hB : ∀ m : ℕ, f 0 (m : Q) = f 0 0 + (m : Q) * q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, hq, ih]; ring
  have ha : ((a.val : ℕ) : Q) = a := ZMod.natCast_zmod_val a
  have hb : ((b.val : ℕ) : Q) = b := ZMod.natCast_zmod_val b
  rw [← ha, ← hb, hA, hB]
  ring

/-- The finite core of the classification: if equal readings stay equal under the exchange, the
two steps agree up to sign. -/
theorem steps_agree_up_to_sign :
    ∀ p q : Q, 2 * q ≠ 0 →
      (∀ a b a' b' : Q, a * p + b * q = a' * p + b' * q → b * p + a * q = b' * p + a' * q) →
      p = q ∨ p = -q := by
  decide

/-- **Only two readings.** A covariant, guarded reading on which the exchange acts by any fixed
rule `g` is the total or the difference. -/
theorem two_readings (f : Q → Q → Q) (p q : Q)
    (hp : ∀ a b, f (a + 1) b = f a b + p) (hq : ∀ a b, f a (b + 1) = f a b + q)
    (hguard : f 0 2 ≠ f 0 0) (g : Q → Q) (hg : ∀ a b, f b a = g (f a b)) :
    (p = q ∧ ∀ a b, f a b = f 0 0 + (a + b) * q) ∨
      (p = -q ∧ ∀ a b, f a b = f 0 0 + (b - a) * q) := by
  have hf := covariant_form f p q hp hq
  have h2 : 2 * q ≠ 0 := by
    intro h
    apply hguard
    rw [hf 0 2]
    have : (2 : Q) * q = 0 := h
    simp [this]
  have hwell : ∀ a b a' b' : Q, a * p + b * q = a' * p + b' * q →
      b * p + a * q = b' * p + a' * q := by
    intro a b a' b' h
    have e : f a b = f a' b' := by rw [hf a b, hf a' b', add_assoc, add_assoc, h]
    have e' : f b a = f b' a' := by rw [hg a b, hg a' b', e]
    rw [hf b a, hf b' a', add_assoc, add_assoc] at e'
    exact add_left_cancel e'
  rcases steps_agree_up_to_sign p q h2 hwell with h | h
  · left
    refine ⟨h, fun a b => ?_⟩
    rw [hf, h]
    ring
  · right
    refine ⟨h, fun a b => ?_⟩
    rw [hf, h]
    ring

/-- **Read on the fold, the reading is the total.** If a pair and its exchange read alike, the two
steps are equal. -/
theorem on_fold_is_total (f : Q → Q → Q) (p q : Q)
    (hp : ∀ a b, f (a + 1) b = f a b + p) (hq : ∀ a b, f a (b + 1) = f a b + q)
    (hs : ∀ a b, f a b = f b a) :
    p = q ∧ ∀ a b, f a b = f 0 0 + (a + b) * q := by
  have hf := covariant_form f p q hp hq
  have hpq : p = q := by
    have h := hs 1 0
    rw [hf 1 0, hf 0 1] at h
    simpa using h
  refine ⟨hpq, fun a b => ?_⟩
  rw [hf, hpq]
  ring

/-- **With the guard, the classes are the total's.** Two pairs read alike exactly when their
totals agree. -/
theorem fold_classes (f : Q → Q → Q) (p q : Q)
    (hp : ∀ a b, f (a + 1) b = f a b + p) (hq : ∀ a b, f a (b + 1) = f a b + q)
    (hs : ∀ a b, f a b = f b a) (hguard : f 0 2 ≠ f 0 0) (a b c d : Q) :
    f a b = f c d ↔ a + b = c + d := by
  obtain ⟨-, hf⟩ := on_fold_is_total f p q hp hq hs
  have h2 : 2 * q ≠ 0 := by
    intro h
    apply hguard
    rw [hf 0 2]
    have : (2 : Q) * q = 0 := h
    simp [this]
  rw [hf a b, hf c d, add_right_inj]
  have key : ∀ q : Q, 2 * q ≠ 0 → ∀ x y : Q, x * q = y * q ↔ x = y := by decide
  exact key q h2 (a + b) (c + d)

/-- **With the mirror, the reading is the difference.** If the exchange acts on the reading as
`x ↦ -x`, the two steps are opposite. -/
theorem mirror_is_difference (f : Q → Q → Q) (p q : Q)
    (hp : ∀ a b, f (a + 1) b = f a b + p) (hq : ∀ a b, f a (b + 1) = f a b + q)
    (hm : ∀ a b, f b a = -f a b) :
    p = -q ∧ ∀ a b, f a b = f 0 0 + (b - a) * q := by
  have hf := covariant_form f p q hp hq
  have h00 := hm 0 0
  have h10 := hm 1 0
  rw [hf 0 1, hf 1 0] at h10
  have hpq : p = -q := by linear_combination h10 - h00
  refine ⟨hpq, fun a b => ?_⟩
  rw [hf, hpq]
  ring

@[simp] theorem lap_mk (a b : Q) : lap s(a, b) = s(a + 2, b + 2) := rfl

/-- A lap keeps the total. -/
theorem lap_total (z : Sym2 Q) : total (lap z) = total z := by
  induction z using Sym2.ind with
  | h a b =>
    simp only [lap_mk, total_mk]
    revert a b
    decide

/-- A lap keeps the difference up to sign. -/
theorem lap_spread (z : Sym2 Q) : spread (lap z) = spread z := by
  induction z using Sym2.ind with
  | h a b =>
    simp only [lap_mk, spread_mk]
    have e1 : b + 2 - (a + 2) = b - a := by ring
    have e2 : a + 2 - (b + 2) = a - b := by ring
    rw [e1, e2]

/-- Two laps return every point. -/
theorem lap_lap (z : Sym2 Q) : lap (lap z) = z := by
  induction z using Sym2.ind with
  | h a b =>
    have h : ∀ x : Q, x + 2 + 2 = x := by decide
    simp only [lap_mk, h]

/-- **One lap fixes only the core.** The points kept by a lap are exactly `s(a, a + 2)`, that is
`s(0, 2)` and `s(1, 3)`, the two points on the core. -/
theorem lap_fixed (a b : Q) : lap s(a, b) = s(a, b) ↔ b = a + 2 := by
  rw [lap_mk, Sym2.eq_iff]
  revert a b
  decide

/-- **Every other point goes to its mirror across the core.** Off the core, a lap moves the
point, keeps its total and its unsigned difference, and lands on the other point that has both. -/
theorem lap_mirrors (a b : Q) (hb : b ≠ a + 2) :
    lap s(a, b) ≠ s(a, b) ∧ total (lap s(a, b)) = total s(a, b) ∧
      spread (lap s(a, b)) = spread s(a, b) :=
  ⟨fun h => hb ((lap_fixed a b).1 h), lap_total _, lap_spread _⟩

/-- In particular the edge: a lap takes each edge point `s(a, a)` to the edge point
`s(a + 2, a + 2)`, so the one edge goes twice round before it closes. -/
theorem lap_edge (a : Q) : lap s(a, a) = s(a + 2, a + 2) ∧ s(a + 2, a + 2) ≠ s(a, a) := by
  refine ⟨rfl, ?_⟩
  rw [Ne, Sym2.eq_iff]
  revert a
  decide

end Builder.Fold571
