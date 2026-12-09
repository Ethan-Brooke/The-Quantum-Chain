/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_carrying_that_adds_and_goes_with_the_quarter_turn_is_multiplying_by_one_number
title: A carrying of two-part whole numbers that adds and that goes with the quarter turn is multiplying by one two-part number, so two such carryings one after the other multiply their numbers; multiplying by a number is such a carrying; and adding alone does not give it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TurnRule (pass 60), for the product of two pairs; Def_APFPaper6_PairsOfWays (pass
 63), for the mirror. The author, 2026-11-20 13:10 HST: "Both of your sentences are approved, let’s try
 to derive them and type the lead next"; the first of the two sentences is "Numbers multiply along a way
 and add where ways meet." Paper 5 Supplement v7.33, 1686-1705, for the quarter turn. The pull-back
 seat's ruling record of 2026-11-19 09:47 HST, read as data, for "Collections of ways add. Supplied."
consumes_inputs: none.
statement: a carrying is any map of pairs of whole numbers to pairs of whole numbers. It adds when the
 carrying of a sum is the sum of the carryings. It goes with the quarter turn when carrying the quarter
 turn of a number gives the quarter turn of what the number is carried to; the quarter turn of a pair
 is its product with (0, 1). (a_carrying_that_adds_carries_nothing_to_nothing,
 a_carrying_that_adds_carries_the_reverse_to_the_reverse, a_carrying_that_adds_carries_whole_multiples)
 a carrying that adds carries (0, 0) to (0, 0), the reverse to the reverse, and every whole multiple to
 that multiple. (a_carrying_that_adds_and_goes_with_the_quarter_turn_is_multiplying_by_one_number) if
 it also goes with the quarter turn, it is the product with the pair it carries (1, 0) to.
 (two_such_carryings_one_after_the_other_multiply_their_numbers) two of them, one after the other, are
 the product with the product of their two pairs.
 (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn) the product with any pair adds and goes
 with the quarter turn. CONTROL (the_mirror_adds_and_is_multiplying_by_no_number): the mirror adds, does
 not go with the quarter turn, and is the product with no pair.
reading: of the approved sentence "Numbers multiply along a way and add where ways meet", the first
 half follows from the second with one more condition. If what a way holds is carried record by record
 so that meeting comes through as adding, and the carrying goes with the quarter turn, then each record
 multiplies by one number and a way multiplies by the product of its records' numbers.
not_claimed: that numbers add where ways meet. NOT DERIVED here. That a carrying adds: it is what
 "add where ways meet" gives once a collection of ways is carried way by way, and that step is not
 typed. That a carrying goes with the quarter turn: a CONDITION, not ruled in this form; it is K4's
 "commuting" said of one way. That what a way holds is a pair of whole numbers: the author's ruling of
 2026-11-19 13:31 HST gives one two-part number; whole numbers are this seat's. Anything about what is
 counted, a chance, or Born.
-/
import Definitions.Def_APFPaper6_PairsOfWays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem a_carrying_that_adds_carries_nothing_to_nothing (f : ℤ × ℤ → ℤ × ℤ)
    (hadd : ∀ x y : ℤ × ℤ, f (x.1 + y.1, x.2 + y.2) = ((f x).1 + (f y).1, (f x).2 + (f y).2)) :
    f (0, 0) = (0, 0) := by
  have h := hadd (0, 0) (0, 0)
  simp only [add_zero] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  exact Prod.ext (by simp only; linarith) (by simp only; linarith)

theorem a_carrying_that_adds_carries_the_reverse_to_the_reverse (f : ℤ × ℤ → ℤ × ℤ)
    (hadd : ∀ x y : ℤ × ℤ, f (x.1 + y.1, x.2 + y.2) = ((f x).1 + (f y).1, (f x).2 + (f y).2))
    (v : ℤ × ℤ) : f (-v.1, -v.2) = (-(f v).1, -(f v).2) := by
  have h := hadd v (-v.1, -v.2)
  simp only [add_neg_cancel] at h
  rw [a_carrying_that_adds_carries_nothing_to_nothing f hadd] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  exact Prod.ext (by simp only; linarith) (by simp only; linarith)

theorem a_carrying_that_adds_carries_whole_multiples (f : ℤ × ℤ → ℤ × ℤ)
    (hadd : ∀ x y : ℤ × ℤ, f (x.1 + y.1, x.2 + y.2) = ((f x).1 + (f y).1, (f x).2 + (f y).2))
    (n : ℤ) (v : ℤ × ℤ) : f (n * v.1, n * v.2) = (n * (f v).1, n * (f v).2) := by
  induction n using Int.induction_on with
  | zero => simpa using a_carrying_that_adds_carries_nothing_to_nothing f hadd
  | succ k ih =>
    have h := hadd ((k : ℤ) * v.1, (k : ℤ) * v.2) v
    simp only at h
    rw [ih] at h
    have e : (((k : ℤ) + 1) * v.1, ((k : ℤ) + 1) * v.2) =
        ((k : ℤ) * v.1 + v.1, (k : ℤ) * v.2 + v.2) := by
      apply Prod.ext <;> dsimp only <;> ring
    rw [e, h]
    apply Prod.ext <;> dsimp only <;> ring
  | pred k ih =>
    have h := hadd (-(k : ℤ) * v.1, -(k : ℤ) * v.2) (-v.1, -v.2)
    simp only at h
    rw [ih, a_carrying_that_adds_carries_the_reverse_to_the_reverse f hadd v] at h
    have e : ((-(k : ℤ) - 1) * v.1, (-(k : ℤ) - 1) * v.2) =
        (-(k : ℤ) * v.1 + -v.1, -(k : ℤ) * v.2 + -v.2) := by
      apply Prod.ext <;> dsimp only <;> ring
    rw [e, h]
    apply Prod.ext <;> dsimp only <;> ring

/-- A carrying of two-part whole numbers that adds, and that goes with the quarter turn, is
multiplying by one two-part number: the number it carries (1, 0) to. -/
theorem a_carrying_that_adds_and_goes_with_the_quarter_turn_is_multiplying_by_one_number
    (f : ℤ × ℤ → ℤ × ℤ)
    (hadd : ∀ x y : ℤ × ℤ, f (x.1 + y.1, x.2 + y.2) = ((f x).1 + (f y).1, (f x).2 + (f y).2))
    (hturn : ∀ x : ℤ × ℤ, f (gmul (0, 1) x) = gmul (0, 1) (f x)) :
    ∀ x : ℤ × ℤ, f x = gmul (f (1, 0)) x := by
  intro x
  have h1 := a_carrying_that_adds_carries_whole_multiples f hadd x.1 (1, 0)
  have h2 := a_carrying_that_adds_carries_whole_multiples f hadd x.2 (0, 1)
  have h3 := hturn (1, 0)
  have h4 := hadd (x.1 * 1, x.1 * 0) (x.2 * 0, x.2 * 1)
  simp only [gmul, mul_one, mul_zero, zero_mul, one_mul, sub_zero, zero_sub, add_zero, zero_add]
    at h1 h2 h3 h4
  rw [h1, h2, h3] at h4
  have e : x = (x.1, x.2) := rfl
  rw [e, h4]
  unfold gmul
  apply Prod.ext <;> dsimp only <;> ring

/-- So two such carryings, one after the other, multiply their numbers. -/
theorem two_such_carryings_one_after_the_other_multiply_their_numbers
    (f g : ℤ × ℤ → ℤ × ℤ)
    (hf : ∀ x y : ℤ × ℤ, f (x.1 + y.1, x.2 + y.2) = ((f x).1 + (f y).1, (f x).2 + (f y).2))
    (hft : ∀ x : ℤ × ℤ, f (gmul (0, 1) x) = gmul (0, 1) (f x))
    (hg : ∀ x y : ℤ × ℤ, g (x.1 + y.1, x.2 + y.2) = ((g x).1 + (g y).1, (g x).2 + (g y).2))
    (hgt : ∀ x : ℤ × ℤ, g (gmul (0, 1) x) = gmul (0, 1) (g x)) :
    ∀ x : ℤ × ℤ, f (g x) = gmul (gmul (f (1, 0)) (g (1, 0))) x := by
  intro x
  rw [a_carrying_that_adds_and_goes_with_the_quarter_turn_is_multiplying_by_one_number g hg hgt x,
    a_carrying_that_adds_and_goes_with_the_quarter_turn_is_multiplying_by_one_number f hf hft]
  unfold gmul
  apply Prod.ext <;> dsimp only <;> ring

/-- The other way round: multiplying by a number adds and goes with the quarter turn. -/
theorem multiplying_by_a_number_adds_and_goes_with_the_quarter_turn (c : ℤ × ℤ) :
    (∀ x y : ℤ × ℤ, gmul c (x.1 + y.1, x.2 + y.2) =
        ((gmul c x).1 + (gmul c y).1, (gmul c x).2 + (gmul c y).2)) ∧
      (∀ x : ℤ × ℤ, gmul c (gmul (0, 1) x) = gmul (0, 1) (gmul c x)) := by
  constructor
  · intro x y
    unfold gmul
    apply Prod.ext <;> dsimp only <;> ring
  · intro x
    unfold gmul
    apply Prod.ext <;> dsimp only <;> ring

/-- Adding alone does not give it. The mirror of a number adds, does not go with the quarter turn,
and is multiplying by no number. -/
theorem the_mirror_adds_and_is_multiplying_by_no_number :
    (∀ x y : ℤ × ℤ, gconj (x.1 + y.1, x.2 + y.2) =
        ((gconj x).1 + (gconj y).1, (gconj x).2 + (gconj y).2)) ∧
      ¬ (∀ x : ℤ × ℤ, gconj (gmul (0, 1) x) = gmul (0, 1) (gconj x)) ∧
      ¬ ∃ c : ℤ × ℤ, ∀ x : ℤ × ℤ, gconj x = gmul c x := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold gconj
    apply Prod.ext
    · rfl
    · dsimp only
      ring
  · intro h
    have h1 := congrArg Prod.snd (h (1, 0))
    simp [gconj, gmul] at h1
  · rintro ⟨c, hc⟩
    have h1 := hc (1, 0)
    have h2 := hc (0, 1)
    simp only [gconj, gmul, mul_one, mul_zero, sub_zero, add_zero, zero_add, zero_sub, neg_zero] at h1 h2
    have a1 := congrArg Prod.fst h1
    have a2 := congrArg Prod.snd h2
    simp only at a1 a2
    linarith

end APFPaper6.TurnRule
