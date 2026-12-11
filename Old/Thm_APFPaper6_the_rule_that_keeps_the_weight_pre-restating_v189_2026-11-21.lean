/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_rule_that_keeps_the_weight
title: With two directions, the turn rule with the right corner reversed keeps the weight and every pair number at five a record for every number of records, and the choices of signs on the corners that do so are exactly that rule relabelled
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_TheKeptRule; Def_APFPaper6_PairsOfWays (pass 63); Def_APFPaper6_LongWaves (pass 65,
 the weight and the pair number of a pattern). The author's ruling of 2026-11-19 11:32 HST
 (RULING_the_signs_of_the_corners_are_set_by_going_back_2026-11-19). The search of every choice of signs
 was first done by machine (NOTE_what_was_missed_the_signs_of_the_corners_and_going_back_2026-11-19).
consumes_inputs: none.
statement: (the_pair_total_is_kept) for every number of records t and any two starts, the pair total with
 one at every end is five to the t if the two starts are the same place and heading, and nothing if they
 are not. (the_weight_is_five_to_the_t) so the weight from any one start is five to the t.
 (two_starts_never_get_a_pair_number) and two different starts have no pair total, at every t.
 (the_kept_table_keeps_every_pair_number, the_kept_table_keeps_the_weight) one record of the rule on any
 two patterns at a place multiplies their pair number by five, and the weight of any pattern by five.
 (a_left_then_a_right_is_the_reverse) a left corner then a right one multiplies by (-2, 0).
 (four_corners_round_are_still_the_reverse) four left corners, and four right, multiply by (-4, 0).
 (turning_back_still_cancels) two left corners and two right corners total nothing.
 (the_smallest_case) "left, right, left" carries (-2, -2) and "straight, left, straight" carries (1, 1);
 together (-1, -1). (the_kept_signs) with no sign on the left corners and one on every right corner, the
 table times its mirror is five on the diagonal and nothing off it. (the_filed_signs_do_not_keep) with no
 sign on any corner, as first filed, it is not. (the_signs_that_keep_the_weight) for any choice of the
 eight signs, the table times its mirror is five on the diagonal and nothing off it exactly when the
 choice is the kept one relabelled: there is a sign for each heading, the sign on a left corner is the
 product of the signs of its two headings, and the sign on a right corner is that product reversed.
reading: the author's rulings fix a corner's number up to its sign. Asking that the rule read backwards
 undo the rule, which is that the table times its mirror is a multiple of the identity, fixes the signs
 up to relabelling: a left then a right counts as the reverse. Then the weight is carried at exactly five
 a record and two different starts never come to have a pair number.
not_claimed: that the weight where ways meet is this pair total (this seat's reading, as in pass 63); that
 a way carries a number that multiplies along the way and adds where ways meet (supplied); that one
 record of the rule is a process that keeps no record (the author's ruling of 11:32 HST, not derived);
 anything about the rate, the waves or the stripes under this rule (not typed here); anything with three
 directions (the next file).
-/
import Definitions.Def_APFPaper6_TheKeptRule
import Definitions.Def_APFPaper6_LongWaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TurnRule

theorem stepTo_same_heading (a b : ℤ × ℤ) (d : Dir4) : stepTo a d = stepTo b d ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [stepTo] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · intro h; rw [h]

theorem the_pair_total_is_kept (t : ℕ) : ∀ (a b : ℤ × ℤ) (h g : Dir4),
    pairTotalK t (fun _ _ => 1) a b h g = if h = g ∧ a = b then ((5 : ℤ) ^ t, 0) else (0, 0) := by
  induction t with
  | zero => intro a b h g; simp [pairTotalK]
  | succ t ih =>
    intro a b h g
    simp only [pairTotalK, ih]
    by_cases hab : a = b
    · subst hab
      cases h <;> cases g <;>
        simp [sum3, moveDir, moveNumK, gmul, gconj, pow_succ] <;> ring
    · cases h <;> cases g <;>
        simp [sum3, moveDir, moveNumK, gmul, gconj, stepTo_same_heading, hab]

theorem the_weight_is_five_to_the_t (t : ℕ) (a : ℤ × ℤ) (h : Dir4) :
    pairTotalK t (fun _ _ => 1) a a h h = ((5 : ℤ) ^ t, 0) := by
  rw [the_pair_total_is_kept]; simp

theorem two_starts_never_get_a_pair_number (t : ℕ) (a b : ℤ × ℤ) (h g : Dir4)
    (hne : ¬(h = g ∧ a = b)) :
    pairTotalK t (fun _ _ => 1) a b h g = (0, 0) := by
  rw [the_pair_total_is_kept, if_neg hne]

theorem the_kept_table_keeps_every_pair_number (x y : Headings) :
    hpair (tableStepK x) (tableStepK y) = (5 * (hpair x y).1, 5 * (hpair x y).2) := by
  simp only [hpair, tableStepK, gmul, gconj]
  apply Prod.ext <;> dsimp only <;> ring

theorem the_kept_table_keeps_the_weight (x : Headings) :
    hweight (tableStepK x) = 5 * hweight x := by
  simp only [hweight, tableStepK, gmul]
  ring

theorem a_left_then_a_right_is_the_reverse (z : ℤ × ℤ) :
    gmul (moveNumK Move.right) (gmul (moveNumK Move.left) z) = (-2 * z.1, -2 * z.2) := by
  simp only [moveNumK, gmul]
  apply Prod.ext <;> dsimp only <;> ring

theorem four_corners_round_are_still_the_reverse (z : ℤ × ℤ) :
    gmul (moveNumK Move.left) (gmul (moveNumK Move.left) (gmul (moveNumK Move.left)
        (gmul (moveNumK Move.left) z))) = (-4 * z.1, -4 * z.2) ∧
      gmul (moveNumK Move.right) (gmul (moveNumK Move.right) (gmul (moveNumK Move.right)
        (gmul (moveNumK Move.right) z))) = (-4 * z.1, -4 * z.2) := by
  simp only [moveNumK, gmul]
  constructor <;> apply Prod.ext <;> dsimp only <;> ring

theorem turning_back_still_cancels (z : ℤ × ℤ) :
    ((gmul (moveNumK Move.left) (gmul (moveNumK Move.left) z)).1 +
        (gmul (moveNumK Move.right) (gmul (moveNumK Move.right) z)).1,
      (gmul (moveNumK Move.left) (gmul (moveNumK Move.left) z)).2 +
        (gmul (moveNumK Move.right) (gmul (moveNumK Move.right) z)).2) = (0, 0) := by
  simp only [moveNumK, gmul]
  apply Prod.ext <;> dsimp only <;> ring

theorem the_smallest_case :
    gmul (moveNumK Move.left) (gmul (moveNumK Move.right) (moveNumK Move.left)) = (-2, -2) ∧
      gmul (moveNumK Move.straight) (gmul (moveNumK Move.left) (moveNumK Move.straight)) = (1, 1) ∧
      ((-2 : ℤ) + 1, (-2 : ℤ) + 1) = ((-1 : ℤ), (-1 : ℤ)) := by
  decide

theorem the_kept_signs (h g : Dir4) :
    gramS (fun _ => false) (fun _ => true) h g = if h = g then (5, 0) else (0, 0) := by
  cases h <;> cases g <;> decide

theorem the_filed_signs_do_not_keep :
    gramS (fun _ => false) (fun _ => false) Dir4.east Dir4.north ≠ (0, 0) := by
  decide

theorem the_signs_that_keep_the_weight (l0 l1 l2 l3 r0 r1 r2 r3 : Bool) :
    (∀ h g : Dir4, gramS (ofFour l0 l1 l2 l3) (ofFour r0 r1 r2 r3) h g =
        if h = g then (5, 0) else (0, 0)) ↔
      ∃ k0 k1 k2 k3 : Bool,
        l0 = xor k0 k1 ∧ l1 = xor k1 k2 ∧ l2 = xor k2 k3 ∧ l3 = xor k3 k0 ∧
        r0 = !(xor k0 k3) ∧ r1 = !(xor k1 k0) ∧ r2 = !(xor k2 k1) ∧ r3 = !(xor k3 k2) := by
  constructor
  · intro hk
    have e1 := hk Dir4.east Dir4.north
    have e2 := hk Dir4.north Dir4.west
    have e3 := hk Dir4.west Dir4.south
    have e4 := hk Dir4.south Dir4.east
    have e5 := hk Dir4.east Dir4.west
    refine ⟨false, l0, xor l0 l1, xor (xor l0 l1) l2, ?_⟩
    revert e1 e2 e3 e4 e5
    cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;> cases r0 <;> cases r1 <;> cases r2 <;>
      cases r3 <;> decide
  · rintro ⟨k0, k1, k2, k3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h g
    cases k0 <;> cases k1 <;> cases k2 <;> cases k3 <;> cases h <;> cases g <;> decide

end APFPaper6.TurnRule
