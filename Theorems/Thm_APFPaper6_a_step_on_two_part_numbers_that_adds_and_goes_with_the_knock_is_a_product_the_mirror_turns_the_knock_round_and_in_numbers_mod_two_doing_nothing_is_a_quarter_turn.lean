/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFPaper6_a_step_on_two_part_numbers_that_adds_and_goes_with_the_knock_is_a_product_the_mirror_turns_the_knock_round_and_in_numbers_mod_two_doing_nothing_is_a_quarter_turn
title: A step on two-part numbers that adds and goes with the knock is a product; the mirror turns the knock round; and in numbers mod two doing nothing is a quarter turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to Sib, 17:43 Pacific, 3 December: "lets write the builder a note about this
 and get his thoughts". Sib's note of 17:51, a simplification put for this seat's thoughts: the top of the K3
 chain as two sentences, a step that done twice is the reverse, and numbers add. Her file of 17:48 (namespace
 APFSib.TwoPartFromTheReverse): where numbers add and a step J done twice is the reverse, whole-number mixes of
 doing nothing and J follow one another by gmul. Def_APFPaper6_TurnRule: gmul, and a way's number multiplied by
 one going straight, by (1, 1) at a left corner and by (1, -1) at a right corner. Typed beside the tree as this
 seat's answer to question 1 of the note; it goes into the tree only on the author's word.
status: SUPPLIED where it speaks of the turn rule's corners, whose values are gmul's own. The general statements
 are about whole-number pairs, about any map of them that adds, and about the numbers mod two.
statement: in words. Write the knock for the pair (0, 1), so that gmul by it done twice is the reverse.
 1. A map of whole-number pairs that adds and goes with the knock (the map after the knock is the knock after the
    map) is gmul by the pair the map takes (1, 0) to.
 2. Conversely, gmul by any fixed pair adds and goes with the knock.
 3. The mirror, which keeps the first part and turns the second over, adds, and after the knock it is the reverse
    of the knock after the mirror. So it turns the knock round.
 4. The mirror is gmul by no pair.
 5. The turn rule's left corner (1, 1) is doing nothing plus the knock, and its right corner (1, -1) is doing
    nothing less the knock. A left corner twice is the knock doubled; a left
    corner then a right corner is doing nothing doubled; four left corners are the reverse four times.
 6. In the numbers mod two, doing nothing is a step that done twice is the reverse, because there every number is
    its own reverse.
note: So on two-part numbers the two sentences of Sib's note, with "every step goes with the knock", make every
 step a whole-number mix of doing nothing and the knock, and the corners of the turn rule are such mixes. Without
 "goes with the knock" the mirror is a step that adds and is no mix: it is the change of hand. Statement 6 is a
 world where both sentences hold and there is no sign to read. Nothing here gives that a way holds one two-part
 number and no more (the ruling of 19 November, 13:31 HST), which value a corner takes, that corners act alike,
 or the hand. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFPaper6.MixesGoWithTheKnock

open APFPaper6.TurnRule

/-- Statement 1. -/
theorem a_map_of_two_part_numbers_that_adds_and_goes_with_the_knock_is_gmul_by_its_value_at_one
    (f : ℤ × ℤ →+ ℤ × ℤ) (hf : ∀ z, f (gmul (0, 1) z) = gmul (0, 1) (f z)) (z : ℤ × ℤ) :
    f z = gmul (f (1, 0)) z := by
  have hz : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  have h01 : f (0, 1) = gmul (0, 1) (f (1, 0)) := by
    have h := hf (1, 0)
    have e : gmul (0, 1) (1, 0) = ((0 : ℤ), (1 : ℤ)) := by decide
    rw [e] at h
    exact h
  conv_lhs => rw [hz, map_add, map_zsmul, map_zsmul, h01]
  ext <;> simp [gmul] <;> ring

/-- Statement 2. -/
theorem gmul_by_a_fixed_pair_goes_with_the_knock (w z : ℤ × ℤ) :
    gmul w (gmul (0, 1) z) = gmul (0, 1) (gmul w z) := by
  ext <;> simp [gmul] <;> ring

/-- Statement 3. -/
theorem the_mirror_adds_and_turns_the_knock_round (z y : ℤ × ℤ) :
    ((z + y).1, -(z + y).2) = (z.1, -z.2) + (y.1, -y.2) ∧
      ((gmul (0, 1) z).1, -(gmul (0, 1) z).2) = -gmul (0, 1) (z.1, -z.2) := by
  constructor
  · ext <;> simp only [Prod.fst_add, Prod.snd_add, neg_add]
  · ext <;> simp [gmul]

/-- Statement 4. -/
theorem the_mirror_is_gmul_by_no_pair :
    ¬ ∃ w : ℤ × ℤ, ∀ z : ℤ × ℤ, (z.1, -z.2) = gmul w z := by
  rintro ⟨w, hw⟩
  have h1 := hw (1, 0)
  have h2 := hw (0, 1)
  simp only [gmul, Prod.mk.injEq] at h1 h2
  omega

/-- Statement 5. -/
theorem the_corners_are_mixes_of_doing_nothing_and_the_knock :
    ((1 : ℤ), (1 : ℤ)) = ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) ∧
      ((1 : ℤ), (-1 : ℤ)) = ((1 : ℤ), (0 : ℤ)) - ((0 : ℤ), (1 : ℤ)) ∧
      gmul (1, 1) (1, 1) = (0, 2) ∧ gmul (1, 1) (1, -1) = (2, 0) ∧
      gmul (1, 1) (gmul (1, 1) (gmul (1, 1) (1, 1))) = (-4, 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Statement 6, a control. -/
theorem in_numbers_mod_two_doing_nothing_done_twice_is_the_reverse :
    ∀ a : ZMod 2, (AddMonoidHom.id (ZMod 2)) ((AddMonoidHom.id (ZMod 2)) a) = -a := by
  decide

end APFPaper6.MixesGoWithTheKnock
