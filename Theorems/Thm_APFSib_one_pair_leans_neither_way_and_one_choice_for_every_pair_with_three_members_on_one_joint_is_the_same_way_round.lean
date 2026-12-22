/-
name: APFSib_one_pair_leans_neither_way_and_one_choice_for_every_pair_with_three_members_on_one_joint_is_the_same_way_round
title: One pair leans neither way, and one choice for every pair, with three members on one joint, is the same way round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A block is half the sum of its product part and its mirror part; the two turns agree on one and are opposite on the
    other.
 2. On a single pair the two parts have one size.
 3. If every pair of three turns by one common sense, and the joint holds anything, that sense is the same way round.
 4. With two members either sense is possible, and with three and no common rule a mixed pattern is.
note: Three occupants at one place is held (record 238), and one choice for every pair is not on file. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheProductPartAndTheMirrorPartOfABlockAndATurnOfThePlane
import Theorems.Thm_APFSib_a_score_that_no_turn_of_either_member_moves_is_a_multiple_of_the_products_size_and_one_of_the_mirrors_and_on_sums_hides_which_turned_only_without_the_mirror
import Definitions.Def_APFSib_ABlockOfTwoMembersOverTheRealsAndAScoreThatNoTurnOfEitherMemberMoves

set_option autoImplicit false

namespace APFSib.OneResolution

open APFSib.BlindJoint

/-- **1.** The two halves, and how the two members' turns act on each. -/
theorem the_two_halves (x : Block) :
    plus (prodPart x) (mirrPart x) = plus x x ∧
    turn1 (prodPart x) = turn2 (prodPart x) ∧
    turn1 (mirrPart x) = neg (turn2 (mirrPart x)) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [plus, prodPart, mirrPart, turn1, turn2, neg] <;> ring

/-- **2.** One pair by itself leans neither way: the two parts are the same size. -/
theorem one_pair_gives_no_lean (p q r s : ℝ) :
    total (prodPart (raw p q r s)) = total (mirrPart (raw p q r s)) := by
  simp only [total, prodPart, mirrPart, raw]; ring

section Three

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **3.** Three members whose turns act on one joint. If every pair turns by one common sense `c`, the same
way (`1`) or opposite (`-1`), and the joint holds anything at all, then `c = 1`. -/
theorem one_choice_for_every_pair (Ja Jb Jc : V →ₗ[ℝ] V) (hJ : ∀ x, Ja (Ja x) = -x)
    (c : ℝ) (hc : c = 1 ∨ c = -1)
    (ab : ∀ x, Ja x = c • Jb x) (bc : ∀ x, Jb x = c • Jc x) (ac : ∀ x, Ja x = c • Jc x)
    (x : V) (hx : x ≠ 0) : c = 1 := by
  rcases hc with h | h
  · exact h
  · exfalso
    subst h
    have h1 : ∀ y, Ja y = -Ja y := fun y => by
      have e : Ja y = Jc y := by rw [ab y, bc y]; module
      have f : Ja y = -Jc y := by rw [ac y]; module
      calc Ja y = -Jc y := f
        _ = -Ja y := by rw [e]
    have h2 : ∀ y, Ja y = 0 := fun y => by
      have z : (2 : ℝ) • Ja y = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (h1 y)
      exact (smul_eq_zero.mp z).resolve_left two_ne_zero
    exact hx (neg_eq_zero.mp ((hJ x).symm.trans (h2 (Ja x))))

end Three

/-- **4.** With two members, one sense for the pair can be either. -/
theorem two_members_allow_either (c : ℝ) (hc : c = 1 ∨ c = -1) :
    ∃ Ja Jb : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, (∀ x, Ja (Ja x) = -x) ∧ (∀ x, Jb (Jb x) = -x) ∧ ∀ x, Ja x = c • Jb x := by
  rcases hc with rfl | rfl
  · exact ⟨J, J, fun x => by ext <;> simp [J], fun x => by ext <;> simp [J], fun x => by simp⟩
  · exact ⟨J, -J, fun x => by ext <;> simp [J], fun x => by ext <;> simp [J], fun x => by simp⟩

/-- **5.** With three members and no common rule, a and b can turn alike while c turns the other way. -/
theorem mixed_senses_are_consistent :
    ∃ Ja Jb Jc : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, (∀ x, Ja (Ja x) = -x) ∧ (∀ x, Jb (Jb x) = -x) ∧ (∀ x, Jc (Jc x) = -x) ∧
      (∀ x, Ja x = Jb x) ∧ (∀ x, Jb x = -Jc x) ∧ ∀ x, Ja x = -Jc x :=
  ⟨J, J, -J, fun x => by ext <;> simp [J], fun x => by ext <;> simp [J], fun x => by ext <;> simp [J],
    fun _ => rfl, fun x => by simp, fun x => by simp⟩

end APFSib.OneResolution
