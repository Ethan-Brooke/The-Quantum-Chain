/-
name: APFAuditor_With_both_family_laws_a_reading_by_owned_rings_exists_exactly_when_two_signed_comparisons_hold_and_owners_alone_let_the_mirror_in_if_private_rings_are_read_together
title: With both family laws a reading by owned rings exists exactly when two signed comparisons hold, and owners alone let the mirror in if private rings are read together
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 301 (Closet auditor/301), 23 December 2026, 14:02, her answer to Sib 671 and 672. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. four, oneChart, witness, testIff: the two comparisons are E10 = E01 and E11 = minus E00, and the way back makes a ring of mathematics only.
 2. fixedOwnersMirror: one ring for each member, read together.
note: That some such rings exist already buys the two comparisons, so the rings have to be the actual ones. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheFourSettingsOfTwoAndTheTwoSignedComparisons
import Theorems.Thm_APFSib_If_each_ring_is_the_ones_or_the_others_or_both_of_theirs_or_nobodys_and_that_does_not_change_and_what_is_read_of_each_adds_and_cancels_then_P10s_two_sentences_follow
import Definitions.Def_APFSib_WhoseRingItIs

set_option autoImplicit false

namespace APFAuditor.Tests301

open APFAuditor.Paths300 APFSib.WhoseRing APFSib.TheCalculussRing

open APFSib.PutTogether APFSib.Proposition APFSib.ThisIsAdditivity

variable {G V W : Type} [AddCommGroup G]

theorem four : ∀ x : Stand, x = rest ∨ x = knock rest ∨ x = reverse rest ∨
    x = reverse (knock rest) := by decide

theorem oneChart (E : Stand → Stand → G)
    (left : ∀ x y, E (reverse x) y = -E x y) (right : ∀ x y, E x (reverse y) = -E x y)
    (a : E (knock rest) rest = E rest (knock rest))
    (b : E (knock rest) (knock rest) = -E rest rest) :
    ∀ x y, E x y = E (on x y) rest := by
  have move : ∀ x, E x (knock rest) = E (knock x) rest := by
    intro x
    rcases four x with rfl | rfl | rfl | rfl
    · exact a.symm
    · exact b.trans (left rest rest).symm
    · calc
        _ = -E rest (knock rest) := left _ _
        _ = -E (knock rest) rest := congrArg Neg.neg a.symm
        _ = _ := (left (knock rest) rest).symm
    · change E (reverse (knock rest)) (knock rest) = E rest rest
      rw [left,b,neg_neg]
  intro x y
  rcases four y with rfl | rfl | rfl | rfl
  · rw [show on x rest = x from (by decide : ∀ t, on t rest = t) x]
  · rw [show on x (knock rest) = knock x from (by decide : ∀ t, on t (knock rest) = knock t) x]
    exact move x
  · rw [show on x (reverse rest) = reverse x from (by decide : ∀ t, on t (reverse rest) = reverse t) x]
    rw [right,left]
  · rw [show on x (reverse (knock rest)) = reverse (knock x) from
      (by decide : ∀ t, on t (reverse (knock rest)) = reverse (knock t)) x]
    rw [right,left,move]

/-- The witness is a representation of the outputs, with one synthetic shared ring. -/
theorem witness (J : Family V → Family W → G) (C : ReadsEach J) (c : Checks J) :
    OfRingsThatAreSomebodys J := by
  classical
  intro k l
  have law := oneChart (entry J k l)
    (fun x y => (neg_eq_of_add_eq_zero_right (one_and_its_reverse (C.one {(l,y)}) k x)).symm)
    (fun x y => (neg_eq_of_add_eq_zero_right (one_and_its_reverse (C.other {(k,x)}) l y)).symm)
    (c k l).1 (c k l).2
  refine ⟨1,fun _ => true,fun _ => true, fun _ h => on (pos h).1 (pos h).2,
    fun _ q => entry J k l q rest, fun _ => ⟨?_,?_⟩, ?_⟩
  · intro h
    exact (by decide : ∀ x y, on (knock x) y = knock (on x y)) (pos h).1 (pos h).2
  · intro h
    exact (by decide : ∀ x y, on x (knock y) = knock (on x y)) (pos h).1 (pos h).2
  · intro h
    rw [Fin.sum_univ_one]
    exact (law _ _).symm

theorem testIff (t₂ : ∀ g : G, g + g = 0 → g = 0)
    (J : Family V → Family W → G) (C : ReadsEach J) :
    OfRingsThatAreSomebodys J ↔ Checks J := by
  classical
  refine ⟨fun a k l => ?_, witness J C⟩
  have e := nothing_tells_which_stepped t₂ J C (of_rings J a) k l
  refine ⟨e rest rest,?_⟩
  exact (e rest (knock rest)).trans
    (neg_eq_of_add_eq_zero_right (one_and_its_reverse (C.other {(k,rest)}) l rest)).symm

/-- Two separate fixed owners permit a mixed observation giving the mirror.
This satisfies both family laws yet fails the one-at-a-time sum representation. -/
theorem fixedOwnersMirror :
    Whose true false (fun h => (pos h).1) ∧ Whose false true (fun h => (pos h).2) ∧
    ReadsEach APFAuditor.Bounds300.mirror ∧
    (∀ h, entry APFAuditor.Bounds300.mirror () () (pos h).1 (pos h).2 =
        num (pos h).1 * star (num (pos h).2)) ∧
    ¬ OfRingsThatAreSomebodys APFAuditor.Bounds300.mirror :=
  ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨fun _ => rfl,fun _ => rfl⟩,
    APFAuditor.Bounds300.mirrorTable.1,fun _ => APFAuditor.Bounds300.coupled.2.2.1 _ _,
    fun r => APFAuditor.Bounds300.mirrorTable.2.1 (of_rings _ r)⟩

end APFAuditor.Tests301
