/-
name: APFAuditor_If_a_ring_that_is_ones_alone_cannot_move_the_answer_any_fixed_reader_gives_the_same_for_a_turn_of_either_and_with_both_family_laws_the_pairs_of_the_two_numbers
title: If a ring that is ones alone cannot move the answer, any fixed reader gives the same for a turn of either, and with both family laws the pairs of the two numbers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 301 (Closet auditor/301), 23 December 2026, 14:02, her answer to Sib 671 and 672. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. allPaths, same: one way to each pair of stands settles the reader for all.
 2. enough, result: with the family laws, both sentences.
note: The condition on the reader is enough, and has to be shown of the actual one. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AFixedReaderOfRingsWithOwnersThatPrivateRingsDoNotMove
import Theorems.Thm_APFAuditor_With_both_family_laws_a_reading_by_owned_rings_exists_exactly_when_two_signed_comparisons_hold_and_owners_alone_let_the_mirror_in_if_private_rings_are_read_together
import Definitions.Def_APFAuditor_TheFourSettingsOfTwoAndTheTwoSignedComparisons

set_option autoImplicit false

namespace APFAuditor.Read301

open APFAuditor.Tests301 APFAuditor.Paths300 APFSib.WhoseRing APFSib.TheCalculussRing

open APFSib.PutTogether APFSib.Proposition APFSib.ThisIsAdditivity

variable {V W G : Type}

variable {n : ℕ} {E : Stand → Stand → G}

theorem allPaths (r : Bank n E) (h : Hist) :
    r.read (fun i => r.z i h) = E (pos h).1 (pos h).2 := by
  rw [← r.calibrate]
  apply congrArg r.read
  funext i
  rw [it_goes_by_the_two (r.fixed i) h,it_goes_by_the_two (r.fixed i) (r.path _ _),r.reaches]

theorem same (r : Bank n E) (x y : Stand) : E (knock x) y = E x (knock y) := by
  rw [← r.calibrate,← r.calibrate]
  apply r.access
  intro i own
  rw [it_goes_by_the_two (r.fixed i) (r.path _ _),it_goes_by_the_two (r.fixed i) (r.path _ _),
    r.reaches,r.reaches,own]
  exact (by decide : ∀ (b : Bool) (u v q : Stand),
    moved b (knock u) (moved b v q) = moved b u (moved b (knock v) q)) _ _ _ _

variable [AddCommGroup G]

/-- No assumption of linearity or addition among the ring readouts. -/
theorem enough (J : Family V → Family W → G) (C : ReadsEach J)
    (h : ∀ k l, ∃ n, Nonempty (Bank n (entry J k l))) :
    OfRingsThatAreSomebodys J := by
  classical
  apply witness J C
  intro k l
  obtain ⟨_,⟨r⟩⟩ := h k l
  refine ⟨same r _ _,(same r rest (knock rest)).trans ?_⟩
  exact (neg_eq_of_add_eq_zero_right (one_and_its_reverse (C.other {(k,rest)}) l rest)).symm

theorem result [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (t₂ : ∀ g : G, g + g = 0 → g = 0)
    (J : Family V → Family W → G) (C : ReadsEach J)
    (h : ∀ k l, ∃ n, Nonempty (Bank n (entry J k l))) :
    (∀ s t, J s t = ∑ k, ∑ l, ((number s k * number t l).re • J {(k,rest)} {(l,rest)} +
      (number s k * number t l).im • J {(k,(true,false))} {(l,rest)})) ∧
    ∀ s t, J (stepped s) t = J s (stepped t) ∧ J (stepped s) (stepped t) = -J s t :=
  P10_from_whose_ring t₂ J C (enough J C h)

end APFAuditor.Read301
