/-
name: APFAuditor_On_the_reached_histories_of_one_bank_a_reader_is_not_moved_by_a_ring_that_is_ones_alone_exactly_when_it_is_a_function_of_the_rings_that_both_own
title: On the reached histories of one bank a reader is not moved by a ring that is ones alone exactly when it is a function of the rings that both own
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 302 (Closet auditor/302), 23 December 2026, 14:23, her answer to Sib 673 and builder 647 and 648. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. accessIff: both ways, at one fixed calibration. Rings that nobody owns stay as they are.
 2. toBank, sameWhole: Sib's reading meets the condition, and one shared bank for a whole cut gives the same answer for either turn.
note: It says nothing of what a larger raw room keeps. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheRingsBothOwnAndAReaderThatPrivateRingsDoNotMove
import Theorems.Thm_APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow
import Theorems.Thm_APFAuditor_If_a_ring_that_is_ones_alone_cannot_move_the_answer_any_fixed_reader_gives_the_same_for_a_turn_of_either_and_with_both_family_laws_the_pairs_of_the_two_numbers
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether
import Definitions.Def_APFAuditor_AFixedReaderOfRingsWithOwnersThatPrivateRingsDoNotMove

set_option autoImplicit false

namespace APFAuditor.Shared302

open APFAuditor.Paths300 APFAuditor.Tests301 APFAuditor.Read301

open APFSib.WhoseRing APFSib.HoldTogether APFSib.PutTogether APFSib.ThisIsAdditivity

variable {n : ℕ} {G V W : Type}

variable (a b : Fin n → Bool) (z : Fin n → Hist → Stand)

variable (read : (Fin n → Stand) → G)

/-- For this bank and its reached histories, access is precisely factorization
through the shared rings. Stationary rings have a fixed calibration. -/
theorem accessIff (fixed : ∀ i, Whose (a i) (b i) (z i)) :
    Access a b z read ↔
      ∃ F : ({i : Fin n // a i = true ∧ b i = true} → Stand) → G,
        ∀ h, read (fun i => z i h) = F (shared a b z h) := by
  classical
  constructor
  · intro ac
    let rep := fun u => if e : ∃ h, shared a b z h = u then Classical.choose e else []
    refine ⟨fun u => read (fun i => z i (rep u)),fun h => ?_⟩
    have same : shared a b z (rep (shared a b z h)) = shared a b z h := by
      have ex : ∃ p, shared a b z p = shared a b z h := ⟨h,rfl⟩
      unfold rep
      rw [dif_pos ex]
      exact Classical.choose_spec ex
    apply ac h (rep (shared a b z h))
    intro i eq
    cases ai : a i with
    | false =>
      have bi := eq.symm.trans ai
      have quiet : ∀ p, z i p = z i [] := fun p => by
        rw [it_goes_by_the_two (fixed i) p,ai,bi]
        rfl
      exact (quiet _).trans (quiet _).symm
    | true =>
      exact (congrFun same ⟨i,ai,eq.symm.trans ai⟩).symm
  · rintro ⟨F,e⟩ h t same
    rw [e h,e t]
    exact congrArg F (funext fun i => same i.val (i.property.1.trans i.property.2.symm))

/-- Same rings, same reader and singletons as Sib. No new synthetic ring. -/
theorem toBank (J : Family V → Family W → G) (T : OfWhatTheyHoldTogether J) (k : V) (l : W) :
    ∃ n, Nonempty (Bank n (entry J k l)) := by
  obtain ⟨m,r,F,w,e⟩ := T k l
  refine ⟨m,⟨⟨fun _ => true,fun _ => true,r,w,F,fun x y => go (x,y),
    fun x y => reach (x,y),?_,?_⟩⟩⟩
  · intro x y
    have q := e (go (x,y))
    rw [reach] at q
    exact q
  · intro h t s
    exact congrArg F (funext fun i => s i rfl)

/-- A particular entire family cut may itself be represented on shared rings.
Any function of those rings gives the same answer on the two next states. -/
theorem sameWhole (r : Fin n → Hist → Stand) (F : (Fin n → Stand) → G)
    (w : ∀ i, Whose true true (r i)) (h : Hist) :
    F (fun i => r i (true :: h)) = F (fun i => r i (false :: h)) :=
  congrArg F ((a_step_of_either w h).1.trans (a_step_of_either w h).2.symm)

end APFAuditor.Shared302
