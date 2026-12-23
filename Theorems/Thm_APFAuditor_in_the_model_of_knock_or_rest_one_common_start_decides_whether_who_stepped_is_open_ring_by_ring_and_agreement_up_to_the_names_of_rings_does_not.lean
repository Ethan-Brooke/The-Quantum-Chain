/-
name: APFAuditor_in_the_model_of_knock_or_rest_one_common_start_decides_whether_who_stepped_is_open_ring_by_ring_and_agreement_up_to_the_names_of_rings_does_not
title: In the model of knock or rest, one common start decides whether who stepped is open, ring by ring, and agreement up to the names of rings does not
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 298 and 298A, Closet branches auditor/298-41cfc28f and auditor/298A-8243ddd0, 23 December 2026, on Sib 667 and 668 and builder 642 to 644; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On builder 644's own definitions.
 1. one, single: who stepped is open everywhere exactly when, from one common start, the two steps leave the same array, ring by ring.
 2. certificate: each ring is a way of everything there exactly when who stepped is open at that one step and every ring moves.
 3. readAt: a reading that tells those two outcomes apart is enough.
 4. namesMatter: two private rings, each held, with outcomes that agree once the ring names are changed over, and who stepped still told.
note: Which ring moves in whose step is taken as fixed. That the clause of B06 covers who stepped is not said here to be installed. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_OneTransitionFromACommonStartAndTwoPrivateRings
import Theorems.Thm_APFBuilder_each_ring_at_a_place_of_two_is_a_way_of_everything_there_exactly_when_who_stepped_has_no_side_and_every_ring_is_held_and_that_does_not_make_the_two_alike
import Definitions.Def_APFBuilder_WhoSteppedAtAPlaceOfHeldRingsAndEveryRingThereHeld

set_option autoImplicit false

namespace APFAuditor.Cut298

open APFSib.Proposition APFBuilder.TheClauseGivesB APFPaper1.RecordOccupant

variable {Two : Fin 2 → Type} {R : Type}

/-- The two transitions have a common literal input and output
at just one preparation. The mask in Place.step is state-independent. -/
theorem one (P : Place (Fin 2) Two R) (x : Room R) :
    WhoIsOpen P ↔ P.step 0 x = P.step 1 x := by
  rw [open_iff]
  refine ⟨fun h => h x, fun h y => ?_⟩
  funext r
  have k : ∀ q : Bool × Bool, knock q ≠ q := by decide
  have e := congrFun h r
  by_cases a : (P.at_ r 0).isSome = true <;> by_cases b : (P.at_ r 1).isSome = true <;>
    simp only [Place.step,a,b,if_pos] at e ⊢
  · exact (k (x r) e).elim
  · exact (k (x r) e.symm).elim

theorem single (P : Place (Fin 2) Two R) (x : Room R) :
    openAt P x ↔ WhoIsOpen P := by
  refine ⟨fun h => ?_,fun h => h x 0⟩
  obtain ⟨_,⟨y,t⟩,hy,e⟩ := h
  have q := hy _ (Finset.mem_singleton_self _)
  have e1 : y = x := congrArg Prod.fst q
  have e2 : P.step t y = P.step 0 x := congrArg Prod.snd q
  have et : t = 1 := (one_or_other t).resolve_left (of_decide_eq_false e)
  rw [e1,et] at e2
  exact (one P x).mpr e2.symm

/-- One doubled observation: the outcome of the literal first branch
leaves the actor open and every ring moved from the common start. -/
theorem certificate (P : Place (Fin 2) Two R) (x : Room R) :
    P.EachRingIsAWayOfEverything ↔ openAt P x ∧ ∀ r, P.step 0 x r ≠ x r := by
  constructor
  · intro b
    refine ⟨(single P x).mpr ((B_is_the_clause_and_held P).mp b).1,fun r => ?_⟩
    have k : ∀ q : Bool × Bool, knock q ≠ q := by decide
    rw [show P.step 0 x r = knock (x r) from if_pos (b r 0)]
    exact k _
  · rintro ⟨h,k⟩
    exact (B_is_the_clause_and_held P).mpr ⟨(single P x).mp h,fun r => ⟨0,x,k r⟩⟩

/-- The same argument is available for a measurement faithful on the
two alternatives at x. No global injectivity is needed. -/
theorem readAt {V : Type*} (P : Place (Fin 2) Two R) (x : Room R) (f : Room R → V)
    (faithful : f (P.step 0 x) = f (P.step 1 x) → P.step 0 x = P.step 1 x) :
    WhoIsOpen P ↔ f (P.step 0 x) = f (P.step 1 x) :=
  (one P x).trans ⟨fun h => congrArg f h,faithful⟩

/-- Every ring moves in one of the two actions. At equal start the
outputs agree after a permutation, yet no literal openAt follows. -/
theorem namesMatter :
    EveryRingIsHeld split ∧
    (∀ q : Bool × Bool, ∀ r : Fin 2, split.step 0 (fun _ => q) r =
      split.step 1 (fun _ => q) (1-r)) ∧ ¬ WhoIsOpen split := by
  refine ⟨(held_iff split).mpr ?_,by decide,?_⟩
  · intro r; fin_cases r <;> simp [Place.IsOf,split]
  · exact a_ring_of_ones_own_says_who split 0 rfl (by simp [Place.IsOf,split])

end APFAuditor.Cut298
