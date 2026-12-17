/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_a_detected_half_turn_keeps_all_four_classes_of_the_selected_product
title: The simultaneous response gives the exact product partition and its absence gives the difference when a half turn is seen
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: The simultaneous response gives the exact product partition and its absence gives the difference when a half turn is seen.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_effect_of_one_common_turn_decides_between_the_two_orientations
import Theorems.Thm_APFSeeker_both_product_readings_pass_the_same_separate_sign_and_loss_tests

set_option autoImplicit false

namespace Seeker.Hand234

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233

theorem halfEvery {A : Type} {F : Signs → Signs → A} (h : stable F) (s : seesHalf F)
    (a b : Signs) : F (spin (spin a)) b ≠ F a b := by
  intro eq
  obtain ⟨x,y,n⟩ := s
  exact n (allPairs (fun i j => F (spin (spin i)) j = F i j)
    (fun _ _ e => (h _ _ _ _ e).1) (fun _ _ e => (h _ _ _ _ e).2) a b eq x y)

theorem rowInjective {A : Type} {F : Signs → Signs → A} (h : stable F) (s : seesHalf F)
    (g : commonTurn F) (a : Signs) : Function.Injective (F a) := by
  have n (b : Signs) : F a (spin (spin b)) ≠ F a b := by
    rw [← g,← g]
    exact halfEvery h s a b
  have next (b : Signs) : F a b ≠ F a (spin b) :=
    fun e => n b (e.trans (h _ _ _ _ e).2).symm
  intro b c e
  have orbit : c = b ∨ c = spin b ∨ c = spin (spin b) ∨ c = spin (spin (spin b)) := by
    simpa only [spin,Bool.not_not] using four b c
  rcases orbit with eq|eq|eq|eq
  · exact eq.symm
  · exact (next b (e.trans (congrArg (F a) eq))).elim
  · exact (n b ((congrArg (F a) eq.symm).trans e.symm)).elim
  · have u : b = spin c := by rw [eq,spinFour]
    exact (next c (e.symm.trans (congrArg (F a) u))).elim

theorem commonExact {A : Type} {F : Signs → Signs → A} (h : stable F) (s : seesHalf F)
    (g : commonTurn F) : exactFor F false := by
  intro a b c d
  change F a b = F c d ↔ times a b = times c d
  rw [canonical F g a b,canonical F g c d]
  constructor
  · intro e
    have eq := rowInjective h s g (false,false) e
    exact (canonical times productTurn a b).trans
      ((congrArg (times (false,false)) eq).trans (canonical times productTurn c d).symm)
  · intro eq
    rw [eq]

theorem flipSpin (b : Signs) : opposite (spin b) = spin (spin (spin (opposite b))) := by
  simp [opposite,spin]

theorem flipBack (b : Signs) : opposite (opposite b) = b := by
  simp [opposite]

theorem otherExact {A : Type} {F : Signs → Signs → A} (h : stable F) (s : seesHalf F)
    (g : ∀ a b, F (spin a) (spin b) = F a b) : exactFor F true := by
  let G := fun a b => F a (opposite b)
  have t : stable G := by
    intro a b c d e
    have e1 := h a (opposite b) c (opposite d) e
    refine ⟨e1.1,?_⟩
    unfold G
    rw [flipSpin,flipSpin]
    exact (h _ _ _ _ (h _ _ _ _ e1.2).2).2
  have u : seesHalf G := by
    obtain ⟨a,b,n⟩ := s
    refine ⟨a,opposite b,?_⟩
    unfold G
    rwa [flipBack]
  have v : commonTurn G := by
    intro a b
    have e := g a (opposite (spin b))
    rw [flipSpin,spinFour] at e
    unfold G
    rwa [flipSpin]
  intro a b c d
  have eq := commonExact t u v a (opposite b) c (opposite d)
  unfold G at eq
  rw [flipBack,flipBack] at eq
  exact eq

theorem classify {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F) :
    (diagonal F → exactFor F false) ∧ (seesHalf F → ¬diagonal F → exactFor F true) := by
  constructor
  · intro d
    obtain ⟨g,s⟩ := togetherForces h l d
    exact commonExact h s g
  · intro s d
    exact otherExact h s (fun a b => of_not_not (fun n => d ⟨a,b,n⟩))

end Seeker.Hand234
