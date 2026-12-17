/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_the_effect_of_one_common_turn_decides_between_the_two_orientations
title: A single observed change under the two knocks together forces the common turn on every sign pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: A single observed change under the two knocks together forces the common turn on every sign pair.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_agreement_after_separate_moves_propagates_a_lost_parity_through_all_sixteen_pairs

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

theorem spinFour (a : Signs) : spin (spin (spin (spin a))) = a := by
  simp [spin]

theorem atOne {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F) :
    (∃ a b, F (spin a) b = F a (spin b)) ∨ (∃ a b, F (spin a) (spin b) = F a b) := by
  obtain ⟨a,b,c,d,e,p,q⟩ := mixed h l
  rcases adjacent a c p with u|u <;> rcases adjacent b d q with v|v
  · exact Or.inr ⟨a,b,by rw [← u,← v,e]⟩
  · exact Or.inl ⟨a,d,by rw [← u,← v,e]⟩
  · exact Or.inl ⟨c,b,by rw [← u,← v,e]⟩
  · exact Or.inr ⟨c,d,by rw [← u,← v,e]⟩

theorem dichotomy {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F) :
    commonTurn F ∨ (∀ a b, F (spin a) (spin b) = F a b) := by
  rcases atOne h l with ⟨a,b,e⟩|⟨a,b,e⟩
  · exact Or.inl (allPairs (fun i j => F (spin i) j = F i (spin j))
      (fun _ _ f => (h _ _ _ _ f).1) (fun _ _ f => (h _ _ _ _ f).2) a b e)
  · exact Or.inr (allPairs (fun i j => F (spin i) (spin j) = F i j)
      (fun _ _ f => (h _ _ _ _ f).1) (fun _ _ f => (h _ _ _ _ f).2) a b e)

theorem togetherForces {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F)
    (test : diagonal F) : commonTurn F ∧ seesHalf F := by
  obtain ⟨a,b,n⟩ := test
  have c := (dichotomy h l).resolve_right (fun same => n (same a b))
  exact ⟨c,a,b,fun eq => n ((c (spin a) b).symm.trans eq)⟩

theorem onlyOne {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F)
    (test : seesHalf F) : commonTurn F ↔ diagonal F := by
  refine ⟨?_,fun e => (togetherForces h l e).1⟩
  obtain ⟨a,b,n⟩ := test
  exact fun c => ⟨a,b,fun e => n ((c (spin a) b).trans e)⟩

end Seeker.Hand234
