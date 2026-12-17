/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_agreement_after_separate_moves_propagates_a_lost_parity_through_all_sixteen_pairs
title: Independent turns make two separate losses of parity yield one collision changing both parities
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: Independent turns make two separate losses of parity yield one collision changing both parities.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSignTestsAndTwoNativeRecorders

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

theorem cycleThrough (P : Signs → Prop) (next : ∀ x, P x → P (spin x))
    (a : Signs) (init : P a) (b : Signs) : P b := by
  have twice := next _ (next a init)
  rcases four a b with e|e|e|e
  · exact e.symm ▸ init
  · rw [e]
    exact next a init
  · rw [e]
    exact twice
  · rw [e]
    simpa only [spin,Bool.not_not] using next _ twice

theorem allPairs (P : Signs → Signs → Prop)
    (left : ∀ x y, P x y → P (spin x) y) (right : ∀ x y, P x y → P x (spin y))
    (a b : Signs) (init : P a b) (x y : Signs) : P x y :=
  cycleThrough (P x) (right x) b
    (cycleThrough (fun z => P z b) (fun z => left z b) a init x) y

theorem toggles (a : Signs) : band (spin a) = !band a := by
  rcases a with ⟨p,q⟩
  cases p <;> cases q <;> rfl

theorem adjacent (a c : Signs) (h : band a ≠ band c) : c = spin a ∨ a = spin c := by
  rcases a with ⟨p,q⟩
  rcases c with ⟨r,s⟩
  revert h
  cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem anyFirst {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F) (x y : Signs) :
    ∃ c d, F x y = F c d ∧ band x ≠ band c := by
  obtain ⟨a,b,c,d,e,k⟩ := l.1
  apply allPairs (fun i j => ∃ u v, F i j = F u v ∧ band i ≠ band u) _ _ a b ⟨c,d,e,k⟩ x y
  · rintro i j ⟨u,v,f,n⟩
    refine ⟨spin u,v,(h _ _ _ _ f).1,?_⟩
    rw [toggles,toggles]
    intro e
    apply n
    simpa only [Bool.not_not] using congrArg Bool.not e
  · rintro i j ⟨u,v,f,n⟩
    exact ⟨u,spin v,(h _ _ _ _ f).2,n⟩

theorem mixed {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F) :
    ∃ a b c d, F a b = F c d ∧ band a ≠ band c ∧ band b ≠ band d := by
  obtain ⟨a,b,c,d,e,k⟩ := l.2
  by_cases p : band a = band c
  · obtain ⟨u,v,r,s⟩ := anyFirst h l c d
    by_cases q : band d = band v
    · exact ⟨a,b,u,v,e.trans r,p.symm ▸ s,q ▸ k⟩
    · exact ⟨c,d,u,v,r,s,q⟩
  · exact ⟨a,b,c,d,e,p,k⟩

end Seeker.Hand234
