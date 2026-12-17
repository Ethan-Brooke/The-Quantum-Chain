/-
APF Foundation Ledger — private research, Seeker 234
name: APFSeeker_every_joint_answer_remains_possible_at_every_separate_sign_on_the_same_paid_source
title: Under stable turns loss of the two separate parities leaves every individual value possible at every answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 233.
statement: Under stable turns loss of the two separate parities leaves every individual value possible at every answer.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_complete_paid_future_reads_exactly_the_selected_product_and_the_same_offer_resets_its_forms
import Theorems.Thm_APFSeeker_both_product_readings_pass_the_same_separate_sign_and_loss_tests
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

theorem canStep {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F)
    (a b : Signs) : ∃ d, F a b = F (spin a) d := by
  obtain ⟨c,d,e,n⟩ := anyFirst h l a b
  rcases adjacent a c n with u|u
  · exact ⟨d,by rw [← u,e]⟩
  · have t : F a d = F (spin a) b := by
      have q := (h _ _ _ _ e.symm).1
      rwa [← u] at q
    refine cycleThrough (fun v => ∃ w, F a v = F (spin a) w) ?_ d ⟨b,t⟩ b
    rintro x ⟨y,k⟩
    exact ⟨_,(h _ _ _ _ k).2⟩

theorem anyValue {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F)
    (a b u : Signs) : ∃ v, F a b = F u v := by
  refine cycleThrough (fun x => ∃ y, F a b = F x y) ?_ a ⟨b,rfl⟩ u
  rintro x ⟨y,e⟩
  obtain ⟨v,g⟩ := canStep h l x y
  exact ⟨v,e.trans g⟩

theorem eitherValue {A : Type} {F : Signs → Signs → A} (h : stable F) (l : lost F)
    (a b u : Signs) : (∃ v, F a b = F u v) ∧ (∃ v, F a b = F v u) := by
  let G := fun x y => F y x
  have p : stable G := fun i j k m e => (h j i m k e).symm
  obtain ⟨⟨c,d,g,r,e,n⟩,⟨i,j,k,m,f,t⟩⟩ := l
  have q : lost G := ⟨⟨j,i,m,k,f,t⟩,⟨d,c,r,g,e,n⟩⟩
  exact ⟨anyValue h ⟨⟨c,d,g,r,e,n⟩,⟨i,j,k,m,f,t⟩⟩ a b u,anyValue p q b a u⟩

theorem alternative {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (diff : Bool) (j : Fin 2) (a : Signs) :
    ∃ (v : Word Fr gTwo gTwo) (t : Room), paid C hr x v t ∧ t.1 = s.1 ∧ signAt t j = a ∧
      onPair (result diff) s = onPair (result diff) t := by
  obtain ⟨⟨u,e⟩,⟨y,f⟩⟩ := eitherValue (twoStable diff) (twoLost diff) (signAt s 0) (signAt s 1) a
  fin_cases j
  · obtain ⟨v,t,q,g,l,r,_⟩ := sixteen p a u
    refine ⟨v,t,q,g,l,?_⟩
    unfold onPair
    rwa [l,r]
  · obtain ⟨v,t,q,g,l,r,_⟩ := sixteen p y a
    refine ⟨v,t,q,g,r,?_⟩
    unfold onPair
    rwa [l,r]

theorem untraceable {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (diff : Bool) (j : Fin 2) (a : Signs) :
    ∃ (v : Word Fr gTwo gTwo) (t : Room), paid C hr x v t ∧ signAt t j = a ∧
      (∀ (k : Ctx) (u : Word Fr gTwo k),
        InClass C gTwo x ⟨k,(w.append (recorder diff)).append u⟩ ↔
        InClass C gTwo x ⟨k,(v.append (recorder diff)).append u⟩) ∧
      ∃ u z, reading z = onPair (result diff) s ∧
        paid C hr x ((w.append (recorder diff)).append (offer u)) z ∧
        paid C hr x ((v.append (recorder diff)).append (offer u)) z := by
  obtain ⟨v,t,q,g,h,e⟩ := alternative p diff j a
  exact ⟨v,t,q,h,(paidFutures p q g.symm diff).mpr e,oneReplacement p q g.symm diff e⟩

end Seeker.Hand234
