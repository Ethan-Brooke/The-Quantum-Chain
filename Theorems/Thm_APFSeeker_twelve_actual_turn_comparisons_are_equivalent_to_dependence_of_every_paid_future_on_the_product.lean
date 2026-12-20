/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_twelve_actual_turn_comparisons_are_equivalent_to_dependence_of_every_paid_future_on_the_product
title: One representative per selected sign pair suffices even for a partial closing word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: One representative per selected sign pair suffices even for a partial closing word. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwelveTurnComparisonsAndAnArbitraryCommonClosingWord

set_option autoImplicit false

namespace Seeker.Product311
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

/-- The normal form of 233 needs three edges of each four-cycle. -/
theorem reduce {A : Type} (F : Signs → Signs → A)
    (e : ∀ a : Signs, a ≠ (false,true) → ∀ b, F (spin a) b = F a (spin b))
    (a b : Signs) :
    F a b = F (false,false)
      (decide ((times a b).re + (times a b).im < 0),
       decide ((times a b).im - (times a b).re < 0)) := by
  let o : Signs := (false,false)
  have orbit : a = o ∨ a = spin o ∨ a = spin (spin o) ∨ a = spin (spin (spin o)) := four o a
  rcases orbit with h|h|h|h
  · rw [h]
    apply congrArg (F o)
    rcases b with ⟨c,d⟩
    cases c <;> cases d <;> rfl
  · rw [h,e o (by decide)]
    apply congrArg (F o)
    rcases b with ⟨c,d⟩
    cases c <;> cases d <;> rfl
  · rw [h,e (spin o) (by decide),e o (by decide)]
    apply congrArg (F o)
    rcases b with ⟨c,d⟩
    cases c <;> cases d <;> rfl
  · rw [h,e (spin (spin o)) (by decide),e (spin o) (by decide),e o (by decide)]
    apply congrArg (F o)
    rcases b with ⟨c,d⟩
    cases c <;> cases d <;> rfl

theorem extend {C : NNReal} {x : Room} {w v : Local}
    (e : future C x w = future C x v) (u : Local) :
    future C x (w.append u) = future C x (v.append u) := by
  funext k q
  unfold future
  rw [Word.append_assoc,Word.append_assoc]
  exact congrFun (congrFun e k) (u.append q)

theorem twelve {C : NNReal} {hr : Respects C} {x base : Room} {startWord : Local}
    (p : paid C hr x startWord base) (u : Local) :
    factors C hr x base u ↔ samples C hr x base u (fun v w => future C x v = future C x w) := by
  constructor
  · intro h a _ b
    obtain ⟨v,s,q,g,l,r,both⟩ := sixteen p a b
    exact ⟨v,s,q,g,l,r,h _ _ _ _ (both 0) (both 1) g g (equalTurns s q.2.2.1.2.2).1⟩
  · intro h
    choose v z pick using (fun a b => sixteen p a b)
    let F := fun a b => future C x ((v a b).append u)
    have rep (w : Local) (s : Room) (q : paid C hr x w s) (g : s.1 = base.1) :
        future C x (w.append u) = F (signAt s 0) (signAt s 1) := by
      obtain ⟨pr,gr,l,r,_⟩ := pick (signAt s 0) (signAt s 1)
      apply extend
      apply (complete q pr (g.trans gr.symm)).mpr
      rw [two q pr,multiply,multiply,l,r]
      exact ⟨rfl,rfl⟩
    have edge : ∀ a : Signs, a ≠ (false,true) → ∀ b, F (spin a) b = F a (spin b) := by
      intro a ne b
      obtain ⟨w,s,q,g,l,r,test⟩ := h a ne b
      have e := (rep _ _ (turnPaid q 0) g).symm.trans (test.trans (rep _ _ (turnPaid q 1) g))
      rw [signTurn s q.2.2.1.2.2 0,signOther s 0 1 (by decide),
        signOther s 1 0 (by decide),signTurn s q.2.2.1.2.2 1,l,r] at e
      exact e
    intro w w' s t q q' g g' eq
    rw [multiply,multiply] at eq
    rw [rep w s q g,rep w' t q' g',reduce F edge (signAt s 0) (signAt s 1),eq]
    exact (reduce F edge (signAt t 0) (signAt t 1)).symm

end Seeker.Product311
