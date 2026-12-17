/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_a_copy_and_two_separate_knocks_present_the_lower_row_and_rejoin_the_two_rings
title: One capture presents the first ordered reading and preserves the original comparison
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: One capture presents the first ordered reading and preserves the original comparison. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoPointwiseComparisonsBeforeTheSameWriter

set_option autoImplicit false

namespace Seeker.Contact249

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

theorem combine {u v : W} {s t z : Room}
    (a : paidRun u s t) (b : paidRun v t z) :
    paidRun (u.append v) s z := by
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,a.1,b.1⟩,?_,b.2.2.trans a.2.2⟩
  rw [charge_append]
  exact Finset.union_subset a.2.1 b.2.1

theorem hitOne (k : Fin 2) (t : Room) :
    paidRun (nativeWord k) t (after k t) :=
  ⟨nativeRuns _ _,nativeCost _,rfl⟩

theorem joinAfter (t : Room) (h : stable t)
    (eq : context89 t.2 1 = context89 t.2 0) :
    let p := after 0 t
    let q := after 1 p
    stable p ∧ stable q ∧ context89 q.2 1 = context89 q.2 0 ∧
    (view q).1 = J (view t).1 ∧
    native p.2 = headings (view q).1 (reverseD (view q).1) := by
  intro p q
  have l : stable p := heldAfter 0 _ h
  have x : (view q).1 = J (view t).1 :=
    (Raw243.unselected 1 0 p.2 (by decide)).trans (actualTurn 0 t.2 (h 0))
  refine ⟨l,heldAfter 1 _ l,?_,x,?_⟩
  · change context89 (Knock132.afterMem 1 (Knock132.afterMem 0 t.2)) 1 =
      context89 (Knock132.afterMem 1 (Knock132.afterMem 0 t.2)) 0
    rw [Knock132.contextAction,Knock132.contextAction]
    simp only [knockAtCtx,Function.update_self,Function.update_of_ne
      (by decide : (0 : Fin 2) ≠ 1),Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),eq]
  · change headings (readD (context89 (Knock132.afterMem 0 t.2) 0))
      (readD (context89 (Knock132.afterMem 0 t.2) 1)) = _
    rw [x,actualTurn 0 _ (h 0),Raw243.unselected 0 1 _ (by decide),eq]
    have j (d : D) : reverseD (J d) = d := by simp [reverseD,J]
    rw [j]
    rfl

theorem keepList (s : Room) : (after 1 (after 0 s)).2.1 = s.2.1 := by
  funext i
  fin_cases i <;> rfl

theorem east (s : Room) :
    paidRun lower s (startRow s) ∧ stable (startRow s) ∧
    paidRun (nativeWord 1) (startRow s) (joined s) ∧ stable (joined s) ∧
    context89 (joined s).2 1 = context89 (joined s).2 0 ∧
    value ((joined s).2.1 0) = tag s ∧
    headRead s = J (view (captured s)).1 ∧
    native (startRow s).2 = headings (headRead s) (reverseD (headRead s)) := by
  obtain ⟨e,k,g,h,c,f,_⟩ := enter s
  obtain ⟨l,r,d,x,y⟩ := joinAfter (captured s) h ((c 1).trans (c 0).symm)
  have z : (joined s).2.1 = (captured s).2.1 := keepList _
  exact ⟨combine (show paidRun onset s (captured s) from ⟨e,k,g⟩) (hitOne 0 _),
    l,hitOne 1 _,r,d,by rw [z]; exact f,x,y⟩

end Seeker.Contact249
