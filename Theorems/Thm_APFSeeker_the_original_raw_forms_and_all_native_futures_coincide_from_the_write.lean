/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_original_raw_forms_and_all_native_futures_coincide_from_the_write
title: The two original writes merge all raw data and every typed future including the spent resource union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The two original writes merge all raw data and every typed future including the spent resource union. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_original_writer_merges_two_actual_distinct_continuation_classes

set_option autoImplicit false

namespace Seeker.Persistence270

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open Seeker.Home263 (route toStart)
open Seeker.Remainder269 (boundary merge)
open Seeker.Reference252 (beforeKnock)

theorem localSame (a b : Room) (h : a.2 = b.2) : localRing a = localRing b := by
  have v := Start256.sameCapture h
  have k := congrArg (Seeker.Knock132.afterMem 0) v
  exact congrArg APFMark.Inside.firstOf k

theorem sameMemory {u v w : Room} (a : step gTwo gTwo (TurnWriter.writer site) u w)
    (b : step gTwo gTwo (TurnWriter.writer site) v w) : u.2 = v.2 := by
  have i := congrArg (fun z : Room => z.2) ((WriterBoundary.writer_rule site _ _).mp a).2
  have j := congrArg (fun z : Room => z.2) ((WriterBoundary.writer_rule site _ _).mp b).2
  exact i.symm.trans j

theorem raw (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let u := incoming m true false
    let v := incoming m true true
    let a := start m true false
    let b := start m true true
    cls C u ≠ cls C v ∧ u.2 = v.2 ∧
    localRing u = localRing v ∧
    beforeKnock (localRing u) = beforeKnock (localRing v) ∧
    unturned (localRing u) = unturned (localRing v) ∧
    written a = written b ∧ ready a = ready b := by
  intro u v a b
  obtain ⟨_,_,_,diff,hu,hv,_,w,f,_⟩ := merge C hc hr m
  have eq : u.2 = v.2 := sameMemory hu hv
  have ringEq : localRing u = localRing v := localSame u v eq
  exact ⟨diff,eq,ringEq,congrArg beforeKnock ringEq,congrArg unturned ringEq,w.symm,f.symm⟩

theorem fromWrite (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (e : Bool) {g : Ctx} (v : Word Fr gTwo g) (z : St g) :
    let w := (toStart m true e).append (Coupling.motion.append Write259.make)
    Executes step (w.append v) (src m) z ↔
      Executes step v (written (start m true false)) z := by
  intro w
  obtain ⟨_,_,_,_,_,a,b,c,_⟩ := boundary C hc hr m e
  have write : Executes step Write259.make (incoming m true e)
      (written (start m true false)) := ⟨_,c,rfl⟩
  have done : Executes step w (src m) (written (start m true false)) :=
    (executes_append step _ _ _ _).mpr ⟨_,a,(executes_append step _ _ _ _).mpr ⟨_,b,write⟩⟩
  exact Start256.splitAfter done v z

theorem everyFuture (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {g : Ctx} (v : Word Fr gTwo g) (z : St g) :
    let x := src m
    let a := route m true false
    let b := route m true true
    let f := ready (start m true false)
    (Executes step (a.append v) x z ↔ Executes step v f z) ∧
    (Executes step (b.append v) x z ↔ Executes step v f z) ∧
    (InClass C gTwo x ⟨g,a.append v⟩ ↔ InClass C gTwo x ⟨g,b.append v⟩) ∧
    (InClass C gTwo x ⟨g,b.append v⟩ ↔
      (∃ t, Executes step v f t) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo) := by
  intro x a b f
  obtain ⟨_,_,_,_,_,_,_,_,_,p,q,_⟩ := merge C hc hr m
  have u := p.2.2.2.2.2 v
  have w := q.2.2.2.2.2 v
  exact ⟨Start256.splitAfter p.1 _ _,Start256.splitAfter q.1 _ _,u.trans w.symm,w⟩

end Seeker.Persistence270
