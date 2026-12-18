/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_one_common_carrier_and_the_same_spent_union_fix_every_remaining_admission
title: The original keeper fixes the spent union after any approach to the designated carrier
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: The original keeper fixes the spent union after any approach to the designated carrier. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSecondWayReflectionWithAQuarterTurnAndThePermittedContacts

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)

open Seeker.Write259 (keep make)
open Seeker.Source241 (sameAt noExtra fullRun)
open Seeker.Match128 (six)

/-- No equal-charge premise on the two prefixes is needed when the keeper still follows. -/
theorem absorbed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {u : W} (e : Executes step u x y)
    (k : cls C y = (alignTwo C hr site).carrier) :
    charge (u.append keep) = keys ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo x ⟨g,(u.append keep).append v⟩ ↔
      InClass C gTwo y ⟨g,keep.append v⟩ := by
  have sub := noExtra C hc hr u e k
  have full : charge keep = keys := rfl
  refine ⟨by rw [charge_append,full,Finset.union_eq_right.mpr sub],?_⟩
  intro g v
  have h : charge u ⊆ charge (keep.append v) := by
    rw [charge_append,full]
    exact Finset.Subset.trans sub Finset.subset_union_left
  rw [Word.append_assoc,Close124.fitsAfter C u e,Finset.union_eq_right.mpr h]
  rfl

theorem approach (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {u : W} (e : Executes step u x y)
    (go : runs (TurnWriter.writer site) (six y))
    (k : cls C (written y) = (alignTwo C hr site).carrier) :
    InClass C gTwo y sameWord.val ∧
    history C hr x (u.append Coupling.trial) (ready y) keys 3 ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo x ⟨g,(u.append Coupling.trial).append v⟩ ↔
      InClass C gTwo (written y) ⟨g,keep.append v⟩ := by
  obtain ⟨adm,base,writer⟩ := fullRun C hc hr y go
  have cut : Executes step ((u.append Coupling.motion).append make) x (written y) := by
    exact (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,e,Run128.sixRun y⟩,_,writer,rfl⟩
  have eq : ((u.append Coupling.motion).append make).append keep =
      u.append Coupling.trial := by
    rw [Word.append_assoc,Word.append_assoc]
    rfl
  obtain ⟨cost,suffix⟩ := absorbed C hc hr cut k
  rw [eq] at cost suffix
  have run := (executes_append step u Coupling.trial x (ready y)).mpr ⟨_,e,base.1⟩
  exact ⟨adm,⟨run,base.2.1,cost,Relative225.price C _ _ _ run _ cost 3 Fork240.basic⟩,suffix⟩

theorem designated (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y s t : Room} {u v : W}
    (e : Executes step u x y) (f : Executes step v s t)
    (go : runs (TurnWriter.writer site) (six y))
    (pass : runs (TurnWriter.writer site) (six t))
    (k : cls C (written y) = (alignTwo C hr site).carrier)
    (j : cls C (written t) = (alignTwo C hr site).carrier) :
    history C hr x (u.append Coupling.trial) (ready y) keys 3 ∧
    history C hr s (v.append Coupling.trial) (ready t) keys 3 ∧
    ∀ {g : Ctx} (w : Word Fr gTwo g),
      InClass C gTwo x ⟨g,(u.append Coupling.trial).append w⟩ ↔
      InClass C gTwo s ⟨g,(v.append Coupling.trial).append w⟩ := by
  obtain ⟨_,a,p⟩ := approach C hc hr e go k
  obtain ⟨_,b,q⟩ := approach C hc hr f pass j
  exact ⟨a,b,fun w => (p w).trans ((sameAt C (k.trans j.symm) _).trans (q w).symm)⟩

end Seeker.Contact272
