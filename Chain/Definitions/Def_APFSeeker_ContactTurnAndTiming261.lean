/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_ContactTurnAndTiming261
title: The real E4 contact followed by the coupled knock or its two mark wires
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: The real E4 contact followed by the coupled knock or its two mark wires. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_CrossingTheTwoNativeSchedules261

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

open Seeker.Start256 (pause)
open Seeker.Feed260 (initialResponse contactRead)

def check (j : Fin 2) : W := initialResponse.append (contactRead j)

def pairWire : W := liftMarks (0,0) knockBothWord

def change (paired : Bool) : W := if paired then coupled else pairWire

noncomputable def lastFlight (now : Bool) : W :=
  ((pause now).append Raw243.reset).append (FieldLap130.lap false)

noncomputable def startPath (j : Fin 2) (paired now : Bool) : W :=
  ((check j).append (change paired)).append (lastFlight now)

def afterChange (paired : Bool) (s : Room) : Room :=
  let b := Ancestry250.nextBoth s
  if paired then b else (s.1,b.2)

noncomputable def launch (m : Memory) (paired now : Bool) : Room :=
  if paired then spin 1 (focused m now) else focused m now

def served (C : NNReal) (hr : Respects C) (s : Room) (u : W) (t : Room) : Prop :=
  Executes step u s t ∧ charge u ⊆ keys ∧ reaches C hr t

def complete (C : NNReal) (hr : Respects C) (s : Room) (u : W) (t : Room) : Prop :=
  served C hr s u t ∧
  (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
  sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
  InClass C gTwo s ⟨gTwo,u.append Coupling.trial⟩ ∧
  history C hr s (u.append Coupling.trial) (ready t) keys 3

end Seeker.Cross261
