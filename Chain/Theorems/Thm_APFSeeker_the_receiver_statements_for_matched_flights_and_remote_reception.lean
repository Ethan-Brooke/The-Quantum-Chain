/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_the_receiver_statements_for_matched_flights_and_remote_reception
title: Receiver in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Receiver153.lean and its original source and build records.
statement: The destination make uses the incoming field even if its marks are fixed to the very same arbitrary memory in both comparisons. This cut-level control does not attach or prepare an independently owned receiver.
-/
import Definitions.Def_APFSeeker_TheReceiverForMatchedFlightsAndRemoteReception

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (named83)

open Seeker.Trial150 (LocalWord launch)

open Seeker.TwoHomes145 (remote extra again)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.Route153 (arrival)

namespace Seeker.Receiver153

theorem paid : keys ∪ charge listen = insert extra keys := by
  have h := FarCircuit152.travelKeys
  simpa only [listen,FarCircuit152.travel,charge_append,TwoHomes145.freeFlight,Finset.empty_union] using h

theorem brightRun (s : Room) (hg : s.1 = (Derivation.flatFinish named83).1) :
    Executes step listen (arrival false s) (remoteEnd s) := by
  obtain ⟨both,here,there⟩ := (executes_append step _ _ _ _).mp (FarCircuit152.travels named83 s hg)
  obtain ⟨mid,flight,write⟩ := (executes_append step _ _ _ _).mp here
  obtain rfl : mid = arrival false s := Trial150.sameEnd flight (TwoHomes145.flies s)
  exact (executes_append step _ _ _ _).mpr ⟨both,write,there⟩

theorem darkStop (s : Room) (hg : s.1 = (Derivation.flatFinish named83).1) (z : Room) :
    ¬ Executes step listen (arrival true s) z := by
  intro run
  obtain ⟨_,⟨_,make,_⟩,_⟩ := (executes_append step _ _ _ _).mp run
  exact (by decide : true ≠ false) ((Route153.writerIff true s hg).1 make.1)

/-- The destination make uses the incoming field even if its marks are fixed to
the very same arbitrary memory in both comparisons. This cut-level control
does not attach or prepare an independently owned receiver. -/
theorem fixedMemory (s : Room) (hg : s.1 = (Derivation.flatFinish named83).1)
    (k : Bool) (m : Contact.Memory) :
    runs (writer remote) ((arrival k s).1,m) ↔ k = false :=
  Route153.writerIff k s hg

theorem fresh (s : Room) (hg : s.1 = (Derivation.flatFinish named83).1) (k : Bool) :
    (arrival k s).1.1 (pairKey remote) = false := by
  rw [congrArg Prod.fst (Route153.kept k s),hg]
  rfl

theorem registered (C : NNReal) (hr : Respects C) (b : Bool) (v : LocalWord) (s : Room)
    (hg : s.1 = (Derivation.flatFinish named83).1)
    (past : Executes step v (launch b) (arrival false s)) (bill : charge v = keys) :
    FarSignal152.Receipt C hr b (v.append listen) (remoteEnd s) := by
  have go := (executes_append step v listen _ _).mpr ⟨_,past,brightRun s hg⟩
  have hc : charge (v.append listen) = insert extra keys := by rw [charge_append,bill,paid]
  have tasks := RemoteCut152.bothTasks C hr named83 s (remoteEnd s) hg
    (Return.pairRun Return.order _).2.2.1.symm (RemoteCut152.drawn s)
  refine ⟨go,?_,tasks,hc,?_,?_⟩
  · change ((∃ y, Executes step _ _ y) ∧ calibration gTwo (charge _) ≤ _) ↔ _
    rw [hc,TwoHomes145.size,and_iff_right ⟨_,go⟩]
  · intro ε
    change ε * calibration gTwo (charge _) = _
    rw [hc,TwoHomes145.size,mul_comm]
  · intro g tail
    simpa only [hc] using Close124.fitsAfter C _ go tail

end Seeker.Receiver153
