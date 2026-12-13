/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 153
name: APFSeeker_the_route_statements_for_matched_flights_and_remote_reception
title: Route in the matched flights and remote reception
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 153, Route153.lean and its original source and build records.
statement: This is the actual make guard at a fixed destination. It looks at neither ring.
-/
import Definitions.Def_APFSeeker_TheRouteForMatchedFlightsAndRemoteReception

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.TwoHomes145 (remote)

open Seeker.Pair083 (named83)

namespace Seeker.Route153

theorem flies (k : Bool) (s : Room) : Executes step (flight k) s (arrival k s) := by
  refine (executes_append step _ _ _ _).2 ⟨_,?_,FieldLap130.run false _⟩
  refine (executes_append step _ _ _ _).2 ⟨_,?_,FieldLap130.run false _⟩
  exact (executes_append step _ _ _ _).2 ⟨_,FieldLap130.run _ _,FieldLap130.run _ _⟩

theorem cost (k : Bool) : charge (flight k) = ∅ := by
  simp only [flight,charge_append,FieldLap130.cost,Finset.union_empty]

theorem task (C : NNReal) (hr : Respects C) (k : Bool) (s : Room)
    (hs : Return.satisfies C hr s) : Return.satisfies C hr (arrival k s) :=
  FieldLap130.task C hr _ _ (FieldLap130.task C hr _ _
    (FieldLap130.task C hr _ _ (FieldLap130.task C hr _ _ hs)))

theorem kept (k : Bool) (s : Room) :
    ((arrival k s).1.1,(arrival k s).2) = (s.1.1,s.2) :=
  (FieldLap130.kept false _).trans ((FieldLap130.kept false _).trans
    ((FieldLap130.kept (!k) _).trans (FieldLap130.kept (!k) s)))

private theorem darkLap (s : Room)
    (dark : ∀ q, s.1.2 remote q = TwoWaysGrid.zeroJ) :
    ∀ q, (afterLap false s).1.2 remote q = TwoWaysGrid.zeroJ := by
  intro q
  exact (FieldLap130.oppositeCoordinate s (emptyField s) remote q).2 dark

theorem dark (s : Room) (hg : s.1 = (Derivation.flatFinish named83).1) :
    ∀ q, (arrival true s).1.2 remote q = TwoWaysGrid.zeroJ := by
  apply darkLap
  apply darkLap
  apply darkLap
  apply darkLap
  intro q
  rw [hg]
  change CornerScalar.joint (0,-4) (TwoWaysGrid.onlyAtJ site site TwoWays.singlet remote q) = _
  rw [TwoWaysGrid.onlyAtJ,if_neg (by simp [show remote ≠ site by decide])]
  rfl

theorem bright (s : Room) (hg : s.1 = (Derivation.flatFinish named83).1) :
    (arrival false s).1.2 remote remote = (⟨0,0,0,-16⟩,⟨0,16,0,0⟩) := by
  change (TwoHomes145.arrived s).1.2 remote remote = _
  rw [RemoteCut152.sameArrivalGrid hg]
  exact TwoHomes145.arrivals _

/-- This is the actual make guard at a fixed destination. It looks at neither ring. -/
theorem writerIff (k : Bool) (s : Room) (hg : s.1 = (Derivation.flatFinish named83).1) :
    runs (writer remote) (arrival k s) ↔ k = false := by
  change (TwoWaysGrid.gainPair false ((arrival k s).1.2 remote remote) ≠ _) ↔ _
  cases k with
  | false => rw [bright s hg]; decide
  | true => rw [dark s hg remote]; decide

end Seeker.Route153
