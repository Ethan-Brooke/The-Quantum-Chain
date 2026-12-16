/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_TwoJointReadingsAfterTheIndividualArrivalsAreLost
title: The two first-way offers, original relay joining, common projection and northern test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The two first-way offers, original relay joining, common projection and northern test. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_repeated_joint_history_preserves_the_original_service_the_task_and_the_whole_bill
import Theorems.Thm_APFSeeker_the_successful_field_test_keeps_all_tasks_and_uses_exactly_seven_keys

set_option autoImplicit false

namespace Seeker.Joint203

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

abbrev Wave := V3 → Num4
def blank : Num4 := ⟨0,0,0,0⟩
def spot : V3 := ⟨1,0,1⟩
def key := TiedGrid.wayRec true (1,0) spot false
noncomputable def spent := insert (Sum.inl key) otherKeys
noncomputable def book := updated other key (fun _ _ => zeroJ)

def lap (u : Wave) := MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 u))
def beginOne : Wave := MarkGrid.onlyAt hub ⟨1,0,0,0⟩
def startOne (early : Bool) : Wave := if early then beginOne else lap (lap beginOne)
def keptOne (u : Wave) := MarkGrid.onlyAt spot (MarkWorld.partOn false (MarkGrid.tickField 1 u spot))
def closeOne (u : Wave) := MarkGrid.tickField 0 (MarkGrid.tickField 2 (keptOne u))
def shape (early : Bool) : Wave :=
  if early then lap (lap (closeOne beginOne)) else closeOne (lap (lap beginOne))
def inbound (b : Bool) : Wave := fun p => (field b hub p).1
def row (b : Bool) := MarkGrid.tickField 1 (inbound b)
def lastRow (b : Bool) := MarkGrid.tickField 2 (row b)
def storedWave := MarkGrid.onlyAt fifthPlace ⟨0,0,0,-256⟩
def live := MarkGrid.tickField 0 storedWave
noncomputable def both (u v : Wave) := carry book (pairF u v)
noncomputable def entry (e b : Bool) := both (shape e) (inbound b)
noncomputable def joining (e b : Bool) : St afterOne := ((book.1.1,pairF (shape e) (row b)),book.2)
noncomputable def finish (e : Bool) := both (shape e) live
noncomputable def answer (e b : Bool) := (joining e b).1.2 site middle
noncomputable def northEnd := carry book (madePairF north false (pairF (shape true) (lap live)))

def pulse : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick1 (0,0))) (.cons (.grid _ (.mk (1,0) true spot false))
    (.cons (.grid _ (.rd (1,0) true spot false))
    (.cons (.grid _ (.tick1 (1,0))) (.single (.grid _ (.tick1 (2,0)))))))
def twice := first.append first
def offer (early : Bool) := if early then pulse.append twice else twice.append pulse
def beforeJoin (e b : Bool) := ((pre b).append (offer e)).append pairReads
def route (e b : Bool) := (beforeJoin e b).append makeLap
def probe := Coupling.three.append ((Word.single (writer north)).append (checkAt north))
def tested (e b : Bool) := (route e b).append probe

end Seeker.Joint203
