/-
APF Foundation Ledger — reconstruction candidate, 2026-12-10.
name: APFSeeker_TheTwoKnockTrialAndItsOriginalServingCuts
title: The physical two-knock trial, its complete room readings and original service boundaries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 325 item 1. Trial 091 and Seeker 106, Seeker 109A, Builder 521 and 524, and the Paper 1 Supplement occupancy formulation.
status: Result on the supplied original OneWorld.
statement: The readings include both listed cells and all eighteen internal cells. Both alternatives use the same word and writer on their own reached rooms.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TrialNineOneTheHomeAndReturnWordsAndTheWordsTheirProofsUse
import Definitions.Def_APFSeeker_SharedWordsFromServiceLocal92
import Definitions.Def_APFSeeker_SharedWordsFromContactGate

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFPaper6 APFOne.TurnWriter LawsOfForm
open APFPaper6.TwoWaysGrid (onlyAtJ)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Lineage091 (atSix91 nextSix91)
open Seeker.Lineage092 (filterInput92)
open Seeker.Dispatch (Room)

namespace Seeker.Receiver095

/-- The grid writer sets the original pair key and keeps the presented local field
at its home. Both modulator memories pass through intact. -/
def first95 (base : Room) (j : TwoWays.Joint2) : Room :=
  ((Function.update base.1.1 (pairKey site) true,onlyAtJ site site j),base.2)
end Seeker.Receiver095

namespace Seeker.Return099

/-- The original service followed by the six unpaid grid ticks. -/
def prefix99 := sameWord.val.2.append nextSix91
end Seeker.Return099

namespace Seeker.Endpoints105

/-- The actual original writer output after the next six ticks. -/
def writerAt (x : Room) := Seeker.Receiver095.first95 x (filterInput92 x)

/-- The keeper finish reached from that writer. -/
def endAt (x : Room) := ServingMotion.finish (writerAt x)
end Seeker.Endpoints105

namespace Seeker.Double106
/-- The two-fragment coupled word. -/
def twice : Word Fr gTwo gTwo := .cons knock (Word.single knock)
/-- State obtained by two native coupled fragments. -/
def afterTwo (x : Room) : Room := act knock (act knock x)
end Seeker.Double106

open Seeker.Double106 (afterTwo twice)

namespace Seeker.Operational106

/-- Equality of every Boolean reading of the listed forms and of the eighteen internal cells. -/
def sameValues (x y : Room) :=
  (∀ i, value (x.2.1 i) = value (y.2.1 i)) ∧ ∀ j, value (x.2.2 j) = value (y.2.2 j)

def cut (m : Memory) := atSix91 (flatFinish m)
def inlet (m : Memory) (hit : Bool) := if hit then afterTwo (cut m) else cut m
def written (m : Memory) (hit : Bool) := Seeker.Receiver095.first95 (inlet m hit) (filterInput92 (inlet m hit))
def finish (m : Memory) (hit : Bool) := ServingMotion.finish (written m hit)
def action (hit : Bool) : Word Fr gTwo gTwo := if hit then twice else .nil _
def history (hit : Bool) : Word Fr gTwo gTwo :=
  Seeker.Return099.prefix99.append ((action hit).append Seeker.Coupling.trial)

end Seeker.Operational106
