/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_TheTwoOrderComparisonAtAnInteriorGridCut
title: The two orders and the complete original history they compare
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 101 original flight and tick cuts, 102 sharp profile depth, 105 launch commutator.
status: The supplied original serving world and its actual outward flights.
statement: A trip stores the actual execution, admission, whole resource and equivalence of every typed future from that prefix.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheClockCutsAndExtremeSupportOfTheOriginalFlight

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open Seeker.Dispatch (Room keys)
open Seeker.Lineage092 Seeker.Orbit101 Seeker.Bill101 Seeker.TickOrbit101
open Seeker.Return (satisfies cls)
open Seeker.Derivation (sameWord)

namespace Seeker.Commute105
def start (n : ℕ) (o : Offset) := (outward101 n).append (pre o)

def plus (o : Offset) := Word.single (tick o)

def round (n : ℕ) (o : Offset) (r : Word Fr (clock (next o)) (clock o)) :=
  (outward101 n).append ((pre o).append (.cons (tick o) r))

/-- A whole original history and its operational reading, including every possible suffix. -/
structure Trip (C : NNReal) (x : Room) (o : Offset) (w p : Word Fr gTwo (clock o))
    (z r : St (clock o)) : Prop where
  run : Executes step w x z
  allowed : InClass C gTwo x ⟨clock o,w⟩
  sameReading : InClass C (clock o) z = InClass C (clock o) r
  addresses : charge w = keys
  bill : ∀ ε : NNReal, ε * calibration gTwo (charge w) = 3*ε
  future : ∀ {h : Ctx} (v : Word Fr (clock o) h),
    InClass C gTwo x ⟨h,w.append v⟩ ↔ InClass C gTwo x ⟨h,p.append v⟩

end Seeker.Commute105
