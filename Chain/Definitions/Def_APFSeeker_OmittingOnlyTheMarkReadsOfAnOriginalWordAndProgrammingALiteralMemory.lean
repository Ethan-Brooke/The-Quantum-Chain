/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_OmittingOnlyTheMarkReadsOfAnOriginalWordAndProgrammingALiteralMemory
title: A typed transformation that omits exactly the mark reads and a separate literal memory wire
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: A typed transformation that omits exactly the mark reads and a separate literal memory wire. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_original_trial_realizes_both_coefficients_while_a_changed_ring_setting_breaks_the_identification

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

def skim : {g h : Ctx} → Fr g h → Word Fr g h
  | _, _, .marks a (.read b _) => .nil (a,b)
  | _, _, .marks a (.wire b w) => .single (.marks a (.wire b w))
  | _, _, .grid b f => .single (.grid b f)
  | _, _, .knockBoth a => .single (.knockBoth a)

def loose : {g h : Ctx} → Word Fr g h → Word Fr g h
  | _, _, .nil g => .nil g
  | _, _, .cons f u => (skim f).append (loose u)

/-- A separately programmed word for a specified finite raw memory. -/
def literal (m : Memory) : W :=
  (fun i => embed (m.1 i),fun i => embed (m.2 i))

def attainable (k : Ctx) (C : NNReal) (K : Finset (Rec gTwo)) (x : Room)
    (P : APFPaper6.TiedGrid.St → Finset (Rec gTwo) → Prop) : Prop :=
  ∃ (w : Word Fr gTwo k) (z : St k), Executes step w x z ∧
    calibration gTwo (K ∪ charge w) ≤ cap C gTwo ∧ P z.1 (K ∪ charge w)

def reachable (C : NNReal) (K : Finset (Rec gTwo)) (x z : Room)
    (T : Finset (Rec gTwo)) : Prop :=
  ∃ w : LocalWord, Executes step w x z ∧ K ∪ charge w = T ∧ calibration gTwo T ≤ cap C gTwo

end Seeker.Route208
