/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_TheRelativeParityOfAPlaceAtEachClockAndWhatThePairBookCanHold
title: A place has a relative parity for each clock and a pair record remembers its own two clocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: A place has a relative parity for each clock and a pair record remembers its own two clocks. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_nonzero_original_write_forgets_the_full_input_members_but_keeps_the_unordered_shares

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

/-- The differences of the relative coordinates remember the partial lap
even when the number of complete laps is unknown. -/
def layer (o : V3) (k : Fin 3) (p : V3) : Prop :=
  (p.y - o.y - (p.x - o.x)) % 2 = (if k = 0 then 0 else 1) ∧
  (p.z - o.z - (p.x - o.x)) % 2 = (if k = 2 then 1 else 0)

def support (o : V3) (c : GCtx) (F : JField) : Prop :=
  ∀ p q, F p q ≠ zeroJ → layer o c.1 p ∧ layer o c.2 q

def ledger (o : V3) (B : TiedGrid.Rc → Bool) : Prop :=
  ∀ d p side, B (TiedGrid.pairRec d p side) = true →
    layer o d.1 p ∧ layer o d.2 p

def fits (o : V3) (c : GCtx) (z : TiedGrid.St) : Prop :=
  support o c z.2 ∧ ledger o z.1

def servedAt (C : NNReal) (hr : Respects C) (p : V3) (s : Room) : Prop :=
  ∀ t ∈ (alignTwo C hr p).carried, t.val (Seeker.Return.cls C s) = true

end Seeker.Clock200
