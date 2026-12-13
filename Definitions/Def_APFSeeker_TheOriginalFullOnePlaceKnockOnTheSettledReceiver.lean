/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 132
name: APFSeeker_TheOriginalFullOnePlaceKnockOnTheSettledReceiver
title: The complete native one-place knock and the history following original service and settling
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 132. The original two-modulator wires, the named 089 service and sweep, Paper 1 Supplement v9.28 and Paper 5 Supplement v7.33.
statement: The selected native wire runs the original feedback and settling on ring zero or one of the same receiver.
-/
import Definitions.Def_APFSeeker_TrialNineOneTheHomeAndReturnWordsAndTheWordsTheirProofsUse

set_option autoImplicit false
open APFPaper1.Continuation APFOne
open APFMark.Inside (twoModulators knockFirst knockSecond knockFirstWire knockSecondWire)
open Seeker.Dispatch (Room)
open Seeker.Contact (Memory)

namespace Seeker.Knock132

def afterMem (k : Fin 2) (m : Memory) : Memory :=
  if k = 0 then knockFirst m else knockSecond m

def nativeWord (k : Fin 2) : Word Fr gTwo gTwo :=
  .single (.marks (0,0) (.wire twoModulators (if k = 0 then knockFirstWire else knockSecondWire)))

def after (k : Fin 2) (s : Room) : Room := (s.1, afterMem k s.2)

def wholeWord (k : Fin 2) : Word Fr gTwo gTwo :=
  Domain089.serveThenSettle89.append (nativeWord k)

end Seeker.Knock132
