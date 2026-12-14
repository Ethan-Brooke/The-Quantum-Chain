/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 133
name: APFSeeker_TheIntegerReadingOfAnOriginalReceiverRing
title: The unscaled integer reading of one receiver ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 133. Original B06 serving trial, Seeker 132, and Paper 24 Supplement v1.5.
statement: Reads the original family count before conversion to complex numbers.
-/
import Definitions.Def_APFSeeker_TheCountedReadingOfOneOriginalReceiverRing

set_option autoImplicit false

open APFPaper5.K1.SideAndRing (held)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89)
open Seeker.Contact (Memory)
open Seeker.Knock132 (afterMem)

namespace Seeker.TurnReading133

noncomputable abbrev raw (k : Fin 2) (m : Memory) : GaussianInt :=
  numN (tallyN (family89 m)) k

end Seeker.TurnReading133
