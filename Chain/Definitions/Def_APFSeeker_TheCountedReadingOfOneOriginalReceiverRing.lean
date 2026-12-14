/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 133
name: APFSeeker_TheCountedReadingOfOneOriginalReceiverRing
title: The counted coordinate of one original receiver ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 133. Seeker 132, original singleton family.
statement: Reads the coordinate of the original receiver memory.
-/
import Theorems.Thm_APFSeeker_the_original_settled_service_realizes_the_counted_quarter_turn_for_three_addresses

set_option autoImplicit false

open APFPaper5.K1.SideAndRing (held)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89)
open Seeker.Contact (Memory)
open Seeker.Knock132 (afterMem)

namespace Seeker.TurnReading133
/-- The counted coordinate of the singleton family read from this receiver. -/
noncomputable abbrev reading (k : Fin 2) (m : Memory) : ℂ :=
  toCN (numN (tallyN (family89 m))) k

end Seeker.TurnReading133
