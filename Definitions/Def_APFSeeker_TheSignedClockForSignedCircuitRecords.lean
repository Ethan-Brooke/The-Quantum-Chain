/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_TheSignedClockForSignedCircuitRecords
title: Signed clock in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, SignedClock140.lean and its original source and build records.
statement: Both arguments are read from the reached room. No initial-room parameter or external sign bit occurs in this decoder.
-/
import Theorems.Thm_APFSeeker_the_clock_wire_statements_for_signed_circuit_records
import Theorems.Thm_APFSeeker_a_signed_second_clock_moment_cannot_be_written_by_a_word_of_raw_carries

set_option autoImplicit false

open APFOne APFOriented APFPaper5.K2.Record145 APFPaper5.K2.RunOfKnocks

open APFPaper5.K1.SideAndRing (held)

open Seeker.HeldClock140

open Seeker.Domain089 (context89)

namespace Seeker.SignedClock140

/-- Keep the original way as the reference. Read the second native occurrence in
    the opposite slot using the corpus's signed multiplicity of one occurrence. -/
def inSlots (x y : Bool × Bool) : Drawing (Bool × Bool) :=
  fun v => once x v + omult rev (once y) (rev x) * once (rev x) v

/-- Both arguments are read from the reached room. No initial-room parameter
    or external sign bit occurs in this decoder. -/
def drawn (s : Dispatch.Room) (k : Fin 2) : Drawing (Bool × Bool) :=
  let r := context89 s.2 k
  inSlots (now r) (other r)

end Seeker.SignedClock140
