/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_TheSamePairTurnOnTheSecondSettlingLaw
title: The same two signs and signed turn on the two settling laws
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original sign experiment, the 184 wider crosses, and the actual starting reading.
statement: Only the low and high ticks differ. The turn and the tested sign are literally those of the original experiment.
-/
import Theorems.Thm_APFSeeker_the_extra_changing_mark_does_not_descend_to_the_original_occupant

set_option autoImplicit false

namespace Seeker.Sign189

open Seeker.Origin188 (Gates answer op run)
open Seeker.Interface149 (eight)


def alt (c : Fin 3) (x : Gates) : Gates :=
  if c = 0 then APFSib.EightMarks.step Wide184.wide false x
  else if c = 1 then APFSib.EightMarks.step Wide184.wide true x
  else op 2 x

def travel (x : Gates) (u : List (Fin 3)) : Gates :=
  u.foldl (fun s c => alt c s) x

def reply (u v : List (Fin 3)) : Bool := travel (travel (eight 0) u) v 3

end Seeker.Sign189
