/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_TheTwoSimultaneousOutputColumnsOfTheHeldRingsAndTheirCommonKnock
title: Record 123 read on both simultaneous outputs of each of the two held rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Record 123 read on both simultaneous outputs of each of the two held rings. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHandColumnOfTheOriginalSignsAndEvenSquaresOfTheGenerator

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

def outputA (q : Num4) : Spinor := ![(q.r : ℂ), (q.y : ℂ)]
def outputB (q : Num4) : Spinor := ![(q.x : ℂ), (q.z : ℂ)]

def chart (phase : ℂ) (s : Room) : Column :=
  split (outputA (reading s)) (phase • outputB (reading s))

def hands (s : Room) : Column := chart Complex.I s

def both (s : Room) : Room := Knock132.after 1 (Knock132.after 0 s)

def bothWord (w : LocalWord) : LocalWord :=
  (w.append (Knock132.nativeWord 0)).append (Knock132.nativeWord 1)

end Seeker.Mass206
