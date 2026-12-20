/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_AReversibleComplementOfTheFirstPackedBit
title: A reversible complement of the first packed bit for the alternative receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: A reversible complement of the first packed bit for the alternative receiver. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheThreeOffersAtAReachedPairAndTheSixAndEightStateMachines
import Theorems.Thm_APFSeeker_two_free_wires_that_restore_profiles_are_holds_of_the_original_b01_objects_in_both_directions
import Theorems.Thm_APFSeeker_equal_oriented_multiplicities_and_disjoint_companions_allow_different_paid_futures

set_option autoImplicit false

namespace Seeker.Probes310
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open Seeker.Persistence309
open APFSib.Predictor
open APFSib.OriginalResidual

open Seeker.Return304 (instruction push)

/-- The first packed bit is off at both of Sib's inputs. No setting labels enter here. -/
def flipFour : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 4 then .cross (.var 6) else .var (2 + j.val))

def flipWord : LocalWord := instruction flipFour
def applyFlip (s : Room) : Room := push flipFour s
def flipped (m : Memory) : Memory := runWire twoModulators.dims flipFour m
def experiment (x : D) : LocalWord := (relationHistory x a).append flipWord
def outPair (x : D) : D := (x.1,false)

end Seeker.Probes310
