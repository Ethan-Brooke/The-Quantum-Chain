/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_ThePresentationsOfTheFiveRoomsAndTheExchangeOfCellsThirteenAndSeventeen
title: Current receiver settings and one interior exchange on the five original finishes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Current receiver settings and one interior exchange on the five original finishes. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_unchanged_original_service_and_a_complete_reversible_paid_contact_have_three_keys
import Theorems.Thm_APFSib_inside_record_154s_scope_an_operation_on_the_held_part_acts_through_the_joint_reading_and_with_records_blind_to_the_common_knock_the_family_ends_need_no_call_7

set_option autoImplicit false

namespace Seeker.Receiver311
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Persistence307 (paid finish)
open APFOccupant.Retains507 APFSib.ScopeSteps
open Seeker.HeldEnd097 (reading97)
open Seeker.Families090 (cellTest90)

abbrev Setting := D × D
def present (r : Setting) := testedAt97 r.1 r.2
def room (r : Setting) := finish r.1 r.2
def swap (r : Setting) : Setting := (r.1,(r.2.2,r.2.1))
def slot (j : Fin 18) : Fin 18 := if j = 13 then 17 else if j = 17 then 13 else j
def exchange : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j => .var (2 + (slot j).val))
def move : LocalWord := instruction exchange
def moved (s : Room) : Room := (s.1,s.2.1,fun j => s.2.2 (slot j))
def history (r : Setting) : Nat → LocalWord
  | 0 => Chain097.history97 r.1 r.2
  | n+1 => (history r n).append move
def now (n : Nat) (r : Setting) := swap^[n] r
def future (C : NNReal) (x : Room) (w : LocalWord) (k : Ctx) (q : Word Fr gTwo k) : Prop :=
  InClass C gTwo x ⟨k,w.append q⟩

end Seeker.Receiver311
