/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_the_first_registration_selects_the_unique_positive_read_at_five_keys
title: Each first registration permits just its own positive read at five keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: Each first registration permits just its own positive read at five keys. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFirstWayEntryAndOneCommonTurn

set_option autoImplicit false

namespace Seeker.First224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)

theorem bit (a d : Bool) (m : Memory) :
    (cut a m).1.1 (key d) = true ↔ d = a := by
  change Function.update (pre m).1.1 (key a) true (key d) = true ↔ _
  by_cases e : d = a
  · subst d
    simp
  · have ne : key d ≠ key a := by
      cases d <;> cases a <;> first | exact (e rfl).elim | decide
    rw [Function.update_of_ne ne, Split146.blank]
    exact iff_of_false (by decide) e

theorem readIff (d : Bool) (s : Room) :
    (∃ y, Executes step (asked d) s y) ↔ s.1.1 (key d) = true := by
  constructor
  · rintro ⟨y,z,h,_⟩
    exact h.1
  · exact fun b => ⟨s,s,⟨b,rfl⟩,rfl⟩

theorem readCost (d : Bool) : charge (asked d) = {packetKey d} := by
  simp [asked,Word.single,charge,keptByFragments,Split146.check,keptFrag,
    TiedGrid.kf,inlE,packetKey,key]

theorem price (a : Bool) : charge (early a) = five a ∧ calibration gTwo (five a) = 5 := by
  constructor
  · rw [early,charge_append,charge_append,TwoHomes145.rereadKeys,
      Split146.flight,charge_append,FieldLap130.cost,Split146.chargeGet]
    simp [five,Finset.insert_comm]
  · have fresh : packetKey a ∉ insert extra keys := by
      rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
      cases a <;> decide
    have n := TwoHomes145.size
    change (((insert extra keys).card : Nat) : NNReal) = 4 at n
    change (((insert (packetKey a) (insert extra keys)).card : Nat) : NNReal) = 5
    rw [Finset.card_insert_of_notMem fresh]
    push_cast
    rw [n]
    norm_num

theorem firstTask (C : NNReal) (hr : Respects C) (a : Bool) (m : Memory) :
    Homes223.full C hr (cut a m) := by
  intro p hp t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (cut a m) = true
  rcases Finset.mem_insert.mp hd with h | h
  · subst d
    change Function.update (TwoHomes145.closed m).1.1 (key a) true
      (TiedGrid.pairRec (0,0) p false) = true
    rw [Function.update_of_ne (by intro e; cases e)]
    rcases hp with rfl | rfl
    · exact (TwoHomes145.keptAtBoth m).2.1
    · exact (TwoHomes145.keptAtBoth m).2.2
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact ServingMotion.finish_side _ i

end Seeker.First224
