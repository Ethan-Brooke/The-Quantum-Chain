/-
APF Foundation Ledger — private research, Seeker 288
name: APFSeeker_a_guarded_lag_wire_listens_to_the_drive_and_the_two_outputs_and_keeps_no_extra_key
title: The conditional drive response is an existing contact with empty standalone kept set
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 286 and 287 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The conditional drive response is an existing contact with empty standalone kept set. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_EveryUpdateOffersTheSameThreeSourceReadingsToTheOtherRing

set_option autoImplicit false

namespace Seeker.Raw288

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287

theorem keepBit (x b d : Bool) :
    (x || !(b || !(!x || !d))) = (x || !b) := by
  cases x <;> cases b <;> cases d <;> rfl

theorem clearBit (x b : Bool) :
    (x || !(!(!(!x) || !b))) = (x || !b) := by
  cases x <;> cases b <;> rfl

theorem sameSide (m : Option Bool) (z : Memory) (i : Fin 2) :
    Raw280.side i (runWire twoModulators.dims (live m) z) = Raw280.side i z := by
  fin_cases i
  · rfl
  · cases m with
    | none => exact clearBit (value (z.1 1)) (value (z.2 9))
    | some a =>
      cases a
      · rfl
      · exact keepBit (value (z.1 1)) (value (z.2 9))
          (value ((runWire twoModulators.dims
          (fun i => .var i.val, fun _ => diffE) z).2 9))

theorem noCharge (m : Option Bool) : charge (contactW m) = ∅ := by
  classical
  have no : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (live m)) = ∅ := by
    rw [APFMark.Words.keptFrag]
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨_,_,_,z,h⟩ := Finset.mem_filter.mp e
    exact h (sameSide m z i)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (live m))) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators (live m))).map (inrE gTwo) = ∅
  rw [no,Finset.map_empty]




theorem xorLaw (a x y b : Bool) :
    let eq := !(!x || !y) || !(!(!x) || !(!y))
    let diff := !(!a || !(!eq)) || !(!(!a) || !eq)
    (b || !(!true || !diff)) = detect a x y b := by
  cases a <;> cases x <;> cases y <;> cases b <;> rfl

theorem contactSign (m : Option Bool) (s : Room) (h : value (s.2.1 1) = true) :
    context89 (connect m s).2 1 =
      (flag m (context89 s.2 0) (context89 s.2 1).1,(context89 s.2 1).2) := by
  refine Prod.ext ?_ ?_
  · cases m with
    | none =>
      change (!(!(!value (s.2.1 1)) || !value (s.2.2 9))) = false
      rw [h]
      rfl
    | some a =>
      cases a
      · rfl
      · let x := value (s.2.2 4)
        let y := value (s.2.2 8)
        let d := value (s.2.2 0)
        let b := value (s.2.2 9)
        let eq := !(!x || !y) || !(!(!x) || !(!y))
        let diff := !(!d || !(!eq)) || !(!(!d) || !eq)
        change (b || !(!value (s.2.1 1) || !diff)) = _
        rw [h]
        exact xorLaw d x y b
  · funext i
    fin_cases i <;> rfl

end Seeker.Raw288
