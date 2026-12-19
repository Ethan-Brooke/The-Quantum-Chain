/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_a_single_live_wire_drives_the_partner_from_the_source_and_never_moves_either_place_side
title: The same fixed raw contact sets the second drive from the first ring in every case
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The same fixed raw contact sets the second drive from the first ring in every case. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheLiveSignAndFourGatesOfAnUnfinishedTurn

set_option autoImplicit false

namespace Seeker.Raw287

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
open Seeker.Response284 Seeker.Raw286

theorem masked (a x z : Bool) :
    (a || !(!(!a || !z) || !(!(!a) || !x))) = (a || !x) := by
  cases a <;> cases x <;> cases z <;> rfl

theorem unchanged (m : Memory) (i : Fin 2) :
    Raw280.side i (runWire twoModulators.dims liveWire m) = Raw280.side i m := by
  fin_cases i
  · rfl
  · exact masked (value (m.1 1)) (value (m.2 9))
      (value ((runWire twoModulators.dims
        (fun i => .var i.val, fun _ => signal) m).2 9))

theorem cost : charge send = ∅ := by
  classical
  have no : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators liveWire) = ∅ := by
    rw [APFMark.Words.keptFrag]
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨_,_,_,m,h⟩ := Finset.mem_filter.mp e
    exact h (unchanged m i)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators liveWire)) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators liveWire)).map (inrE gTwo) = ∅
  rw [no,Finset.map_empty]



theorem signalLaw (x a b c d y : Bool) :
    (!(!true || !(!(!x || !(!(!(!a || !d) || !(!b || !c)))) || !(!(!x) || !(a || b)))) ||
      !(!(!true) || !y)) =
    ((x && !((a && d) || (b && c))) || (!x && (a || b))) := by
  cases x <;> cases a <;> cases b <;> cases c <;> cases d <;> cases y <;> rfl

theorem registerSign (s : Room) (h : value (s.2.1 1) = true) :
    context89 (written s).2 1 = (busy (context89 s.2 0),(context89 s.2 1).2) := by
  refine Prod.ext ?_ ?_
  · let x := value (s.2.2 0)
    let a := value (s.2.2 2)
    let b := value (s.2.2 6)
    let c := value (s.2.2 7)
    let d := value (s.2.2 8)
    let y := value (s.2.2 9)
    change (!(!value (s.2.1 1) ||
      !(!(!x || !(!(!(!a || !d) || !(!b || !c)))) || !(!(!x) || !(a || b)))) ||
      !(!(!value (s.2.1 1)) || !y)) = _
    rw [h]
    exact signalLaw x a b c d y
  · funext i
    fin_cases i <;> rfl

end Seeker.Raw287
