/-
APF Foundation Ledger — private research, Seeker 286
name: APFSeeker_one_native_contact_moves_only_the_second_sign_when_the_first_response_is_live
title: A conditional second sign turn leaves the two paid place readings unchanged
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 284 and 285 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A conditional second sign turn leaves the two paid place readings unchanged. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_APaidStageAndASecondRingThatCanRememberAnUnfinishedKnock

set_option autoImplicit false

namespace Seeker.Raw286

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
open Seeker.Response284

theorem sideLaw (a x z : Bool) :
    (a || !(!(!(!(!a || z) || x) || !(!(!(!a || z)) || !x)))) = (a || !x) := by
  cases a <;> cases x <;> cases z <;> rfl

theorem sides (m : Memory) (i : Fin 2) :
    Raw280.side i (runWire twoModulators.dims contactWire m) = Raw280.side i m := by
  fin_cases i
  · rfl
  · exact sideLaw (value (m.1 1)) (value (m.2 9))
      (value (m.2 0) || !(value (m.2 2) || value (m.2 6)))

theorem noKey : charge contact = ∅ := by
  classical
  have no : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators contactWire) = ∅ := by
    rw [APFMark.Words.keptFrag]
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨_,_,_,m,h⟩ := Finset.mem_filter.mp e
    exact h (sides m i)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators contactWire)) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators contactWire)).map (inrE gTwo) = ∅
  rw [no,Finset.map_empty]


theorem toggleLaw (a b c d : Bool) :
    (!(!(!(!true || (a || !(b || c))) || d) ||
      !(!(!(!true || (a || !(b || c)))) || !d))) =
    (if !a && (b || c) then !d else d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem register (s : Room) (h : value (s.2.1 1) = true) :
    context89 (touch s).2 1 = load (context89 s.2 0) (context89 s.2 1) := by
  have e : ∀ x y, load x y = (if pulse x then !y.1 else y.1, y.2) := by
    intro x y
    unfold load
    split <;> rfl
  rw [e]
  refine Prod.ext ?_ ?_
  · let a := value (s.2.2 0)
    let b := value (s.2.2 2)
    let c := value (s.2.2 6)
    let d := value (s.2.2 9)
    change (!(!(!(!value (s.2.1 1) || (a || !(b || c))) || d) ||
      !(!(!(!value (s.2.1 1) || (a || !(b || c)))) || !d))) = _
    rw [h]
    exact toggleLaw a b c d
  · funext i
    fin_cases i <;> rfl

end Seeker.Raw286
