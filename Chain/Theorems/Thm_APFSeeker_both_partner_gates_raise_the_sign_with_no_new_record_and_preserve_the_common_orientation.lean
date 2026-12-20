/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_both_partner_gates_raise_the_sign_with_no_new_record_and_preserve_the_common_orientation
title: The feedback uses native wires, keeps every listed side and respects the two-knock twin
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The feedback uses native wires, keeps every listed side and respects the two-knock twin. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoPartnerGatesCanFeedTheirDrawnPlaceBackIntoItsOwnSign

set_option autoImplicit false

namespace Seeker.Raw285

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

theorem sideFact (a x y z : Bool) :
    (a || !(x || !(!a || !(y || z)))) = (a || !x) := by
  cases a <;> cases x <;> cases y <;> cases z <;> rfl

theorem unchanged (m : Memory) (i : Fin 2) :
    Raw280.side i (runWire twoModulators.dims echoWire m) = Raw280.side i m := by
  fin_cases i
  · exact sideFact (value (m.1 0)) (value (m.2 0)) (value (m.2 2)) (value (m.2 6))
  · rfl

theorem noKey : charge echo = ∅ := by
  classical
  have no : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators echoWire) = ∅ := by
    rw [APFMark.Words.keptFrag]
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨_,_,_,m,h⟩ := Finset.mem_filter.mp e
    exact h (unchanged m i)
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators echoWire)) ∪ ∅ = _
  rw [Finset.union_empty]
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators echoWire)).map (inrE gTwo) = ∅
  rw [no,Finset.map_empty]

theorem actualFeed (s : Room) (lit : value (s.2.1 0) = true) :
    Executes step echo s (feed s) ∧ (feed s).1 = s.1 ∧ (feed s).2.1 = s.2.1 ∧
    context89 (feed s).2 1 = context89 s.2 1 ∧
    context89 (feed s).2 0 = level (context89 s.2 0) := by
  refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,rfl,?_,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  · apply Prod.ext
    · change (value (s.2.2 0) || !(!value (s.2.1 0) || !(value (s.2.2 2) || value (s.2.2 6)))) =
        (value (s.2.2 0) || (value (s.2.2 2) || value (s.2.2 6)))
      rw [lit]
      simp only [Bool.not_true,Bool.false_or,Bool.not_not]
    · funext i
      fin_cases i <;> rfl

theorem levelTwin (x : Stage) : level (twin x) = twin (level x) := by
  refine Prod.ext ?_ rfl
  exact congrArg (fun t => x.1 || t) (Bool.or_comm (x.2 5) (x.2 1))

theorem twinResponse (n : ℕ) (x : Stage) : respond n (twin x) = twin (respond n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have u : command false (twin x) = twin (command false x) := symmetric [false] x
    rw [respond,u,levelTwin,ih,respond]

end Seeker.Raw285
