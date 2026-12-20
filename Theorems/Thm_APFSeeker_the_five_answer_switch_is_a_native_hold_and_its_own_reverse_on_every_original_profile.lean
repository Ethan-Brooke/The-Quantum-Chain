/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_five_answer_switch_is_a_native_hold_and_its_own_reverse_on_every_original_profile
title: The same fixed wire keeps no address and reverses on every original continuation profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: The same fixed wire keeps no address and reverses on every original continuation profile. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheReversibleSwitchAtTheFiveOriginalJointFinishes

set_option autoImplicit false

namespace Seeker.Persistence307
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

theorem free : charge pulse = ∅ := by
  classical
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators wire)).map (inrE gTwo) ∪ ∅ = ∅
  rw [Finset.union_empty]
  have h : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators wire) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    rw [APFMark.Words.keptFrag] at hi
    obtain ⟨_,_,ok,s,ne⟩ := Finset.mem_filter.mp hi
    have eq (j : Fin 2) : sideAt twoModulators.dims twoModulators.content j (change s) =
        sideAt twoModulators.dims twoModulators.content j s := by fin_cases j <;> rfl
    exact ne (eq ⟨i.val,ok⟩)
  rw [h,Finset.map_empty]

private theorem undo (u x : Bool) :
    let f := fun v => !( !(u || v) || !(!u || !v))
    f (f x) = x := by cases u <;> cases x <;> rfl

theorem twice (s : Room) : agrees (contact (contact s)) s := by
  change agrees (g := gTwo) (s.1,change (change s.2)) s
  refine ⟨rfl,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> first
    | rfl
    | exact undo (!(value (s.2.2 13) || value (s.2.2 17))) (value (s.2.2 4))

theorem physical (C : NNReal) (hr : Respects C) :
    holdsOnOriginal hr pulse ∧ reversesOnOriginal C pulse pulse ∧
      (∀ s : Room, Executes step pulse s (contact s) ∧
        InClass C gTwo (contact (contact s)) = InClass C gTwo s) := by
  obtain ⟨r,_,h,_⟩ := bothHolds (u := wire) (v := wire) hr free free twice twice
  exact ⟨h,r,fun s => ⟨runOne wire s,agree_gives_same_profile C _ _ (twice s)⟩⟩

end Seeker.Persistence307
