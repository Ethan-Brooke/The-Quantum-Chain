/-
APF Foundation Ledger — private research, Seeker 310
name: APFSeeker_one_reversible_zero_key_wire_moves_the_two_relation_finishes_to_two_literal_targets
title: One reversible zero key wire moves the two relation finishes to two literal targets
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, master 0d4007d, 308 and 309, Sib 019ccbb, Builder 536.
statement: One reversible zero key wire moves the two relation finishes to two literal targets. Profiles from the specified original histories include spent keys. Test bits denote admission of separate words. No mandatory preparation or basis reduction is asserted.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AReversibleComplementOfTheFirstPackedBit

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

open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305

theorem zeroKeys : charge flipWord = ∅ := by
  classical
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators flipFour)).map (inrE gTwo) ∪ ∅ = ∅
  rw [Finset.union_empty]
  have h : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators flipFour) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    rw [APFMark.Words.keptFrag] at hi
    obtain ⟨_,_,ok,s,ne⟩ := Finset.mem_filter.mp hi
    have eq (j : Fin 2) : sideAt twoModulators.dims twoModulators.content j (flipped s) =
        sideAt twoModulators.dims twoModulators.content j s := by fin_cases j <;> rfl
    exact ne (eq ⟨i.val,ok⟩)
  rw [h,Finset.map_empty]


theorem undone (s : Room) : agrees (applyFlip (applyFlip s)) s := by
  change agrees (g := gTwo) (s.1,flipped (flipped s.2)) s
  refine ⟨rfl,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro j
    fin_cases j <;> first
    | rfl
    | exact Bool.not_not (value (s.2.2 4))

theorem physicalFlip (C : NNReal) (hr : Respects C) :
    holdsOnOriginal hr flipWord ∧ reversesOnOriginal C flipWord flipWord ∧
      (∀ s : Room, Executes step flipWord s (applyFlip s) ∧
        InClass C gTwo (applyFlip (applyFlip s)) = InClass C gTwo s) := by
  obtain ⟨r,_,h,_⟩ := bothHolds (u := flipFour) (v := flipFour) hr zeroKeys zeroKeys undone undone
  exact ⟨h,r,fun s => ⟨runOne flipFour s,agree_gives_same_profile C _ _ (undone s)⟩⟩

theorem commuteFinish (m : Memory) : applyFlip (flatFinish m) = flatFinish (flipped m) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem relabel (x : D) (hx : group97 x = false) :
    flipped (relationMemory x a) = relationMemory a (outPair x) := by
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i <;> rfl
  funext j
  have result : ∀ t : D, group97 t = false → ∀ j : Cell,
      (flipped (relationMemory t a)).2 j = (relationMemory a (outPair t)).2 j := by
    intro t ht i
    obtain ⟨l,r⟩ := t
    cases l <;> cases r <;> first | exact absurd ht (by decide +kernel) | fin_cases i <;> rfl
  exact result x hx j

end Seeker.Probes310
