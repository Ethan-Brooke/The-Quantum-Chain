/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_common_exchange_commutes_with_the_raw_packing_and_the_source_can_be_held_before_it_moves
title: The exchange commutes with raw routing and the four interventions share a reached source
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The exchange commutes with raw routing and the four interventions share a reached source. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_same_fixed_two_guard_word_selects_the_two_output_rings_on_each_held_setting
import Theorems.Thm_APFSeeker_the_same_reversible_wire_turns_both_complete_canonical_inputs_and_held_outputs

set_option autoImplicit false

namespace Seeker.Persistence309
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

open APFMark.Inside

theorem indices (g h : Bool) (j : Fin 18) :
    perm true true (sourceCell g h j) = sourceCell g h (perm true true j) := by
  cases g <;> cases h <;> revert j <;> decide +kernel

theorem commute (g h : Bool) (m : Memory) :
    runWire _ (send g h) (runWire _ (guardSecond h)
      (runWire _ (guardWire97 g) (runWire _ (half true true) m))) =
    runWire _ (half true true)
      (runWire _ (send g h) (runWire _ (guardSecond h) (runWire _ (guardWire97 g) m))) := by
  refine (routed g h _).trans ?_
  refine Eq.trans ?_ (congrArg (runWire _ (half true true)) (routed g h m)).symm
  refine Eq.trans ?_ (permutation true true _).symm
  refine Prod.ext rfl (funext fun j => ?_)
  exact (congrArg (fun w : Memory => w.2 (sourceCell g h j)) (permutation true true m)).trans
    (congrArg m.2 (indices g h j))

theorem fromSource (e : Bool) (m : Memory) (x y : D) (l r : Bool) :
    let s := start site e m
    let c₀ := start site e (canonical97 x y)
    let c₁ := start site e (canonical97 (turn l x) (turn r y))
    let t := start site e (result x y l r)
    Executes step (setWord94 (state x) (state y)) s c₀ ∧
    Executes step (move l r) c₀ c₁ ∧
    Executes step (readOut (group97 x) (group97 y)) c₁ t ∧
    Executes step (front x y l r) s t ∧ charge (front x y l r) ⊆ keys := by
  intro s c₀ c₁ t
  obtain ⟨pre,cost⟩ := setMemory94 (state x) (state y) s
  have shifted : Executes step (move l r) c₀ c₁ := native _ _ _ _ _
  have go : Executes step (readOut (group97 x) (group97 y)) c₁ t :=
    (fixed s.1 (turn l x) (turn r y) _ _ _).mpr
      ⟨(selectors l x).symm,(selectors r y).symm,rfl⟩
  refine ⟨pre,shifted,go,?_,?_⟩
  · exact (executes_append step _ _ _ _).mpr
      ⟨c₁,(executes_append step _ _ _ _).mpr ⟨c₀,pre,shifted⟩,go⟩
  · rw [front,charge_append,charge_append]
    exact Finset.union_subset (Finset.union_subset cost (reversible l r c₀).2) (outputCharge _ _)

theorem exactService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) (x y : D) (l r : Bool) :
    let s := start site e m
    let n := result x y l r
    let z := flatFinish n
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site e n) sameWord.val ∧
    step gTwo gTwo (writer site) (flatCut e n) (flatWrite n) ∧
    Executes step (pKeepTwo site).val.2 (flatWrite n) z ∧
    Executes step (trial x y l r) s z ∧ InClass C gTwo s ⟨gTwo,trial x y l r⟩ ∧
    satisfies C hr z ∧ charge (trial x y l r) = keys ∧ ∀ ε, bill86 ε (trial x y l r) = 3*ε := by
  obtain ⟨_,_,_,go,cost⟩ := fromSource e m x y l r
  exact Service097.serves97 C hc hr e m _ _ go cost

end Seeker.Persistence309
