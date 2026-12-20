/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_an_existing_three_key_continuation_separates_equal_joint_readings_after_member_loss
title: A common half-turn and loss of both members still allow a paid distinction at cell thirteen
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: A common half-turn and loss of both members still allow a paid distinction at cell thirteen. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_and_the_axis_receivers_have_exactly_five_and_six_paid_classes

set_option autoImplicit false

namespace Seeker.Persistence308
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

theorem axisControl (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) :
    let s := start site e m
    let F := fun x y => paidFuture C s (history x y)
    (∀ x y u v, F x y = F u v → joint97 x y = joint97 u v) ∧
    companions F ∧ opposite F ∧
    (∀ x y u v, sum97 x y = sum97 u v → F x y = F u v) ∧
    (descends F ↔ F b a = F b b) ∧ ¬ descends F := by
  intro s F
  have eq : ∀ x y u v, F x y = F u v ↔ code x y = code u v := axisProfile C hc hr e m
  have read : ∀ x y u v, F x y = F u v → joint97 x y = joint97 u v :=
    fun x y u v h => jointOfCode x y u v ((eq ..).mp h)
  have loss : companions F := by
    intro x y
    obtain ⟨u,v,h,disj⟩ := disjointLoss x y
    exact ⟨u,v,(eq ..).mpr ((boundaries ..).2.mp (congrArg Prod.snd h)),disj⟩
  have half : opposite F := by
    intro x y h
    exact (eq ..).mpr ((by decide +kernel : ∀ x y : D, group97 x = false →
      code x y = code (rev x) (rev y)) x y h)
  have comparison := lastComparison read loss half
  refine ⟨read,loss,half,fun x y u v h => (eq ..).mpr (literal _ _ _ _ h),comparison,?_⟩
  intro ok
  have bad := (eq ..).mp (comparison.mp ok)
  exact (by decide +kernel : code b a ≠ code b b) bad

theorem axisTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) :
    let s := start site e m
    let w := (history b a).append (cellTest90 13)
    let u := (history b b).append (cellTest90 13)
    (sum97 b a = ![0,⟨0,2⟩]) ∧ (sum97 b b = ![0,-2]) ∧
    joint97 b a = joint97 b b ∧
    paidFuture C s (Chain097.history97 b a) = paidFuture C s (Chain097.history97 b b) ∧
    InClass C gTwo s ⟨gTwo,w⟩ ∧ (∃ z, Executes step w s z ∧ satisfies C hr z) ∧
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧ ¬ InClass C gTwo s ⟨gTwo,u⟩ := by
  intro s w u
  have j : joint97 b a = joint97 b b := (phaseClass97 ..).mpr ⟨rfl,Or.inl rfl⟩
  obtain ⟨cost,amount,pos,ok⟩ := test C hc hr e m b a 13
  obtain ⟨z,run,task,_⟩ := ok rfl
  refine ⟨by decide +kernel,by decide +kernel,j,(originalProfile C hc hr e m ..).mpr j,
    pos.mpr rfl,⟨z,run,task⟩,cost,amount,?_⟩
  intro no
  exact Bool.false_ne_true ((test C hc hr e m b b 13).2.2.1.mp no)

end Seeker.Persistence308
