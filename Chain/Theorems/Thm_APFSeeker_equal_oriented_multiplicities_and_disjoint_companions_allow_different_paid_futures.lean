/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_equal_oriented_multiplicities_and_disjoint_companions_allow_different_paid_futures
title: The very same oriented multiplicities can precede opposite cell thirteen admission answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: The very same oriented multiplicities can precede opposite cell thirteen admission answers. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_sign_offer_serves_the_original_full_task_and_gives_the_exact_paid_domain
import Theorems.Thm_APFSeeker_an_existing_three_key_continuation_separates_equal_joint_readings_after_member_loss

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

open APFOriented

theorem readingControl (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) :
    let s := start site e m
    let F := fun x y => paidFuture C s (relationHistory x y)
    (∀ x y u v, F x y = F u v → joint97 x y = joint97 u v) ∧
    companions F ∧ ¬ opposite F ∧
    ¬ (∀ x y u v, sum97 x y = sum97 u v → F x y = F u v) ∧ ¬ descends F := by
  intro s F
  have eq : ∀ x y u v, F x y = F u v ↔ relationCode x y = relationCode u v :=
    signProfile C hc hr e m
  refine ⟨fun x y u v h => jointOfRelation x y u v ((eq ..).mp h),?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨u,v,h,disj⟩ := signLoss x y
    exact ⟨u,v,(eq ..).mpr h,disj⟩
  · intro h
    exact (by decide +kernel : relationCode b a ≠ relationCode d c)
      ((eq b a d c).mp (h b a rfl))
  · intro h
    exact (by decide +kernel : relationCode b a ≠ relationCode d a)
      ((eq b a d a).mp (literalIff.mp h b a))
  · intro h
    have j : joint97 b a = joint97 d a := (phaseClass97 ..).mpr ⟨rfl,Or.inr rfl⟩
    exact (by decide +kernel : relationCode b a ≠ relationCode d a) ((eq ..).mp (h _ _ _ _ j))

theorem sameMultiplicity :
    omult oppN (tallyN (testedAt97 b a)) = omult oppN (tallyN (testedAt97 d a)) ∧
    sum97 b a = sum97 d a ∧ joint97 b a = joint97 d a ∧
    (moment (numbers (family97 b a))).re = -4 ∧ (moment (numbers (family97 d a))).re = 4 := by
  have exactSum : sum97 b a = sum97 d a := by decide +kernel
  refine ⟨?_,exactSum,(phaseClass97 ..).mpr ⟨rfl,Or.inr rfl⟩,signLaw b a rfl,signLaw d a rfl⟩
  apply (one_number_exactly_when_one_oriented_multiplicity _ _).mp
  rw [(inputFamily false b a).2.2.2.2,(inputFamily false d a).2.2.2.2,exactSum]

theorem signTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (e : Bool) (m : Memory) :
    let s := start site e m
    let w := (relationHistory b a).append (cellTest90 13)
    let u := (relationHistory d a).append (cellTest90 13)
    relationStep b a = offer true ∧ relationStep d a = offer true ∧
    paidFuture C s (Chain097.history97 b a) = paidFuture C s (Chain097.history97 d a) ∧
    paidFuture C s (history b a) = paidFuture C s (history d a) ∧
    InClass C gTwo s ⟨gTwo,w⟩ ∧ charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (∃ z, Executes step w s z ∧ satisfies C hr z ∧
      ∀ (k : Ctx) (q : Word Fr gTwo k), paidFuture C s w k q ↔
        (∃ r, Executes step q z r) ∧
          calibration gTwo (keys ∪ resource gTwo ⟨k,q⟩) ≤ cap C gTwo) ∧
    charge u = keys ∧ ¬ InClass C gTwo s ⟨gTwo,u⟩ := by
  intro s w u
  obtain ⟨cost,amount,pos,ok⟩ := signTest C hc hr e m b a 13
  obtain ⟨price,_,neg,_⟩ := signTest C hc hr e m d a 13
  exact ⟨rfl,rfl,(originalProfile C hc hr e m ..).mpr sameMultiplicity.2.2.1,
    (axisProfile C hc hr e m ..).mpr rfl,pos.mpr rfl,cost,amount,ok rfl,
    price,fun h => Bool.false_ne_true (neg.mp h)⟩

end Seeker.Persistence308
