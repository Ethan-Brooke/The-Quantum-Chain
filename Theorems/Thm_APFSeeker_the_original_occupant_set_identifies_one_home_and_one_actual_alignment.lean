/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_occupant_set_identifies_one_home_and_one_actual_alignment
title: The single designated alignment and its home on the four-address trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: TheOccupantWhereTheCoupledStepLives, TiedGridSourceData, named128, Paper 1 Supplement v9.28 and Paper 5 Supplement v7.33.
status: Original supplied two-modulator world and the named 128 service.
statement: The original pair reread distinguishes unequal home sites. Every member at a fixed site equals the named alignment. Both claims retain their capacity guards. The named service keeps the original whole task and full four-address bill.
note: The singleton concerns designated actual alignments. The room contains the grid, both modulators and their raw data.
-/
import Theorems.Thm_APFSeeker_the_original_serving_word_keeps_the_same_input_K4_corner_at_weight_one_hundred_twenty_eight_for_four_addresses

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
open Seeker.Match128

namespace Seeker.OriginalOwner130

theorem sameActual (C : NNReal) (hr : Respects C) (p : V3)
    {a b : Sigma fun g : Ctx => APFB06.OriginalAlignment (InClass C g)
      (APFB06.physicalDomain (InClass C g) (Delta g) (hr g))}
    (ha : a ∈ actualJointTwo C hr p) (hb : b ∈ actualJointTwo C hr p) : a = b :=
  (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm

theorem homeRead (C : NNReal) (one : 1 ≤ cap C gTwo) (p q : V3) :
    InClass C gTwo (occTwo q)
      ⟨gTwo,Word.single (Fr.grid _ (.rdPair (0,0) p false))⟩ ↔ p = q := by
  let w : Word Fr gTwo gTwo := Word.single (Fr.grid _ (.rdPair (0,0) p false))
  have run : (∃ y, Executes step w (occTwo q) y) ↔ p = q := by
    constructor
    · rintro ⟨_,_,⟨on,_⟩,_⟩
      change decide (TiedGrid.pairRec (0,0) p false = TiedGrid.pairRec (0,0) q false) = true at on
      simpa [TiedGrid.pairRec] using of_decide_eq_true on
    · rintro rfl
      exact ⟨_,_,⟨decide_eq_true rfl,rfl⟩,rfl⟩
  have price : calibration gTwo (charge w) = 1 := by
    simp [w,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,calibration]
  change ((∃ y, Executes step w (occTwo q) y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
  rw [run,price,and_iff_left one]

theorem carrierHome (C : NNReal) (hr : Respects C) (one : 1 ≤ cap C gTwo) (p q : V3) :
    (alignTwo C hr p).carrier = (alignTwo C hr q).carrier ↔ p = q := by
  constructor
  · intro eq
    let w : WordFrom Fr gTwo := ⟨gTwo,Word.single (Fr.grid _ (.rdPair (0,0) p false))⟩
    let ask : APFB01.PhysicalState (InClass C gTwo) → Prop :=
      Quot.lift (fun x : Room => InClass C gTwo x w) (by intro x y e; exact congrFun e w)
    have e := congrArg ask eq
    change InClass C gTwo (occTwo p) w = InClass C gTwo (occTwo q) w at e
    exact (homeRead C one p q).mp (e.mp ((homeRead C one p p).mpr rfl))
  · rintro rfl
    rfl

theorem memberHome (C : NNReal) (hr : Respects C) (one : 1 ≤ cap C gTwo) (p q : V3) :
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr q) ↔ p = q := by
  constructor
  · intro h
    have he : alignTwo C hr p = alignTwo C hr q := eq_of_heq
      (Sigma.mk.inj (Set.mem_singleton_iff.mp h)).2
    exact (carrierHome C hr one p q).mp (congrArg APFB06.OriginalAlignment.carrier he)
  · rintro rfl
    exact Set.mem_singleton _

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := prepared b named83
    let z := finished b named83
    (∀ a ∈ actualJointTwo C hr site, a = ⟨gTwo,alignTwo C hr site⟩) ∧
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step preword x y ∧ Executes step sameWord.val.2 y z ∧ InClass C gTwo y sameWord.val ∧
    WriterBoundary.ServesAt C hr (atPair b named83) (written b named83) ∧ satisfies C hr z ∧
    Executes step word x z ∧ charge sameWord.val.2 = keys ∧ charge word = insert key keys ∧
    (∀ ε, Price086.bill86 ε word = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,word⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,word.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  exact ⟨fun _ ha => sameActual C hr site ha (Set.mem_singleton _),
    Run128.served C hc hr b named83 (firstOpen128 b named83) (pairOpen128 b named83)⟩

end Seeker.OriginalOwner130
