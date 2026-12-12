/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_a_first_way_make_and_reread_isolates_the_home_corner_of_weight_one_hundred_twenty_eight
title: The original receiver makes and rereads the selected home corner of weight 128
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on complete word execution and charge, the original pair write, the matched incoming flights and the first-way closing read.
status: Both named launches with arbitrary original modulator memory, in the supplied original world.
statement: The additional home make and reread isolate the positive-first and negative-second corner on the same completed serving trial. The retained first-way side bit and selected field are explicit. The complete history uses five distinct addresses.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_separated_positive_making_gives_the_original_writer_its_same_input_corner
import Theorems.Thm_APFSeeker_the_prewrite_flight_and_original_service_execute_with_their_full_address_union

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (openFirstAt onlyAtJ madeFirstF zeroJ)
open APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Match128
open Seeker.Contact (Memory)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies)

namespace Seeker.Measure128

theorem before (b : Bool) (m : Memory) :
    let J := (finished b m).1.2 site site
    TubeJoint.ctxSideAt site 2 = false ∧
    Corner126.score J true false = 128 ∧ Corner126.score J false true = 128 ∧
    TwoWays.jweight J = 256 := by
  dsimp only
  rw [finishedField128,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  cases b <;> decide

theorem gate (b : Bool) (m : Memory) : openFirstAt site true (finished b m).1.2 := by
  refine ⟨site,?_⟩
  rw [finishedField128,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  cases b <;> change _ ≠ _ <;> decide

theorem field (b : Bool) (m : Memory) :
    (Close124.result site true (finished b m)).1.2 = onlyAtJ site site
      (if b then (⟨0,0,-8,-8⟩,⟨0,0,0,0⟩) else (⟨0,0,8,-8⟩,⟨0,0,0,0⟩)) := by
  change madeFirstF site true _ = _
  rw [finishedField128]
  funext p q
  by_cases hp : p = site <;> by_cases hq : q = site <;> cases b <;>
    simp [madeFirstF,onlyAtJ,TwoWays.gainFirst,zeroJ,hp,hq]

theorem distinct : Close124.key site true ∉ insert key keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [Close124.key,Close124.entry,key,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt]

theorem chargeFive : charge (word.append (Close124.close site true)) =
    insert (Close124.key site true) (insert key keys) := by
  rw [charge_append,Run128.chargeAll,Close124.price,Finset.union_comm,Finset.singleton_union]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory) :
    let x := FirstPairRecord.start site b m
    let y := finished b m
    let z := Close124.result site true y
    let w := word.append (Close124.close site true)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared b m) y ∧
    InClass C gTwo (prepared b m) Derivation.sameWord.val ∧ satisfies C hr y ∧
    Executes step (Close124.close site true) y z ∧ Executes step w x z ∧ satisfies C hr z ∧
    y.1.1 (Close124.entry site true) = false ∧ z.1.1 (Close124.entry site true) = true ∧
    Corner126.score (z.1.2 site site) true false = 128 ∧ TwoWays.jweight (z.1.2 site site) = 128 ∧
    charge w = insert (Close124.key site true) (insert key keys) ∧
    (∀ ε, Price086.bill86 ε w = 5*ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 5 ≤ cap C gTwo) ∧
    (∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,w.append u⟩ ↔
      (∃ s, Executes step u z s) ∧
        calibration gTwo (insert (Close124.key site true) (insert key keys) ∪ charge u) ≤ cap C gTwo) := by
  intro x y z w
  obtain ⟨occ,mem,_,srv,ad,_,met,ran,_,_,_,_,_⟩ :=
    Run128.served C hc hr b m (firstOpen128 b m) (pairOpen128 b m)
  have got := Close124.run site true y (gate b m)
  have whole : Executes step w x z := (executes_append step _ _ _ _).2 ⟨y,ran,got⟩
  have size4 := Run128.sizeAll
  rw [Run128.chargeAll] at size4
  change ((insert key keys).card : NNReal) = 4 at size4
  have size : calibration gTwo (charge w) = 5 := by
    rw [show charge w = _ from chargeFive]
    change ((insert (Close124.key site true) (insert key keys)).card : NNReal) = 5
    rw [Finset.card_insert_of_notMem distinct,Nat.cast_add,size4]
    norm_num
  have weights : Corner126.score (z.1.2 site site) true false = 128 ∧
      TwoWays.jweight (z.1.2 site site) = 128 := by
    change Corner126.score ((Close124.result site true (finished b m)).1.2 site site) true false = 128 ∧
      TwoWays.jweight ((Close124.result site true (finished b m)).1.2 site site) = 128
    rw [field,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    cases b <;> decide
  refine ⟨occ,mem,srv,ad,met,got,whole,Close124.served _ hr _ _ _ met,?_,
    (Close124.retains site site true y).1,weights.1,weights.2,chargeFive,?_,?_,?_⟩
  · rfl
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ s, Executes step w x s) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,whole⟩
  · intro h u
    simpa only [show charge w = _ from chargeFive] using Close124.fitsAfter C w whole u

end Seeker.Measure128
