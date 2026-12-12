/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_setting_of_weight_sixty_four_executes_with_its_entire_bill
title: The original B06 trial admits the midway and closing measurements of the weight-sixty-four setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on finite concatenation, Paper 5 Supplement v7.33 on composition, the original named B06 receiver in 124 and the two-place context (0,3).
status: Selected named histories in the supplied original world with exact whole-history admission.
statement: The original service, the fourth response, the first positive registration, and the complete midway and closing experiment retain the full task. The midway entry is fresh. The closing make and read reuse the existing second-way address. The whole completed history costs six epsilon.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_midpoint_has_a_new_address_on_the_five_key_input
import Theorems.Thm_APFSeeker_the_sixteen_tube_form_weights_on_the_original_written_packet
import Theorems.Thm_APFSeeker_the_original_receiver_executes_the_midway_and_closing_makings

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Reuse116 (prefixWord finish)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)
open Seeker.Radius102 (probeKey test)

namespace Seeker.Trial125

private theorem spentUnion (f k j : Rec gTwo) (old : Finset (Rec gTwo)) :
    insert f (insert k old) ∪ {j,k} = insert j (insert f (insert k old)) := by
  ext addr
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

/-- An already positive home entry can be reread before closing. That read keeps the
whole room. The field-sensitive closing making actually removes the other heading. -/
theorem closingControl (p q : V3) (v : Room)
    (initial : v.1.2 = TwoWaysGrid.onlyAtJ p q Field125.projected)
    (on : Record119.bit q v = true) :
    Executes step (Record119.read q) (Mid125.atHome q v) (Mid125.atHome q v) ∧
    TwoWays.jweight ((Mid125.atHome q v).1.2 p q) = 128 ∧
    TwoWays.jweight ((Mid125.result q v).1.2 p q) = 64 ∧
    ¬ Executes step (Record119.read q) (Mid125.atHome q v) (Mid125.result q v) := by
  have before : TwoWays.jweight ((Mid125.atHome q v).1.2 p q) = 128 := by
    change TwoWays.jweight (Field125.beforeClose q v.1.2 p q) = 128
    rw [initial,Field125.lastValue]
    decide
  have afterClose := Mid125.weight p q v initial
  refine ⟨(Record119.readIff ..).mpr ⟨(Mid125.homePreviously q v).trans on,rfl⟩,
    before,afterClose,?_⟩
  intro readOnly
  have same := ((Record119.readIff ..).mp readOnly).2
  rw [same,afterClose] at before
  norm_num at before

theorem named125 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    let J : TwoWays.Joint2 := (⟨4,0,0,0⟩,⟨0,4,0,0⟩)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ ∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
    ∃ (q : V3) (z : Room),
      let k := probeKey .first q
      let f := Close124.key site true
      let j := Mid125.key q
      let four := (((prefixWord b .onward).append (test .first q)).append (Record119.read q)).append Action123.move
      let a := Action123.next z
      let five := four.append (Close124.close site true)
      let v := Close124.result site true a
      let six := five.append (Mid125.word q)
      let endRoom := Mid125.result q v
      Executes step (test .first q) (finish b .onward y) z ∧
      Executes step four x a ∧ satisfies C hr a ∧ a.1.2 = TwoWaysGrid.onlyAtJ site q J ∧
      charge four = insert k keys ∧ (∀ ε, bill86 ε four = 4*ε) ∧
      (InClass C gTwo x ⟨gTwo,four⟩ ↔ 4 ≤ cap C gTwo) ∧
      Executes step five x v ∧ satisfies C hr v ∧ charge five = insert f (insert k keys) ∧
      (∀ ε, bill86 ε five = 5*ε) ∧ (InClass C gTwo x ⟨gTwo,five⟩ ↔ 5 ≤ cap C gTwo) ∧
      v.1.1 (Mid125.entry q) = false ∧ Record119.bit q v = true ∧
      j ∉ insert f (insert k keys) ∧
      Executes step (Mid125.out q) v (Mid125.atMid q v) ∧
      Executes step Mid125.back (Mid125.atMid q v) (Mid125.atHome q v) ∧
      satisfies C hr (Mid125.atMid q v) ∧ satisfies C hr (Mid125.atHome q v) ∧
      Executes step (test .first q) (Mid125.atHome q v) endRoom ∧
      Executes step (Record119.read q) endRoom endRoom ∧
      Executes step (Mid125.word q) v endRoom ∧ Executes step six x endRoom ∧
      endRoom.1.1 (Mid125.entry q) = true ∧ Record119.bit q endRoom = true ∧
      endRoom.1.1 (Close124.entry site true) = true ∧ satisfies C hr endRoom ∧
      TwoWays.jweight (endRoom.1.2 site q) = 64 ∧
      ¬ Executes step (Record119.read q) (Mid125.atHome q v) endRoom ∧
      TwoPlaces.jointWeightAt2 TubeForm.tubeFormLinks site q 0 3 J = (TwoWays.jweight (endRoom.1.2 site q) : ℝ) ∧
      charge six = insert j (insert f (insert k keys)) ∧ (∀ ε, bill86 ε six = 6*ε) ∧
      (InClass C gTwo x ⟨gTwo,six⟩ ↔ 6 ≤ cap C gTwo) ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,six.append u⟩ ↔
        (∃ t, Executes step u endRoom t) ∧ calibration gTwo (insert j (insert f (insert k keys)) ∪ charge u) ≤ cap C gTwo := by
  intro x y J
  obtain ⟨owner,member,ad,used,full,routes,q,z,made,fourRun,_,fourTask,grid,fourCost,fourFee,fourFit,choose⟩ :=
    Pair124.named124 C hc hr side b m
  let k := probeKey .first q
  let f := Close124.key site true
  let j := Mid125.key q
  let four := (((prefixWord b .onward).append (test .first q)).append (Record119.read q)).append Action123.move
  let a := Action123.next z
  let five := four.append (Close124.close site true)
  let v := Close124.result site true a
  let six := five.append (Mid125.word q)
  let endRoom := Mid125.result q v
  obtain ⟨_,_,_,fiveRun,flags,fiveTask,shape,_,_,fiveCost,fiveFee,fiveFit,_⟩ := choose true
  have blank := initiallyBlank q b m made
  have native := Mid125.run site q v shape
  have whole : Executes step six x endRoom :=
    (executes_append step _ _ _ _).mpr ⟨v,fiveRun,native⟩
  have fresh := newAddress q
  have budget : charge six = insert j (insert f (insert k keys)) := by
    change charge (five.append (Mid125.word q)) = _
    rw [charge_append,show charge five = insert f (insert k keys) from fiveCost,Mid125.price]
    exact spentUnion f k j keys
  have size5 : calibration gTwo (insert f (insert k keys)) = 5 := by
    have h := fiveFee 1
    change 1 * calibration gTwo (charge five) = 5*1 at h
    simpa only [one_mul,mul_one,show charge five = insert f (insert k keys) from fiveCost] using h
  have size6 : calibration gTwo (insert j (insert f (insert k keys))) = 6 := by
    change ((insert j (insert f (insert k keys))).card : NNReal) = 6
    change ((insert f (insert k keys)).card : NNReal) = 5 at size5
    rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,size5]
    norm_num
  have bits := Mid125.recorded q v
  have wt := Mid125.weight site q v shape
  have cuts := Mid125.beforeClosing C hr q v fiveTask
  have closing := Mid125.closeRun site q v shape
  refine ⟨owner,member,ad,used,full,routes,q,z,made,fourRun,fourTask,grid,fourCost,fourFee,fourFit,
    fiveRun,fiveTask,fiveCost,fiveFee,fiveFit,blank,flags.2,fresh,
    Mid125.outRun site q v shape,Mid125.backRun q v,cuts.1,cuts.2,closing.1,closing.2,
    native,whole,bits.1,bits.2,
    (Mid125.firstRetained site q v).trans flags.1,Mid125.served C hr q v fiveTask,wt,
    (closingControl site q v shape flags.2).2.2.2,?_,budget,?_,?_,?_⟩
  · rw [Table124.onPacket,wt]
    change (16 : ℝ) * 4 = ((64 : ℤ) : ℝ)
    norm_num
  · intro ε
    change ε * calibration gTwo (charge six) = 6*ε
    rw [budget,size6,mul_comm]
  · change ((∃ t, Executes step six x t) ∧ calibration gTwo (charge six) ≤ _) ↔ _
    rw [budget,size6]
    exact and_iff_right ⟨_,whole⟩
  · intro h u
    simpa only [budget] using Close124.fitsAfter C six whole u

end Seeker.Trial125
