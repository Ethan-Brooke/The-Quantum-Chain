/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_original_home_reread_preserves_two_separate_corners_of_weight_sixty_four
title: The admitted reread reaches total weight 128 with both individual second-way corners of weight 64
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on original budgeted words, the original 124 service and the 125 native midway and home cuts.
status: The same named original B06 trial with one chosen passive closing read.
statement: The positive aligned book bit can be reread at the partial-word return while both second-side weights stay 64. Their unselected local total is 128. The entire alternative word retains the full task and costs six epsilon.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheSecondWaysPassiveHomeRereadAfterTheMidwayMaking
import Theorems.Thm_APFSeeker_the_original_setting_of_weight_sixty_four_executes_with_its_entire_bill

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Reuse116 (prefixWord)
open Seeker.Dispatch (Room keys)
open Seeker.Radius102 (test probeKey)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)

namespace Seeker.Total126

theorem price (q : V3) : charge (listen q) = {Mid125.key q,probeKey .first q} := by
  simp [listen,Mid125.out,Mid125.back,Mid125.midpoint,charge,Word.append,Word.single,
    keptByFragments,keptFrag,TickOrbit101.tick,TiedGrid.kf,inlE,Record119.read,probeKey,
    Mid125.key,Mid125.entry,TickOrbit101.phase]

private theorem unionKeys (j k f : Rec gTwo) (old : Finset (Rec gTwo)) :
    insert f (insert k old) ∪ {j,k} = insert j (insert f (insert k old)) := by
  ext a
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem total126 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    ∃ (q : V3) (z : Room),
      let four := (((prefixWord b .onward).append (test .first q)).append (Record119.read q)).append Action123.move
      let a := Action123.next z
      let five := four.append (Close124.close site true)
      let v := Close124.result site true a
      let w := five.append (listen q)
      let home := Mid125.atHome q v
      let paid := insert (Mid125.key q) (insert (Close124.key site true) (insert (probeKey .first q) keys))
      Executes step five x v ∧ Executes step (listen q) v home ∧ Executes step w x home ∧
      Executes step (Record119.read q) home home ∧ satisfies C hr home ∧
      home.1.2 site q = (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) ∧ TwoWays.jweight (home.1.2 site q) = 128 ∧
      (∀ s, TwoWays.jweight (TwoWays.gainSecond s (home.1.2 site q)) = 64) ∧
      charge w = paid ∧ (∀ ε, bill86 ε w = 6*ε) ∧
      (InClass C gTwo x ⟨gTwo,w⟩ ↔ 6 ≤ cap C gTwo) ∧
      ∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo x ⟨g,w.append u⟩ ↔
        (∃ t, Executes step u home t) ∧ calibration gTwo (paid ∪ charge u) ≤ cap C gTwo := by
  intro x y
  obtain ⟨owner,member,ad,ran,task,_,q,z,_,_,_,_,_,_,_,_,choose⟩ := Pair124.named124 C hc hr side b m
  let four := (((prefixWord b .onward).append (test .first q)).append (Record119.read q)).append Action123.move
  let five := four.append (Close124.close site true)
  let v := Close124.result site true (Action123.next z)
  let w := five.append (listen q)
  let home := Mid125.atHome q v
  let k := probeKey .first q
  let f := Close124.key site true
  let j := Mid125.key q
  obtain ⟨_,_,_,fiveRun,flags,fiveTask,shape,_,_,fiveCost,fiveFee,_,_⟩ := choose true
  have atCut : home.1.2 site q = (⟨0,-8,-8,0⟩,⟨0,0,0,0⟩) := by
    change Field125.beforeClose q v.1.2 site q = _
    rw [show v.1.2 = TwoWaysGrid.onlyAtJ site q Field125.projected from shape,Field125.lastValue]
  have ctl := Trial125.closingControl site q v shape flags.2
  have suffix : Executes step (listen q) v home :=
    (executes_append step _ _ _ _).mpr ⟨_,Mid125.outRun site q v shape,
      (executes_append step _ _ _ _).mpr ⟨_,Mid125.backRun q v,ctl.1⟩⟩
  have allRun : Executes step w x home := (executes_append step _ _ _ _).mpr ⟨_,fiveRun,suffix⟩
  have spend : charge w = insert j (insert f (insert k keys)) := by
    change charge (five.append (listen q)) = _
    rw [charge_append,show charge five = insert f (insert k keys) from fiveCost,price]
    exact unionKeys j k f keys
  have cost5 : calibration gTwo (insert f (insert k keys)) = 5 := by
    have h := fiveFee 1
    change 1 * calibration gTwo (charge five) = 5*1 at h
    simpa only [one_mul,mul_one,show charge five = insert f (insert k keys) from fiveCost] using h
  have cost6 : calibration gTwo (insert j (insert f (insert k keys))) = 6 := by
    change ((insert j (insert f (insert k keys))).card : NNReal) = 6
    change ((insert f (insert k keys)).card : NNReal) = 5 at cost5
    rw [Finset.card_insert_of_notMem (Trial125.newAddress _),Nat.cast_add,cost5]
    norm_num
  refine ⟨owner,member,ad,ran,task,q,z,fiveRun,suffix,allRun,ctl.1,(Mid125.beforeClosing C hr q v fiveTask).2,
    atCut,ctl.2.1,?_,spend,?_,?_,?_⟩
  · intro s
    change TwoWays.jweight (TwoWays.gainSecond s (home.1.2 site q)) = 64
    rw [atCut]
    cases s <;> decide
  · intro ε
    change ε * calibration gTwo (charge w) = 6*ε
    rw [spend,cost6,mul_comm]
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [spend,cost6]
    exact and_iff_right ⟨_,allRun⟩
  · intro g u
    simpa only [spend] using Close124.fitsAfter C w allRun u

end Seeker.Total126
