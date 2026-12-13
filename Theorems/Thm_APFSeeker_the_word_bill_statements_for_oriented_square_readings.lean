/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_word_bill_statements_for_oriented_square_readings
title: Word bill in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, WordBill143.lean and its original source and build records.
statement: Establishes word bill results for oriented square readings, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheWordBillForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Word143

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context tick reached flight flightRun flightCharge carried served uniqueEnd)

open Seeker.PlanarTrial142 (pick inlet pickKey pickAddr)

open Seeker.TrialField140 (liftRoom)

open Seeker.Interference142 (pickup)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

theorem fresh (side : Bool) : pickAddr ∉ keys ∧ addr side ∉ insert pickAddr keys := by
  refine ⟨PlanarTrial142.fresh.1, ?_⟩
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl, ServingMotion.original_records]
  simp [addr,key,pickAddr,pickKey,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,
    TwoWaysGrid.recAt,pickup,point,context]

theorem cost (side : Bool) : calibration gTwo (paid side) = 5 := by
  have old := PlanarTrial142.cost.1
  change ((insert pickAddr keys).card : NNReal) = 4 at old
  change ((insert (addr side) (insert pickAddr keys)).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem (fresh side).2,Nat.cast_add,old]
  norm_num

private theorem pickData (x : StQ gTwo) :
    (actQO pick x).1.1.1 = Function.update x.1.1.1 pickKey true ∧
    (actQO pick x).2 = x.2 := ⟨rfl,rfl⟩

private theorem closeData (x : StQ (context 11)) (side : Bool) :
    (closeState x side).1.1.1 = Function.update x.1.1.1 (key side) true ∧
    (closeState x side).2 = x.2 := ⟨rfl,rfl⟩

theorem ledger (s : StQ gTwo) (side : Bool) :
    (cut s).1.1.1 = Function.update s.1.1.1 pickKey true ∧
    (terminal s side).1.1.1 = Function.update (Function.update s.1.1.1 pickKey true) (key side) true ∧
    (terminal s side).2 = s.2 := by
  obtain ⟨afterBook,afterMarks,_⟩ := carried 11 (picked s)
  obtain ⟨beforeBook,beforeMarks,_⟩ := carried 6 s
  obtain ⟨pickBook,pickMarks⟩ := pickData (inlet s)
  obtain ⟨lastBook,lastMarks⟩ := closeData (cut s) side
  have b : (cut s).1.1.1 = Function.update s.1.1.1 pickKey true :=
    afterBook.trans (pickBook.trans (congrArg (fun (f : TiedGrid.Rc → Bool) =>
      Function.update f pickKey true) beforeBook))
  exact ⟨b, lastBook.trans (congrArg (fun (f : TiedGrid.Rc → Bool) => Function.update f (key side) true) b),
    lastMarks.trans (afterMarks.trans (pickMarks.trans beforeMarks))⟩

theorem recorded (s : StQ gTwo) (side : Bool) :
    (terminal s side).1.1.1 pickKey = true ∧ (terminal s side).1.1.1 (key side) = true := by
  have ne : pickKey ≠ key side := by cases side <;> decide
  rw [(ledger s side).2.1, Function.update_of_ne ne, Function.update_self, Function.update_self]
  exact ⟨rfl,rfl⟩

theorem blank (L : LinksQ) (k : Fin 2) (side : Bool) :
    let s := liftRoom L (served k)
    s.1.1.1 pickKey = false ∧ s.1.1.1 (key side) = false ∧
    (cut s).1.1.1 pickKey = true ∧ (cut s).1.1.1 (key side) = false := by
  intro s
  have ne : key side ≠ pickKey := by cases side <;> decide
  rw [(ledger s side).1, Function.update_self, Function.update_of_ne ne]
  cases side <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem preservesTask (C : NNReal) (hr : Respects C) (s : StQ gTwo) (side : Bool)
    (before : satisfies C hr (s.1.1,s.2)) :
    satisfies C hr ((terminal s side).1.1,(terminal s side).2) := by
  intro t ht
  have ok := before t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (s.1.1,s.2) = true at ok
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with e | rest
  · subst d
    change (terminal s side).1.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [(ledger s side).2.1,Function.update_of_ne (by simp [key,TiedGrid.pairRec,TiedGrid.wayRec]),
      Function.update_of_ne (by simp [pickKey,TiedGrid.pairRec,TiedGrid.wayRec])]
    exact ok
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
    change APFMark.Inside.sideAt _ _ j (terminal s side).2 = true
    rw [(ledger s side).2.2]
    exact ok

theorem charges (k : Fin 2) (side : Bool) (old : charge (Knock132.wholeWord k) = keys) :
    charge (throughPickup k) = insert pickAddr keys ∧
    charge (toCut k) = insert pickAddr keys ∧ charge (full k side) = paid side := by
  have p : charge (Word.single pick) = {pickAddr} := by
    simp [charge,Word.single,pick,keptByFragments,keptFrag,TiedGrid.kf,pickAddr,pickKey,inlE]
  have e : charge (throughPickup k) = insert pickAddr keys := by
    have free : charge PlanarTrial142.firstFlight = ∅ := flightCharge 6
    rw [throughPickup,charge_append,charge_append,old,free,p]
    simp
  have cutBill : charge (toCut k) = insert pickAddr keys := by
    rw [toCut,charge_append,e,flightCharge,Finset.union_empty]
  have c : charge (close side) = {addr side} := by
    simp [close,charge,Word.single,make,read,tick,keptByFragments,keptFrag,TiedGrid.kf,
      addr,key,inlE,context]
  refine ⟨e,cutBill,?_⟩
  rw [full,charge_append,cutBill,c,Finset.union_comm,Finset.singleton_union,paid]

end Seeker.Word143
