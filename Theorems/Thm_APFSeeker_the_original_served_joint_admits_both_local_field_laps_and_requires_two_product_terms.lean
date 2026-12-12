/-
APF research tree candidate, 2026-12-11
name: APFSeeker_the_original_served_joint_admits_both_local_field_laps_and_requires_two_product_terms
title: Both factor-local laps execute on the served joint, whose home field requires two product terms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, native grid pair transport and the actual four-address finish.
statement: Either coordinate executes a lap at the original clock with full service and the whole bill. On products it evolves just its own field. The reached home joint has determinant with real part minus 128 and has a two-product decomposition.
-/
import Definitions.Def_APFSeeker_TheTwoSeparateClockLapsOnTheOriginalJointField
import Theorems.Thm_APFSeeker_the_original_serving_word_keeps_the_same_input_K4_corner_at_weight_one_hundred_twenty_eight_for_four_addresses
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (tickFirst tickSecond pairF onlyAtJ)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
open Seeker.Match128 (finished prepared word key)
namespace Seeker.FieldLap130

theorem run (side : Bool) (x : Room) : Executes step (lap side) x (afterLap side x) := by
  cases side <;> exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem cost (side : Bool) : charge (lap side) = ∅ := by cases side <;> rfl

theorem kept (side : Bool) (x : Room) :
    ((afterLap side x).1.1,(afterLap side x).2) = (x.1.1,x.2) := by cases side <;> rfl

theorem task (C : NNReal) (hr : Respects C) (side : Bool) (x : Room)
    (hx : satisfies C hr x) : satisfies C hr (afterLap side x) := by
  intro t ht
  have ok := hx t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  rcases Finset.mem_insert.mp hd with h | h
  · subst d
    cases side <;> exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    cases side <;> exact ok

theorem onProduct (x : Room) (u v : V3 → Num4) (h : x.1.2 = pairF u v) :
    (afterLap true x).1.2 = pairF (singleLap u) v ∧
    (afterLap false x).1.2 = pairF u (singleLap v) := by
  constructor
  · change tickFirst 0 (tickFirst 2 (tickFirst 1 x.1.2)) = _
    simp only [h,TwoWaysGrid.the_rule_for_the_first_way_carries_a_pair_as_a_pair,singleLap]
  · change tickSecond 0 (tickSecond 2 (tickSecond 1 x.1.2)) = _
    simp only [h,TwoWaysGrid.the_rule_for_the_second_way_carries_a_pair_as_a_pair,singleLap]

/-- This equality also holds for correlated fields, with no product hypothesis. -/
theorem ticksCommute (i j : Fin 3) (F : TwoWaysGrid.JField) :
    tickFirst i (tickSecond j F) = tickSecond j (tickFirst i F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [tickFirst,tickSecond,TwoWaysGrid.swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem lapsCommute (x : Room) :
    afterLap true (afterLap false x) = afterLap false (afterLap true x) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change tickFirst 0 (tickFirst 2 (tickFirst 1 (tickSecond 0 (tickSecond 2 (tickSecond 1 x.1.2))))) =
        tickSecond 0 (tickSecond 2 (tickSecond 1 (tickFirst 0 (tickFirst 2 (tickFirst 1 x.1.2)))))
      simp only [ticksCommute]
  · rfl

private theorem column (i : Fin 3) {F G : TwoWaysGrid.JField} {q : V3}
    (h : ∀ p, F p q = G p q) (p : V3) : tickFirst i F p q = tickFirst i G p q := by
  have a : (fun v => (TwoWaysGrid.swapJ (F v q)).1) = (fun v => (TwoWaysGrid.swapJ (G v q)).1) :=
    funext fun v => congrArg (fun J => (TwoWaysGrid.swapJ J).1) (h v)
  have b : (fun v => (TwoWaysGrid.swapJ (F v q)).2) = (fun v => (TwoWaysGrid.swapJ (G v q)).2) :=
    funext fun v => congrArg (fun J => (TwoWaysGrid.swapJ J).2) (h v)
  simp only [tickFirst,a,b]

private theorem row (j : Fin 3) {F G : TwoWaysGrid.JField} {p : V3}
    (h : ∀ q, F p q = G p q) (q : V3) : tickSecond j F p q = tickSecond j G p q := by
  have a : (fun v => (F p v).1) = (fun v => (G p v).1) := funext fun v => congrArg Prod.fst (h v)
  have b : (fun v => (F p v).2) = (fun v => (G p v).2) := funext fun v => congrArg Prod.snd (h v)
  simp only [tickSecond,a,b]

/-- On an arbitrary joint field each output slice uses only the same opposite-coordinate slice. -/
theorem oppositeCoordinate (x y : Room) (p q : V3) :
    ((∀ v, x.1.2 v q = y.1.2 v q) → (afterLap true x).1.2 p q = (afterLap true y).1.2 p q) ∧
    ((∀ v, x.1.2 p v = y.1.2 p v) → (afterLap false x).1.2 p q = (afterLap false y).1.2 p q) :=
  ⟨fun h => column 0 (column 2 (column 1 h)) p,fun h => row 0 (row 2 (row 1 h)) q⟩

theorem movedHome (b side : Bool) (m : Seeker.Contact.Memory) :
    (afterLap side (finished b m)).1.2 site site = TwoWaysGrid.zeroJ := by
  cases side
  · change tickSecond 0 (tickSecond 2 (tickSecond 1 (finished b m).1.2)) site site = _
    rw [Match128.finishedField128]
    cases b <;> decide +kernel
  · change tickFirst 0 (tickFirst 2 (tickFirst 1 (finished b m).1.2)) site site = _
    rw [Match128.finishedField128]
    cases b <;> decide +kernel

theorem detPair (u v : Num4) : realDet (TwoWays.pairOf u v) = 0 := by
  simp only [realDet,TwoWays.pairOf,TwoWays.cmul]
  ring

theorem atFinish (b : Bool) (m : Seeker.Contact.Memory) :
    let J := (finished b m).1.2 site site
    realDet J = -128 ∧ (¬ ∃ u v, J = TwoWays.pairOf u v) ∧
      J = TwoWays.jadd (TwoWays.pairOf ⟨1,0,0,0⟩ J.1) (TwoWays.pairOf ⟨0,0,1,0⟩ J.2) := by
  intro J
  have h : realDet J = -128 := by
    dsimp only [J]
    rw [Match128.finishedField128,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    cases b <;> decide
  refine ⟨h,?_,?_⟩
  · rintro ⟨u,v,e⟩
    rw [e,detPair] at h
    contradiction
  · dsimp only [J]
    rw [Match128.finishedField128,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    cases b <;> decide

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b side : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := finished b named83
    let z := afterLap side y
    let w := word.append (lap side)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared b named83) y ∧
    InClass C gTwo (prepared b named83) Derivation.sameWord.val ∧
    satisfies C hr y ∧ Executes step w x z ∧ satisfies C hr z ∧
    charge w = insert key keys ∧ (∀ ε, Price086.bill86 ε w = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (v : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append v⟩ ↔
      (∃ t, Executes step v z t) ∧ calibration gTwo (insert key keys ∪ charge v) ≤ cap C gTwo) := by
  intro x y z w
  obtain ⟨own,member,_,serve,ad,_,met,ran,_,paid,fee,_,_⟩ :=
    Run128.served C hc hr b named83 (Match128.firstOpen128 b named83) (Match128.pairOpen128 b named83)
  have whole : Executes step w x z := (executes_append step word (lap side) x z).2 ⟨y,ran,run side y⟩
  have same : charge w = charge word := by
    change charge (word.append (lap side)) = charge word
    rw [charge_append,cost,Finset.union_empty]
  have size : calibration gTwo (charge w) = 4 := by rw [same]; exact Run128.sizeAll
  refine ⟨own,member,serve,ad,met,whole,task C hr side y met,same.trans paid,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,whole⟩
  · intro j v
    rw [← paid,← same]
    exact Close124.fitsAfter C w whole v

theorem bothOnTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b side : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := finished b named83
    let z := afterLap (!side) (afterLap side y)
    let w := (word.append (lap side)).append (lap (!side))
    Executes step w x z ∧ z = afterLap side (afterLap (!side) y) ∧ satisfies C hr z ∧
    charge w = insert key keys ∧ (∀ ε, Price086.bill86 ε w = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (v : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append v⟩ ↔
      (∃ t, Executes step v z t) ∧ calibration gTwo (insert key keys ∪ charge v) ≤ cap C gTwo) := by
  intro x y z w
  obtain ⟨_,_,_,_,_,first,met,paid,_,_,_⟩ := named C hc hr b side
  have whole : Executes step w x z := (executes_append step (word.append (lap side)) (lap (!side)) x z).2
    ⟨afterLap side y,first,run (!side) _⟩
  have costW : charge w = insert key keys := by
    change charge ((word.append (lap side)).append (lap (!side))) = _
    rw [charge_append,cost,Finset.union_empty,paid]
  have size : calibration gTwo (charge w) = 4 := by rw [costW,← Run128.chargeAll]; exact Run128.sizeAll
  refine ⟨whole,?_,task C hr (!side) _ met,costW,?_,?_,?_⟩
  · cases side
    · exact lapsCommute y
    · exact (lapsCommute y).symm
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,whole⟩
  · intro j v
    rw [← costW]
    exact Close124.fitsAfter C w whole v

end Seeker.FieldLap130
