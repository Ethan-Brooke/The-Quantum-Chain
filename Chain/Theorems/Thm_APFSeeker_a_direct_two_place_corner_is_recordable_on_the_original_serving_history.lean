/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_a_direct_two_place_corner_is_recordable_on_the_original_serving_history
title: A separate first-way closing record on the original fourth-address trial measures a direct two-place corner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 on local embeddings, Paper 1 Supplement v9.28 on whole-word execution and cost, Seeker 119, 121, 123 and the two-place joint weight.
status: A specified pair of direct contexts, on either original preparation and either named onward depth.
statement: The same native trial prepares the localized joint and retains the positive second-way entry. Either first-way side can be made and recorded in a separate continuation. At that corner the joint weight is sixteen. The original three-key service, four-key response and five-key completed two-way registration all carry their full bills.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_other_ways_closing_read_keeps_the_task_and_costs_one_more_address
import Theorems.Thm_APFSeeker_the_actual_frontier_packet_supplies_the_direct_two_place_corner_weights

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Record119 (bit read)
open Seeker.Radius102 (test probeKey elapsed)
open Seeker.Reuse116 (prefixWord finish depth)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)
open Seeker.Close124 (entry key close result)

namespace Seeker.Pair124

private theorem projected (p q : V3) (s : Bool) (z : Room) (J : TwoWays.Joint2)
    (atPair : z.1.2 = onlyAtJ p q J) :
    (result p s z).1.2 = onlyAtJ p q (TwoWays.gainFirst s J) := by
  change TwoWaysGrid.madeFirstF p s z.1.2 = _
  rw [atPair]
  funext r t
  by_cases hr : r = p <;> by_cases ht : t = q <;> cases s <;>
    simp [hr,ht,TwoWaysGrid.madeFirstF,onlyAtJ,TwoWays.gainFirst,TwoWaysGrid.zeroJ]

theorem named124 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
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
      let make : Word Fr gTwo gTwo := test .first q
      let four := (((prefixWord b .onward).append make).append (read q)).append Action123.move
      let a := Action123.next z
      Executes step make (finish b .onward y) z ∧ Executes step four x a ∧
      bit q a = true ∧ satisfies C hr a ∧ a.1.2 = onlyAtJ site q J ∧
      charge four = insert k keys ∧ (∀ ε, bill86 ε four = 4*ε) ∧
      (InClass C gTwo x ⟨gTwo,four⟩ ↔ 4 ≤ cap C gTwo) ∧
      ∀ s : Bool, let e := key site s
        let v := result site s a
        let five := four.append (close site s)
        e ∉ insert k keys ∧ a.1.1 (entry site s) = false ∧
        Executes step (close site s) a v ∧ Executes step five x v ∧
        (v.1.1 (entry site s) = true ∧ bit q v = true) ∧ satisfies C hr v ∧
        v.1.2 = onlyAtJ site q (TwoWays.gainFirst s J) ∧
        (∀ L, APFOne.TwoPlaces.jointWeightAt2 L site q (if s then 0 else 1) 0 J =
          (TwoWays.jweight (v.1.2 site q) : ℝ)) ∧ TwoWays.jweight (v.1.2 site q) = 16 ∧
        charge five = insert e (insert k keys) ∧ (∀ ε, bill86 ε five = 5*ε) ∧
        (InClass C gTwo x ⟨gTwo,five⟩ ↔ 5 ≤ cap C gTwo) ∧
        ∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,five.append u⟩ ↔
          (∃ g, Executes step u v g) ∧ calibration gTwo (insert e (insert k keys) ∪ charge u) ≤ cap C gTwo := by
  intro x y J
  obtain ⟨owner,member,ad,used,full,routes,q,high,fresh,_,_,_,paid,fee,_,z,made,on,_,_,whole,met,_,_⟩ :=
    Whole119.named119 C hc hr side b m
  let k := probeKey .first q
  let make : Word Fr gTwo gTwo := test .first q
  let written := ((prefixWord b .onward).append make).append (read q)
  let four := written.append Action123.move
  let a := Action123.next z
  have prep : y ∈ Lineage092.served92 C hr x := ⟨x,rfl,ad,used,full⟩
  have grid : a.1.2 = onlyAtJ site q J := (Corners124.prepared C hr x m prep b q high made).2
  have fourRun : Executes step four x a :=
    (executes_append step _ _ _ _).mpr ⟨z,whole,Action123.moveRun z⟩
  have fourCost : charge four = insert k keys := by
    change charge (written.append Action123.move) = _
    rw [charge_append,show charge written = insert k keys from paid,
      Finset.union_eq_left.mpr (Action123.moveCost.trans (Finset.subset_insert _ _))]
  have size4 : calibration gTwo (insert k keys) = 4 := by
    have bill := fee 1
    change 1 * calibration gTwo (charge written) = 4*1 at bill
    simpa only [one_mul,mul_one,show charge written = insert k keys from paid] using bill
  have served := Action123.keepsTask C hr z met
  refine ⟨owner,member,ad,used,full,routes,q,z,made,fourRun,on,served,grid,fourCost,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge four) = 4*ε
    rw [fourCost,size4,mul_comm]
  · change ((∃ v, Executes step four x v) ∧ calibration gTwo (charge four) ≤ _) ↔ _
    rw [fourCost,size4]
    exact and_iff_right ⟨_,fourRun⟩
  · intro s e v five
    have newKey := Close124.distinct site q s
    have gate : TwoWaysGrid.openFirstAt site s a.1.2 := by
      refine ⟨q,?_⟩
      rw [grid]
      simp only [onlyAtJ, eq_self, and_self, if_true]
      cases s <;> change _ ≠ _ <;> decide
    have go := Close124.run site s a gate
    have allRun : Executes step five x v := (executes_append step _ _ _ _).mpr ⟨a,fourRun,go⟩
    have budget : charge five = insert e (insert k keys) := by
      change charge (four.append (close site s)) = _
      rw [charge_append,fourCost,Close124.price,Finset.union_comm,Finset.singleton_union]
    have size5 : calibration gTwo (insert e (insert k keys)) = 5 := by
      change ((insert e (insert k keys)).card : NNReal) = 5
      change ((insert k keys).card : NNReal) = 4 at size4
      rw [Finset.card_insert_of_notMem newKey,Nat.cast_add,size4]
      norm_num
    have blank : a.1.1 (entry site s) = false := by
      change z.1.1 (entry site s) = false
      rw [Record119.elsewhere q made (entry site s) (by simp [entry,Record119.entry,TiedGrid.wayRec,TwoWaysGrid.recAt])]
      cases b <;> rfl
    have flags := Close124.retains site q s a
    have shape := projected site q s a J grid
    have weight : TwoWays.jweight (v.1.2 site q) = 16 := by
      change TwoWays.jweight ((result site s a).1.2 site q) = 16
      rw [shape]
      simp only [onlyAtJ, eq_self, and_self, if_true]
      cases s <;> decide
    refine ⟨newKey,blank,go,allRun,⟨flags.1,flags.2.trans on⟩,Close124.served C hr site s a served,
      shape,?_,weight,budget,?_,?_,?_⟩
    · intro L
      rw [weight]
      exact Corners124.directWeights L site q s true
    · intro ε
      change ε * calibration gTwo (charge five) = 5*ε
      rw [budget,size5,mul_comm]
    · change ((∃ t, Executes step five x t) ∧ calibration gTwo (charge five) ≤ _) ↔ _
      rw [budget,size5]
      exact and_iff_right ⟨_,allRun⟩
    · intro h u
      simpa only [budget] using Close124.fitsAfter C five allRun u

end Seeker.Pair124
