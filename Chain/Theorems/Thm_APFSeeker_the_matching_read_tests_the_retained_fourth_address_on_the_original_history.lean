/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_matching_read_tests_the_retained_fourth_address_on_the_original_history
title: The matching read tests the fourth book entry before passing the reached room to a continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, the landed native fourth-address make and read, and the original named B06 word.
status: Original supplied world, either named preparation and either prescribed outward depth.
statement: Moving the read before the fresh write prevents the complete word from running at the same charge. After the successful write, inserting its native read leaves the whole endpoint, later executions, admissions and whole resource bill equal.
note: A downstream use by a separately selected chain procedure requires its own word. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_named_fourth_address_write_and_read_keep_the_whole_original_task

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (flatFinish sameWord)
open Seeker.Price086 (bill86)
open Seeker.Record119 (bit read)
open Seeker.Radius102 (test probeKey)
open Seeker.Reuse116 (prefixWord finish)
open Seeker.Return (satisfies)

namespace Seeker.Consumer122

/-- An actual matching read passes the identical room to the next fragment exactly when the bit is set. -/
theorem readThen (q : V3) (s : Room) {t : Ctx} (u : Word Fr gTwo t) (v : St t) :
    Executes step ((read q).append u) s v ↔ bit q s = true ∧ Executes step u s v := by
  rw [executes_append]
  constructor
  · rintro ⟨z,rd,go⟩
    obtain ⟨on,rfl⟩ := (Seeker.Record119.readIff q s z).mp rd
    exact ⟨on,go⟩
  · rintro ⟨on,go⟩
    exact ⟨s,(Seeker.Record119.readIff q s s).mpr ⟨on,rfl⟩,go⟩

private theorem suffixRun {x z : Room} {p : Word Fr gTwo gTwo} (pRun : Executes step p x z)
    {t : Ctx} (u : Word Fr gTwo t) (v : St t) :
    Executes step (p.append u) x v ↔ Executes step u z v := by
  constructor
  · intro both
    obtain ⟨z',first,rest⟩ := (executes_append step _ _ _ _).mp both
    have eq := (Seeker.Pair083.reached83 p first).symm.trans (Seeker.Pair083.reached83 p pRun)
    rwa [← eq]
  · intro rest
    exact (executes_append step _ _ _ _).mpr ⟨z,pRun,rest⟩

/-- Complete future admission keeps both the reached-room execution and the entire spent prefix. -/
private theorem suffixPaid {C : NNReal} {x z : Room} {p : Word Fr gTwo gTwo}
    (go : Executes step p x z) {t : Ctx} (u : Word Fr gTwo t) :
    InClass C gTwo x ⟨t,p.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (charge p ∪ charge u) ≤ cap C gTwo := by
  change ((∃ v, Executes step (p.append u) x v) ∧ calibration gTwo (charge (p.append u)) ≤ _) ↔ _
  rw [charge_append]
  exact and_congr (exists_congr (suffixRun go u)) Iff.rfl

/-- The actual original word, a same-cost wrong-order control, and all typed futures with
and without the final read. The book bit is acquired and consumed on the same onward history. -/
theorem named122 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ ∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
    ∃ q : V3, let k := probeKey .first q
      let pre : Word Fr gTwo gTwo := prefixWord b .onward
      let s := finish b .onward y
      let make : Word Fr gTwo gTwo := test .first q
      let bare := pre.append make
      let checked := bare.append (read q)
      let reverse := (pre.append (read q)).append make
      k ∉ charge sameWord.val.2 ∧ bit q s = false ∧
      charge bare = insert k keys ∧ charge checked = insert k keys ∧ charge reverse = insert k keys ∧
      (∀ ε, bill86 ε bare = 4*ε ∧ bill86 ε checked = 4*ε ∧ bill86 ε reverse = 4*ε) ∧
      (¬ ∃ v, Executes step reverse x v) ∧ (¬ InClass C gTwo x ⟨gTwo,reverse⟩) ∧
      (InClass C gTwo x ⟨gTwo,bare⟩ ↔ 4 ≤ cap C gTwo) ∧
      (InClass C gTwo x ⟨gTwo,checked⟩ ↔ 4 ≤ cap C gTwo) ∧
      ∃ z, Executes step make s z ∧ bit q z = true ∧ Executes step (read q) z z ∧
        Executes step bare x z ∧ Executes step checked x z ∧ satisfies C hr z ∧
        ∀ {t : Ctx} (u : Word Fr gTwo t),
          (∀ v, Executes step (bare.append u) x v ↔ Executes step (checked.append u) x v) ∧
          (InClass C gTwo x ⟨t,bare.append u⟩ ↔ InClass C gTwo x ⟨t,checked.append u⟩) ∧
          (InClass C gTwo x ⟨t,checked.append u⟩ ↔
            (∃ v, Executes step u z v) ∧ calibration gTwo (insert k keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y
  obtain ⟨present,member,ad,run,full,routes,q,_,fresh,blank,_,_,paid,price,allowed,z,made,
    lit,rd,_,hist,served,_,future⟩ := Seeker.Whole119.named119 C hc hr side b m
  let k := probeKey .first q
  let pre : Word Fr gTwo gTwo := prefixWord b .onward
  let make : Word Fr gTwo gTwo := test .first q
  have preRun := (routes .onward).1
  have bareRun : Executes step (pre.append make) x z :=
    (executes_append step _ _ _ _).mpr ⟨_,preRun,made⟩
  have address : charge make = {k} := Seeker.Record119.readCharge q
  have preCost : charge pre = keys := (routes .onward).2.2.2.1
  have checkedCost : charge ((pre.append make).append (read q)) = insert k keys := paid
  have bareCost : charge (pre.append make) = insert k keys := by
    rw [charge_append,preCost,address,Finset.union_comm,Finset.singleton_union]
  have reverseCost : charge ((pre.append (read q)).append make) = insert k keys := by
    rw [charge_append,charge_append,preCost,address,Seeker.Record119.readCharge]
    ext a
    simp [k]
  have shut : ¬ ∃ v, Executes step ((pre.append (read q)).append make) x v := by
    rintro ⟨v,attempt⟩
    obtain ⟨s,earlier,_⟩ := (executes_append step _ _ _ _).mp attempt
    exact (blank .onward).2 ⟨s,(suffixRun preRun (read q) s).mp earlier⟩
  have equalBudget : calibration gTwo (charge (pre.append make)) =
      calibration gTwo (charge ((pre.append make).append (read q))) :=
    congrArg (calibration gTwo) (bareCost.trans checkedCost.symm)
  have bareAllowed : InClass C gTwo x ⟨gTwo,pre.append make⟩ ↔ 4 ≤ cap C gTwo := by
    rw [← allowed]
    change ((_ ∧ calibration gTwo (charge (pre.append make)) ≤ _) ↔
      (_ ∧ calibration gTwo (charge ((pre.append make).append (read q))) ≤ _))
    rw [equalBudget]
    exact and_congr (iff_of_true ⟨_,bareRun⟩ ⟨_,hist⟩) Iff.rfl
  refine ⟨present,member,ad,run,full,routes,q,?_,(blank .onward).1,bareCost,paid,reverseCost,
    ?_,shut,fun h => shut h.1,bareAllowed,allowed,z,made,lit,rd,bareRun,hist,served,?_⟩
  · simpa only [show charge sameWord.val.2 = keys from Seeker.Coupling.cost.2.1] using fresh
  · intro ε
    have bill := price ε
    change ε * calibration gTwo (charge ((pre.append make).append (read q))) = 4*ε at bill
    rw [checkedCost] at bill
    exact ⟨by change ε * calibration gTwo _ = _; rwa [bareCost],price ε,
      by change ε * calibration gTwo _ = _; rwa [reverseCost]⟩
  · intro t u
    have left := suffixPaid (C := C) bareRun u
    rw [bareCost] at left
    exact ⟨fun v => (suffixRun bareRun u v).trans (suffixRun hist u v).symm,
      left.trans (future u).symm,future u⟩

end Seeker.Consumer122
