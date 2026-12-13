/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_intertwine_statements_for_registered_local_actions
title: Intertwine in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, Intertwine146.lean and its original source and build records.
statement: Establishes intertwine results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheIntertwineForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote)

open Seeker.Split146 (endpoint leftPacket rightPacket whereAt spent)

open Seeker.Address146 (move)

open Seeker.HomeMove146 (out)

open Seeker.FieldLap130 (singleLap)

namespace Seeker.Intertwine146

theorem field (as : List Bool) (s : Room) (u v : V3 → Num4) (h : s.1.2 = TwoWaysGrid.pairF u v) :
    (finish as s).1.2 = TwoWaysGrid.pairF (factors as u v).1 (factors as u v).2 := by
  induction as generalizing s u v with
  | nil => exact h
  | cons a as ih =>
    cases a
    · exact ih _ _ _ (HomeMove146.onProduct _ _ _ h).2
    · exact ih _ _ _ (HomeMove146.onProduct _ _ _ h).1

theorem sameBook (as : List Bool) (s : Room) : (finish as s).1.1 = s.1.1 := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => exact (ih (out a s)).trans (Address146.books a s)

theorem choose (m : Seeker.Contact.Memory) (as : List Bool) (p : V3) (a : Bool) :
    (∃ z, Executes step (move p a) (finish as (endpoint m)) z) ↔ p = whereAt a := by
  have way := Split146.wayEntry m a true p
  have mark : (finish as (endpoint m)).1.1 (Address146.wayKey p a) = true ↔ p = whereAt a := by
    rw [sameBook]
    simpa only [Address146.wayKey,and_true] using way
  constructor
  · rintro ⟨z,ran⟩
    exact mark.mp ((Address146.guard _ _ _ _).mp ran).1
  · rintro rfl
    refine ⟨_,(Address146.guard _ _ _ _).mpr ⟨mark.mpr rfl,?_,rfl⟩⟩
    rw [sameBook]
    cases a
    · exact (Split146.homeBits m).2
    · exact (Split146.homeBits m).1

theorem executes (as : List Bool) (m : Seeker.Contact.Memory) (s : Room) (book : s.1.1 = (endpoint m).1.1) :
    Executes step (word as) s (finish as s) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    have way : s.1.1 (Address146.wayKey (whereAt a) a) = true := by
      rw [book]
      exact (Split146.wayEntry m a true _).mpr ⟨rfl,rfl⟩
    have home : s.1.1 (pairKey (whereAt a)) = true := by
      rw [book]
      cases a
      · exact (Split146.homeBits m).2
      · exact (Split146.homeBits m).1
    exact (executes_append step _ _ _ _).2
      ⟨_,(Address146.guard _ _ _ _).2 ⟨way,home,rfl⟩,ih _ ((Address146.books a s).trans book)⟩

theorem coveredSpent (as : List Bool) : charge (word as) ⊆ spent := by
  have each (a : Bool) : charge (move (whereAt a) a) ⊆ spent := by
    rw [Address146.cost]
    unfold spent
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl]
    simp only [ServingMotion.original_records]
    cases a <;> decide
  induction as with
  | nil => exact Finset.empty_subset _
  | cons a as ih =>
    rw [word,charge_append]
    exact Finset.union_subset (each a) ih

theorem tasks (C : NNReal) (hr : Respects C) (m : Seeker.Contact.Memory) (as : List Bool) :
    ∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried,
      t.val (Return.cls C (finish as (endpoint m))) = true := by
  have preserve (a : Bool) (s : Room) (p : V3)
      (all : ∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C s) = true) :
      ∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C (out a s)) = true := by
    intro t ht
    have h := all t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    change d.val (out a s) = true
    change d.val s = true at h
    rcases Finset.mem_insert.mp hd with e | e
    · subst d
      cases a <;> exact h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
      exact ServingMotion.finish_side _ _
  intro p hp
  generalize atS : endpoint m = s
  have init : ∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C s) = true :=
    atS ▸ Split146.fieldTasks C hr m p hp
  clear atS
  induction as generalizing s with
  | nil => exact init
  | cons a as ih => exact ih _ (preserve a s p init)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b first : Bool) (m : Seeker.Contact.Memory) (as : List Bool) :
    let x := FirstPairRecord.start site b m
    let z := finish as (endpoint m)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 x (Derivation.flatFinish m) ∧ InClass C gTwo x Derivation.sameWord.val ∧
    (∀ a, Address146.prot (whereAt a) a ∈ Retarget.joints C hr gTwo (alignTwo C hr (whereAt a)).carried) ∧
    Executes step (history first as) x z ∧
    (∀ p, p = site ∨ p = remote → ∀ t ∈ (alignTwo C hr p).carried, t.val (Return.cls C z) = true) ∧
    z.1.2 = TwoWaysGrid.pairF (factors as leftPacket rightPacket).1 (factors as leftPacket rightPacket).2 ∧
    charge (history first as) = spent ∧ (∀ ε, Price086.bill86 ε (history first as) = 6*ε) ∧
    (InClass C gTwo x ⟨gTwo,history first as⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,(history first as).append u⟩ ↔
       (∃ t, Executes step u z t) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo) := by
  intro x z
  obtain ⟨o,r,id,svc,adm,initialRun,_,_,_,_,_⟩ := Split146.named C hc hr b m first
  have total : Executes step (history first as) x z :=
    (executes_append step _ _ _ _).2 ⟨_,initialRun,executes as m _ rfl⟩
  have bill : charge (history first as) = spent := by
    rw [history,charge_append,Split146.chargeHistory,Finset.union_eq_left.mpr (coveredSpent as)]
  refine ⟨o,r,id,svc,adm,fun a => Address146.full C hr _ _,total,tasks C hr m as,
    field as _ _ _ (Split146.product m),bill,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (history first as)) = _
    rw [bill,Split146.size,mul_comm]
  · change ((∃ t, Executes step (history first as) x t) ∧ calibration gTwo (charge (history first as)) ≤ _) ↔ _
    rw [bill,Split146.size,and_iff_right ⟨_,total⟩]
  · intro j u
    simpa only [bill] using Close124.fitsAfter C _ total u

end Seeker.Intertwine146
