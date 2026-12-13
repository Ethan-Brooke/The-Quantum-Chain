/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_source_named_statements_for_registered_local_actions
title: Source named in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceNamed146.lean and its original source and build records.
statement: Establishes source named results for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_source_ways_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Return (cls)

open Seeker.TwoHomes145 (remote closed)

namespace Seeker.SourceCut146

theorem wasBlank (m : Seeker.Contact.Memory) (w : Bool) (p : V3) (s : Bool) :
    (closed m).1.1 (TiedGrid.wayRec w (0,0) p s) = false := by
  change Function.update (TwoHomes145.arrived (Derivation.flatFinish m)).1.1 (pairKey remote)
    true (TiedGrid.wayRec w (0,0) p s) = false
  rw [Function.update_of_ne (by intro e; cases e)]
  rfl

theorem keptBoth (m : Seeker.Contact.Memory) (w : Bool) (p q : V3) (s t : Bool) :
    let z := doneRoom m w p q s t
    z.1.1 (TiedGrid.wayRec w (0,0) p s) = true ∧ z.1.1 (TiedGrid.wayRec (!w) (0,0) q t) = true := by
  intro z
  have diff : TiedGrid.wayRec w (0,0) p s ≠ TiedGrid.wayRec (!w) (0,0) q t := by
    cases w <;> simp [TiedGrid.wayRec,TwoWaysGrid.recAt]
  let r := response w p s (closed m)
  constructor
  · change Function.update r.1.1 (TiedGrid.wayRec (!w) (0,0) q t) true (TiedGrid.wayRec w (0,0) p s) = true
    rw [Function.update_of_ne diff]
    exact Function.update_self ..
  · exact Function.update_self ..

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Seeker.Contact.Memory)
    (w s : Bool) (cap6 : 6 ≤ cap C gTwo) :
    let x := FirstPairRecord.start site b m
    let z := doneRoom m w remote remote s (!s)
    let offered := history w remote remote s (!s)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 x (Derivation.flatFinish m) ∧ InClass C gTwo x Derivation.sameWord.val ∧
    Seeker.Return.satisfies C hr (Derivation.flatFinish m) ∧
    (∃ v : Pr gTwo, v.val = ⟨gTwo,writeServe remote⟩ ∧ v ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    InClass C gTwo x ⟨gTwo,offered⟩ ∧ Executes step offered x z ∧
    (∀ a, a = site ∨ a = remote → ∀ d ∈ (alignTwo C hr a).carried, d.val (cls C z) = true) ∧
    (closed m).1.1 (TiedGrid.wayRec w (0,0) remote s) = false ∧
    (closed m).1.1 (TiedGrid.wayRec (!w) (0,0) remote (!s)) = false ∧
    z.1.1 (TiedGrid.wayRec w (0,0) remote s) = true ∧ z.1.1 (TiedGrid.wayRec (!w) (0,0) remote (!s)) = true ∧
    charge offered = used w remote remote s (!s) ∧ (∀ ε, Price086.bill86 ε offered = 6*ε) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,offered.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (used w remote remote s (!s) ∪ charge u) ≤ cap C gTwo) := by
  intro x z offered
  obtain ⟨home,other,proto,original,had,met,remoteProtocol,_⟩ := TwoHomes145.twoHomes C hc hr b m
  obtain ⟨ad,full⟩ := trial C hc hr b m w remote remote s (!s)
  obtain ⟨ran,tasks,bill,after⟩ := full rfl rfl rfl
  obtain ⟨a,d⟩ := keptBoth m w remote remote s (!s)
  exact ⟨home,other,proto,original,had,met,remoteProtocol,ad.mpr ⟨⟨rfl,rfl,rfl⟩,cap6⟩,
    ran,tasks,wasBlank ..,wasBlank ..,a,d,totalKeys ..,bill,after⟩

end Seeker.SourceCut146
