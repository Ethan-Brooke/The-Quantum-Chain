/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_source_owner_statements_for_registered_local_actions
title: Source owner in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceOwner146.lean and its original source and build records.
statement: Establishes source owner results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSourceOwnerForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room)

open Seeker.Return (cls)

open APFPaper6.TwoWaysGrid (onlyAtJ openAt madeF pairF)

namespace Seeker.SourceCut146

theorem ownRunIff (h p : V3) (w s : Bool) (z : Room) :
    Executes step (acquire w p s) (occTwo h) z ↔ p = h ∧ z = response w p s (occTwo h) := by
  rw [acquisition]
  change (openAt w p s (onlyAtJ h h TwoWays.singlet) ∧ _) ↔ _
  rw [isolatedGuard]
  have live : localOpen w s TwoWays.singlet := by
    cases w <;> cases s <;> dsimp [localOpen,TwoWays.firstOpen,TwoWays.secondOpen,MarkWorld.SideOpen] <;> decide
  tauto

theorem ownField (h : V3) (w : Bool) :
    (response w h true (occTwo h)).1.2 =
      (if w then pairF (point h up) (point h down) else pairF (point h negDown) (point h up)) := by
  change madeF w h true (onlyAtJ h h TwoWays.singlet) = _
  rw [isolatePart]
  funext a b
  by_cases ha : a = h <;> by_cases hb : b = h <;> cases w <;>
    simp [onlyAtJ,pairF,point,ha,hb] <;> rfl

theorem ownGuards (p q : V3) (w v : Bool) :
    let y := response w p true (occTwo p)
    (y.1.1 (TiedGrid.wayRec v (0,0) q true) = true ∧ y.1.1 (pairKey q) = true) ↔
      q = p ∧ v = w := by
  intro y
  change (Function.update (occTwo p).1.1 (TiedGrid.wayRec w (0,0) p true) true (TiedGrid.wayRec v (0,0) q true) = true ∧
    Function.update (occTwo p).1.1 (TiedGrid.wayRec w (0,0) p true) true (pairKey q) = true) ↔ _
  have disjoint : pairKey q ≠ TiedGrid.wayRec w (0,0) p true := by intro e; cases e
  rw [Function.update_of_ne disjoint]
  by_cases h : q = p
  · subst q
    have retained : (occTwo p).1.1 (pairKey p) = true := decide_eq_true rfl
    rw [retained]
    have blank (k : Bool) : (occTwo p).1.1 (TiedGrid.wayRec k (0,0) p true) = false := rfl
    by_cases same : v = w
    · subst v
      simp
    · have diff : TiedGrid.wayRec v (0,0) p true ≠ TiedGrid.wayRec w (0,0) p true := by
        cases w <;> cases v <;> simp_all [TiedGrid.wayRec,TwoWaysGrid.recAt]
      rw [Function.update_of_ne diff,blank]
      simp [same]
  · have bad : (occTwo p).1.1 (pairKey q) = false := by
      change decide (pairKey q = pairKey p) = false
      simp [pairKey,TiedGrid.pairRec,h]
    rw [bad]
    simp [h]

theorem actualOwnerWay (C : NNReal) (hr : Respects C) (p : V3) (w : Bool) :
    let x := occTwo p
    let y := response w p true x
    let word := acquire w p true
    (⟨gTwo,alignTwo C hr p⟩ ∈ actualJointTwo C hr p) ∧
    Executes step word x y ∧ (InClass C gTwo x ⟨gTwo,word⟩ ↔ 1 ≤ cap C gTwo) ∧
    (∀ d ∈ (alignTwo C hr p).carried, d.val (cls C y) = true) ∧
    x.1.1 (TiedGrid.wayRec w (0,0) p true) = false ∧ y.1.1 (TiedGrid.wayRec w (0,0) p true) = true ∧
    y.1.1 (pairKey p) = true ∧ charge word = {wayKey w p true} ∧
    (∀ ε, Price086.bill86 ε word = ε) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,word.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo ({wayKey w p true} ∪ charge u) ≤ cap C gTwo) := by
  intro x y word
  have ran : Executes step word x y := (ownRunIff p p w true y).2 ⟨rfl,rfl⟩
  have one : calibration gTwo (charge word) = 1 := by
    rw [show charge word = {wayKey w p true} from price ..]
    change ((({wayKey w p true} : Finset (Rec gTwo)).card : Nat) : NNReal) = 1
    simp
  have on := (ownGuards p p w w).mpr ⟨rfl,rfl⟩
  refine ⟨?_,ran,?_,keepFamily C hr p x w p true ?_,rfl,on.1,on.2,price ..,?_,?_⟩
  · exact Set.mem_singleton _
  · change ((∃ z, Executes step word x z) ∧ calibration gTwo (charge word) ≤ _) ↔ _
    rw [one,and_iff_right ⟨y,ran⟩]
  · exact (alignTwo C hr p).active
  · intro ε
    change ε * calibration gTwo (charge word) = ε
    rw [one,mul_one]
  · intro j u
    simpa only [word,price] using Close124.fitsAfter C word ran u

end Seeker.SourceCut146
