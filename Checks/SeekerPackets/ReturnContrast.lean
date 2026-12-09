import ReturnHistory
import ReturnGuard
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
open Seeker.Ancestry
open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
namespace Seeker.Return


open LawsOfForm (Expr marked Form)
def source (i j : Bool) : Memory :=
  (fun _ => Form.blank,fun a =>
    if (a.val = 0 ∧ i = true) ∨ (a.val = 9 ∧ j = true) then marked else Form.blank)
def past (i j : Bool) := named (source i j)

theorem inputs (i j : Bool) : (L (past i j)).1 = i ∧ (R (past i j)).1 = j ∧
    leftD (past i j) = (false,false) ∧ rightD (past i j) = (false,false) := by
  cases i <;> cases j <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem readings (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    (admits C (past i j) leftWire ↔ i = true) ∧
    (admits C (past i j) rightWire ↔ j = true) ∧
    (admits C (past i j) agreeWire ↔ i = j) := by
  have h := threeTests C hc hr (past i j) (namedLive _)
  rw [(inputs i j).1,(inputs i j).2.1] at h
  exact h

theorem fourMemories (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j u v : Bool) :
    cls C (past i j) = cls C (past u v) ↔ i = u ∧ j = v := by
  constructor
  · intro eq
    have same := (classIff C _ _).mp eq
    have a := readings C hc hr i j
    have b := readings C hc hr u v
    unfold admits at a b
    rw [same] at a
    exact ⟨Bool.eq_iff_iff.mpr (a.1.symm.trans b.1),
      Bool.eq_iff_iff.mpr (a.2.1.symm.trans b.2.1)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem originalBlind (C : NNReal) (i j u v : Bool) (p : Pr gTwo) :
    (InClass C gTwo (past i j) p.val ↔ InClass C gTwo (past u v) p.val) ∧
    ∀ a b : St p.val.1, Executes step p.val.2 (past i j) a →
      Executes step p.val.2 (past u v) b → ∀ d : Dist p.val.1, d.val a = d.val b := by
  refine OriginalProtocolPhase.same_grid_and_listed_sides C (past i j) (past u v) rfl ?_ p
  intro w
  exact (ServingMotion.finish_side (FirstPairRecord.target site (source i j)) w).trans
    (ServingMotion.finish_side (FirstPairRecord.target site (source u v)) w).symm

theorem noOriginalComparator (C : NNReal) :
    ¬ ∃ p : Pr gTwo, ∀ i j, InClass C gTwo (past i j) p.val ↔ i = j := by
  rintro ⟨p,h⟩
  have both := (originalBlind C true true true false p).1.mp ((h true true).mpr rfl)
  exact (by decide : true ≠ false) ((h true false).mp both)

theorem outsideOriginal (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    (⟨gTwo,gated agreeWire⟩ : WordFrom Fr gTwo) ∉ protocols gTwo := by
  intro h
  apply noOriginalComparator C
  exact ⟨⟨_,h⟩,fun i j => (readings C hc hr i j).2.2⟩

end Seeker.Return
