import ActualRecombination
import Selection

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.RelativeRead APFOne.PaidRelativeTurn APFOne.ServiceMemory APFOne.TurnWriter

namespace APFOne.QuarterCriterion

private abbrev R := APFPaper5.K1.SideAndRing.knock

private theorem second_read (s : St gTwo) (n : Nat) :
    readsCell (secondOf (moved s 0 n).2) = R^[n] (readsCell (secondOf s.2)) :=
  (congrArg readsCell (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 n s.2).2).trans
    (knocks_given_the_cell_read_as_the_archives_knocks n _)

def servedPhase (C : NNReal) (s : St gTwo) (n : Nat) :=
  APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (moved s 0 n))

private theorem physical_iff_ring (C : NNReal) (s : St gTwo) (n m : Nat) :
    servedPhase C s n = servedPhase C s m ↔
    R^[n] (readsCell (secondOf s.2)) = R^[m] (readsCell (secondOf s.2)) := by
  rw [← second_read,← second_read]
  have g := same_after_service_iff C (moved s 0 n) (moved s 0 m) rfl
  constructor
  · intro equal
    have h := g.mp equal
    exact Prod.ext (h 9) (funext fun i => h ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩)
  · intro right
    apply g.mpr
    have left := congrArg readsCell ((APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 n s.2).1.trans
      (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 m s.2).1.symm)
    intro j
    fin_cases j
    · exact congrArg Prod.fst left
    · exact congrFun (congrArg Prod.snd left) 0
    · exact congrFun (congrArg Prod.snd left) 1
    · exact congrFun (congrArg Prod.snd left) 2
    · exact congrFun (congrArg Prod.snd left) 3
    · exact congrFun (congrArg Prod.snd left) 4
    · exact congrFun (congrArg Prod.snd left) 5
    · exact congrFun (congrArg Prod.snd left) 6
    · exact congrFun (congrArg Prod.snd left) 7
    · exact congrArg Prod.fst right
    · exact congrFun (congrArg Prod.snd right) 0
    · exact congrFun (congrArg Prod.snd right) 1
    · exact congrFun (congrArg Prod.snd right) 2
    · exact congrFun (congrArg Prod.snd right) 3
    · exact congrFun (congrArg Prod.snd right) 4
    · exact congrFun (congrArg Prod.snd right) 5
    · exact congrFun (congrArg Prod.snd right) 6
    · exact congrFun (congrArg Prod.snd right) 7

/-- The decision uses one chosen bit on any paid initial preparation and the exact
original whole process. The full physical classes return in four after knock two.
Their two-step return fails exactly when the two-visit paid test answers differ. -/
theorem paid_bit_decides_physical_turn (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (high : Bool) :
    let distinguishes := ¬ (InClass C gTwo s ⟨gTwo,measured p high 4⟩ ↔
      InClass C gTwo s ⟨gTwo,measured p high 2⟩)
    servedPhase C s 6 = servedPhase C s 2 ∧ servedPhase C s 3 ≠ servedPhase C s 2 ∧
    (distinguishes ↔ servedPhase C s 4 ≠ servedPhase C s 2) ∧
    (distinguishes ↔ APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 2).2))) := by
  dsimp only
  have basin := RingBasin.after_two (readsCell (secondOf s.2))
  have testIff : (¬ (InClass C gTwo s ⟨gTwo,measured p high 4⟩ ↔ InClass C gTwo s ⟨gTwo,measured p high 2⟩)) ↔
      APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 2).2)) := by
    rw [(complete_reading C hc p s paid high 4).1,(complete_reading C hc p s paid high 2).1]
    have b := (by decide : ∀ x y : Bool, (¬ (x = true ↔ y = true)) ↔ x ≠ y)
    cases high
    · exact (b _ _).trans (detects_basin s).2
    · exact (b _ _).trans (detects_basin s).1
  refine ⟨(physical_iff_ring C s 6 2).mpr basin.1,
    (fun e => basin.2.2 ((physical_iff_ring C s 3 2).mp e)),testIff.trans ?_,testIff⟩
  rw [second_read]
  exact basin.2.1.symm.trans (not_congr (physical_iff_ring C s 4 2)).symm

#print axioms paid_bit_decides_physical_turn
end APFOne.QuarterCriterion
