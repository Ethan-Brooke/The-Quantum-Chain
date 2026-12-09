import KnockProfile

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside
open APFOne.TurnWriter

namespace APFOne.KnockProfile

private theorem original_bill (p : V3) (n : Nat) :
    resource gTwo ⟨gTwo,afterKnocks n (pKeepTwo p).val.2⟩ = resource gTwo (pKeepTwo p).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change keptFrag gTwo gTwo gTwo knock ∪ resource gTwo ⟨gTwo,afterKnocks n (pKeepTwo p).val.2⟩ = _
    rw [ih,ServingMotion.original_records]
    apply Finset.union_eq_right.mpr
    intro r hr
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hr
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)

private theorem same_book (x : St gTwo) (n : Nat) : (orbit n x).1.1 = x.1.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (act knock x)

/-- An arbitrary run of the coupled motion, followed by the literal full original service, is
admissible from any preparation with the designated paid pair. It bills the identical record set. -/
theorem every_phase_serves_original (C : NNReal) (hc : 1 ≤ C) (p : V3) (x : St gTwo)
    (paid : x.1.1 (pairKey p) = true) (n : Nat) :
    let w := afterKnocks n (pKeepTwo p).val.2
    InClass C gTwo x ⟨gTwo,w⟩ ∧
    Executes step w x (ServingMotion.finish (orbit n x)) ∧
    resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,w⟩) = 3 := by
  dsimp only
  have h : (orbit n x).1.1 (pairKey p) = true := (congrFun (same_book x n) _).trans paid
  have run := (execution_after_knocks n _ x _).mpr ((ServingMotion.executes_iff p _ _).mpr ⟨h,rfl⟩)
  have bill := original_bill p n
  refine ⟨⟨⟨_,run⟩,?_⟩,run,bill,(congrArg (calibration gTwo) bill).trans (ServingMotion.exact_bill p)⟩
  exact (congrArg (calibration gTwo) bill).le.trans (ServingMotion.admitted_from_start C hc p Finset.univ).2

#print axioms every_phase_serves_original

private theorem step_reads (x : St gTwo) :
    readsCell (firstOf (act knock x).2) = APFPaper5.K1.SideAndRing.knock (readsCell (firstOf x.2)) ∧
    readsCell (secondOf (act knock x).2) = APFPaper5.K1.SideAndRing.knock (readsCell (secondOf x.2)) := by
  let h1 := APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
    (knockSecond x.2)
  let h2 := APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part x.2
  constructor
  · exact (congrArg readsCell (h1.1.trans (congrArg (knockIn cellIn) h2.2))).trans
      (a_knock_given_the_cell_reads_as_the_archives_knock _)
  · exact (congrArg readsCell (h1.2.trans h2.1)).trans (a_knock_given_the_cell_reads_as_the_archives_knock _)

/-- Both rings execute the original Boolean dynamics on the actual coupled word. -/
theorem orbit_reads (x : St gTwo) (n : Nat) :
    readsCell (firstOf (orbit n x).2) = APFPaper5.K1.SideAndRing.knock^[n] (readsCell (firstOf x.2)) ∧
    readsCell (secondOf (orbit n x).2) = APFPaper5.K1.SideAndRing.knock^[n] (readsCell (secondOf x.2)) := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have a := ih (act knock x)
    have b := step_reads x
    exact ⟨a.1.trans (congrArg (APFPaper5.K1.SideAndRing.knock^[n]) b.1),
      a.2.trans (congrArg (APFPaper5.K1.SideAndRing.knock^[n]) b.2)⟩

#print axioms orbit_reads
end APFOne.KnockProfile
