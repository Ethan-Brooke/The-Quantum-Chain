import RingBasin
import KnockService

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside
open APFOne.TurnWriter APFOne.KnockProfile
namespace APFOne.OccupiedRhythm

private abbrev R := APFPaper5.K1.SideAndRing.knock
private abbrev held := APFPaper5.K1.SideAndRing.held

def carrier (C : NNReal) (x : St gTwo) (n : Nat) :=
  APFB01.physicalClass (InClass C gTwo) (orbit n x)

private theorem same_iff (C : NNReal) (x : St gTwo) (n m : Nat) :
    carrier C x n = carrier C x m ↔
      R^[n] (readsCell (firstOf x.2)) = R^[m] (readsCell (firstOf x.2)) ∧
      R^[n] (readsCell (secondOf x.2)) = R^[m] (readsCell (secondOf x.2)) := by
  rw [carrier,carrier,phase_physical_iff_rings,(orbit_reads x n).1,(orbit_reads x m).1,
    (orbit_reads x n).2,(orbit_reads x m).2]

/-- After two knocks, all original carriers have period two or four under the same
coupled operation. At least one settled local memory is necessary and sufficient
for the four distinct physical phases. No restriction on the grid field is used. -/
theorem physical_period (C : NNReal) (x : St gTwo) :
    carrier C x 6 = carrier C x 2 ∧ carrier C x 3 ≠ carrier C x 2 ∧
      (carrier C x 4 ≠ carrier C x 2 ↔
        held (readsCell (firstOf (orbit 2 x).2)) ∨
        held (readsCell (secondOf (orbit 2 x).2))) := by
  have l := RingBasin.after_two (readsCell (firstOf x.2))
  have r := RingBasin.after_two (readsCell (secondOf x.2))
  simp only [ne_eq]
  rw [same_iff C x 6 2,same_iff C x 3 2,same_iff C x 4 2,
    (orbit_reads x 2).1,(orbit_reads x 2).2]
  refine ⟨⟨l.1,r.1⟩,fun e => l.2.2 e.1,?_⟩
  change (¬ (R^[2] (R (R _)) = R (R _) ∧ R^[2] (R (R _)) = R (R _))) ↔ _
  classical
  exact not_and_or.trans (or_congr l.2.1 r.2.1)

#print axioms physical_period

/-- Choose only the first ring contents. Both listed own cells are marked and
both drive bits are blank. The grid and the whole second modulator are shared. -/
def compareStart (x : St gTwo) (ready : Bool) : St gTwo :=
  (x.1, (fun _ => LawsOfForm.marked, fun j =>
    if ready && (j.val == 1 || j.val == 4 || j.val == 7)
    then LawsOfForm.marked else LawsOfForm.Form.blank))

theorem same_declared_readings (x : St gTwo) :
    RecordedArrival.sides (compareStart x false) = RecordedArrival.sides (compareStart x true) := by
  funext d
  rcases d with ⟨_, ⟨k,rfl⟩ | ⟨i,rfl⟩⟩
  · cases k <;> rfl
  · fin_cases i <;> rfl

private theorem comparison_first (x : St gTwo) (b : Bool) :
    readsCell (firstOf (compareStart x b).2) =
      RingBasin.decode (false,if b then 73 else 0) := by
  cases b <;> refine Prod.ext rfl (funext ?_) <;> intro i <;> fin_cases i <;> rfl

private theorem comparison_second (x : St gTwo) (b : Bool) :
    readsCell (secondOf (compareStart x b).2) = RingBasin.decode (false,0) := by
  cases b <;> refine Prod.ext rfl (funext ?_) <;> intro i <;> fin_cases i <;> rfl

/-- Both controls admit the identical service whenever the common grid holds its
pair. Their first returns already differ from the initial cut. -/
theorem same_task_different_periods (C : NNReal) (hc : 1 ≤ C) (p : V3) (x : St gTwo)
    (paid : x.1.1 (pairKey p) = true) :
    let slow := compareStart x false
    let fast := compareStart x true
    RecordedArrival.sides slow = RecordedArrival.sides fast ∧
    carrier C slow 1 ≠ carrier C slow 0 ∧ carrier C slow 2 = carrier C slow 0 ∧
    carrier C fast 2 ≠ carrier C fast 0 ∧ carrier C fast 4 = carrier C fast 0 ∧
    ∀ (b : Bool) (n : Nat), let w := afterKnocks n (pKeepTwo p).val.2
      InClass C gTwo (compareStart x b) ⟨gTwo,w⟩ ∧
      resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo p).val ∧
      calibration gTwo (resource gTwo ⟨gTwo,w⟩) = 3 := by
  dsimp only
  refine ⟨same_declared_readings x,?_,?_,?_,?_,?_⟩
  · rw [ne_eq,same_iff,comparison_first,comparison_second]
    intro h
    have e := congrArg Prod.fst h.1
    cases e
  · rw [same_iff,comparison_first,comparison_second]
    constructor <;> exact Prod.ext rfl (funext (by intro i; fin_cases i <;> rfl))
  · rw [ne_eq,same_iff,comparison_first,comparison_second]
    intro h
    have e := congrArg (fun z : APFPaper5.K1.SideAndRing.St => z.2 3) h.1
    cases e
  · rw [same_iff,comparison_first,comparison_second]
    constructor <;> exact Prod.ext rfl (funext (by intro i; fin_cases i <;> rfl))
  · intro b n
    have h := every_phase_serves_original C hc p (compareStart x b) paid n
    exact ⟨h.1,h.2.2⟩

#print axioms same_task_different_periods


/-- A blank is the false input of the local ring. The two drives need not be
in phase: each ring is sampled at its own next blank drive. -/
theorem four_iff_opposed_outputs (C : NNReal) (x : St gTwo) :
    carrier C x 4 ≠ carrier C x 2 ↔
      RingBasin.opposedAtBlank (readsCell (firstOf (orbit 2 x).2)) ∨
      RingBasin.opposedAtBlank (readsCell (secondOf (orbit 2 x).2)) := by
  refine (physical_period C x).2.2.trans ?_
  rw [(orbit_reads x 2).1,(orbit_reads x 2).2]
  exact or_congr (RingBasin.held_iff_opposed_at_blank _) (RingBasin.held_iff_opposed_at_blank _)

#print axioms four_iff_opposed_outputs

end APFOne.OccupiedRhythm
