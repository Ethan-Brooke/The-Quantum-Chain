import QuarterCriterion

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.RelativeRead APFOne.PaidRelativeTurn APFOne.QuarterCriterion APFOne.TurnWriter

namespace APFOne.RelativeRepair

def repair (p : V3) (n : Nat) : Word Fr gTwo gTwo := knockWord n (pKeepTwo p).val.2

theorem repair_bill (p : V3) (n : Nat) :
    resource gTwo ⟨gTwo,repair p n⟩ = resource gTwo (pKeepTwo p).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change keptFrag gTwo _ _ RelativeRecombination.secondKnock ∪ resource gTwo ⟨gTwo,repair p n⟩ = _
    rw [ih,Finset.union_eq_right]
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

private theorem moved_add (s : St gTwo) (a b : Nat) :
    moved (moved s 0 a) 0 b = moved s 0 (a+b) := by
  change (s.1,knockSecond^[b] (knockSecond^[a] s.2)) = (s.1,knockSecond^[a+b] s.2)
  rw [Nat.add_comm a b,Function.iterate_add_apply]

theorem repair_executes (p : V3) (s y : St gTwo) (cut n : Nat) :
    Executes step (repair p n) (moved s 0 cut) y ↔
      s.1.1 (pairKey p) = true ∧ y = ServingMotion.finish (moved s 0 (cut+n)) := by
  have h := (split_knocks n ((pKeepTwo p).val.2 : Word Fr gTwo gTwo) (moved s 0 cut) y).trans
    (ServingMotion.executes_iff p _ y)
  rw [moved_add] at h
  exact h

theorem admitted (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (cut n : Nat) :
    InClass C gTwo (moved s 0 cut) ⟨gTwo,repair p n⟩ ∧
    resource gTwo ⟨gTwo,repair p n⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,repair p n⟩) = 3 := by
  have bill := repair_bill p n
  exact ⟨⟨⟨_,(repair_executes p s _ cut n).mpr ⟨paid,rfl⟩⟩,
    bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill,
    (congrArg (calibration gTwo) bill).trans (ServingMotion.exact_bill p)⟩

/-- A typed original recovery reaches the exact served B01 class of the specified
earlier or later cut of this same initial state. -/
def returnsTo (C : NNReal) (p : V3) (s : St gTwo) (cut goal n : Nat) : Prop :=
  ∃ y, Executes step (repair p n) (moved s 0 cut) y ∧
    APFB01.physicalClass (InClass C gTwo) y = servedPhase C s goal

private theorem returns_iff (C : NNReal) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (cut goal n : Nat) :
    returnsTo C p s cut goal n ↔ servedPhase C s (cut+n) = servedPhase C s goal := by
  constructor
  · rintro ⟨y,h,eq⟩
    obtain ⟨_,rfl⟩ := (repair_executes p s y cut n).mp h
    exact eq
  · intro eq
    exact ⟨_,(repair_executes p s _ cut n).mpr ⟨paid,rfl⟩,eq⟩

private theorem shifted_phase (C : NNReal) (s : St gTwo) (a b : Nat) :
    servedPhase C (moved s 0 a) b = servedPhase C s (a+b) :=
  congrArg (fun x => APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish x)) (moved_add s a b)

private abbrev settled (s : St gTwo) := APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 2).2))

private theorem pattern (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    (∀ a, servedPhase C s (2+a+4) = servedPhase C s (2+a)) ∧
    (∀ a, servedPhase C s (2+a+1) ≠ servedPhase C s (2+a)) ∧
    (servedPhase C s 4 = servedPhase C s 2 ↔ ¬ settled s) := by
  have next (a : Nat) := paid_bit_decides_physical_turn C hc p (moved s 0 a) paid true
  have at0 := paid_bit_decides_physical_turn C hc p s paid true
  refine ⟨?_,?_,?_⟩
  · intro a
    have h := (next a).1
    simpa only [shifted_phase,show 2+a+4 = a+6 by omega,show 2+a = a+2 by omega] using h
  · intro a
    have h := (next a).2.1
    simpa only [shifted_phase,show 2+a+1 = a+3 by omega,show 2+a = a+2 by omega] using h
  · classical
    simpa only [not_not] using not_congr (at0.2.2.1.symm.trans at0.2.2.2)

/-- Correcting a two-knock displacement uses the same further two-knock word from
every post-transient cut, for both physical periods. -/
theorem correct_two (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (a : Nat) :
    returnsTo C p s (2+a+2) (2+a) 2 ∧
    InClass C gTwo (moved s 0 (2+a+2)) ⟨gTwo,repair p 2⟩ ∧
    resource gTwo ⟨gTwo,repair p 2⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,repair p 2⟩) = 3 :=
  ⟨(returns_iff C p s paid _ _ _).mpr ((pattern C hc p s paid).1 a),
   admitted C hc p s paid _ _⟩

/-- Complete classification for returning to the served class at the first cut. -/
theorem target_two (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (a n : Nat) :
    returnsTo C p s (2+a) 2 n ↔
      (a+n)%4 = 0 ∨ (a+n)%4 = 2 ∧ ¬ settled s := by
  obtain ⟨per,adj,half⟩ := pattern C hc p s paid
  have multiple (r q : Nat) : servedPhase C s (2+(r+4*q)) = servedPhase C s (2+r) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [show 2+(r+4*(q+1)) = 2+(r+4*q)+4 by omega,per,ih]
  have reduce (k : Nat) : servedPhase C s (2+k) = servedPhase C s (2+k%4) := by
    simpa only [Nat.mod_add_div] using multiple (k%4) (k/4)
  rw [returns_iff C p s paid,Nat.add_assoc,reduce]
  have n1 : servedPhase C s 3 ≠ servedPhase C s 2 := adj 0
  have n3 : servedPhase C s 5 ≠ servedPhase C s 2 := by
    rw [← per 0]
    exact Ne.symm (adj 3)
  have choices : (a+n)%4 = 0 ∨ (a+n)%4 = 1 ∨ (a+n)%4 = 2 ∨ (a+n)%4 = 3 := by omega
  rcases choices with h|h|h|h <;> rw [h] <;> simp [n1,n3,half]

/-- At any post-transient starting cut, a d-knock disturbance and its fixed
n-knock response compose. The sum must be divisible by four on the long basin
or even on the short basin. -/
theorem all_response_counts (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (a d n : Nat) :
    returnsTo C p s (2+a+d) (2+a) n ↔
      (d+n)%4 = 0 ∨ (d+n)%4 = 2 ∧
        ¬ APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 (2+a)).2)) := by
  have h := target_two C hc p (moved s 0 a) paid d n
  rw [returns_iff C p (moved s 0 a) paid, shifted_phase,shifted_phase] at h
  rw [returns_iff C p s paid]
  simpa only [settled,moved_add,show a+(2+d+n) = 2+a+d+n by omega,show a+2 = 2+a by omega] using h

/-- One fixed count attempting to erase the two-cut difference and restore a
single shared target at cut two exists precisely on the short cycle. -/
theorem common_target (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (n : Nat) :
    returnsTo C p s 2 2 n ∧ returnsTo C p s 4 2 n ↔ ¬ settled s ∧ n%2 = 0 := by
  change (returnsTo C p s (2+0) 2 n ∧ returnsTo C p s (2+2) 2 n) ↔ _
  rw [target_two C hc p s paid 0 n,target_two C hc p s paid 2 n]
  have a : (2+n)%4 = (2+n%4)%4 := (Nat.add_mod_mod ..).symm
  have b : n%2 = (n%4)%2 := (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)).symm
  rw [a,b]
  have choices : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  simp only [Nat.zero_add]
  rcases choices with h|h|h|h <;> rw [h] <;> simp


#print axioms repair_executes
#print axioms admitted
#print axioms correct_two
#print axioms all_response_counts
#print axioms target_two
#print axioms common_target
end APFOne.RelativeRepair
