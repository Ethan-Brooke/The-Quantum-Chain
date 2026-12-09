import MissingMate

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.TurnWriter

/-- A preparation where both ways meet at p. The joint there is unrestricted. -/
def atMeeting (p : V3) (F : JField) : Prop :=
  F = onlyAtJ p p (F p p)

private theorem opposed_fixes_iff_equal_vanishes (j : APFPaper6.TwoWays.Joint2) :
    gainPair false j = j ↔ gainPair true j = zeroJ := by
  rcases j with ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩
  simp [gainPair,zeroJ,Num4.mk.injEq,Prod.mk.injEq,eq_comm]

theorem fixed_iff_meeting_and_sharp (p : V3) (F : JField) :
    madePairF p false F = F ↔ atMeeting p F ∧ ¬ openPairAt p true F := by
  constructor
  · intro fixed
    have localFixed := congrFun (congrFun fixed p) p
    change onlyAtJ p p (gainPair false (F p p)) p p = F p p at localFixed
    simp only [onlyAtJ, true_and, if_true] at localFixed
    refine ⟨?_,?_⟩
    · change F = onlyAtJ p p (F p p)
      change onlyAtJ p p (gainPair false (F p p)) = F at fixed
      rw [localFixed] at fixed
      exact fixed.symm
    · exact fun h => h ((opposed_fixes_iff_equal_vanishes _).mp localFixed)
  · rintro ⟨locality,shut⟩
    have noEqual : gainPair true (F p p) = zeroJ := Classical.byContradiction shut
    change onlyAtJ p p (gainPair false (F p p)) = F
    rw [(opposed_fixes_iff_equal_vanishes _).mpr noEqual]
    exact locality.symm

/-- With the named pair record present, literal one-step repair in the original
interpreter is equivalent to support at the meeting and exactly one open pair side. -/
theorem repair_iff_sharp_meeting (p : V3) (x : St gTwo) (present : x.1.1 (pairKey p) = true) :
    Executes step (Word.single (writer p)) (mate p x) x ↔
      atMeeting p x.1.2 ∧ openPairAt p false x.1.2 ∧ ¬ openPairAt p true x.1.2 := by
  change Executes step (afterKnocks 0 (Word.single (writer p))) (mate p x) x ↔ _
  rw [exact_cut_iff p x present 0,fixed_iff_meeting_and_sharp]
  change (_ ∧ (_ ∧ _) ∧ x = x) ↔ _
  tauto

theorem service_on_any_sharp_meeting (p : V3) (x : St gTwo) (C : NNReal) (hC : 1 ≤ C)
    (present : x.1.1 (pairKey p) = true) (locality : atMeeting p x.1.2)
    (opposed : openPairAt p false x.1.2) (shut : ¬ openPairAt p true x.1.2) :
    Executes step (Word.single (writer p)) (mate p x) x ∧
    Executes step (pKeepTwo p).val.2 x (ServingMotion.finish x) ∧
    InClass C gTwo (mate p x) ⟨gTwo,writeServe p⟩ ∧
    resource gTwo ⟨gTwo,writeServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,writeServe p⟩) = 3 := by
  refine ⟨(repair_iff_sharp_meeting p x present).mpr ⟨locality,opposed,shut⟩,
    (ServingMotion.executes_iff p _ _).mpr ⟨present,rfl⟩,(write_serve_iff C hC 0 p _).mpr opposed,
    bill_at_every_phase 0 p,?_⟩
  rw [show resource gTwo ⟨gTwo,writeServe p⟩ = resource gTwo (pKeepTwo p).val from bill_at_every_phase 0 p]
  exact ServingMotion.exact_bill p

#print axioms repair_iff_sharp_meeting
#print axioms service_on_any_sharp_meeting
end APFOne.TurnWriter
