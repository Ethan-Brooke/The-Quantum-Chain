import MissingMate
import Retarget
import Source224

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFPaper6.TwoWaysGrid
open APFPaper1.RecordOccupant APFB06.ByTheTie APFOne.ByTheTie APFOne.TurnWriter

namespace APFOne.RemoteRepair

/-- Two localized singlets at distinct diagonal sites. -/
def field (p q : V3) : JField := fun a b =>
  if a = p ∧ b = p then TwoWays.singlet else onlyAtJ q q TwoWays.singlet a b

noncomputable def target (p q : V3) := Retarget.stateAt p (field p q)

private theorem local_value (p q : V3) : field p q p p = TwoWays.singlet := by simp [field]
private theorem remote_value (p q : V3) (hpq : q ≠ p) :
    field p q q q = TwoWays.singlet := by simp [field, onlyAtJ, hpq]

theorem local_relation (p q : V3) :
    (∀ x : Two, x ∈ allowed (foundInTurn ((target p q).1.2 p p)) theTie ↔ x 1 = !x 0) ∧
    WhollyJointByTheTie sideOfWay (foundInTurn ((target p q).1.2 p p)) theTie Finset.univ
      (differ sideOfWay 0 1) := by
  have eq : (target p q).1.2 p p = jointAtTheTie p :=
    (local_value p q).trans (the_joint_at_the_tie_is_the_antisymmetric_joint p).symm
  rw [eq]
  exact ⟨found_in_turn_at_the_tie_iff p, what_can_be_found_in_turn_from_the_tie_is_wholly_joint_by_the_tie p⟩

private theorem open_local (p q : V3) : runs (writer p) (mate p (target p q)) := by
  change pairOpen false (field p q p p)
  rw [local_value]
  exact at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side.2.1

def probe (q : V3) : WordFrom Fr gTwo := ⟨gTwo, Word.single (writer q)⟩

theorem probe_iff (C : NNReal) (hC : 1 ≤ C) (q : V3) (x : St gTwo) :
    InClass C gTwo x (probe q) ↔ openPairAt q false x.1.2 := by
  constructor
  · rintro ⟨⟨_, _, ⟨ready, _⟩, _⟩, _⟩
    exact ready
  · intro ready
    refine ⟨⟨_, _, ⟨ready, rfl⟩, rfl⟩, ?_⟩
    change ((((( {TiedGrid.pairRec (0,0) q false} : Finset _).map (inlE gTwo)) ∪ ∅).card : ℕ) : NNReal) ≤ _
    simpa [cap] using hC.trans (le_add_of_nonneg_right (show (0 : NNReal) ≤ APFMark.Words.cap gTwo.2 by positivity))

theorem target_accepts_probe (C : NNReal) (hC : 1 ≤ C) (p q : V3) (hpq : q ≠ p) :
    InClass C gTwo (target p q) (probe q) := by
  apply (probe_iff C hC q _).mpr
  change pairOpen false (field p q q q)
  rw [remote_value p q hpq]
  exact at_the_tie_only_the_side_opposed_can_be_gained_and_each_way_can_gain_either_side.2.1

private theorem writer_erases_remote (p q : V3) (hpq : q ≠ p) (z : St gTwo) :
    ¬ openPairAt q false (act (writer p) z).1.2 := by
  change ¬ openPairAt q false (madePairF p false z.1.2)
  simp [openPairAt, pairOpen, madePairF, onlyAtJ, gainPair, zeroJ, hpq]

/-- The exact identified maker and full old service run at any instrument phase. The
remote original one-record probe rejects every write cut and accepts the intended target. -/
theorem paid_repair_loses_remote (C : NNReal) (hC : 1 ≤ C) (p q : V3) (hpq : q ≠ p) (n : Nat) :
    let pre := mate p (target p q)
    InClass C gTwo pre ⟨gTwo, afterKnocks n (writeServe p)⟩ ∧
    resource gTwo ⟨gTwo, afterKnocks n (writeServe p)⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo, afterKnocks n (writeServe p)⟩) = 3 ∧
    ∀ y : St gTwo, Executes step (afterKnocks n (Word.single (writer p))) pre y →
      ¬ InClass C gTwo y (probe q) ∧ InClass C gTwo (target p q) (probe q) ∧
      InClass C gTwo y ≠ InClass C gTwo (target p q) := by
  dsimp only
  refine ⟨(write_serve_iff C hC n p _).mpr (open_local p q), bill_at_every_phase n p, ?_, ?_⟩
  · rw [bill_at_every_phase, ServingMotion.exact_bill]
  · intro y he
    have ep := ((writer_after_knocks_iff n p _ _).mp he).2.trans (commutes_at_every_phase n p _).symm
    have no : ¬ InClass C gTwo y (probe q) := by
      intro hy
      exact writer_erases_remote p q hpq _ (ep ▸ (probe_iff C hC q y).mp hy)
    have yes := target_accepts_probe C hC p q hpq
    exact ⟨no, yes, fun e => no (e ▸ yes)⟩

#print axioms local_relation
/-- The same field is admissible as the alternatively selected carrier
under the actual-use retargeting theorem, with the old complete task and word. -/
theorem full_task (C : NNReal) (hC : 1 ≤ C) (hr : Respects C) (p q : V3)
    (src : Retarget.Wide C hr (actualJointTwo C hr p)) :
    Retarget.Proposed C hr {⟨gTwo, Retarget.alignment C hr p (field p q)⟩} ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo (Retarget.alignment C hr p (field p q)).carried ∧
    InClass C gTwo (target p q) (pKeepTwo p).val ∧
    Executes step (pKeepTwo p).val.2 (target p q) (ServingMotion.finish (target p q)) ∧
    calibration gTwo (resource gTwo (pKeepTwo p).val) = 3 :=
  Retarget.field_transfer C hC hr p (field p q) src

#print axioms full_task
#print axioms paid_repair_loses_remote
end APFOne.RemoteRepair
