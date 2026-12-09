import OneCellTrial
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts

set_option autoImplicit false
set_option maxRecDepth 40000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside
open APFOne.TurnWriter APFOne.OccupiedFlight
namespace APFOne.PhaseWire

def first : Fr gTwo gTwo := .marks _ (.wire twoModulators knockFirstWire)
def second : Fr gTwo gTwo := .marks _ (.wire twoModulators knockSecondWire)
def marksPair (x : St gTwo) : St gTwo := act first (act second x)
def control : Word Fr gTwo gTwo := .cons second (.cons first (.cons second (.cons first (.nil _))))
def twice : Word Fr gTwo gTwo := afterKnocks 2 (.nil _)

theorem paired_runs (x : St gTwo) :
    Executes step twice x (orbit 2 x) ∧
    Executes step control x (marksPair (marksPair x)) := by
  exact ⟨(execution_after_knocks 2 (.nil _) _ _).mpr rfl,
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩⟩

private theorem marks_eq (x : St gTwo) :
    (marksPair x).2 = knockFirst (knockSecond x.2) := by
  change runWire _ knockFirstWire (runWire _ knockSecondWire x.2) = _
  rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two x.2).2,
    (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1]

/-- After two actual coupled knocks, a process executing exactly their marks updates
    gives the same complete owner except for the common minus sign on the field. -/
theorem physical_reverse (x : St gTwo) :
    orbit 2 x = CornerScalar.state (-1,0) (marksPair (marksPair x)) := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext p q
    change turnJ (turnJ (x.1.2 p q)) = CornerScalar.joint (-1,0) (x.1.2 p q)
    apply Prod.ext <;> apply Num4.ext <;>
      simp [turnJ,turnInPlace,uTurn,qmul,CornerScalar.joint,CornerScalar.num,TwoWays.cmul]
  · rw [show (CornerScalar.state (-1,0) (marksPair (marksPair x))).2 = (marksPair (marksPair x)).2 from rfl,
      marks_eq,marks_eq]
    rfl

/-- Simultaneously checks the first B06 owner's visible bit, any later mark/book,
    all executable words, and the budgeted physical class. -/
theorem later (x : St gTwo) (C : NNReal) {h : Ctx} (w : Word Fr gTwo h) :
    LawsOfForm.value ((orbit 2 x).2.1 1) =
      LawsOfForm.value ((marksPair (marksPair x)).2.1 1) ∧
    ((∃ y, Executes step w (orbit 2 x) y) ↔ ∃ y, Executes step w (marksPair (marksPair x)) y) ∧
    let u := FieldContinuation.terminal w (orbit 2 x)
    let v := FieldContinuation.terminal w (marksPair (marksPair x))
    u.1.1 = v.1.1 ∧ u.2 = v.2 ∧
    APFB01.physicalClass (InClass C h) u = APFB01.physicalClass (InClass C h) v := by
  dsimp only
  rw [physical_reverse,FieldContinuation.terminal_scaled]
  exact ⟨rfl,CornerScalar.word _ (by decide) _ _,rfl,rfl,CornerScalar.physical C _ (by decide) _⟩

/-- The twice-coupled test and its executable control have identical address
    sets. Their union fits inside the serving protocol's original ledger. -/
theorem same_charge (p : V3) :
    resource gTwo ⟨gTwo,twice⟩ = resource gTwo ⟨gTwo,control⟩ ∧
    resource gTwo ⟨gTwo,twice⟩ ⊆ resource gTwo (pKeepTwo p).val := by
  let a := APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators knockFirstWire)
  let b := APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators knockSecondWire)
  change (a ∪ b).map (inrE gTwo) ∪ ((a ∪ b).map (inrE gTwo) ∪ ∅) =
    b.map (inrE gTwo) ∪ (a.map (inrE gTwo) ∪ (b.map (inrE gTwo) ∪ (a.map (inrE gTwo) ∪ ∅))) ∧ _
  constructor
  · simp [Finset.map_union,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm]
  · change (a ∪ b).map (inrE gTwo) ∪ ((a ∪ b).map (inrE gTwo) ∪ ∅) ⊆ _
    rw [Finset.union_empty,Finset.union_self,ServingMotion.original_records]
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ i))

end APFOne.PhaseWire
#print axioms APFOne.PhaseWire.paired_runs
#print axioms APFOne.PhaseWire.physical_reverse
#print axioms APFOne.PhaseWire.later
#print axioms APFOne.PhaseWire.same_charge
