import LoadedResult

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RelativeRead
open APFOne.TicksBeforePair (site)

namespace APFOne.MarkHistory

/-- The unreported inside mark is at 11 or 12. Neither ring reports either cell. -/
def precursor (b : Bool) : APFMark.Words.St twoModulators :=
  (fun _ => LawsOfForm.Form.blank, fun j =>
    if j.val = 0 ∨ j.val = 9 ∨ (b = false ∧ j.val = 11) ∨ (b = true ∧ j.val = 12)
    then LawsOfForm.marked else LawsOfForm.Form.blank)

/-- Keep both public cells, move 12 to 13 and clear the two old locations. -/
def route : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 11 ∨ j.val = 12 then .blank
    else if j.val = 13 then .var 14 else .var (2 + j.val))

def gate : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators route)
def before (b : Bool) := LoadedInlet.blank (precursor b) (LoadedResult.sourceField b)
def after (b : Bool) := LoadedInlet.blank (LoadedResult.ctrl b).2 (LoadedResult.sourceField b)

/-- Both native ring amplitudes agree before the routing fragment. -/
theorem hidden_at_both_outputs :
    IndependentInlet.amplitude (firstOf (precursor false)) = IndependentInlet.amplitude (firstOf (precursor true)) ∧
    IndependentInlet.amplitude (secondOf (precursor false)) = IndependentInlet.amplitude (secondOf (precursor true)) :=
  ⟨rfl, rfl⟩

theorem distinct_preparations : precursor false ≠ precursor true := by
  intro e
  have h := congrArg (fun (z : APFMark.Words.St twoModulators) => z.2 11) e
  cases h

theorem new_marks (b : Bool) : precursor b ≠ (LoadedResult.ctrl b).2 := by
  intro e
  cases b
  · have h := congrArg (fun (z : APFMark.Words.St twoModulators) => z.2 11) e
    cases h
  · have h := congrArg (fun (z : APFMark.Words.St twoModulators) => z.2 12) e
    cases h

theorem exact_output (b : Bool) :
    runWire twoModulators.dims route (precursor b) = (LoadedResult.ctrl b).2 := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext j
    fin_cases j <;> cases b <;> rfl

theorem physical_handoff (b : Bool) : step gTwo gTwo gate (before b) (after b) :=
  ⟨trivial, Prod.ext rfl (exact_output b).symm⟩

theorem side_unchanged (z : APFMark.Words.St twoModulators) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i (runWire twoModulators.dims route z) =
    sideAt twoModulators.dims twoModulators.content i z := by
  fin_cases i <;> rfl

theorem no_address : keptFrag gTwo gTwo gTwo gate = ∅ := by
  have hz : APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators route) = ∅ := by
    ext i
    simp only [APFMark.Words.keptFrag, Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rintro ⟨h,z,ne⟩
    exact ne (side_unchanged z ⟨i.val,h⟩)
  change Finset.map (inrE gTwo) _ = ∅
  rw [hz,Finset.map_empty]

/-- A history can begin with a marks word. The installed B06 service remains
the literal, ordered suffix with its own full task membership. -/
def routed : Word Fr gTwo gTwo := .cons gate LoadedInlet.preparedServer.val.2

theorem route_bill :
    resource gTwo ⟨gTwo,routed⟩ = resource gTwo LoadedInlet.preparedServer.val := by
  change keptFrag gTwo gTwo gTwo gate ∪ _ = _
  rw [no_address,Finset.empty_union]
  rfl

theorem complete (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let w := FirstPairRecord.fullProtocol site
    let y := ServingMotion.finish (LoadedResult.scaledCut b)
    Executes step routed (before b) y ∧ InClass C gTwo (before b) ⟨gTwo,routed⟩ ∧
    w.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    step gTwo gTwo (writer site) (LoadedResult.arrival b) (LoadedResult.scaledCut b) ∧
    (LoadedResult.scaledCut b).1.1 (pairKey site) = true ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    resource gTwo ⟨gTwo,routed⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,routed⟩) = 3 := by
  dsimp only
  obtain ⟨_,_,_,_,_,_,word,first,record,_,_,_,member,_,_,served,_,run,admit,_,_,bill,price⟩ :=
    LoadedResult.independent_source_and_full_service C hc hr b
  have full : Executes step routed (before b) (ServingMotion.finish (LoadedResult.scaledCut b)) :=
    ⟨after b,physical_handoff b,run⟩
  have cost := admit.2
  rw [← route_bill] at cost
  exact ⟨full,⟨⟨_,full⟩,cost⟩,word,member,first,record,served,route_bill.trans bill,route_bill ▸ price⟩

/-- The second trial first makes the *visible* packet prescription agree with
the packet already held. The source field itself does not change in this step. -/
theorem disagreement_to_agreement :
    (before true).1.2 ≠ IndependentInlet.packet (before true) ∧
    (after true).1.2 = IndependentInlet.packet (after true) := by
  constructor
  · intro same
    have witness := congrArg (fun (F : JField) => (F site IndependentInlet.lowB).1.x) same
    exact (by decide +kernel :
      (((before true).1.2 site IndependentInlet.lowB).1.x) ≠
      ((IndependentInlet.packet (before true) site IndependentInlet.lowB).1.x)) witness
  · rfl

private def firstGrid {g h : Ctx} : Word Fr g h → Bool
  | .nil _ => false
  | .cons (.grid _ _) _ => true
  | .cons _ _ => false

private def beginsMarkGrid {g h : Ctx} : Word Fr g h → Bool
  | .nil _ => false
  | .cons (.marks _ _) w => firstGrid w
  | .cons _ _ => false

private theorem pair_grammar {a : GCtx} {b : MCtx} (p : WordFrom TiedGrid.Fr a)
    (q : WordFrom APFMark.Words.Fr b) : beginsMarkGrid (pairWord p q).2 = false := by
  obtain ⟨c,u⟩ := p
  obtain ⟨d,v⟩ := q
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons f w => cases w <;> rfl
  | cons f w => rfl

/-- A joint protocol runs its grid part before its marks part. The earlier
mark routing belongs to the history in which the original protocol serves. -/
theorem prefix_not_protocol : (⟨gTwo,routed⟩ : WordFrom Fr gTwo) ∉ protocols gTwo := by
  rintro ⟨p,_,q,_,eq⟩
  have h := congrArg (fun t : WordFrom Fr gTwo => beginsMarkGrid t.2) eq
  rw [pair_grammar] at h
  cases h

theorem all_address_supports (D : Dist gTwo) :
    {r | r ∈ resource gTwo ⟨gTwo,routed⟩ ∧ Reads gTwo r D.val} =
      supportOf gTwo (pKeepTwo site) D := by
  rw [route_bill,LoadedInlet.bill]
  rfl

/-- A settled raw knock writes a cross at the first ring cell. Both exact
inlet controls instead have the blank constructor there. -/
theorem knock_cannot_finish (b : Bool) (x : St gTwo) :
    ¬ step gTwo gTwo (.knockBoth (0,0)) x (after b) := by
  intro ran
  have clash := congrArg (fun z : St gTwo => z.2.2 1) ran.2
  cases b <;> cases clash

#print axioms complete
#print axioms all_address_supports
#print axioms disagreement_to_agreement
#print axioms prefix_not_protocol
#print axioms knock_cannot_finish
end APFOne.MarkHistory
