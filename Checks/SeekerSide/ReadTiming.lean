import CutRepair
import RedrawSelection
import FreeRedraw

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.ServiceMemory APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RepairCapacity
open APFOne.RelativeRead APFOne.PaidRelativeTurn APFOne.QuarterCriterion APFOne.ActualRecombination

namespace APFOne.ReadTiming

abbrev displayWord : Word Fr gTwo gTwo := liftMarks (0,0) display

/-- After two identical knocks and the full original server, swap only the order
of the internal ring redraw and the original two-mark display. -/
def timed (p : V3) (early : Bool) : Word Fr gTwo gTwo :=
  (history 2).append ((pKeepTwo p).val.2.append
    (if early then FreeRedraw.word.append displayWord else displayWord.append FreeRedraw.word))

def result (early : Bool) (s : St gTwo) : St gTwo :=
  let x := ServingMotion.finish (moved s 0 2)
  if early then report (FreeRedraw.after x) else FreeRedraw.after (report x)

private theorem run_display (s : St gTwo) : Executes step displayWord s (report s) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem same_account (p : V3) (early : Bool) :
    resource gTwo ⟨gTwo,timed p early⟩ = resource gTwo (pKeepTwo p).val := by
  have zero : charge FreeRedraw.word = ∅ := FreeRedraw.empty_resource
  have read : charge (pKeepTwo p).val.2 ∪ charge displayWord = resource gTwo (pKeepTwo p).val :=
    (charge_append ((pKeepTwo p).val.2 : Word Fr gTwo gTwo) displayWord).symm.trans (later_bill p display)
  have c : charge (history 2) ⊆ resource gTwo (pKeepTwo p).val :=
    Finset.union_subset (covered p knockSecondWire) (Finset.union_subset (covered p knockSecondWire) (Finset.empty_subset _))
  have both (w : Word Fr gTwo gTwo) (h : charge w = charge displayWord) :
      charge ((history 2).append ((pKeepTwo p).val.2.append w)) = resource gTwo (pKeepTwo p).val := by
    refine (charge_append (history 2) ((pKeepTwo p).val.2.append w)).trans ?_
    have b := (charge_append ((pKeepTwo p).val.2 : Word Fr gTwo gTwo) w).trans
      ((congrArg (fun z => charge (pKeepTwo p).val.2 ∪ z) h).trans read)
    exact (congrArg (fun z => charge (history 2) ∪ z) b).trans (Finset.union_eq_right.mpr c)
  cases early
  · apply both (displayWord.append FreeRedraw.word)
    rw [charge_append,zero,Finset.union_empty]
  · apply both (FreeRedraw.word.append displayWord)
    rw [charge_append,zero,Finset.empty_union]

theorem executes_both (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (early : Bool) :
    Executes step (timed p early) s (result early s) ∧ InClass C gTwo s ⟨gTwo,timed p early⟩ := by
  let x := moved s 0 2
  let u := ServingMotion.finish x
  have prep := (history_exact 2 s x).mpr rfl
  have service := (ServingMotion.executes_iff p x u).mpr ⟨paid,rfl⟩
  have run : Executes step (timed p early) s (result early s) := by
    apply (executes_append step _ _ _ _).mpr
    refine ⟨x,prep,(executes_append step _ _ _ _).mpr ⟨u,service,?_⟩⟩
    cases early
    · exact (executes_append step _ _ _ _).mpr ⟨_,run_display u,FreeRedraw.executes _⟩
    · exact (executes_append step _ _ _ _).mpr ⟨_,FreeRedraw.executes u,run_display _⟩
  exact ⟨run,⟨⟨_,run⟩,(same_account p early) ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩⟩

private theorem raw_answer (x : St gTwo) :
    code (FreeRedraw.after (ServingMotion.finish x)) = code (RedrawSelection.redraw x) := rfl

private theorem late_read (x : St gTwo) :
    reported (FreeRedraw.after x) = reported x := rfl

theorem endpoint_answers (s : St gTwo) :
    reported (result true s) = code (RedrawSelection.redraw (moved s 0 2)) ∧
    reported (result false s) = code (moved s 0 2) := by
  let x := moved s 0 2
  have a := reads_relative (FreeRedraw.after (ServingMotion.finish x))
  have b := reads_relative (ServingMotion.finish x)
  constructor
  · change reported (report (FreeRedraw.after (ServingMotion.finish x))) = _
    exact a.trans (raw_answer x)
  · change reported (FreeRedraw.after (report (ServingMotion.finish x))) = _
    exact (late_read _).trans (b.trans (finish_keeps_code x))

/-- The read has the same real, declared answer for both orders exactly in the
four-step regime. Both executions start at the same arbitrary paid raw state. -/
theorem one_free_tick_selects_four (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (high : Bool) :
    let stable := pick high (reported (result true s)) = pick high (reported (result false s))
    (∀ early : Bool, Executes step (timed p early) s (result early s) ∧
      InClass C gTwo s ⟨gTwo,timed p early⟩ ∧ resource gTwo ⟨gTwo,timed p early⟩ = resource gTwo (pKeepTwo p).val) ∧
    (stable ↔ servedPhase C s 4 ≠ servedPhase C s 2) ∧
    (stable ↔ APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 2).2))) := by
  dsimp only
  have same := endpoint_answers s
  have bits := RedrawSelection.fixed_bit_iff_settled s
  have stable : (pick high (reported (result true s)) = pick high (reported (result false s))) ↔
      APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved s 0 2).2)) := by
    rw [same.1,same.2]
    cases high
    · exact bits.2
    · exact bits.1
  have previous := paid_bit_decides_physical_turn C hc p s paid high
  exact ⟨fun b => ⟨(executes_both C hc p s paid b).1,(executes_both C hc p s paid b).2,same_account p b⟩,
    stable.trans (previous.2.2.2.symm.trans previous.2.2.1),stable⟩

/-- Equality of continuation profiles fixes this future measurement on the current state. -/
theorem phase_read_descends (C : NNReal) (x y : St gTwo) (same : InClass C gTwo x = InClass C gTwo y) :
    code x = code y := by
  have inside := (ReturnTest.same_profile_reads_all_cells C x y same).2
  change compareBits (value (x.2.2 4),value (x.2.2 8)) (value (x.2.2 13),value (x.2.2 17)) = _
  rw [inside 4,inside 8,inside 13,inside 17]
  rfl

/-- In the present original context no native record reads this premeasurement
quantity as its own distinction over all raw states. A later display can write it. -/
theorem phase_read_outside_declared (high : Bool) :
    ¬ Delta gTwo (fun x => pick high (code x)) ∧
    ∀ r : Rec gTwo, ¬ Reads gTwo r (fun x => pick high (code x)) := by
  have absent : ¬ Delta gTwo (fun x => pick high (code x)) := by
    intro h
    let s := OccupiedRhythm.compareStart (occTwo ⟨0,0,0⟩) false
    let x := moved s 0 2
    have eq := FreeRedraw.all_declared x ⟨_,h⟩
    change pick high (code (RedrawSelection.redraw x)) = pick high (code x) at eq
    have bits := RedrawSelection.fixed_bit_iff_settled s
    have fixed : APFPaper5.K1.SideAndRing.held (readsCell (secondOf x.2)) := by
      cases high
      · exact bits.2.mp eq
      · exact bits.1.mp eq
    exact Bool.noConfusion (show true = false from congrFun fixed (3 : Fin 8))
  refine ⟨absent,?_⟩
  rintro r (⟨d,e,_⟩ | ⟨i,e,_⟩)
  · exact absent (Or.inl ⟨d,e⟩)
  · exact absent (Or.inr ⟨i,e⟩)

#print axioms one_free_tick_selects_four
#print axioms phase_read_descends
#print axioms phase_read_outside_declared
end APFOne.ReadTiming
