import MarkHistory

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.TurnWriter APFOne.OccupiedFlight

namespace APFOne.RouteSettings

/-- One fixed raw mark state, with the internal token at 12 and cell 13 blank. -/
def seed : APFMark.Words.St twoModulators := MarkHistory.precursor true

/-- The reference setting clears the earlier token and the destination.
The turned setting routes the earlier token to the destination. -/
def wiring (b : Bool) : Wire twoModulators.dims :=
  if b then MarkHistory.route else
    (fun i => .var i.val, fun j =>
      if j.val = 11 ∨ j.val = 12 ∨ j.val = 13 then .blank else .var (2 + j.val))

def gate (b : Bool) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (wiring b))

def setting (b : Bool) : Word Fr gTwo gTwo := Word.single (gate b)

theorem exact_output (b : Bool) :
    runWire twoModulators.dims (wiring b) seed = (LoadedResult.ctrl b).2 := by
  cases b
  · apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · funext j
      fin_cases j <;> rfl
  · exact MarkHistory.exact_output true

/-- The same marks are supplied for any incoming field and any record book. -/
theorem fire (b : Bool) (grid : TiedGrid.St) :
    step gTwo gTwo (gate b) (grid,seed) (grid,(LoadedResult.ctrl b).2) :=
  ⟨trivial,Prod.ext rfl (exact_output b).symm⟩

theorem run (b : Bool) (grid : TiedGrid.St) :
    Executes step (setting b) (grid,seed) (grid,(LoadedResult.ctrl b).2) :=
  ⟨_,fire b grid,rfl⟩

theorem different_words : setting false ≠ setting true := by
  intro e
  have r := run false (MarkHistory.before true).1
  rw [e] at r
  obtain ⟨m,stepm,finish⟩ := r
  have clash := congrArg (fun z : St gTwo => z.2.2 13) (finish.symm.trans stepm.2)
  cases clash

private theorem sides_fixed (b : Bool) (z : APFMark.Words.St twoModulators) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i (runWire twoModulators.dims (wiring b) z) =
      sideAt twoModulators.dims twoModulators.content i z := by
  cases b <;> fin_cases i <;> rfl

theorem no_address (b : Bool) : keptFrag gTwo gTwo gTwo (gate b) = ∅ := by
  have hz : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (wiring b)) = ∅ := by
    ext i
    simp only [APFMark.Words.keptFrag, Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rintro ⟨h,z,ne⟩
    exact ne (sides_fixed b z ⟨i.val,h⟩)
  change Finset.map (inrE gTwo) _ = ∅
  rw [hz,Finset.map_empty]

theorem free (b : Bool) : charge (setting b) = ∅ := by
  change keptFrag gTwo gTwo gTwo (gate b) ∪ ∅ = ∅
  rw [no_address,Finset.empty_union]

theorem same_charge (flight suffix : Word Fr gTwo gTwo) (b : Bool) :
    charge (flight.append ((setting b).append suffix)) = charge (flight.append suffix) := by
  simp only [charge_append,free,Finset.empty_union]

/-- The choice can be made after any flight that has preserved the common
mark seed, at the last instant before the actual serving word. -/
theorem after_flight {g h : Ctx} (flight : Word Fr g gTwo) (suffix : Word Fr gTwo h)
    (b : Bool) (grid : TiedGrid.St) (x : St g) (y : St h)
    (arrived : Executes step flight x (grid,seed))
    (served : Executes step suffix (grid,(LoadedResult.ctrl b).2) y) :
    Executes step (flight.append ((setting b).append suffix)) x y := by
  apply (executes_append step _ _ _ _).mpr
  refine ⟨_,arrived,?_⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,run b grid,served⟩

#print axioms exact_output
#print axioms run
#print axioms free
#print axioms different_words
#print axioms after_flight
end APFOne.RouteSettings
