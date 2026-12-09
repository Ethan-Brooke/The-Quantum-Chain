import MarkSelector

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.PortSelector

def port (setting : Bool) : Fin 2 := if setting then 1 else 0

/-- One fixed wire, independent of the route subsequently tested. Both
public cells are driven by the same inner mark with opposite polarities. -/
def revealWire : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then .cross (.var 15) else .var 15, fun j => .var (2+j.val))

def resetWire : Wire twoModulators.dims :=
  (fun _ => .blank, fun j => .var (2+j.val))

def lift (w : Wire twoModulators.dims) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators w)
def reveal : Fr gTwo gTwo := lift revealWire
def reset : Fr gTwo gTwo := lift resetWire
def read (want : Bool) : Fr gTwo gTwo := .marks (0,0) (.read twoModulators (port want))

def test (want : Bool) : Word Fr gTwo gTwo :=
  .cons reveal (.cons (read want) (.cons reset (.nil _)))

def exposed (actual : Bool) : APFMark.Words.St twoModulators :=
  runWire twoModulators.dims revealWire (LoadedResult.ctrl actual).2

theorem exposure (actual : Bool) :
    sideAt twoModulators.dims twoModulators.content 0 (exposed actual) = !actual ∧
    sideAt twoModulators.dims twoModulators.content 1 (exposed actual) = actual ∧
    (exposed actual).2 = (LoadedResult.ctrl actual).2.2 := by
  refine ⟨?_,?_,?_⟩
  · cases actual <;> rfl
  · cases actual <;> rfl
  · funext j
    fin_cases j <;> rfl

theorem read_iff (want actual : Bool) :
    APFMark.Words.runs (.read twoModulators (port want)) (exposed actual) ↔ want = actual := by
  change LawsOfForm.value ((exposed actual).1 (port want)) = true ↔ _
  cases want <;> cases actual <;> decide +kernel

theorem exact_one (actual : Bool) : ∃! want : Bool,
    APFMark.Words.runs (.read twoModulators (port want)) (exposed actual) :=
  ⟨actual,(read_iff _ _).mpr rfl,fun want h => (read_iff want actual).mp h⟩

theorem restored (actual : Bool) :
    runWire twoModulators.dims resetWire (exposed actual) = (LoadedResult.ctrl actual).2 := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext j
    fin_cases j <;> rfl

theorem grid_throughout (want actual : Bool) (grid : TiedGrid.St) :
    step gTwo gTwo reveal (grid,(LoadedResult.ctrl actual).2) (grid,exposed actual) ∧
    (step gTwo gTwo (read want) (grid,exposed actual) (grid,exposed actual) ↔ want = actual) ∧
    step gTwo gTwo reset (grid,exposed actual) (grid,(LoadedResult.ctrl actual).2) :=
  ⟨⟨trivial,rfl⟩,⟨fun h => (read_iff _ _).mp h.1,fun e => ⟨(read_iff _ _).mpr e,rfl⟩⟩,
    ⟨trivial,Prod.ext rfl (restored actual).symm⟩⟩

theorem outcome (want actual : Bool) (grid : TiedGrid.St) (y : St gTwo) :
    Executes step (test want) (grid,(LoadedResult.ctrl actual).2) y ↔
      want = actual ∧ y = (grid,(LoadedResult.ctrl actual).2) := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨yes,rfl⟩,_,⟨_,rfl⟩,last⟩
    exact ⟨(read_iff want actual).mp yes,last.symm.trans (Prod.ext rfl (restored actual))⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨opened,permits,closed⟩ := grid_throughout want want grid
    exact ⟨_,opened,_,permits.mpr rfl,_,closed,rfl⟩

theorem accepts_iff (want actual : Bool) (grid : TiedGrid.St) :
    Executes step (test want) (grid,(LoadedResult.ctrl actual).2) (grid,(LoadedResult.ctrl actual).2) ↔
      want = actual := by rw [outcome]; simp

def ports : Finset (Rec gTwo) := (Finset.univ : Finset (Fin 2)).map (inrE gTwo)

private theorem upper (w : Wire twoModulators.dims) :
    keptFrag gTwo gTwo gTwo (lift w) ⊆ ports := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
  exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem lower (i : Fin 2) :
    Sum.inr i ∈ keptFrag gTwo gTwo gTwo reveal := by
  classical
  apply Finset.mem_map.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,i.isLt,?_⟩,rfl⟩
  fin_cases i
  · exact ⟨(LoadedResult.ctrl false).2,by decide +kernel⟩
  · exact ⟨(LoadedResult.ctrl true).2,by decide +kernel⟩

theorem reveal_price : keptFrag gTwo gTwo gTwo reveal = ports := by
  refine Finset.Subset.antisymm (upper _) ?_
  intro r h
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
  exact lower i

theorem price (want : Bool) : charge (test want) = ports := by
  have freeRead : keptFrag gTwo gTwo gTwo (read want) = ∅ := by
    change Finset.map (inrE gTwo) ∅ = ∅
    rw [Finset.map_empty]
  change keptFrag _ _ _ reveal ∪ (keptFrag _ _ _ (read want) ∪ (keptFrag _ _ _ reset ∪ ∅)) = _
  rw [freeRead,Finset.empty_union,Finset.union_empty,reveal_price,Finset.union_eq_left]
  exact upper _

theorem paid (want : Bool) :
    charge (test want) ∪ resource gTwo (pKeepTwo site).val = resource gTwo (pKeepTwo site).val := by
  rw [price,ServingMotion.original_records,Finset.union_eq_right]
  exact Finset.subset_union_right

theorem guard_suffix {h : Ctx} (want actual : Bool) (grid : TiedGrid.St)
    (w : Word Fr gTwo h) (y : St h) :
    Executes step ((test want).append w) (grid,(LoadedResult.ctrl actual).2) y ↔
      want = actual ∧ Executes step w (grid,(LoadedResult.ctrl actual).2) y := by
  rw [executes_append]
  constructor
  · rintro ⟨m,first,tail⟩
    obtain ⟨matchBit,rfl⟩ := (outcome want actual grid m).mp first
    exact ⟨matchBit,tail⟩
  · rintro ⟨rfl,tail⟩
    exact ⟨_,(accepts_iff _ _ grid).mpr rfl,tail⟩

#print axioms exposure
#print axioms exact_one
#print axioms grid_throughout
#print axioms outcome
#print axioms reveal_price
#print axioms price
#print axioms paid
#print axioms guard_suffix
end APFOne.PortSelector
