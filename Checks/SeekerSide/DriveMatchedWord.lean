import PairHistory

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.RepairCapacity APFOne.OccupiedFlight APFOne.ServiceMemory APFOne.TurnWriter

namespace APFOne.DriveMatchedWord

private def both (x y : Expr) := Expr.cross (.beside (.cross x) (.cross y))
private def select (q x y : Expr) := Expr.beside (both q x) (both (.cross q) y)
private def whenMatched (drive old fresh : Expr) : Expr :=
  select (select drive old (.cross old)) fresh old

private theorem matched_value (s : APFMark.Inside.St twoModulators) (drive old fresh : Expr) :
    value (drawCell twoModulators.dims s (whenMatched drive old fresh)) =
      if value (drawCell twoModulators.dims s drive) = value (drawCell twoModulators.dims s old)
      then value (drawCell twoModulators.dims s fresh) else value (drawCell twoModulators.dims s old) := by
  simp only [whenMatched, select, both, drawCell, value]
  cases value (drawCell twoModulators.dims s drive) <;>
    cases value (drawCell twoModulators.dims s old) <;>
    cases value (drawCell twoModulators.dims s fresh) <;> rfl

/-- A single ordinary marks wire. The only nonidentity output is the gate
address itself. The selector uses the existing raw drive and gate values. -/
def gate (i : Fin 8) : Wire twoModulators.dims :=
  (fun k => .var k.val, fun j => if j.val = 10 + i.val then
    whenMatched (.var 11) (.var (2 + j.val)) ((secondRingWire secondCellIn).2 j)
    else .var (2 + j.val))

abbrev ring := GateWord.ring
abbrev Ring := GateOrder.RingState
abbrev K := APFPaper5.K1.SideAndRing.knock

def response (i : Fin 8) (z : Ring) := if z.1 = z.2 i then GateOrder.refresh i z else z

theorem gate_reads (i : Fin 8) (s : St gTwo) :
    ring (wireState (gate i) s) = response i (ring s) := by
  have atGate : (ring (wireState (gate i) s)).2 i =
    if (ring s).1 = (ring s).2 i then eightStep (ring s).1 (ring s).2 i else (ring s).2 i := by
    fin_cases i <;> apply matched_value
  have elsewhere (j : Fin 8) (ne : j ≠ i) :
      (ring (wireState (gate i) s)).2 j = (ring s).2 j := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne rfl).elim
  unfold response
  split <;> rename_i h
  · apply Prod.ext
    · fin_cases i <;> rfl
    · funext j
      by_cases same : j = i
      · subst j; rw [if_pos h] at atGate
        simpa [GateOrder.refresh] using atGate
      · simpa [GateOrder.refresh,same] using elsewhere j same
  · apply Prod.ext
    · fin_cases i <;> rfl
    · funext j
      by_cases same : j = i
      · subst j; rwa [if_neg h] at atGate
      · exact elsewhere j same

/-- All raw cells outside the selected gate, including the drive, survive the
wire literally. At that gate the inactive branch preserves its Boolean reading. -/
theorem raw_cells (i : Fin 8) (s : St gTwo) :
    (wireState (gate i) s).1 = s.1 ∧ (wireState (gate i) s).2.1 = s.2.1 ∧
    ∀ j : Fin 18, j.val ≠ 10 + i.val → (wireState (gate i) s).2.2 j = s.2.2 j := by
  refine ⟨rfl,?_,?_⟩
  · funext k; fin_cases k <;> rfl
  · intro j h
    change drawCell twoModulators.dims s.2 ((gate i).2 j) = _
    simp only [gate,if_neg h]
    fin_cases j <;> rfl

theorem no_record (i : Fin 8) : keptFrag gTwo _ _ (wired (gate i)) = ∅ := by
  have nothing : APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (gate i)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k mem
    obtain ⟨v,changed⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp mem
    apply changed
    fin_cases i <;> fin_cases k <;> rfl
  change (APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (gate i))).map (inrE gTwo) = ∅
  rw [nothing,Finset.map_empty]

#print axioms gate_reads
#print axioms raw_cells
#print axioms no_record
end APFOne.DriveMatchedWord
