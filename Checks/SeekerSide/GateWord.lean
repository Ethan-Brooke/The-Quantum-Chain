import GateOrder

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.ServiceMemory APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.RelativeRead APFOne.PaidRelativeTurn APFOne.QuarterCriterion

namespace APFOne.GateWord

abbrev ring (s : St gTwo) : GateOrder.RingState := readsCell (secondOf s.2)

/-- Use the installed second-ring expression at the addressed gate, with
identity expressions at every other output. No value is written by fiat. -/
def wire (i : Fin 8) : Wire twoModulators.dims :=
  (fun k => .var k.val,fun j => if j.val = 10+i.val
    then (secondRingWire secondCellIn).2 j else .var (2+j.val))

def fragment (i : Fin 8) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (wire i))
def one (i : Fin 8) (s : St gTwo) : St gTwo := act (fragment i) s

def word : List (Fin 8) → Word Fr gTwo gTwo
  | [] => .nil _
  | i::xs => .cons (fragment i) (word xs)

def preparedBy : List (Fin 8) → St gTwo → St gTwo
  | [],s => s
  | i::xs,s => preparedBy xs (one i s)

private theorem local_ring (i : Fin 8) (s : St gTwo) :
    ring (one i s) = GateOrder.refresh i (ring s) := by
  apply Prod.ext
  · fin_cases i <;> rfl
  · funext j
    fin_cases i <;> fin_cases j <;> rfl

theorem prepared_ring (xs : List (Fin 8)) (s : St gTwo) :
    ring (preparedBy xs s) = GateOrder.run xs (ring s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => exact (ih _).trans (congrArg (GateOrder.run xs) (local_ring i s))

private theorem declared_side (i : Fin 8) (v : APFMark.Inside.St twoModulators) (k : Fin 2) :
    sideAt _ twoModulators.content k (runWire _ (wire i) v) = sideAt _ twoModulators.content k v := by
  fin_cases i <;> fin_cases k <;> rfl

private theorem free_gate (i : Fin 8) : keptFrag gTwo _ _ (fragment i) = ∅ := by
  have nothing : APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (wire i)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k mem
    obtain ⟨z,changed⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp mem
    exact changed (declared_side i z k)
  change (APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (wire i))).map (inrE gTwo) = ∅
  rw [nothing,Finset.map_empty]

theorem preparation_run (xs : List (Fin 8)) (s : St gTwo) :
    Executes step (word xs) s (preparedBy xs s) ∧ charge (word xs) = ∅ ∧
      (preparedBy xs s).1 = s.1 ∧ firstOf (preparedBy xs s).2 = firstOf s.2 ∧
      ∀ d : Dist gTwo, d.val (preparedBy xs s) = d.val s := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | cons i xs ih =>
    obtain ⟨run,free,grid,firstRest,decl⟩ := ih (one i s)
    have unchanged : firstOf (one i s).2 = firstOf s.2 := by
      apply Prod.ext
      · funext k
        fin_cases k; rfl
      · funext j
        fin_cases i <;> fin_cases j <;> rfl
    refine ⟨⟨_,⟨trivial,rfl⟩,run⟩,?_,grid,firstRest.trans unchanged,?_⟩
    · change keptFrag gTwo _ _ (fragment i) ∪ charge (word xs) = ∅
      rw [free_gate,free,Finset.union_empty]
    · intro d
      refine (decl d).trans ?_
      rcases d with ⟨_,⟨g,rfl⟩ | ⟨k,rfl⟩⟩
      · rfl
      · exact declared_side i s.2 k

private theorem run_fixed (xs : List (Fin 8)) (z : GateOrder.RingState)
    (fixed : APFPaper5.K1.SideAndRing.held z) : GateOrder.run xs z = z := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have same : GateOrder.refresh i z = z := by
      apply Prod.ext
      · rfl
      · funext k
        change (if k = i then eightStep z.1 z.2 k else z.2 k) = _
        split <;> first | exact congrFun fixed k | rfl
    exact (congrArg (GateOrder.run xs) same).trans ih

/-- Already settled internal phase is preserved exactly; either drive and every first
ring are allowed. Two ordered sweeps suffice on arbitrary original preparations. -/
theorem settles_preserving_held (s : St gTwo) :
    let xs := GateOrder.settlingOrder ++ GateOrder.settlingOrder
    APFPaper5.K1.SideAndRing.held (ring (preparedBy xs s)) ∧
    (APFPaper5.K1.SideAndRing.held (ring s) → ring (preparedBy xs s) = ring s) := by
  dsimp only
  rw [prepared_ring]
  exact ⟨GateOrder.two_sweeps_settle _,run_fixed _ _⟩

theorem then_knock_and_serve (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (xs : List (Fin 8)) (n : Nat) :
    let y := preparedBy xs s
    let hist := (word xs).append ((history n).append (pKeepTwo p).val.2)
    Executes step hist s (ServingMotion.finish (moved y 0 n)) ∧ InClass C gTwo s ⟨gTwo,hist⟩ ∧
      resource gTwo ⟨gTwo,hist⟩ = resource gTwo (pKeepTwo p).val := by
  let y := preparedBy xs s
  have prep := preparation_run xs s
  have yp : y.1.1 (pairKey p) = true := (congrArg (fun grid => grid.1 (pairKey p)) prep.2.2.1).trans paid
  have move : Executes step (history n) y (moved y 0 n) := (history_exact n y _).mpr rfl
  have finish := (ServingMotion.executes_iff p (moved y 0 n) _).mpr ⟨yp,rfl⟩
  have path := (executes_append step _ _ _ _).mpr ⟨_,prep.1,(executes_append step _ _ _ _).mpr ⟨_,move,finish⟩⟩
  have fromHistory : charge (history n) ⊆ resource gTwo (pKeepTwo p).val := by
    have bill := measured_bill p true n
    change charge ((history n).append _) = _ at bill
    intro r hr
    rw [← bill,charge_append]
    exact Finset.mem_union_left _ hr
  have bill : charge ((word xs).append ((history n).append (pKeepTwo p).val.2)) = resource gTwo (pKeepTwo p).val := by
    rw [charge_append,prep.2.1,Finset.empty_union,charge_append]
    exact Finset.union_eq_right.mpr fromHistory
  change resource gTwo ⟨gTwo,(word xs).append ((history n).append (pKeepTwo p).val.2)⟩ = _ at bill
  exact ⟨path,⟨⟨_,path⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill⟩

private theorem cut (s : St gTwo) :
    ring (moved s 0 2) = APFPaper5.K1.SideAndRing.knock^[2] (ring s) :=
  (congrArg readsCell (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 2 s.2).2).trans
    (knocks_given_the_cell_read_as_the_archives_knocks 2 _)

/-- The very same eight individual gate rules, one use each, realize opposite
served periods from the same blank second ring when only the order changes. -/
theorem matched_sweeps (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (blank : ring s = RingBasin.decode (false,0)) :
    let good := preparedBy GateOrder.settlingOrder s
    let bad := preparedBy GateOrder.cyclingOrder s
    servedPhase C good 4 ≠ servedPhase C good 2 ∧ servedPhase C bad 4 = servedPhase C bad 2 := by
  let good := preparedBy GateOrder.settlingOrder s
  let bad := preparedBy GateOrder.cyclingOrder s
  have test (xs) : servedPhase C (preparedBy xs s) 4 ≠ servedPhase C (preparedBy xs s) 2 ↔
      APFPaper5.K1.SideAndRing.held (ring (moved (preparedBy xs s) 0 2)) := by
    have pre := preparation_run xs s
    have yp := (congrArg (fun grid => grid.1 (pairKey p)) pre.2.2.1).trans paid
    have h := paid_bit_decides_physical_turn C hc p (preparedBy xs s) yp true
    exact h.2.2.1.symm.trans h.2.2.2
  have pos : ring good = RingBasin.decode (false,73) :=
    (prepared_ring _ s).trans ((congrArg (GateOrder.run _) blank).trans GateOrder.good_from_blank)
  have neg : ring bad = RingBasin.decode (false,185) :=
    (prepared_ring _ s).trans ((congrArg (GateOrder.run _) blank).trans GateOrder.cycling_from_blank.1)
  constructor
  · apply (test _).mpr
    change APFPaper5.K1.SideAndRing.held (ring (moved good 0 2))
    rw [cut,pos]
    funext j; fin_cases j <;> rfl
  · apply Classical.byContradiction
    intro ne
    have h := (test GateOrder.cyclingOrder).mp ne
    change APFPaper5.K1.SideAndRing.held (ring (moved bad 0 2)) at h
    rw [cut,neg] at h
    exact GateOrder.cycling_from_blank.2.2.2.2 h

#print axioms preparation_run
#print axioms settles_preserving_held
#print axioms then_knock_and_serve
#print axioms matched_sweeps
end APFOne.GateWord
