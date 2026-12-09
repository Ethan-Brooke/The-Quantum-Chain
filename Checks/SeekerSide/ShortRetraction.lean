import DriveMatchedHistory
import FamilyRepair

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.OccupiedFlight APFOne.TurnWriter APFOne.ServiceMemory APFOne.PaidRelativeTurn
open APFOne.RepairCapacity APFOne.QuarterCriterion APFOne.GateSymmetry
open APFPaper5.K1.SideAndRing (held)
namespace APFOne.ShortRetraction

private abbrev Ring := GateOrder.RingState
private abbrev ring := GateWord.ring
private abbrev K := APFPaper5.K1.SideAndRing.knock

/-- The virtual two-knock gate comparison is evaluated as an expression in
the current marks. The retraction executes neither of those knocks. -/
private def preview := thenWire twoModulators.dims knockSecondWire knockSecondWire
private def site (i : Fin 8) : Inside := ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩
private def present (i : Fin 8) : Expr := .var (2+(site i).val)
private def both (x y : Expr) : Expr := .cross (.beside (.cross x) (.cross y))
private def selection (q x y : Expr) : Expr := .beside (both q x) (both (.cross q) y)
private def differs (x y : Expr) : Expr := selection x (.cross y) y
private def turnTest := differs (preview.2 (site 2)) (preview.2 (site 3))

private theorem both_reads (s : St gTwo) (x y : Expr) :
    value (drawCell _ s.2 (both x y)) = (value (drawCell _ s.2 x) && value (drawCell _ s.2 y)) := by
  simp only [both,drawCell,value]
  cases value (drawCell twoModulators.dims s.2 x) <;> cases value (drawCell twoModulators.dims s.2 y) <;> rfl

private theorem selection_reads (s : St gTwo) (q x y : Expr) :
    value (drawCell _ s.2 (selection q x y)) =
      if value (drawCell _ s.2 q) then value (drawCell _ s.2 x) else value (drawCell _ s.2 y) := by
  simp only [selection,both,drawCell,value]
  cases value (drawCell twoModulators.dims s.2 q) <;> cases value (drawCell twoModulators.dims s.2 x) <;>
    cases value (drawCell twoModulators.dims s.2 y) <;> rfl

private theorem term_of_two (z : Ring) :
    ((two z).2 2 != (two z).2 3) = true ↔ held (two z) := by
  let t := RingBasin.step (RingBasin.step (RingBasin.encode z))
  have tab : ∀ d : Bool, ∀ k : Fin 256, let v : RingBasin.Packed := (d,BitVec.ofNat 8 k.val)
    (RingBasin.settledCode v || RingBasin.shortCode v) = true →
    ((RingBasin.decode v).2 2 != (RingBasin.decode v).2 3) = RingBasin.settledCode v := by decide +kernel
  have table : ((RingBasin.decode t).2 2 != (RingBasin.decode t).2 3) = RingBasin.settledCode t := by
    simpa using tab t.1 ⟨t.2.toNat,t.2.isLt⟩ (by simpa using RingBasin.terminal_cases (RingBasin.encode z))
  have cut : RingBasin.decode t = two z := by simp only [t,two,RingBasin.decode_step,RingBasin.decode_encode]
  rw [←cut,table,RingBasin.count_test_iff_held]

private theorem preview_ring (s : St gTwo) : ring (wireState preview s) = two (ring s) := by
  have read (t : St gTwo) : ring (wireState knockSecondWire t) = K (ring t) := by
    have parts := (APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part t.2).1
    have w := (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two t.2).2
    exact (congrArg (fun z => readsCell (secondOf z)) w).trans
      ((congrArg readsCell parts).trans (a_knock_given_the_cell_reads_as_the_archives_knock _))
  have comp := APFMark.Wired.one_wire_after_another_is_a_wire twoModulators.dims knockSecondWire knockSecondWire s.2
  exact (congrArg (fun v => readsCell (secondOf v)) comp).trans
    ((read (wireState knockSecondWire s)).trans (congrArg K (read s)))

private theorem test_reads (s : St gTwo) : value (drawCell _ s.2 turnTest) = true ↔ held (two (ring s)) := by
  have h (i : Fin 8) : value (drawCell twoModulators.dims s.2 (preview.2 (site i))) = (two (ring s)).2 i :=
    congrArg (fun z : Ring => z.2 i) (preview_ring s)
  have eval : value (drawCell twoModulators.dims s.2 turnTest) = ((two (ring s)).2 2 != (two (ring s)).2 3) := by
    unfold turnTest differs
    rw [selection_reads]
    change (if value (drawCell _ s.2 (preview.2 (site 2))) then !value (drawCell _ s.2 (preview.2 (site 3))) else _) = _
    rw [h 2,h 3]
    cases (two (ring s)).2 2 <;> cases (two (ring s)).2 3 <;> rfl
  rw [eval,term_of_two]

private def combined (z : Ring) : Ring := (z.1,fun i => z.2 i && z.2 (partner i))
private theorem combined_fixed (z : Ring) : exchange (combined z) = combined z := by
  refine Prod.ext (by rfl) ?_
  funext i
  fin_cases i <;> apply Bool.and_comm

private def repaired (z : Ring) := if ((two z).2 2 != (two z).2 3) then combined z else z

def wire : Wire twoModulators.dims := (fun k => .var k.val,fun j =>
  if 10 ≤ j.val then
    let i : Fin 8 := ⟨(j.val-10)%8,Nat.mod_lt _ (by decide)⟩
    selection turnTest (both (present i) (present (partner i))) (present i)
  else .var (2+j.val))

def after (s : St gTwo) := wireState wire s

private theorem present_reads (s : St gTwo) (i : Fin 8) : value (drawCell _ s.2 (present i)) = (ring s).2 i := by
  fin_cases i <;> rfl

theorem ring_after (s : St gTwo) : ring (after s) = repaired (ring s) := by
  have test : value (drawCell _ s.2 turnTest) = ((two (ring s)).2 2 != (two (ring s)).2 3) :=
    Bool.eq_iff_iff.mpr ((test_reads s).trans (term_of_two _).symm)
  by_cases yes : ((two (ring s)).2 2 != (two (ring s)).2 3) = true
  · rw [repaired,if_pos yes]
    refine Prod.ext (by rfl) ?_
    funext i
    have hi : 10 ≤ (site i).val := by dsimp [site,Fin.val_succ]; omega
    have idx : (⟨((site i).val-10)%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := by fin_cases i <;> rfl
    change value (drawCell _ s.2 (wire.2 (site i))) = _
    simp only [wire,if_pos hi,idx,combined]
    rw [selection_reads s turnTest _ _,test,if_pos yes,both_reads s _ _,present_reads s i,present_reads s (partner i)]
  · rw [repaired,if_neg yes]
    refine Prod.ext (by rfl) ?_
    funext i
    have hi : 10 ≤ (site i).val := by dsimp [site,Fin.val_succ]; omega
    have idx : (⟨((site i).val-10)%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = i := by fin_cases i <;> rfl
    change value (drawCell _ s.2 (wire.2 (site i))) = _
    simp only [wire,if_pos hi,idx]
    rw [selection_reads s turnTest _ _,test,if_neg yes,present_reads s i]

theorem short_after (s : St gTwo) : ¬held (two (ring (after s))) := by
  rw [ring_after]
  unfold repaired
  split
  · intro h
    exact ((held_iff_asymmetry_survives _).mp h) (congrArg two (combined_fixed _))
  · rename_i failed
    exact fun h => failed ((term_of_two _).mpr h)

theorem preserved_spectators (s : St gTwo) :
    (after s).1 = s.1 ∧ (after s).2.1 = s.2.1 ∧
    (∀ j : Inside, j.val < 10 → (after s).2.2 j = s.2.2 j) ∧
    (∀ d : Dist gTwo, d.val (after s) = d.val s) := by
  refine ⟨rfl,?_,?_,?_⟩
  · funext k; fin_cases k <;> rfl
  · intro j hj
    change drawCell _ s.2 (wire.2 j) = _
    simp only [wire,if_neg (by omega : ¬ 10 ≤ j.val)]
    fin_cases j <;> rfl
  · rintro ⟨_,⟨r,rfl⟩|⟨i,rfl⟩⟩
    · rfl
    · fin_cases i <;> rfl

theorem fixes_all_short (C : NNReal) (s : St gTwo) (short : ¬held (two (ring s))) :
    InClass C gTwo (after s) = InClass C gTwo s := by
  have rhs : ring (after s) = ring s := by
    rw [ring_after,repaired,if_neg (fun h => short ((term_of_two _).mp h))]
  have orig := preserved_spectators s
  apply ReturnTest.agree_gives_same_profile
  refine ⟨orig.1,fun k => congrArg value (congrFun orig.2.1 k),?_⟩
  intro j
  by_cases before : j.val < 10
  · exact congrArg value (orig.2.2.1 j before)
  · let i : Fin 8 := ⟨j.val-10,by have hj := j.isLt; change j.val < 18 at hj; omega⟩
    have atSite : j = site i := Fin.ext (by dsimp [site,i,Fin.val_succ]; omega)
    rw [atSite]
    exact congrArg (fun z : Ring => z.2 i) rhs

theorem runs (s : St gTwo) : Executes step (Word.single (wired wire)) s (after s) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem empty_resource : charge (Word.single (wired wire)) = ∅ := by
  have nil : APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators wire) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k mem
    obtain ⟨x,bad⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp mem
    exact bad (by fin_cases k <;> rfl)
  change (APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators wire)).map (inrE gTwo) ∪ ∅ = ∅
  rw [nil,Finset.map_empty,Finset.empty_union]

#print axioms ring_after
#print axioms short_after
#print axioms preserved_spectators
#print axioms fixes_all_short
#print axioms runs
#print axioms empty_resource
end APFOne.ShortRetraction
