import MaintenanceChoice

set_option autoImplicit false
set_option maxHeartbeats 1100000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm APFMark.Inside
open APFOne.PaidRelativeTurn APFOne.TurnWriter APFOne.RelativeRead
namespace APFOne.BeforeRecord

/-- Agreement on the original grid and the listed marks; the off-list forms
encoding the two-site relative phase are allowed to differ. -/
def agrees {g : Ctx} (x y : St g) : Prop :=
  x.1 = y.1 ∧ ∀ i, marksSide g i x = marksSide g i y

private def transfers {g h : Ctx} (f : Fr g h) : Prop :=
  ∀ x y : St g, agrees x y → ∀ v : St h, step g h f x v →
    ∃ z : St h, step g h f y z ∧ agrees v z

private def transfersEach : {g h : Ctx} → Word Fr g h → Prop
  | _,_,.nil _ => True
  | _,_,.cons f w => transfers f ∧ transfersEach w

private theorem append_test {g h k : Ctx} (a : Word Fr g h) (b : Word Fr h k) :
    transfersEach (a.append b) ↔ transfersEach a ∧ transfersEach b := by
  induction a with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,And.right⟩
  | cons f a ih =>
    change (_ ∧ transfersEach (a.append b)) ↔ (_ ∧ transfersEach a) ∧ transfersEach b
    rw [ih,and_assoc]

private theorem grid_steps {g h : GCtx} (c : MCtx) (w : Word TiedGrid.Fr g h) :
    transfersEach (liftGrid c w) := by
  induction w with
  | nil => trivial
  | cons f w ih =>
    refine ⟨?_,ih⟩
    rintro x y ⟨grid,marks⟩ v ⟨ran,rfl⟩
    refine ⟨_,⟨?_,rfl⟩,?_,marks⟩
    · change TiedGrid.runs f y.1
      exact grid ▸ ran
    · exact congrArg (TiedGrid.act f) grid

private theorem original_steps (p : Pr gTwo) : transfersEach p.val.2 := by
  rcases p with ⟨w,g,_,m,⟨row,rfl⟩,rfl⟩
  apply (append_test _ _).mpr
  refine ⟨grid_steps _ _,?_,trivial⟩
  rintro x y ⟨grid,marks⟩ v ⟨_,rfl⟩
  refine ⟨_,⟨trivial,rfl⟩,grid,?_⟩
  intro i
  exact (OriginalProtocolPhase.listed_side_after_row row x.2 i).trans
    ((congrArg (fun u => value (row i) || u) (marks i)).trans
      (OriginalProtocolPhase.listed_side_after_row row y.2 i).symm)

private theorem match_run {g h : Ctx} (w : Word Fr g h) (ok : transfersEach w)
    {x y : St g} (eq : agrees x y) {v : St h} (run : Executes step w x v) :
    ∃ z : St h, Executes step w y z ∧ agrees v z := by
  induction w with
  | nil => exact ⟨y,rfl,run ▸ eq⟩
  | cons f w ih =>
    obtain ⟨mid,first,last⟩ := run
    obtain ⟨other,first',eq'⟩ := ok.1 x y eq mid first
    obtain ⟨out,last',agreeOut⟩ := ih ok.2 eq' last
    exact ⟨out,⟨other,first',last'⟩,agreeOut⟩

/-- Every executed prefix of the same original protocol can be matched from
an agreeing input, including every grid and listed answer at the cut. -/
theorem every_cut (p : Pr gTwo) {h : Ctx} (a : Word Fr gTwo h) (b : Word Fr h p.val.1)
    (split : p.val.2 = a.append b) {x y : St gTwo} (same : agrees x y)
    {v : St h} (run : Executes step a x v) :
    ∃ z : St h, Executes step a y z ∧ agrees v z ∧ ∀ d : Dist h, d.val v = d.val z := by
  have all := original_steps p
  rw [split] at all
  obtain ⟨z,ran,e⟩ := match_run a ((append_test a b).mp all).1 same run
  refine ⟨z,ran,e,?_⟩
  rintro ⟨_,⟨r,rfl⟩|⟨i,rfl⟩⟩
  · exact congrArg (TiedGrid.readSide h.1 r) e.1
  · exact e.2 i

/-- Includes a failed guard at a prefix and that prefix's own unchanged bill. -/
theorem prefix_admission (C : NNReal) (p : Pr gTwo) {h : Ctx}
    (a : Word Fr gTwo h) (b : Word Fr h p.val.1) (split : p.val.2 = a.append b)
    {x y : St gTwo} (same : agrees x y) :
    InClass C gTwo x ⟨h,a⟩ ↔ InClass C gTwo y ⟨h,a⟩ := by
  have forward {u t : St gTwo} (eq : agrees u t) :
      InClass C gTwo u ⟨h,a⟩ → InClass C gTwo t ⟨h,a⟩ := by
    rintro ⟨⟨v,run⟩,cost⟩
    obtain ⟨z,ran,_,_⟩ := every_cut p a b split eq run
    exact ⟨⟨z,ran⟩,cost⟩
  exact ⟨forward same,forward ⟨same.1.symm,fun i => (same.2 i).symm⟩⟩

/-- Two executable histories from one original preparation carry opposite
measured signs. Every cut of the same selected full original protocol has the
same admittedness on these histories. Each actual prefix has matching named
results by every_cut. Both original phase queries still have the keeper's bill. -/
theorem opposite_inputs (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (site : V3) :
    let s := prepared site
    let u := moved s 0 2
    let v := moved s 0 4
    Executes step (history 2) s u ∧ Executes step (history 4) s v ∧
    code u = (false,false) ∧ code v = (true,true) ∧ agrees u v ∧
    pKeepTwo site ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ high : Bool,
      (InClass C gTwo s ⟨gTwo,measured site high 4⟩ ↔ ¬InClass C gTwo s ⟨gTwo,measured site high 2⟩) ∧
      ∀ n, resource gTwo ⟨gTwo,measured site high n⟩ = resource gTwo (pKeepTwo site).val) ∧
    ∀ (p : Pr gTwo) {h : Ctx} (a : Word Fr gTwo h) (b : Word Fr h p.val.1),
      p.val.2 = a.append b →
      ((InClass C gTwo u ⟨h,a⟩ ↔ InClass C gTwo v ⟨h,a⟩) ∧
       ∀ z : St h, Executes step a u z →
         ∃ z' : St h, Executes step a v z' ∧ ∀ d : Dist h, d.val z = d.val z') := by
  dsimp only
  let s := prepared site
  have base : code (moved s 0 0) = (true,true) := rfl
  have turn (n : Nat) := relative_four s 0 0 n (prepared_rings site).1 (prepared_rings site).2
  have phases (n : Nat) : code (moved s 0 n) = quarter^[n] (true,true) :=
    by simpa only [Nat.zero_add] using (turn n).trans (congrArg (quarter^[n]) base)
  have eq : agrees (moved s 0 2) (moved s 0 4) := by
    refine ⟨rfl,?_⟩
    intro i
    have marks (k : Nat) := APFMark.Wired.with_both_records_kept_both_sides_stay_marked_through_the_knocks
      s.2 (by rfl) (by rfl) 0 k
    fin_cases i
    · exact (marks 2).1.trans (marks 4).1.symm
    · exact (marks 2).2.trans (marks 4).2.symm
  refine ⟨(history_exact 2 s _).mpr rfl,(history_exact 4 s _).mpr rfl,
    (phases 2).trans rfl,(phases 4).trans rfl,eq,InstalledUse.full_joint_with_actual_use C hr site,?_,?_⟩
  · intro high
    exact ⟨half_turn_detected C hc site s (decide_eq_true rfl) (prepared_rings site).1
      (prepared_rings site).2 high 2,measured_bill site high⟩
  intro p h a b sp
  refine ⟨prefix_admission C p a b sp eq,?_⟩
  intro z run
  obtain ⟨z',run',_,reads⟩ := every_cut p a b sp eq run
  exact ⟨z',run',reads⟩

#print axioms every_cut
#print axioms prefix_admission
#print axioms opposite_inputs
end APFOne.BeforeRecord
