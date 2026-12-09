import ServingMotion

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 LawsOfForm
open APFMark.Inside (twoModulators)

namespace APFOne.ServingMotion.FixedStart

def CellsAgree (g : MCtx) (x y : APFMark.Words.St g) : Prop :=
  (∀ i, value (x.1 i) = value (y.1 i)) ∧ ∀ j, value (x.2 j) = value (y.2 j)

private theorem drawing_agrees {g : MCtx} {x y : APFMark.Words.St g}
    (h : CellsAgree g x y) (e : Expr) :
    value (APFMark.Inside.drawCell g.dims x e) = value (APFMark.Inside.drawCell g.dims y e) := by
  induction e with
  | blank => rfl
  | var n =>
    unfold APFMark.Inside.drawCell
    split
    · exact h.1 _
    · split
      · exact h.2 _
      · rfl
  | cross a ih => exact congrArg Bool.not ih
  | beside a b iha ihb =>
    change (_ || _) = (_ || _)
    rw [iha, ihb]

private theorem wire_agrees {g : MCtx} (w : APFMark.Inside.Wire g.dims)
    {x y : APFMark.Words.St g} (h : CellsAgree g x y) :
    CellsAgree g (APFMark.Inside.runWire g.dims w x) (APFMark.Inside.runWire g.dims w y) :=
  ⟨fun i => drawing_agrees h (w.1 i), fun j => drawing_agrees h (w.2 j)⟩

private theorem repeated_wire_agrees {g : MCtx} (w : APFMark.Inside.Wire g.dims)
    (n : Nat) {x y : APFMark.Words.St g} (h : CellsAgree g x y) :
    CellsAgree g ((APFMark.Inside.runWire g.dims w)^[n] x)
      ((APFMark.Inside.runWire g.dims w)^[n] y) := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [Function.iterate_succ_apply']; exact wire_agrees w ih

/-- Grid states agree exactly. Marks agree at every cell, listed or off-list. -/
def Agree (g : Ctx) (x y : St g) := x.1 = y.1 ∧ CellsAgree g.2 x.2 y.2

private theorem fragment_agrees {g h : Ctx} (f : Fr g h) (x y : St g) (ha : Agree g x y) :
    (runs f x ↔ runs f y) ∧ Agree h (act f x) (act f y) := by
  cases f with
  | grid b f =>
    exact ⟨by change APFPaper6.TiedGrid.runs f x.1 ↔ APFPaper6.TiedGrid.runs f y.1; rw [ha.1],
      congrArg (APFPaper6.TiedGrid.act f) ha.1, ha.2⟩
  | marks a f =>
    cases f with
    | wire w => exact ⟨Iff.rfl, ha.1, wire_agrees w ha.2⟩
    | read i =>
      exact ⟨by change (value (x.2.1 i) = true ↔ value (y.2.1 i) = true); rw [ha.2.1 i], ha⟩
  | knockBoth a =>
    have hs : CellsAgree twoModulators (APFMark.Inside.knockSecond x.2)
        (APFMark.Inside.knockSecond y.2) :=
      repeated_wire_agrees _ 4 (wire_agrees _ ha.2)
    exact ⟨Iff.rfl, congrArg (fun t : APFPaper6.TiedGrid.St => (t.1, turnField t.2)) ha.1,
      repeated_wire_agrees _ 4 (wire_agrees _ hs)⟩

private theorem replay {g h : Ctx} (w : Word Fr g h) (x y : St g) (z : St h)
    (ha : Agree g x y) (hex : Executes step w x z) :
    ∃ z', Executes step w y z' ∧ Agree h z z' := by
  induction w with
  | nil => exact ⟨y, rfl, hex ▸ ha⟩
  | cons f w ih =>
    obtain ⟨m, ⟨hr, hm⟩, tail⟩ := hex
    subst m
    obtain ⟨hrun, hact⟩ := fragment_agrees f x y ha
    obtain ⟨z', hw, heq⟩ := ih _ _ z hact tail
    exact ⟨z', ⟨_, ⟨hrun.mp hr, rfl⟩, hw⟩, heq⟩

theorem profiles_agree {g : Ctx} (C : NNReal) (x y : St g) (ha : Agree g x y) :
    InClass C g x = InClass C g y := by
  have hr : Agree g y x := ⟨ha.1.symm, fun i => (ha.2.1 i).symm, fun i => (ha.2.2 i).symm⟩
  funext w
  apply propext
  constructor
  · rintro ⟨⟨z, hx⟩, hb⟩
    obtain ⟨z', he, _⟩ := replay w.2 x y z ha hx
    exact ⟨⟨z', he⟩, hb⟩
  · rintro ⟨⟨z, hy⟩, hb⟩
    obtain ⟨z', he, _⟩ := replay w.2 y x z hr hy
    exact ⟨⟨z', he⟩, hb⟩

abbrev Place := Fin (twoModulators.dims.1 + 1)

private theorem finish_own (x : St gTwo) (i : Place) : value ((finish x).2.1 i) = true := by
  change value (APFMark.Inside.drawCell twoModulators.dims x.2
    (.beside (embed (APFMark.Inside.marksAt twoModulators Finset.univ i)) (.var i.val))) = true
  have hm : APFMark.Inside.marksAt twoModulators Finset.univ i = marked := by
    simp [APFMark.Inside.marksAt, APFMark.Listed.marksAt]
  rw [hm]; rfl

private theorem finish_off (x : St gTwo) (j : Fin (twoModulators.dims.2 + 1)) :
    (finish x).2.2 j = x.2.2 j := by
  change APFMark.Inside.drawCell twoModulators.dims x.2 (.var (2 + j.val)) = _
  have hj : j.val < 18 := j.isLt
  simp [APFMark.Inside.drawCell, twoModulators, hj]
  exact congrArg x.2.2 (Fin.ext rfl)

private def readPlace (i : Place) : WordFrom Fr gTwo :=
  ⟨gTwo, Word.single (.marks _ (.read twoModulators i))⟩

private theorem read_place_iff (C : NNReal) (x : St gTwo) (i : Place) :
    InClass C gTwo x (readPlace i) ↔ value (x.2.1 i) = true := by
  constructor
  · rintro ⟨⟨y,m,⟨hr,_⟩,_⟩,_⟩; exact hr
  · intro hr
    refine ⟨⟨x,x,⟨hr,rfl⟩,rfl⟩,?_⟩
    have he : resource gTwo (readPlace i) = ∅ := by
      change (∅ : Finset Place).map (inrE gTwo) ∪ ∅ = ∅
      simp
    rw [he]; simp [calibration]

/-- The complete unchanged serving word moves the physical state exactly when at least
    one listed own cell was blank. Off-list contents can make the place side read true
    even when this particular cell is blank. -/
theorem unchanged_profile_iff_both_cells_drawn (C : NNReal) (p0 : V3) (x y : St gTwo)
    (he : Executes step (pKeepTwo p0).val.2 x y) :
    InClass C gTwo x = InClass C gTwo y ↔ ∀ i : Place, value (x.2.1 i) = true := by
  obtain ⟨_, rfl⟩ := (executes_iff _ _ _).mp he
  constructor
  · intro h i
    apply (read_place_iff C x i).mp
    rw [h]
    exact (read_place_iff C _ i).2 (finish_own x i)
  · intro h
    apply profiles_agree
    exact ⟨rfl, fun i => (h i).trans (finish_own x i).symm, fun j => congrArg value (finish_off x j).symm⟩

noncomputable def drawnStart (p0 : V3) : St gTwo :=
  (APFPaper6.TiedGrid.occ p0, (fun _ => marked, fun _ => Form.blank))

theorem stationary_three_record_run (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    let x := drawnStart p0
    let y := finish x
    InClass C gTwo x (pKeepTwo p0).val ∧ Executes step (pKeepTwo p0).val.2 x y ∧
    calibration gTwo (resource gTwo (pKeepTwo p0).val) = 3 ∧ InClass C gTwo x = InClass C gTwo y := by
  dsimp only
  have he : Executes step (pKeepTwo p0).val.2 (drawnStart p0) (finish (drawnStart p0)) :=
    (executes_iff _ _ _).2 ⟨decide_eq_true rfl, rfl⟩
  exact ⟨⟨⟨_,he⟩,(admitted_from_start C hC p0 ∅).2⟩,he,exact_bill p0,
    (unchanged_profile_iff_both_cells_drawn C p0 _ _ he).2 (fun _ => rfl)⟩

#print axioms unchanged_profile_iff_both_cells_drawn
#print axioms stationary_three_record_run

/-- The first feedback from pass 204 lifted to the very same joined context. -/
private def feedback : Fr gTwo gTwo :=
  .marks _ (.wire twoModulators (APFMark.Inside.feedBack twoModulators 0 0))

private def probeWire : Fr gTwo gTwo :=
  .marks _ (.wire twoModulators (APFMark.Words.bringIn twoModulators 0))

private def probe : WordFrom Fr gTwo :=
  ⟨gTwo, Word.cons probeWire (Word.single (.marks _ (.read twoModulators 0)))⟩

private theorem marks_budget (C : NNReal) (w : WordFrom Fr gTwo) (s : Finset Place)
    (hs : resource gTwo w = s.map (inrE gTwo)) :
    calibration gTwo (resource gTwo w) ≤ cap C gTwo := by
  rw [hs]
  have h : s.card ≤ 2 := Finset.card_le_univ s
  change (((s.map (inrE gTwo)).card : ℕ) : NNReal) ≤ C + 2
  rw [Finset.card_map]
  exact le_trans (by exact_mod_cast h : (s.card : NNReal) ≤ 2) (le_add_of_nonneg_left (show 0 ≤ C from zero_le))

private theorem probe_admitted_iff (C : NNReal) (x : St gTwo) :
    InClass C gTwo x probe ↔ value (x.2.2 0) = true := by
  constructor
  · rintro ⟨⟨_, m, ⟨_, rfl⟩, _, ⟨hr, _⟩, _⟩, _⟩
    exact hr
  · intro hr
    refine ⟨⟨act probeWire x, act probeWire x, ⟨True.intro,rfl⟩,
      act probeWire x, ⟨hr,rfl⟩,rfl⟩,?_⟩
    apply marks_budget C _ (APFMark.Words.keptFrag twoModulators _ _
      (.wire twoModulators (APFMark.Words.bringIn twoModulators 0)))
    change _ ∪ ((∅ : Finset Place).map (inrE gTwo) ∪ ∅) = _
    simp
    rfl

/-- Even an available, physically nontrivial feedback at the exact stationary
    start does not force the serving word to move. The feedback is separate. -/
theorem active_feedback_at_the_stationary_start (C : NNReal) (p0 : V3) :
    let x := drawnStart p0
    let q := (⟨gTwo, Word.single feedback⟩ : WordFrom Fr gTwo)
    let z := act feedback x
    InClass C gTwo x q ∧ Executes step q.2 x z ∧
      ¬ InClass C gTwo x probe ∧ InClass C gTwo z probe := by
  dsimp only
  have he : Executes step (Word.single feedback) (drawnStart p0) (act feedback (drawnStart p0)) :=
    ⟨_, ⟨True.intro,rfl⟩,rfl⟩
  refine ⟨⟨⟨_,he⟩,?_⟩,he,?_,?_⟩
  · apply marks_budget C _ (APFMark.Words.keptFrag twoModulators _ _
      (.wire twoModulators (APFMark.Inside.feedBack twoModulators 0 0)))
    change _ ∪ ∅ = _
    exact Finset.union_empty _
  · intro h
    have ht := (probe_admitted_iff C _).1 h
    change false = true at ht
    contradiction
  · exact (probe_admitted_iff C _).2 rfl

#print axioms active_feedback_at_the_stationary_start
end APFOne.ServingMotion.FixedStart
