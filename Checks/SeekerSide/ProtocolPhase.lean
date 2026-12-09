import KnockService

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.KnockProfile

namespace APFOne.OriginalProtocolPhase

private abbrev GridWord := WordFrom TiedGrid.Fr (0,0)
private abbrev Row := APFMark.Places.Row twoModulators.dims.1
private abbrev paired (g : GridWord) (a : Row) :=
  pairWord g (APFMark.Words.pOf twoModulators a).val

/-- The only marks fragment in a protocol is an unconditional row wire. -/
private theorem paired_exec (g : GridWord) (a : Row) (x : St gTwo)
    (y : St (g.1,twoModulators)) :
    Executes step (paired g a).2 x y ↔
      Executes TiedGrid.step g.2 x.1 y.1 ∧
      y.2 = runWire twoModulators.dims (prWire twoModulators.dims a) x.2 := by
  change Executes step ((liftGrid twoModulators g.2).append
    (.cons (.marks g.1 (.wire twoModulators (prWire twoModulators.dims a))) (.nil _))) x y ↔ _
  rw [executes_append]
  constructor
  · rintro ⟨mid,hgrid,z,⟨_,rfl⟩,rfl⟩
    obtain ⟨run,unchanged⟩ := (a_grid_word_runs_in_the_one_world_exactly_as_alone _ _ x.2 x.1 mid).1 hgrid
    exact ⟨run,congrArg (runWire twoModulators.dims (prWire twoModulators.dims a)) unchanged⟩
  · rintro ⟨grid,endmarks⟩
    refine ⟨(y.1,x.2), (a_grid_word_runs_in_the_one_world_exactly_as_alone _ _ x.2 x.1 _).2 ⟨grid,rfl⟩,
      y,⟨trivial,Prod.ext rfl endmarks⟩,rfl⟩

private theorem admitted_iff (C : NNReal) (g : GridWord) (a : Row) (x : St gTwo) :
    InClass C gTwo x (paired g a) ↔
      (∃ z, Executes TiedGrid.step g.2 x.1 z) ∧
      calibration gTwo (resource gTwo (paired g a)) ≤ cap C gTwo := by
  constructor
  · rintro ⟨⟨z,run⟩,bill⟩
    exact ⟨⟨z.1,((paired_exec g a x z).1 run).1⟩,bill⟩
  · rintro ⟨⟨z,run⟩,bill⟩
    exact ⟨⟨(z,_),(paired_exec g a x _).2 ⟨run,rfl⟩⟩,bill⟩

private theorem marks_irrelevant (C : NNReal) (g : GridWord) (a : Row) (x y : St gTwo)
    (same : x.1 = y.1) :
    InClass C gTwo x (paired g a) ↔ InClass C gTwo y (paired g a) := by
  rw [admitted_iff,admitted_iff,same]

/-- Across every number of original knocks, the complete class of admitted
protocols is unchanged, even when arbitrary typed continuation words can sense phase. -/
theorem protocol_available_at_every_knock (C : NNReal) (p : Pr gTwo) (x : St gTwo) (n : Nat) :
    InClass C gTwo (orbit n x) p.val ↔ InClass C gTwo x p.val := by
  rcases p with ⟨w,g,_,m,⟨a,rfl⟩,rfl⟩
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine (ih (act knock x)).trans ?_
    exact (marks_irrelevant C g a (act knock x) (gridTurn x) rfl).trans
      (iff_of_eq (congrFun (grid_turn_profile C x) (paired g a)))

private theorem two_knocks_row_outputs (a : Row) (x : St gTwo) (i : Fin (twoModulators.dims.1+1)) :
    sideAt _ twoModulators.content i (runWire _ (prWire _ a) (orbit 2 x).2) =
    sideAt _ twoModulators.content i (runWire _ (prWire _ a) x.2) := by
  have own (j : Fin (twoModulators.dims.1+1)) : (orbit 2 x).2.1 j = x.2.1 j := by
    fin_cases j <;> rfl
  have d0 := congrArg Prod.fst (orbit_reads x 2).1
  have d1 := congrArg Prod.fst (orbit_reads x 2).2
  change value ((orbit 2 x).2.2 0) = !(!(value (x.2.2 0))) at d0
  change value ((orbit 2 x).2.2 9) = !(!(value (x.2.2 9))) at d1
  simp only [Bool.not_not] at d0 d1
  rw [every_protocol_is_a_wire,every_protocol_is_a_wire]
  fin_cases i
  · change ((value (a 0) || value ((orbit 2 x).2.1 0)) || !(value ((orbit 2 x).2.2 0))) = _
    rw [own,d0]
    rfl
  · change ((value (a 1) || value ((orbit 2 x).2.1 1)) || !(value ((orbit 2 x).2.2 9))) = _
    rw [own,d1]
    rfl

/-- Any two executions of the same original protocol, from a preparation and
two coupled knocks later, give the same value to each declared output mark. -/
theorem original_protocol_outputs_at_matched_input (p : Pr gTwo) (x : St gTwo)
    (v z : St p.val.1) (first : Executes step p.val.2 x v)
    (second : Executes step p.val.2 (orbit 2 x) z) :
    ∀ i, marksSide p.val.1 i z = marksSide p.val.1 i v := by
  rcases p with ⟨w,g,_,m,⟨a,rfl⟩,rfl⟩
  intro i
  have out1 := ((paired_exec g a x v).1 first).2
  have out2 := ((paired_exec g a (orbit 2 x) z).1 second).2
  change sideAt _ twoModulators.content i z.2 = sideAt _ twoModulators.content i v.2
  rw [out2,out1]
  exact two_knocks_row_outputs a x i

#print axioms protocol_available_at_every_knock
#print axioms original_protocol_outputs_at_matched_input

private theorem fragment_book {g h : Ctx} (f : Fr g h) (x y : St g) (same : x.1.1 = y.1.1) :
    (act f x).1.1 = (act f y).1.1 := by
  cases f with
  | grid b f =>
    cases f with
    | mk w p s => exact congrArg (fun book => Function.update book _ true) same
    | mkPair p s => exact congrArg (fun book => Function.update book _ true) same
    | rd | rdPair | tick1 | tick2 => exact same
  | marks | knockBoth => exact same

/-- The same executed fragment sequence updates equal books to equal books. -/
private theorem matching_books {g h : Ctx} (w : Word Fr g h)
    (x y : St g) (v z : St h) (same : x.1.1 = y.1.1) (r : Executes step w x v)
    (s : Executes step w y z) : v.1.1 = z.1.1 := by
  induction w with
  | nil => subst v; subst z; exact same
  | cons f w ih =>
    obtain ⟨v',⟨_,rfl⟩,rv⟩ := r
    obtain ⟨z',⟨_,rfl⟩,rz⟩ := s
    exact ih _ _ _ _ (fragment_book f x y same) rv rz

/-- The result includes every declared grid side as well as both listed marks
at the original protocol's output context. -/
theorem every_declared_output_at_matched_input (p : Pr gTwo) (x : St gTwo)
    (v z : St p.val.1) (first : Executes step p.val.2 x v)
    (second : Executes step p.val.2 (orbit 2 x) z) :
    ∀ d : Dist p.val.1, d.val z = d.val v := by
  have grids := matching_books p.val.2 x (orbit 2 x) v z rfl first second
  rintro ⟨_, ⟨d,rfl⟩ | ⟨i,rfl⟩⟩
  · cases d with
    | inl d => exact congrFun grids.symm _
    | inr d => exact congrFun grids.symm _
  · exact original_protocol_outputs_at_matched_input p x v z first second i

#print axioms every_declared_output_at_matched_input


/-- A canonical original row takes the disjunction of its own fixed mark with
the initial listed side. Only the drive cell contributes to that initial side. -/
theorem listed_side_after_row (a : APFMark.Places.Row twoModulators.dims.1)
    (x : APFMark.Inside.St twoModulators) (i : Fin (twoModulators.dims.1+1)) :
    sideAt _ twoModulators.content i (runWire _ (prWire _ a) x) =
      (value (a i) || sideAt _ twoModulators.content i x) := by
  rw [every_protocol_is_a_wire]
  fin_cases i <;> exact Bool.or_assoc _ _ _

/-- Equality of the original grid and of the two listed sides suffices for
agreement on every protocol's admission and every declared endpoint reading. -/
theorem same_grid_and_listed_sides (C : NNReal) (x y : St gTwo) (grid : x.1 = y.1)
    (sides : ∀ i, marksSide gTwo i x = marksSide gTwo i y) (p : Pr gTwo) :
    (InClass C gTwo x p.val ↔ InClass C gTwo y p.val) ∧
    ∀ (v z : St p.val.1), Executes step p.val.2 x v → Executes step p.val.2 y z →
      ∀ d : Dist p.val.1, d.val v = d.val z := by
  rcases p with ⟨w,g,_,m,⟨a,rfl⟩,rfl⟩
  refine ⟨marks_irrelevant C g a x y grid,?_⟩
  intro v z first second
  have books := matching_books _ x y v z (congrArg Prod.fst grid) first second
  rintro ⟨_,⟨d,rfl⟩ | ⟨i,rfl⟩⟩
  · cases d <;> exact congrFun books _
  · change sideAt _ twoModulators.content i v.2 = sideAt _ twoModulators.content i z.2
    rw [((paired_exec g a x v).1 first).2,((paired_exec g a y z).1 second).2]
    exact (listed_side_after_row a x.2 i).trans ((congrArg (fun u => value (a i) || u) (sides i)).trans (listed_side_after_row a y.2 i).symm)

#print axioms same_grid_and_listed_sides

end APFOne.OriginalProtocolPhase
