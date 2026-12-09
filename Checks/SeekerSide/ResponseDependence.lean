import OccupiedRhythm

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.ResponseDependence

/-- Use the first preparation's entire grid and the second's entire mark state. -/
def combine {g : Ctx} (x y : St g) : St g := (x.1,y.2)

private theorem common_step {g h : Ctx} (f : Fr g h) (x y : St g)
    (hx : runs f x) (hy : runs f y) :
    runs f (combine x y) ∧ act f (combine x y) = combine (act f x) (act f y) := by
  cases f with
  | grid b f => exact ⟨hx,rfl⟩
  | marks a f => exact ⟨hy,rfl⟩
  | knockBoth a => exact ⟨trivial,rfl⟩

/-- Even for a word containing both coupled knocks and readings, two executions
give the two crossed executions. Endpoints and guards respect this split. -/
theorem combine_runs {g h : Ctx} (w : Word Fr g h) {x y : St g} {u v : St h}
    (a : Executes step w x u) (b : Executes step w y v) :
    Executes step w (combine x y) (combine u v) := by
  induction w with
  | nil => cases a; cases b; rfl
  | cons f w ih =>
    obtain ⟨_,⟨hx,rfl⟩,tail⟩ := a
    obtain ⟨_,⟨hy,rfl⟩,rest⟩ := b
    obtain ⟨guard,actEq⟩ := common_step f _ _ hx hy
    exact ⟨_,⟨guard,actEq.symm⟩,ih tail rest⟩

theorem combine_admitted {g : Ctx} (C : NNReal) (w : WordFrom Fr g) (x y : St g)
    (a : InClass C g x w) (b : InClass C g y w) : InClass C g (combine x y) w := by
  obtain ⟨⟨u,hu⟩,bill⟩ := a
  obtain ⟨⟨v,hv⟩,_⟩ := b
  exact ⟨⟨_,combine_runs w.2 hu hv⟩,bill⟩

/-- If a fixed original response runs from both branches, a difference in
ring memory alone cannot change which grid it produces. -/
theorem same_grid_after_response {g h : Ctx} (w : Word Fr g h) {x y : St g} {u v : St h}
    (grid : x.1 = y.1) (a : Executes step w x u) (b : Executes step w y v) : u.1 = v.1 := by
  induction w with
  | nil => cases a; cases b; exact grid
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := a
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := b
    apply ih _ tail rest
    cases f with
    | grid b f => exact congrArg (APFPaper6.TiedGrid.act f) grid
    | marks => exact grid
    | knockBoth => exact congrArg (fun z : APFPaper6.TiedGrid.St => (z.1,turnField z.2)) grid

#print axioms combine_runs
#print axioms combine_admitted
#print axioms same_grid_after_response
end APFOne.ResponseDependence
