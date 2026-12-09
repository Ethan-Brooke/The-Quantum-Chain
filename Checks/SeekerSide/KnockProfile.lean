import Recurrence

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside LawsOfForm APFOne.TurnWriter

namespace APFOne.KnockProfile

/-- Advance only the grid phase, holding the original books and all marks fixed. -/
def gridTurn {g : Ctx} (x : St g) : St g := ((x.1.1,turnField x.1.2),x.2)

private theorem tick (k : Fin 3) (F : JField) :
    turnField (tickFirst k F) = tickFirst k (turnField F) ∧
    turnField (tickSecond k F) = tickSecond k (turnField F) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,tickFirst,tickSecond,
      swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

private theorem equivariant {g h : Ctx} (f : Fr g h) (x : St g) :
    (runs f (gridTurn x) ↔ runs f x) ∧ act f (gridTurn x) = gridTurn (act f x) := by
  cases f with
  | marks a f => cases f <;> exact ⟨Iff.rfl,rfl⟩
  | knockBoth a => exact ⟨Iff.rfl,rfl⟩
  | grid b f =>
    refine ⟨every_grid_fragment_runs_after_the_turn_exactly_where_it_ran_before f x.1,?_⟩
    cases f with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (tick _ _).1.symm) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (tick _ _).2.symm) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl ((the_turn_commutes_with_every_making_of_the_grid).1 w p s _).symm) rfl
    | mkPair p s => exact Prod.ext (Prod.ext rfl ((the_turn_commutes_with_every_making_of_the_grid).2 p s _).symm) rfl

private theorem follows_grid_turn {g h : Ctx} (w : Word Fr g h) (x : St g) :
    (∃ z, Executes step w (gridTurn x) z) ↔ ∃ y, Executes step w x y := by
  induction w with
  | nil => exact ⟨fun _ => ⟨x,rfl⟩,fun _ => ⟨gridTurn x,rfl⟩⟩
  | cons f u ih =>
    have a := equivariant f x
    constructor
    · rintro ⟨z,m,⟨hg,rfl⟩,tail⟩
      rw [a.2] at tail
      obtain ⟨y,hy⟩ := (ih (act f x)).mp ⟨z,tail⟩
      exact ⟨y,act f x,⟨a.1.mp hg,rfl⟩,hy⟩
    · rintro ⟨y,m,⟨hg,rfl⟩,tail⟩
      obtain ⟨z,hz⟩ := (ih (act f x)).mpr ⟨y,tail⟩
      rw [← a.2] at hz
      exact ⟨z,act f (gridTurn x),⟨a.1.mpr hg,rfl⟩,hz⟩

theorem grid_turn_profile (C : NNReal) {g : Ctx} (x : St g) :
    InClass C g (gridTurn x) = InClass C g x := by
  funext w
  exact propext (and_congr_left fun _ => follows_grid_turn w.2 x)

private theorem strip_grid_turns (C : NNReal) (n : Nat) (x : St gTwo)
    (marks : APFMark.Words.St gTwo.2) :
    InClass C gTwo (((orbit n x).1,marks) : St gTwo) = InClass C gTwo (x.1,marks) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    exact (ih (act knock x)).trans (grid_turn_profile C ((x.1,marks) : St gTwo))

/-- Two phases have precisely the same complete physical profile iff every cell reads alike. -/
theorem phase_profile_iff_cells (C : NNReal) (x : St gTwo) (n m : Nat) :
    InClass C gTwo (orbit n x) = InClass C gTwo (orbit m x) ↔
      (∀ i, value ((orbit n x).2.1 i) = value ((orbit m x).2.1 i)) ∧
      (∀ j, value ((orbit n x).2.2 j) = value ((orbit m x).2.2 j)) := by
  refine ⟨ReturnTest.same_profile_reads_all_cells C _ _,?_⟩
  rintro ⟨a,b⟩
  have e := ReturnTest.agree_gives_same_profile C ((x.1,(orbit n x).2) : St gTwo)
    ((x.1,(orbit m x).2) : St gTwo) ⟨rfl,a,b⟩
  exact (strip_grid_turns C n x _).trans (e.trans (strip_grid_turns C m x _).symm)

#print axioms grid_turn_profile
#print axioms phase_profile_iff_cells

private theorem own_step (x : St gTwo) (i : Fin (twoModulators.dims.1+1)) :
    (act knock x).2.1 i = x.2.1 i := by
  fin_cases i <;> rfl

private theorem own_after (x : St gTwo) (n : Nat) (i : Fin (twoModulators.dims.1+1)) :
    (orbit n x).2.1 i = x.2.1 i := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (ih (act knock x)).trans (own_step x i)

private theorem part_values (u v : APFMark.Inside.St modulator) :
    readsCell u = readsCell v ↔ ∀ j, value (u.2 j) = value (v.2 j) := by
  constructor
  · intro h
    exact Fin.cases (congrArg Prod.fst h) (fun k => congrArg (fun r : APFPaper5.K1.SideAndRing.St => r.2 k) h)
  · intro h
    exact Prod.ext (h 0) (funext (fun k => h k.succ))

private theorem off_iff_rings (u v : APFMark.Inside.St twoModulators) :
    (∀ j, value (u.2 j) = value (v.2 j)) ↔
      readsCell (firstOf u) = readsCell (firstOf v) ∧
      readsCell (secondOf u) = readsCell (secondOf v) := by
  rw [part_values,part_values]
  constructor
  · intro h
    exact ⟨fun j => h _, fun j => h _⟩
  · rintro ⟨a,b⟩
    change ∀ j : Fin (9+9), value (u.2 j) = value (v.2 j)
    intro j
    induction j using Fin.addCases with
    | left i => exact a i
    | right i => simpa [secondOf,Fin.natAdd,Nat.add_comm] using b i

/-- The full quotient on the actual coupled orbit is exactly the pair of original ring readings. -/
theorem phase_physical_iff_rings (C : NNReal) (x : St gTwo) (n m : Nat) :
    APFB01.physicalClass (InClass C gTwo) (orbit n x) =
      APFB01.physicalClass (InClass C gTwo) (orbit m x) ↔
    readsCell (firstOf (orbit n x).2) = readsCell (firstOf (orbit m x).2) ∧
    readsCell (secondOf (orbit n x).2) = readsCell (secondOf (orbit m x).2) := by
  rw [← off_iff_rings]
  constructor
  · intro e
    have h := congrArg (Quot.lift (InClass C gTwo) (fun _ _ k => k)) e
    exact ((phase_profile_iff_cells C x n m).mp h).2
  · intro e
    apply Quot.sound
    exact (phase_profile_iff_cells C x n m).mpr
      ⟨fun i => congrArg value ((own_after x n i).trans (own_after x m i).symm),e⟩

#print axioms phase_physical_iff_rings
end APFOne.KnockProfile
