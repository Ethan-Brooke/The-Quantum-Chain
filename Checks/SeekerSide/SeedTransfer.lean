import SeedParity

set_option autoImplicit false
set_option maxRecDepth 12000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.SignSchedule
open APFOne.TicksBeforePair (site)

namespace APFOne.SeedTransfer

noncomputable def prepared (f : JField) : St gTwo := ((fun _ => false,f),(occTwo site).2)

private theorem unique {g h : Ctx} (w : Word Fr g h) {x : St g} {y z : St h}
    (left : Executes step w x y) (right : Executes step w x z) : y = z := by
  induction w with
  | nil => exact left.symm.trans right
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,left⟩ := left
    obtain ⟨_,⟨_,rfl⟩,right⟩ := right
    exact ih left right

private theorem writer_action (f g : JField) (same : f site site = g site site) :
    act (writer site) (prepared f) = act (writer site) (prepared g) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact congrArg (fun v => onlyAtJ site site (gainPair false v)) same
  · rfl

private theorem tail (f g : JField) (same : f site site = g site site) (y : St gTwo) :
    Executes step (writeServe site) (prepared f) y ↔ Executes step (writeServe site) (prepared g) y := by
  have enabled : runs (writer site) (prepared f) ↔ runs (writer site) (prepared g) := by
    change (gainPair false (f site site) ≠ zeroJ) ↔ (gainPair false (g site site) ≠ zeroJ)
    rw [same]
  have action := writer_action f g same
  constructor
  · rintro ⟨_,⟨hg,rfl⟩,finish⟩
    exact ⟨_,⟨enabled.mp hg,rfl⟩,action ▸ finish⟩
  · rintro ⟨_,⟨hg,rfl⟩,finish⟩
    exact ⟨_,⟨enabled.mpr hg,rfl⟩,action.symm ▸ finish⟩

private theorem cut {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat} (h : GridTicks w n m)
    (f : JField) (y : St gTwo) :
    Executes step (run w) (prepared f) y ↔
    Executes step (writeServe site) (prepared (secondN m 0 (firstN n 0 f))) y := by
  have reach : Executes step (liftGrid twoModulators w) (prepared f) (prepared (secondN m 0 (firstN n 0 f))) :=
    (a_grid_word_runs_in_the_one_world_exactly_as_alone twoModulators w _ _ _).mpr ⟨grid_execution h _ _,rfl⟩
  rw [run,executes_append]
  constructor
  · rintro ⟨z,before,afterward⟩
    exact unique (liftGrid twoModulators w) before reach ▸ afterward
  · intro afterward
    exact ⟨_,reach,afterward⟩

theorem same_outcomes {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat} (h : GridTicks w n m)
    (f g : JField) (same : SeedParity.sample n m f = SeedParity.sample n m g) (y : St gTwo) :
    Executes step (run w) (prepared f) y ↔ Executes step (run w) (prepared g) y :=
  (cut h f y).trans ((tail _ _ same y).trans (cut h g y).symm)

private theorem same_admission (C : NNReal) (w : Word TiedGrid.Fr (0,0) (0,0)) (x z : St gTwo)
    (same : ∀ y, Executes step (run w) x y ↔ Executes step (run w) z y) :
    InClass C gTwo x ⟨gTwo,run w⟩ ↔ InClass C gTwo z ⟨gTwo,run w⟩ := by
  constructor
  · rintro ⟨⟨y,ran⟩,cap⟩
    exact ⟨⟨y,(same y).mp ran⟩,cap⟩
  · rintro ⟨⟨y,ran⟩,cap⟩
    exact ⟨⟨y,(same y).mpr ran⟩,cap⟩

/-- Any fixed tick prefix that distinguishes the remote signs by full-word
admission on the locally seeded inputs preserves every complete raw outcome
and both admissions under removal of the seed. There is no length bound. -/
theorem selection_survives_removal {w : Word TiedGrid.Fr (0,0) (0,0)} {n m : Nat}
    (h : GridTicks w n m) (C : NNReal)
    (sensitive : ¬ (InClass C gTwo (JointTicks.start true) ⟨gTwo,run w⟩ ↔
                     InClass C gTwo (JointTicks.start false) ⟨gTwo,run w⟩)) :
    (n : ℤ) % 2 ≠ 0 ∧
    (∀ b y, Executes step (run w) (JointTicks.start b) y ↔
      Executes step (run w) (RemotePreparation.start b) y) ∧
    (∀ b, InClass C gTwo (JointTicks.start b) ⟨gTwo,run w⟩ ↔
      InClass C gTwo (RemotePreparation.start b) ⟨gTwo,run w⟩) ∧
    resource gTwo ⟨gTwo,run w⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,run w⟩) = 3 := by
  have odd : (n : ℤ) % 2 ≠ 0 := by
    intro even
    exact sensitive (same_admission C w _ _ (same_outcomes h _ _ (SeedParity.even_signs_agree n m even true false)))
  have same (b : Bool) (y : St gTwo) : Executes step (run w) (JointTicks.start b) y ↔
      Executes step (run w) (RemotePreparation.start b) y :=
    same_outcomes h _ _ (SeedParity.odd_seed_removal n m odd b) y
  exact ⟨odd,same,fun b => same_admission C w _ _ (same b),bill h,bill h ▸ ServingMotion.exact_bill site⟩

#print axioms same_outcomes
#print axioms selection_survives_removal

end APFOne.SeedTransfer
