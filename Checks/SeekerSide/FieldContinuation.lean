import GeometricService

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.FieldContinuation

/-- The action of a word, evaluated independently of whether its guards run. -/
def terminal {g h : Ctx} (w : Word Fr g h) : St g → St h :=
  match w with
  | .nil _ => id
  | .cons f rest => fun x => terminal rest (act f x)

private theorem reached {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (run : Executes step w x y) : terminal w x = y := by
  induction w with
  | nil => exact run
  | cons f rest ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
    exact ih tail

private theorem made_scaled (n : ℤ × ℤ) (w s : Bool) (p : V3) (F : JField) :
    madeF w p s (CornerScalar.field n F) = CornerScalar.field n (madeF w p s F) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,CornerScalar.field,CornerScalar.joint,CornerScalar.num,
      TwoWays.cmul,TwoWays.gainFirst,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

private theorem act_scaled {g h : Ctx} (n : ℤ × ℤ) (f : Fr g h) (x : St g) :
    act f (CornerScalar.state n x) = CornerScalar.state n (act f x) := by
  cases f with
  | marks a f => rfl
  | knockBoth g => exact Prod.ext (Prod.ext rfl (CornerScalar.turn n _)) rfl
  | grid b f =>
    cases f with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).1) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (CornerScalar.tick n _ _).2) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl (made_scaled n w s p _)) rfl
    | mkPair p s =>
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change onlyAtJ p p (gainPair s (CornerScalar.joint n _)) = _
      rw [CornerScalar.project,CornerScalar.localized]
      rfl

theorem terminal_scaled {g h : Ctx} (n : ℤ × ℤ) (w : Word Fr g h) (x : St g) :
    terminal w (CornerScalar.state n x) = CornerScalar.state n (terminal w x) := by
  induction w with
  | nil => rfl
  | cons f rest ih =>
    change terminal rest (act f _) = CornerScalar.state n (terminal rest (act f x))
    rw [act_scaled,ih]

private theorem scaled_run {g h : Ctx} (n : ℤ × ℤ) (nz : n ≠ (0,0)) (w : Word Fr g h)
    (x : St g) (yes : ∃ y, Executes step w x y) :
    Executes step w (CornerScalar.state n x) (CornerScalar.state n (terminal w x)) := by
  obtain ⟨z,run⟩ := (CornerScalar.word n nz w x).mpr yes
  rw [← terminal_scaled,reached w run]
  exact run

private theorem gain_ne_zero (i : Bool) : LoadedResult.scale i ≠ (0,0) := by
  cases i <;> decide +kernel

private theorem same_listed {g : Ctx} (n : ℤ × ℤ) (x : St g) :
    SignInputs.listed (CornerScalar.state n x) = SignInputs.listed x :=
  SignInputs.listed_of_books_and_marks rfl rfl

/-- On every successful native continuation the two routed first writes lead
to the same unscaled representative. The two actual endpoint fields are its
respective integer multiples. Books, mark memories, listed readings, complete
affordable continuations and the physical classes agree at those endpoints. -/
theorem routed_suffix (C : NNReal) (i j setting : Bool) {h : Ctx}
    (w : Word Fr gTwo h) {z : St h} (run : Executes step w (RouteService.cut i setting) z) :
    ∃ y z' : St h,
      Executes step w (LoadedResult.target setting) y ∧
      z = CornerScalar.state (LoadedResult.scale i) y ∧
      Executes step w (RouteService.cut j setting) z' ∧
      z' = CornerScalar.state (LoadedResult.scale j) y ∧
      z.1.1 = z'.1.1 ∧ z.2 = z'.2 ∧ SignInputs.listed z = SignInputs.listed z' ∧
      InClass C h z = InClass C h z' ∧
      APFB01.physicalClass (InClass C h) z = APFB01.physicalClass (InClass C h) z' := by
  let base := LoadedResult.target setting
  let y := terminal w base
  have possible := (CornerScalar.word (LoadedResult.scale i) (gain_ne_zero i) w base).mp ⟨z,run⟩
  obtain ⟨u,coreRun⟩ := possible
  have atCore : Executes step w base y := by
    change Executes step w base (terminal w base)
    rw [reached w coreRun]
    exact coreRun
  have zi : z = CornerScalar.state (LoadedResult.scale i) y :=
    (reached w run).symm.trans (terminal_scaled _ w base)
  refine ⟨y,CornerScalar.state (LoadedResult.scale j) y,atCore,zi,
    scaled_run _ (gain_ne_zero j) w base ⟨y,atCore⟩,rfl,?_⟩
  rw [zi]
  exact ⟨rfl,rfl,(same_listed _ y).trans (same_listed _ y).symm,
    (CornerScalar.profile C _ (gain_ne_zero i) y).trans (CornerScalar.profile C _ (gain_ne_zero j) y).symm,
    (CornerScalar.physical C _ (gain_ne_zero i) y).trans (CornerScalar.physical C _ (gain_ne_zero j) y).symm⟩

/-- The literal history from the one prepared start through the first writer. -/
def firstBoundary (i setting : Bool) : Word Fr gTwo gTwo :=
  (RouteService.preparation i setting).append (Word.single (writer site))

theorem actual_cut (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i setting : Bool) :
    Executes step (firstBoundary i setting) (RouteService.start GeometricService.source)
      (RouteService.cut i setting) := by
  have write := (RouteService.full_service C hc hr GeometricService.source
    GeometricService.reaches_original_joints i setting).2.1
  exact (executes_append step _ _ _ _).mpr
    ⟨_,(RouteService.prepare GeometricService.source i setting).2.2.2,_,write,rfl⟩

theorem from_first_write_iff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i setting : Bool)
    {h : Ctx} (w : Word Fr gTwo h) (z : St h) :
    Executes step ((firstBoundary i setting).append w) (RouteService.start GeometricService.source) z ↔
      Executes step w (RouteService.cut i setting) z := by
  rw [executes_append]
  have ran := actual_cut C hc hr i setting
  constructor
  · rintro ⟨u,pre,go⟩
    have eq : u = RouteService.cut i setting := (reached _ pre).symm.trans (reached _ ran)
    rw [← eq]
    exact go
  · exact fun yes => ⟨_,ran,yes⟩

theorem first_boundary_bill {h : Ctx} (i setting : Bool) (w : Word Fr gTwo h) :
    resource gTwo ⟨h,(firstBoundary i setting).append w⟩ =
      charge (Word.single (writer site)) ∪ charge w := by
  change charge (((RouteService.preparation i setting).append (Word.single (writer site))).append w) = _
  rw [charge_append,charge_append,RouteService.free,Finset.empty_union]

/-- The charge of any later native word, appended after the original full
service, is the old three-address set union the distinct addresses it retains. -/
theorem full_history_bill {h : Ctx} (i setting : Bool) (w : Word Fr gTwo h) :
    resource gTwo ⟨h,(RouteService.history i setting).append w⟩ =
      resource gTwo (pKeepTwo site).val ∪ charge w := by
  change charge ((RouteService.history i setting).append w) = _
  rw [charge_append]
  exact congrArg (fun a => a ∪ charge w) (RouteService.bill i setting)

/-- A finite decision tree can inspect an arbitrary predicate of the full
listed reading. A paid-word test follows the actual endpoint on success and
continues at the test input on failure. This grants a cost-free decision
oracle for failure, which includes ordinary tests using less information. -/
inductive Tree (A : Type) : Ctx → Type 1 where
  | leaf {g : Ctx} (a : A) : Tree A g
  | look {g : Ctx} (test : (Dist g → Bool) → Bool) (yes no : Tree A g) : Tree A g
  | attempt {g h : Ctx} (C : NNReal) (w : Word Fr g h) (yes : Tree A h) (no : Tree A g) : Tree A g

noncomputable def answer {A : Type} {g : Ctx} (t : Tree A g) (x : St g) : A :=
  match t with
  | .leaf a => a
  | .look test yes no => if test (SignInputs.listed x) then answer yes x else answer no x
  | .attempt C w yes no => by
    classical
    exact if InClass C _ x ⟨_,w⟩ then answer yes (terminal w x) else answer no x

theorem answer_scaled {A : Type} {g : Ctx} (t : Tree A g) (n : ℤ × ℤ) (nz : n ≠ (0,0))
    (x : St g) : answer t (CornerScalar.state n x) = answer t x := by
  induction t with
  | leaf => rfl
  | look test yes no hy hn => simp only [answer,same_listed,hy,hn]
  | attempt C w yes no hy hn =>
    have same : InClass C _ (CornerScalar.state n x) ⟨_,w⟩ = InClass C _ x ⟨_,w⟩ :=
      congrFun (CornerScalar.profile C n nz x) ⟨_,w⟩
    simp only [answer,terminal_scaled,hy,hn]
    split <;> split
    · rfl
    · rename_i left right
      exact (right (Eq.mp same left)).elim
    · rename_i left right
      exact (left (Eq.mpr same right)).elim
    · rfl

theorem tree_same {A : Type} (t : Tree A gTwo) (i j setting : Bool) :
    answer t (RouteService.cut i setting) = answer t (RouteService.cut j setting) :=
  (answer_scaled t _ (gain_ne_zero i) (LoadedResult.target setting)).trans
    (answer_scaled t _ (gain_ne_zero j) (LoadedResult.target setting)).symm

end APFOne.FieldContinuation
#print axioms APFOne.FieldContinuation.terminal_scaled
#print axioms APFOne.FieldContinuation.routed_suffix
#print axioms APFOne.FieldContinuation.from_first_write_iff
#print axioms APFOne.FieldContinuation.first_boundary_bill
#print axioms APFOne.FieldContinuation.full_history_bill
#print axioms APFOne.FieldContinuation.answer_scaled
#print axioms APFOne.FieldContinuation.tree_same
