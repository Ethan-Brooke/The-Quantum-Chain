import ReferenceJoin

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

/- Paper 1 Supplement v9.28 identifies states by paid continuations. Paper 5
Supplement v7.33 tests relative orientation at recombination, and Paper 37
Supplement v0.17 requires a named, physically supplied outcome. The parked
fp4_process_defender.py distinguishes a common merge from its prehistories.
FirstPairRecord.filter_entries and ScaledService previously identify the local
filter and sufficient full service. This checks its exact additive kernel at
the first native write and tests the supplied balanced field on both runs. -/
namespace APFOne.WriterBoundary

def addField (F R : JField) : JField := fun p q => TwoWays.jadd (F p q) (R p q)

def withReference (x : St gTwo) (R : JField) : St gTwo :=
  ((x.1.1,addField x.1.2 R),x.2)

/-- Exact guard, one original book update, point-supported surviving field,
and untouched raw mark state, for an arbitrary initial book and grid. -/
theorem writer_rule (p : V3) (x y : St gTwo) :
    step gTwo gTwo (writer p) x y ↔ gainPair false (x.1.2 p p) ≠ zeroJ ∧
      y = ((Function.update x.1.1 (pairKey p) true,onlyAtJ p p (gainPair false (x.1.2 p p))),x.2) :=
  Iff.rfl

theorem gain_add (s : Bool) (j k : TwoWays.Joint2) :
    gainPair s (TwoWays.jadd j k) = TwoWays.jadd (gainPair s j) (gainPair s k) := by
  cases s <;> rfl

private theorem right_zero_iff (a b : TwoWays.Joint2) : TwoWays.jadd a b = a ↔ b = zeroJ := by
  rcases a with ⟨⟨ar,ai,br,bi⟩,⟨cr,ci,dr,di⟩⟩
  rcases b with ⟨⟨er,ei,fr,fi⟩,⟨gr,gi,hr,hi⟩⟩
  simp [TwoWays.jadd,nadd,zeroJ,Num4.mk.injEq]

private theorem only_same (p : V3) (a b : TwoWays.Joint2) :
    onlyAtJ p p a = onlyAtJ p p b ↔ a = b := by
  constructor
  · intro h
    simpa only [onlyAtJ,true_and,if_true] using congrArg (fun F : JField => F p p) h
  · exact fun h => congrArg (onlyAtJ p p) h

theorem same_field_iff (p : V3) (F R : JField) :
    madePairF p false (addField F R) = madePairF p false F ↔ gainPair false (R p p) = zeroJ := by
  change onlyAtJ p p (gainPair false (TwoWays.jadd (F p p) (R p p))) =
    onlyAtJ p p (gainPair false (F p p)) ↔ _
  rw [only_same,gain_add,right_zero_iff]

theorem same_action_iff (p : V3) (x : St gTwo) (R : JField) :
    act (writer p) (withReference x R) = act (writer p) x ↔ gainPair false (R p p) = zeroJ := by
  constructor
  · exact fun h => (same_field_iff p x.1.2 R).mp (congrArg (fun z : St gTwo => z.1.2) h)
  · exact fun h => Prod.ext (Prod.ext rfl ((same_field_iff p x.1.2 R).mpr h)) rfl

/-- A native write that succeeds on the original field reaches precisely the
same raw state on the newly loaded field iff the local reference has zero
opposed projection. Remote support and complementary local components are
unrestricted. -/
theorem same_cut_iff (p : V3) (x y : St gTwo) (R : JField) (old : step gTwo gTwo (writer p) x y) :
    step gTwo gTwo (writer p) (withReference x R) y ↔ gainPair false (R p p) = zeroJ := by
  constructor
  · exact fun h => (same_action_iff p x R).mp (h.2.symm.trans old.2)
  · intro gone
    refine ⟨?_,old.2.trans ((same_action_iff p x R).mpr gone).symm⟩
    change gainPair false (TwoWays.jadd (x.1.2 p p) (R p p)) ≠ zeroJ
    rw [gain_add,(right_zero_iff _ _).mpr gone]
    exact old.1

/-- The actual local components of a reference invisible at the write. -/
theorem discarded_iff (p : V3) (R : JField) :
    gainPair false (R p p) = zeroJ ↔ (R p p).1.y = 0 ∧ (R p p).1.z = 0 ∧
      (R p p).2.r = 0 ∧ (R p p).2.x = 0 := by
  simp [gainPair,zeroJ,Num4.mk.injEq,and_assoc]

theorem off_site (p : V3) (x y : St gTwo) (R : JField) (away : R p p = zeroJ)
    (old : step gTwo gTwo (writer p) x y) : step gTwo gTwo (writer p) (withReference x R) y :=
  (same_cut_iff p x y R old).mpr (by rw [away]; rfl)

def arrival (r a : Bool) := RouteService.arrival GeometricService.source r a

theorem routed_gain (r a : Bool) :
    gainPair false ((arrival r a).1.2 site site) = CornerScalar.joint (LoadedResult.scale r) TwoWays.singlet := by
  change gainPair false (TwoRoutes.flight r GeometricService.source site site) = _
  rw [GeometricService.reaches_original_joints r]
  exact LoadedResult.independent_gain r

/-- Full task at the original raw cut and named finish, for the original
writer/keeper word, with the complete distinction supports and address set. -/
def ServesAt (C : NNReal) (hr : Respects C) (x cut : St gTwo) : Prop :=
  let server := FirstPairRecord.fullProtocol site
  let y := ServingMotion.finish cut
  server.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
  step gTwo gTwo (writer site) x cut ∧ Executes step server.val.2 x y ∧ InClass C gTwo x server.val ∧
  server ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
  (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
  (∀ D : Dist gTwo, supportOf gTwo server D = supportOf gTwo (pKeepTwo site) D) ∧
  resource gTwo server.val = resource gTwo (pKeepTwo site).val ∧ calibration gTwo (resource gTwo server.val) = 3

private theorem serves_scaled (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (F : JField)
    (marks : APFMark.Words.St APFMark.Inside.twoModulators) (k : ℤ × ℤ) (hk : k ≠ (0,0))
    (sample : gainPair false (F site site) = CornerScalar.joint k TwoWays.singlet) :
    ServesAt C hr (ScaledService.fromField F marks)
      (CornerScalar.state k (FirstPairRecord.target site marks)) := by
  obtain ⟨_,word,write,_,_,_,_,member,go,admit,task,support,bill,price⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site F k hk sample marks
  exact ⟨word,write,go,admit,member,task,support,bill,price⟩

theorem discarded_reference_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool)
    (R : JField) (gone : gainPair false (R site site) = zeroJ) :
    ServesAt C hr (withReference (arrival r a) R) (RouteService.cut r a) := by
  apply serves_scaled C hc hr (addField (arrival r a).1.2 R) (LoadedResult.ctrl a).2 (LoadedResult.scale r)
  · cases r <;> decide +kernel
  · change gainPair false (TwoWays.jadd _ _) = _
    rw [gain_add,(right_zero_iff _ _).mpr gone,routed_gain]

/-- Starting earlier with any loaded field, the actual free native setting
and three-tick preparation need only reproduce the four projected numbers
at this trial. The whole program reaches the literal old finish and bill. -/
theorem loaded_history (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool) (F : JField)
    (sample : gainPair false (TwoRoutes.flight r F site site) =
      gainPair false ((arrival r a).1.2 site site)) :
    ServesAt C hr (RouteService.arrival F r a) (RouteService.cut r a) ∧
    Executes step (RouteService.history r a) (RouteService.start F) (ServingMotion.finish (RouteService.cut r a)) ∧
    InClass C gTwo (RouteService.start F) ⟨gTwo,RouteService.history r a⟩ ∧
    resource gTwo ⟨gTwo,RouteService.history r a⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,RouteService.history r a⟩) = 3 := by
  have nz : LoadedResult.scale r ≠ (0,0) := by cases r <;> decide +kernel
  have service := serves_scaled C hc hr (TwoRoutes.flight r F) (LoadedResult.ctrl a).2 _ nz
    (sample.trans (routed_gain r a))
  have prep := (RouteService.prepare F r a).2.2.2
  have go := (executes_append step _ _ _ _).mpr ⟨_,prep,service.2.2.1⟩
  have bill := RouteService.bill r a
  exact ⟨service,go,⟨⟨_,go⟩,bill ▸ (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩,
    bill,bill ▸ ServingMotion.exact_bill site⟩

/-- Place the previously proposed independent reference on the named site
before the writer. A physical source delivering this field is a separate
requirement. -/
def placed := onlyAtJ site site ReferenceJoin.reference

theorem placed_gain (r a : Bool) :
    gainPair false ((withReference (arrival r a) placed).1.2 site site) = ReferenceJoin.sumAt r a := by
  change gainPair false (TwoWays.jadd ((arrival r a).1.2 site site) (placed site site)) = _
  rw [gain_add,routed_gain]
  cases r <;> cases a <;> rfl

theorem placed_runs_iff (r a : Bool) :
    runs (writer site) (withReference (arrival r a) placed) ↔ r = true := by
  change gainPair false _ ≠ zeroJ ↔ _
  rw [placed_gain]
  cases r <;> cases a <;> decide +kernel

theorem placed_rejects_reference (C : NNReal) (a : Bool) :
    ¬ InClass C gTwo (withReference (arrival false a) placed) (FirstPairRecord.fullProtocol site).val := by
  rintro ⟨⟨_,_,⟨yes,_⟩,_⟩,_⟩
  exact Bool.false_ne_true ((placed_runs_iff false a).mp yes)

theorem placed_serves_relative (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a : Bool) :
    ServesAt C hr (withReference (arrival true a) placed)
      (CornerScalar.state (-2,0) (LoadedResult.target a)) := by
  apply serves_scaled C hc hr (addField (arrival true a).1.2 placed) (LoadedResult.ctrl a).2 (-2,0)
  · decide
  · exact (placed_gain true a).trans (ReferenceJoin.sums a).2

end APFOne.WriterBoundary
#print axioms APFOne.WriterBoundary.writer_rule
#print axioms APFOne.WriterBoundary.same_cut_iff
#print axioms APFOne.WriterBoundary.discarded_iff
#print axioms APFOne.WriterBoundary.discarded_reference_service
#print axioms APFOne.WriterBoundary.loaded_history
#print axioms APFOne.WriterBoundary.placed_runs_iff
#print axioms APFOne.WriterBoundary.placed_rejects_reference
#print axioms APFOne.WriterBoundary.placed_serves_relative
