import TwoRoutes
import RouteSettings

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.RouteService

/-- The same empty-book grid and the same raw mark memory for every run. -/
def start (F : JField) : St gTwo := LoadedInlet.blank RouteSettings.seed F

def tuned (F : JField) (j : Bool) : St gTwo :=
  LoadedInlet.blank (LoadedResult.ctrl j).2 F

def arrival (F : JField) (i j : Bool) : St gTwo :=
  LoadedInlet.blank (LoadedResult.ctrl j).2 (TwoRoutes.flight i F)

/-- Only the two local incident joints, sampled after their respective native flights. -/
def Lands (F : JField) : Prop := ∀ i, TwoRoutes.flight i F site site =
  LoadedInlet.fly (LoadedResult.sourceField i) site site

def cut (i j : Bool) : St gTwo :=
  CornerScalar.state (LoadedResult.scale i) (LoadedResult.target j)

/-- Choose the mark wire first, then the three-tick route, before any grid record. -/
def preparation (i j : Bool) : Word Fr gTwo gTwo :=
  (RouteSettings.setting j).append (TwoRoutes.route i)

def history (i j : Bool) : Word Fr gTwo gTwo :=
  (preparation i j).append (FirstPairRecord.fullProtocol site).val.2

noncomputable def score (i : Bool) : ℝ := if i then 1/2 else 1

/-- The incident fraction follows the chosen grid route. The modulators'
equal-sum answer follows the chosen mark setting. -/
theorem scores (F : JField) (lands : Lands F) (i j : Bool) :
    IndependentInlet.fraction ((arrival F i j).1.2 site site) = score i ∧
    NativePreparation.equalSum (NativePreparation.original (arrival F i j)) = score j := by
  constructor
  · change IndependentInlet.fraction (TwoRoutes.flight i F site site) = score i
    rw [lands i]
    apply (IndependentInlet.local_response (LoadedResult.ctrl i)).trans
    cases i <;> first | exact NativePreparation.native_responses.1 | exact NativePreparation.native_responses.2
  · change NativePreparation.equalSum (NativePreparation.original (LoadedResult.ctrl j)) = score j
    cases j <;> first | exact NativePreparation.native_responses.1 | exact NativePreparation.native_responses.2

theorem scores_agree_iff (F : JField) (lands : Lands F) (i j : Bool) :
    IndependentInlet.fraction ((arrival F i j).1.2 site site) =
      NativePreparation.equalSum (NativePreparation.original (arrival F i j)) ↔ i = j := by
  rw [(scores F lands i j).1,(scores F lands i j).2]
  cases i <;> cases j <;> norm_num [score]

theorem empty_at_setting (F : JField) (empty : F site site = zeroJ) (j : Bool) :
    (start F).1.2 site site = zeroJ ∧ (tuned F j).1.2 site site = zeroJ := ⟨empty,empty⟩

theorem free (i j : Bool) : charge (preparation i j) = ∅ := by
  unfold preparation
  rw [charge_append,RouteSettings.free,TwoRoutes.free,Finset.empty_union]

theorem prepare (F : JField) (i j : Bool) :
    (∀ r, (start F).1.1 r = false ∧ (tuned F j).1.1 r = false ∧ (arrival F i j).1.1 r = false) ∧
    Executes step (RouteSettings.setting j) (start F) (tuned F j) ∧
    Executes step (TwoRoutes.route i) (tuned F j) (arrival F i j) ∧
    Executes step (preparation i j) (start F) (arrival F i j) := by
  have set := RouteSettings.run j (start F).1
  have fly := TwoRoutes.run_from i (LoadedResult.ctrl j).2 F
  exact ⟨fun _ => ⟨rfl,rfl,rfl⟩,set,fly,(executes_append step _ _ _ _).mpr ⟨tuned F j,set,fly⟩⟩

theorem admitted_preparation (C : NNReal) (F : JField) (i j : Bool) :
    InClass C gTwo (start F) ⟨gTwo,preparation i j⟩ := by
  refine ⟨⟨_,(prepare F i j).2.2.2⟩,?_⟩
  change calibration gTwo (charge (preparation i j)) ≤ _
  rw [free]
  simp [calibration]

theorem bill (i j : Bool) :
    resource gTwo ⟨gTwo,history i j⟩ = resource gTwo (pKeepTwo site).val := by
  change charge ((preparation i j).append (writeServe site)) = _
  rw [charge_append,free,Finset.empty_union]
  exact bill_at_every_phase 0 site

/-- Both diagonal runs and both crossed runs have the literal writer and
the named finish class, and serve every member of the original carried task.
The grid-then-marks serving suffix is the same protocol in each history. -/
theorem full_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (F : JField) (lands : Lands F) (i j : Bool) :
    let w := FirstPairRecord.fullProtocol site
    let y := ServingMotion.finish (cut i j)
    w.val.2 = Word.cons (writer site) (pKeepTwo site).val.2 ∧
    step gTwo gTwo (writer site) (arrival F i j) (cut i j) ∧
    (cut i j).1.1 (pairKey site) = true ∧
    APFB01.physicalClass (InClass C gTwo) (cut i j) =
      APFB01.physicalClass (InClass C gTwo) (LoadedResult.target j) ∧
    APFB01.physicalClass (InClass C gTwo) y =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (LoadedResult.target j)) ∧
    Executes step w.val.2 (arrival F i j) y ∧ InClass C gTwo (arrival F i j) w.val ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    (∀ D : Dist gTwo, supportOf gTwo w D = supportOf gTwo (pKeepTwo site) D) ∧
    w ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step (history i j) (start F) y ∧ InClass C gTwo (start F) ⟨gTwo,history i j⟩ ∧
    resource gTwo ⟨gTwo,history i j⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,history i j⟩) = 3 := by
  dsimp only
  have nz : LoadedResult.scale i ≠ (0,0) := by cases i <;> decide +kernel
  have gain : gainPair false (TwoRoutes.flight i F site site) =
      CornerScalar.joint (LoadedResult.scale i) TwoWays.singlet := by
    rw [lands i]; exact LoadedResult.independent_gain i
  obtain ⟨_,word,written,paid,_,cutClass,finishClass,member,server,admit,task,support,_,_⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site (TwoRoutes.flight i F)
      (LoadedResult.scale i) nz gain (LoadedResult.ctrl j).2
  have ran : Executes step (history i j) (start F) (ServingMotion.finish (cut i j)) :=
    (executes_append step _ _ _ _).mpr ⟨arrival F i j,(prepare F i j).2.2.2,server⟩
  exact ⟨word,written,paid,cutClass,finishClass,server,admit,task,support,member,ran,
    ⟨⟨_,ran⟩,bill i j ▸ (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩,
    bill i j,bill i j ▸ ServingMotion.exact_bill site⟩

/-- The first write registers the same book and original distinctions on all
four histories, including the two different pre-write fractions. -/
theorem same_first_registered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (F : JField) (lands : Lands F) (i j k m : Bool) :
    (cut i j).1.1 = (cut k m).1.1 ∧ ∀ d : Dist gTwo, d.val (cut i j) = d.val (cut k m) := by
  have marks : RelativeRead.reported (arrival F i j) = RelativeRead.reported (arrival F k m) := by
    cases j <;> cases m <;> rfl
  obtain ⟨_,_,_,books,_,dist⟩ := LoadedRecordBill.same_first_registered site
    (show (arrival F i j).1.1 = (arrival F k m).1.1 from rfl) marks rfl
    (full_service C hc hr F lands i j).2.1 (full_service C hc hr F lands k m).2.1
  exact ⟨books,dist⟩

/-- Grid fragments are true, mark fragments are false. The distinction between
these two kinds is all the protocol grammar proof needs. -/
private def gridTag {g h : Ctx} : Fr g h → Bool
  | .grid .. => true
  | .marks .. => false
  | .knockBoth .. => false

private def tags {g h : Ctx} : Word Fr g h → List Bool
  | .nil _ => []
  | .cons f w => gridTag f :: tags w

private theorem tags_append {g h k : Ctx} (v : Word Fr g h) (w : Word Fr h k) :
    tags (v.append w) = tags v ++ tags w := by
  induction v with
  | nil => rfl
  | cons f v ih => simp [Word.append,tags,ih]

private theorem grid_trace {a c : GCtx} (b : MCtx) (w : Word TiedGrid.Fr a c) :
    ∃ n : Nat, tags (liftGrid b w) = List.replicate n true := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons f w ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by simp [liftGrid,tags,gridTag,hn,List.replicate_succ]⟩

private theorem marks_trace {b d : MCtx} (a : GCtx) (w : Word APFMark.Words.Fr b d) :
    ∃ n : Nat, tags (liftMarks a w) = List.replicate n false := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons f w ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,by simp [liftMarks,tags,gridTag,hn,List.replicate_succ]⟩

private theorem ordered {g : Ctx} (w : WordFrom Fr g) (h : w ∈ protocols g) :
    ∃ n m : Nat, tags w.2 = List.replicate n true ++ List.replicate m false := by
  obtain ⟨p,_,q,_,rfl⟩ := h
  obtain ⟨n,hn⟩ := grid_trace g.2 p.2
  obtain ⟨m,hm⟩ := marks_trace p.1 q.2
  refine ⟨n,m,?_⟩
  change tags ((liftGrid _ p.2).append (liftMarks _ q.2)) = _
  rw [tags_append,hn,hm]

/-- The actual historical word puts the mark setting before the flight.
Its unchanged suffix is an original registered joint, while the full history
does not belong to the installed grid-then-marks protocol grammar. -/
theorem history_outside_protocols (i j : Bool) : (⟨gTwo,history i j⟩ : WordFrom Fr gTwo) ∉ protocols gTwo := by
  intro mem
  obtain ⟨n,m,h⟩ := ordered _ mem
  have shape : ∃ t, tags (history i j) = false :: true :: t := by
    cases i <;> cases j <;> exact ⟨_,rfl⟩
  obtain ⟨t,ht⟩ := shape
  change tags (history i j) = _ at h
  rw [ht] at h
  cases n with
  | succ n => simp [List.replicate_succ] at h
  | zero =>
    cases m with
    | zero => simp at h
    | succ m => cases m <;> simp [List.replicate_succ] at h

/-- The separated row and column in TwoRoutes meet the exact same local assumptions. -/
theorem two_routes_land : Lands TwoRoutes.common := by
  intro i
  rw [TwoRoutes.out_eq,TwoRoutes.arrival]

end APFOne.RouteService
#print axioms APFOne.RouteService.two_routes_land
#print axioms APFOne.RouteService.empty_at_setting
#print axioms APFOne.RouteService.free
#print axioms APFOne.RouteService.scores
#print axioms APFOne.RouteService.scores_agree_iff
#print axioms APFOne.RouteService.prepare
#print axioms APFOne.RouteService.admitted_preparation
#print axioms APFOne.RouteService.bill
#print axioms APFOne.RouteService.full_service
#print axioms APFOne.RouteService.same_first_registered
#print axioms APFOne.RouteService.history_outside_protocols
