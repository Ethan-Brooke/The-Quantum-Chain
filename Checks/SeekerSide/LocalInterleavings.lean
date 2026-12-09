import JointObservation

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFOne.TurnWriter APFOne.OccupiedFlight

namespace APFOne.LocalInterleavings

/- Consulted Paper 1 Supplement v9.28 on whole retained resources, Paper 5
v7.33 on occupied recombination and synchronized composites, and Paper 37
v0.17 on a named admitted readout. The parked fp4_process_defender.py tests
the response to a common merge. PortExchange.LocalSchedule projects a list
of loops to the receiver; JointObservation compares the isolated B01 classes.
This checks arbitrary intermediate contexts and both complete owner bills. -/

abbrev Frame := Ctx × Ctx
abbrev State (g : Frame) := St g.1 × St g.2
abbrev both : Frame := (gTwo,gTwo)

/-- A fragment from one installed owner. The passive owner's complete state
and context stay fixed. This syntax specifies the independent class only. -/
inductive Move : Frame → Frame → Type where
  | left {g h : Ctx} (k : Ctx) (f : Fr g h) : Move (g,k) (h,k)
  | right {g h : Ctx} (k : Ctx) (f : Fr g h) : Move (k,g) (k,h)

def localStep : (g h : Frame) → Move g h → State g → State h → Prop
  | _, _, .left _ f, x, y => step _ _ f x.1 y.1 ∧ y.2 = x.2
  | _, _, .right _ f, x, y => y.1 = x.1 ∧ step _ _ f x.2 y.2

def leftWord : {g h : Frame} → Word Move g h → Word Fr g.1 h.1
  | _, _, .nil _ => .nil _
  | _, _, .cons (@Move.left _ dst k f) tail => .cons f (@leftWord (dst,k) _ tail)
  | _, _, .cons (@Move.right _ dst k _) tail => @leftWord (k,dst) _ tail

def rightWord : {g h : Frame} → Word Move g h → Word Fr g.2 h.2
  | _, _, .nil _ => .nil _
  | _, _, .cons (@Move.left _ dst k _) tail => @rightWord (dst,k) _ tail
  | _, _, .cons (@Move.right _ dst k f) tail => .cons f (@rightWord (k,dst) _ tail)

/-- Exact endpoint factorization; every ordering of the native moves is
allowed, including context changes on either owner between successive steps. -/
theorem factor {g h : Frame} (w : Word Move g h) (x : State g) (y : State h) :
    Executes localStep w x y ↔
      Executes step (leftWord w) x.1 y.1 ∧ Executes step (rightWord w) x.2 y.2 := by
  induction w with
  | nil => exact Prod.ext_iff
  | cons f tail ih =>
    cases f with
    | left k f =>
      constructor
      · rintro ⟨m,⟨one,same⟩,rest⟩
        obtain ⟨l,r⟩ := (ih m y).mp rest
        exact ⟨⟨_,one,l⟩,same ▸ r⟩
      · rintro ⟨⟨u,one,l⟩,r⟩
        exact ⟨(u,x.2),⟨one,rfl⟩,(ih _ _).mpr ⟨l,r⟩⟩
    | right k f =>
      constructor
      · rintro ⟨m,⟨same,one⟩,rest⟩
        obtain ⟨l,r⟩ := (ih m y).mp rest
        exact ⟨same ▸ l,_,one,r⟩
      · rintro ⟨l,⟨u,one,r⟩⟩
        exact ⟨(x.1,u),⟨rfl,one⟩,(ih _ _).mpr ⟨l,r⟩⟩

abbrev Gains := (ℤ × ℤ) × (ℤ × ℤ)
def Nonzero (n : Gains) : Prop := n.1 ≠ (0,0) ∧ n.2 ≠ (0,0)
def scaled {g : Frame} (n : Gains) (x : State g) : State g :=
  (CornerScalar.state n.1 x.1,CornerScalar.state n.2 x.2)

def Related (n m : Gains) {g : Frame} (x y : State g) : Prop :=
  ∃ base : State g, x = scaled n base ∧ y = scaled m base

private theorem reached {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (go : Executes step w x y) : FieldContinuation.terminal w x = y := by
  induction w with
  | nil => exact go
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    exact ih rest

private theorem independent_gain {g h : Ctx} (w : Word Fr g h) (base : St g) (n m : ℤ × ℤ)
    (hn : n ≠ (0,0)) (hm : m ≠ (0,0)) {y : St h} (go : Executes step w (CornerScalar.state n base) y) :
    y = CornerScalar.state n (FieldContinuation.terminal w base) ∧
    Executes step w (CornerScalar.state m base) (CornerScalar.state m (FieldContinuation.terminal w base)) := by
  have yval := (reached w go).symm.trans (FieldContinuation.terminal_scaled n w base)
  obtain ⟨v,rv⟩ := (CornerScalar.word m hm w base).mpr ((CornerScalar.word n hn w base).mp ⟨y,go⟩)
  refine ⟨yval,?_⟩
  rw [← FieldContinuation.terminal_scaled,reached w rv]
  exact rv

/-- Any local interleaving transports any pair of independent nonzero
owner gains to its two exact endpoints, without dividing one by the other. -/
theorem replay {g h : Frame} (w : Word Move g h) (n m : Gains) (hn : Nonzero n) (hm : Nonzero m)
    {x y : State g} {u : State h} (eq : Related n m x y) (go : Executes localStep w x u) :
    ∃ v, Executes localStep w y v ∧ Related n m u v := by
  obtain ⟨z,rfl,rfl⟩ := eq
  obtain ⟨l,r⟩ := (factor w _ _).mp go
  obtain ⟨leq,lgo⟩ := independent_gain (leftWord w) z.1 n.1 m.1 hn.1 hm.1 l
  obtain ⟨req,rgo⟩ := independent_gain (rightWord w) z.2 n.2 m.2 hn.2 hm.2 r
  let base : State h := (FieldContinuation.terminal (leftWord w) z.1,
    FieldContinuation.terminal (rightWord w) z.2)
  exact ⟨scaled m base,(factor w _ _).mpr ⟨lgo,rgo⟩,base,Prod.ext leq req,rfl⟩

/-- At a pair of scale-matched endpoints every installed listed test and
every affordable native continuation profile agree separately on each owner. -/
theorem endpoint_views {g : Frame} (n m : Gains) (hn : Nonzero n) (hm : Nonzero m)
    {x y : State g} (same : Related n m x y) (c d : NNReal) :
    SignInputs.listed x.1 = SignInputs.listed y.1 ∧ SignInputs.listed x.2 = SignInputs.listed y.2 ∧
    InClass c g.1 x.1 = InClass c g.1 y.1 ∧ InClass d g.2 x.2 = InClass d g.2 y.2 := by
  obtain ⟨z,rfl,rfl⟩ := same
  exact ⟨SignInputs.listed_of_books_and_marks rfl rfl,SignInputs.listed_of_books_and_marks rfl rfl,
    (CornerScalar.profile c _ hn.1 z.1).trans (CornerScalar.profile c _ hm.1 z.1).symm,
    (CornerScalar.profile d _ hn.2 z.2).trans (CornerScalar.profile d _ hm.2 z.2).symm⟩

theorem native_move_matches {g h : Frame} (f : Move g h) (n m : Gains) (hn : Nonzero n) (hm : Nonzero m)
    {x y : State g} {u : State h} (eq : Related n m x y) (go : localStep g h f x u) :
    ∃ v, localStep g h f y v ∧ Related n m u v := by
  have run : Executes localStep (Word.single f) x u := ⟨u,go,rfl⟩
  obtain ⟨v,⟨t,other,last⟩,same⟩ := replay (Word.single f) n m hn hm eq run
  change t = v at last
  cases last
  exact ⟨_,other,same⟩

private theorem unit_gain {g : Ctx} (x : St g) : CornerScalar.state (1,0) x = x := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  change CornerScalar.field (1,0) x.1.2 p q = x.1.2 p q
  apply Prod.ext <;> apply Num4.ext <;> simp [CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

def gains (r : Bool) : Gains := (LoadedResult.scale r,(1,0))

theorem trial_related (r s a b : Bool) :
    Related (g := both) (gains r) (gains s) (JointObservation.input r a b) (JointObservation.input s a b) := by
  refine ⟨(ServingMotion.finish (LoadedResult.target a),ReferenceEmitter.endState b),?_,?_⟩ <;>
    exact Prod.ext rfl (unit_gain _).symm

private theorem nz (r : Bool) : Nonzero (gains r) := by cases r <;> constructor <;> decide +kernel

theorem actual_replay {h : Frame} (w : Word Move both h) (r s a b : Bool) {u : State h}
    (go : Executes localStep w (JointObservation.input r a b) u) :
    ∃ v, Executes localStep w (JointObservation.input s a b) v ∧ Related (gains r) (gains s) u v :=
  replay w _ _ (nz r) (nz s) (trial_related r s a b) go

/-- The actual two preparation words precede the projected suffix words on
their respective raw starts. The same-owner bills are whole-word unions. -/
noncomputable def wholeBill {h : Frame} (w : Word Move both h) (r a b : Bool) :
    Finset (Sum (Rec gTwo) (Rec gTwo)) :=
  (resource gTwo ⟨h.1,(PortService.history a a r).append (leftWord w)⟩).disjSum
    (resource gTwo ⟨h.2,(ReferenceEmitter.network b).append (rightWord w)⟩)

theorem full_addresses {h : Frame} (w : Word Move both h) (r a b : Bool) :
    wholeBill w r a b =
      (resource gTwo (pKeepTwo APFOne.TicksBeforePair.site).val ∪ charge (leftWord w)).disjSum
        (resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩ ∪ charge (rightWord w)) := by
  change (charge ((PortService.history a a r).append (leftWord w))).disjSum
    (charge ((ReferenceEmitter.network b).append (rightWord w))) = _
  rw [charge_append,charge_append]
  rw [show charge (PortService.history a a r) = _ from PortService.billed a a r]
  rfl

/-- The two preparations alone have three signal and five donor addresses,
independently of the route and both mark settings. -/
theorem initial_price (r a b : Bool) : (wholeBill (Word.nil both) r a b).card = 8 := by
  rw [full_addresses]
  change ((resource gTwo (pKeepTwo APFOne.TicksBeforePair.site).val ∪ ∅).disjSum
    (resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩ ∪ ∅)).card = 8
  simp only [Finset.union_empty,Finset.card_disjSum]
  have l := ServingMotion.exact_bill APFOne.TicksBeforePair.site
  have d := (ReferenceEmitter.total_bill b).2
  change ((resource gTwo (pKeepTwo APFOne.TicksBeforePair.site).val).card : NNReal) = 3 at l
  change ((resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩).card : NNReal) = 5 at d
  have ls : (resource gTwo (pKeepTwo APFOne.TicksBeforePair.site).val).card = 3 := by exact_mod_cast l
  have ds : (resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩).card = 5 := by exact_mod_cast d
  rw [ls,ds]

/-- A shared cap on the whole two-owner address union. The preparations
themselves run from the original raw starts by JointObservation.original_inputs. -/
def Admitted {h : Frame} (limit : ℕ) (w : Word Move both h) (r a b : Bool) : Prop :=
  (∃ y, Executes localStep w (JointObservation.input r a b) y) ∧ (wholeBill w r a b).card ≤ limit

theorem admitted_same {h : Frame} (limit : ℕ) (w : Word Move both h) (r s a b : Bool) :
    Admitted limit w r a b ↔ Admitted limit w s a b := by
  have bill := (full_addresses w r a b).trans (full_addresses w s a b).symm
  constructor
  · rintro ⟨⟨u,go⟩,cost⟩
    obtain ⟨v,other,_⟩ := actual_replay w r s a b go
    exact ⟨⟨v,other⟩,bill ▸ cost⟩
  · rintro ⟨⟨u,go⟩,cost⟩
    obtain ⟨v,other,_⟩ := actual_replay w s r a b go
    exact ⟨⟨v,other⟩,bill.symm ▸ cost⟩

/-- Each owner first executes its already proved B06 history. Any subsequent
mixed order of independent moves starts at the actual two emitted states. -/
def onLeft (k : Ctx) {g h : Ctx} : Word Fr g h → Word Move (g,k) (h,k)
  | .nil _ => .nil _
  | .cons f tail => .cons (.left k f) (onLeft k tail)

def onRight (k : Ctx) {g h : Ctx} : Word Fr g h → Word Move (k,g) (k,h)
  | .nil _ => .nil _
  | .cons f tail => .cons (.right k f) (onRight k tail)

private theorem left_run {g h k : Ctx} (w : Word Fr g h) {x : St g} {z : St h} (y : St k)
    (go : Executes step w x z) : Executes localStep (onLeft k w) (x,y) (z,y) := by
  induction w with
  | nil => cases go; rfl
  | cons f tail ih =>
    obtain ⟨u,one,rest⟩ := go
    exact ⟨(u,y),⟨one,rfl⟩,ih rest⟩

private theorem right_run {g h k : Ctx} (w : Word Fr g h) {x : St g} {z : St h} (y : St k)
    (go : Executes step w x z) : Executes localStep (onRight k w) (y,x) (y,z) := by
  induction w with
  | nil => cases go; rfl
  | cons f tail ih =>
    obtain ⟨u,one,rest⟩ := go
    exact ⟨(y,u),⟨rfl,one⟩,ih rest⟩

def prepare (r a b : Bool) : Word Move both both :=
  (onLeft gTwo (PortService.history a a r)).append (onRight gTwo (ReferenceEmitter.network b))

abbrev start : State both :=
  (RouteService.start GeometricService.source,RouteService.start GeometricService.source)

theorem these_preparations (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a b : Bool) :
    Executes localStep (prepare r a b) start (JointObservation.input r a b) := by
  obtain ⟨l,_,d,_⟩ := JointObservation.original_inputs C hc hr r a b
  exact (executes_append localStep _ _ _ _).mpr
    ⟨_,left_run _ (RouteService.start GeometricService.source) l,right_run _ (JointObservation.input r a b).1 d⟩

theorem raw_history_iff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {h : Frame}
    (w : Word Move both h) (r a b : Bool) (y : State h) :
    Executes localStep ((prepare r a b).append w) start y ↔ Executes localStep w (JointObservation.input r a b) y := by
  rw [executes_append]
  have old := these_preparations C hc hr r a b
  constructor
  · rintro ⟨u,pre,go⟩
    obtain ⟨l1,d1⟩ := (factor _ _ _).mp pre
    obtain ⟨l2,d2⟩ := (factor _ _ _).mp old
    have eq : u = JointObservation.input r a b := Prod.ext
      ((reached _ l1).symm.trans (reached _ l2)) ((reached _ d1).symm.trans (reached _ d2))
    rw [← eq]
    exact go
  · exact fun go => ⟨_,old,go⟩

theorem whole_admission (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {h : Frame}
    (limit : ℕ) (w : Word Move both h) (r a b : Bool) :
    ((∃ y, Executes localStep ((prepare r a b).append w) start y) ∧ (wholeBill w r a b).card ≤ limit) ↔
      Admitted limit w r a b := by
  constructor
  · rintro ⟨⟨y,go⟩,pay⟩
    exact ⟨⟨y,(raw_history_iff C hc hr w r a b y).mp go⟩,pay⟩
  · rintro ⟨⟨y,go⟩,pay⟩
    exact ⟨⟨y,(raw_history_iff C hc hr w r a b y).mpr go⟩,pay⟩

theorem no_local_decision {h : Frame} (limit : ℕ) (w : Word Move both h) (C : NNReal) (a b : Bool) :
    ¬ ∀ r, Admitted limit w r a b ↔ JointObservation.detects C (JointObservation.input r a b) := by
  intro law
  have yes := (law true).mpr ((JointObservation.actual_decision C true a b).mpr rfl)
  have no := (admitted_same limit w true false a b).mp yes
  exact Bool.false_ne_true ((JointObservation.actual_decision C false a b).mp ((law false).mp no))

/-- Physical meaning of a failed matching step. The enabled move on the
first trajectory has no enabled successor on the second preserving the
two independent owner gains. The second alternative advances both runs. -/
def BreakAlong {F : Frame → Frame → Type} (trans : (g h : Frame) → F g h → State g → State h → Prop)
    (n m : Gains) {g h : Frame} : Word F g h → State g → State g → Prop
  | .nil _, _, _ => False
  | .cons f tail, x, y => ∃ u, trans _ _ f x u ∧
      ((¬ ∃ v, trans _ _ f y v ∧ Related n m u v) ∨
        ∃ v, trans _ _ f y v ∧ Related n m u v ∧ BreakAlong trans n m tail u v)

theorem separating_run_breaks {F : Frame → Frame → Type}
    (trans : (g h : Frame) → F g h → State g → State h → Prop) (n m : Gains)
    {g h : Frame} (w : Word F g h) (x y : State g) (u : State h)
    (go : Executes trans w x u) (no : ¬∃ v, Executes trans w y v) : BreakAlong trans n m w x y := by
  induction w with
  | nil => exact (no ⟨y,rfl⟩).elim
  | cons f tail ih =>
    obtain ⟨z,first,rest⟩ := go
    refine ⟨z,first,?_⟩
    by_cases can : ∃ v, trans _ _ f y v ∧ Related n m z v
    · obtain ⟨v,next,same⟩ := can
      right
      exact ⟨v,next,same,ih z v u rest (fun ⟨t,endRun⟩ =>
        no ⟨t,v,next,endRun⟩)⟩
    · exact Or.inl can

/-- A proposed native realization which succeeds exactly on the observed
positive trial must lose separate owner-gain matching at some actual move. -/
theorem detector_requires_break {F : Frame → Frame → Type}
    (trans : (g h : Frame) → F g h → State g → State h → Prop) {h : Frame}
    (w : Word F both h) (a b : Bool)
    (realizes : ∀ r, (∃ v, Executes trans w (JointObservation.input r a b) v) ↔ r = true) :
    Related (g := both) (gains true) (gains false) (JointObservation.input true a b) (JointObservation.input false a b) ∧
    BreakAlong trans (gains true) (gains false) w (JointObservation.input true a b) (JointObservation.input false a b) := by
  obtain ⟨u,go⟩ := (realizes true).mpr rfl
  exact ⟨trial_related _ _ _ _,separating_run_breaks trans _ _ w _ _ u go
    (fun possible => Bool.false_ne_true ((realizes false).mp possible))⟩

end APFOne.LocalInterleavings
#print axioms APFOne.LocalInterleavings.factor
#print axioms APFOne.LocalInterleavings.replay
#print axioms APFOne.LocalInterleavings.endpoint_views
#print axioms APFOne.LocalInterleavings.native_move_matches
#print axioms APFOne.LocalInterleavings.actual_replay
#print axioms APFOne.LocalInterleavings.full_addresses
#print axioms APFOne.LocalInterleavings.initial_price
#print axioms APFOne.LocalInterleavings.admitted_same
#print axioms APFOne.LocalInterleavings.whole_admission
#print axioms APFOne.LocalInterleavings.no_local_decision
#print axioms APFOne.LocalInterleavings.detector_requires_break
