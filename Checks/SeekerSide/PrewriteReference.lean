import CommonSourceRun

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 5000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.GeometricPackets (corner)
namespace APFOne.PrewriteReference

/- Prior work. Paper 1 Supplement v9.28 requires the original joint protocol
and complete bill. Paper 5 Supplement v7.33 distinguishes a common coherent
input from its subsystem descriptions. The parked FP4 process defender already
tests the distinction between structural common history and quantum response.
GeometricPackets gives both flights from one source, WriterBoundary gives
the original writer's field, and CommonSourceRun checks postwrite free flight.
Here the sampling window is immediately before that writer. -/
abbrev Amp := IndependentInlet.Amp
def leftPort : V3 := ⟨1,-1,-1⟩
def rightPort : V3 := ⟨1,1,1⟩
def remote (a : Amp) : TwoWays.Joint2 := (⟨-a.1-a.2,a.1-a.2,0,0⟩,⟨0,0,0,0⟩)
def upperSum (j : TwoWays.Joint2) : Amp := (j.1.r+j.1.y,j.1.x+j.1.z)
def formatRef (x : Amp) : TwoWays.Joint2 := (⟨x.1,x.2,-x.2,x.1⟩,⟨0,0,0,0⟩)
def localRef (j : TwoWays.Joint2) := formatRef (upperSum j)
def remoteRef (j : TwoWays.Joint2) := formatRef (-j.1.r+j.1.x,-j.1.r-j.1.x)
def response (a b : Amp) (r : Bool) := GeometricPackets.flight r (GeometricPackets.source a b)

/-- A single fixed nonzero corner carries the first input regardless of which
route turns the second input. This is the whole joint at that remote socket. -/
theorem remote_packet (a b : Amp) (r : Bool) : response a b r leftPort rightPort = remote a := by
  cases r <;> apply Prod.ext <;> apply Num4.ext <;>
    norm_num [response,GeometricPackets.flight,LoadedInlet.fly,tickFirst,tickSecond,swapJ,
      MarkGrid.tickField,MarkWorld.relay,MarkGrid.ahead,MarkGrid.behind,GeometricPackets.source,
      GeometricPackets.aligned,GeometricPackets.offset,corner,GeometricPackets.packed,
      leftPort,rightPort,TicksBeforePair.low,TicksBeforePair.high,site,V3.mk.injEq,remote,zeroJ] <;> ring

theorem split_local (a b : Amp) :
    upperSum (IndependentInlet.landed a b) = (2*a.1,2*a.2) ∧
    gainPair false (IndependentInlet.landed a b) = CornerScalar.joint (a.1+b.1,a.2+b.2) TwoWays.singlet := by
  refine ⟨Prod.ext (by dsimp [upperSum,IndependentInlet.landed,IndependentInlet.fromFirst,
    IndependentInlet.fromSecond,TwoWays.jadd,nadd];ring) (by dsimp [upperSum,IndependentInlet.landed,
    IndependentInlet.fromFirst,IndependentInlet.fromSecond,TwoWays.jadd,nadd];ring),?_⟩
  apply Prod.ext <;> apply Num4.ext <;>
    simp [IndependentInlet.landed,IndependentInlet.fromFirst,IndependentInlet.fromSecond,TwoWays.jadd,
      nadd,gainPair,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWays.singlet] <;> ring

theorem chart_agreement (a b : Amp) (r : Bool) :
    localRef (response a b r site site) = formatRef (2*a.1,2*a.2) ∧
    remoteRef (response a b r leftPort rightPort) = formatRef (2*a.1,2*a.2) := by
  constructor
  · unfold localRef response
    rw [GeometricPackets.local_landing,(split_local a _).1]
  · rw [remote_packet]
    apply congrArg formatRef
    exact Prod.ext (by simp [remote];ring) (by simp [remote];ring)

/-- Both extractions give the full physical emitter reference, including both
complex entries. The installed original writer still returns its own signal. -/
theorem actual (r a : Bool) :
    (WriterBoundary.arrival r a).1.2 leftPort rightPort = remote (1,1) ∧
    localRef ((WriterBoundary.arrival r a).1.2 site site) = SpatialReceiver.reference ∧
    remoteRef ((WriterBoundary.arrival r a).1.2 leftPort rightPort) = SpatialReceiver.reference ∧
    gainPair false ((WriterBoundary.arrival r a).1.2 site site) = SpatialReceiver.signal r := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Even allowing a nonlinear function of just the original first write, the
reference on the whole source family cannot be recovered. Two different
first inputs give exactly the same projected joint. -/
theorem no_postwrite_factor :
    ¬ ∃ f : TwoWays.Joint2 → TwoWays.Joint2, ∀ a b : Amp,
      f (gainPair false (IndependentInlet.landed a b)) = localRef (IndependentInlet.landed a b) := by
  rintro ⟨f,law⟩
  have first := law (1,1) (1,1)
  have second := law (0,0) (2,2)
  have eq : gainPair false (IndependentInlet.landed (1,1) (1,1)) =
      gainPair false (IndependentInlet.landed (0,0) (2,2)) := rfl
  rw [eq,second] at first
  exact (by decide +kernel : localRef (IndependentInlet.landed (0,0) (2,2)) ≠
    localRef (IndependentInlet.landed (1,1) (1,1))) first

def entries (j : TwoWays.Joint2) : Fin 4 → Amp :=
  ![(j.1.r,j.1.x),(j.1.y,j.1.z),(j.2.r,j.2.x),(j.2.y,j.2.z)]

/-- Every single named-site complex coordinate changes on the two trials.
The two-corner sum that supplies the common reference is available before
the writer discards the diagonal. -/
theorem every_local_coordinate_changes (a : Bool) (c : Fin 4) :
    entries ((WriterBoundary.arrival false a).1.2 site site) c ≠
    entries ((WriterBoundary.arrival true a).1.2 site site) c := by
  cases a <;> fin_cases c <;> decide +kernel

/-- The original preparation and complete serving word retain the literal
first writer, carried task and entire three-address bill. That writer erases
the remote joint. Its upper-pair sum at the cut agrees with the remote
reference only on the unturned route. -/
theorem original_window (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a : Bool) :
    let x := WriterBoundary.arrival r a
    let y := RouteService.cut r a
    let z := GridFollower.terminal r a
    Executes step (RouteService.preparation r a) (RouteService.start GeometricService.source) x ∧
    step gTwo gTwo (writer site) x y ∧ y.1.2 leftPort rightPort = zeroJ ∧
    (localRef (y.1.2 site site) = SpatialReceiver.reference ↔ r = false) ∧
    Executes step (PortService.history a a r) (RouteService.start GeometricService.source) z ∧
    (∀ t ∈ (alignTwo C hr site).carried,t.val (APFB01.physicalClass (InClass C gTwo) z) = true) ∧
    resource gTwo ⟨gTwo,PortService.history a a r⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,PortService.history a a r⟩) = 3 := by
  obtain ⟨_,_,write,_,_,_,_,_,tasks,go,_,keys,bill⟩ := PortService.full_service C hc hr a r
  refine ⟨(RouteService.prepare GeometricService.source r a).2.2.2,write,?_,?_,go,tasks,keys,bill⟩
  · cases r <;> rfl
  · cases a <;> cases r <;> decide +kernel


private def possibleP (p : V3) : Prop := p=site ∨ p=corner (-1) 1 1 ∨ p=leftPort ∨
  p=corner (-1) 1 (-1) ∨ p=corner 1 1 (-1)
private def possibleQ (q : V3) : Prop := q=site ∨ q=corner (-1) (-1) (-1) ∨ q=rightPort ∨
  q=corner (-1) 1 1 ∨ q=leftPort

private theorem missing_first (p q : V3) (h : ¬ possibleP p) :
    response (1,1) (1,1) false p q = zeroJ := by
  simp [possibleP,leftPort,corner] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  simp [response,GeometricPackets.flight,LoadedInlet.fly,tickSecond,MarkGrid.tickField,
    MarkWorld.relay,GeometricPackets.source,GeometricPackets.offset,
    corner,swapJ,zeroJ,h1,h2,h3,h4,h5]

private theorem missing_second (p q : V3) (h : ¬ possibleQ q) :
    response (1,1) (1,1) true p q = zeroJ := by
  simp [possibleQ,leftPort,rightPort,corner] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  simp [response,GeometricPackets.flight,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,
    GeometricPackets.source,GeometricPackets.aligned,TicksBeforePair.low,
    TicksBeforePair.high,corner,zeroJ,h1,h2,h3,h4,h5]

/-- Global uniqueness for equal *whole* nonzero joints on the two arrivals.
A frozen first coordinate on the second-way flight and a frozen second
coordinate on the first-way flight reduce the infinite search to 25 cases. -/
theorem unique_common_joint (p q : V3) :
    (response (1,1) (1,1) false p q = response (1,1) (1,1) true p q ∧
      response (1,1) (1,1) false p q ≠ zeroJ) ↔ p = leftPort ∧ q = rightPort := by
  constructor
  · rintro ⟨same,live⟩
    have hp : possibleP p := by by_contra off; exact live (missing_first p q off)
    have hq : possibleQ q := by by_contra off; exact live (same.trans (missing_second p q off))
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact ⟨rfl,rfl⟩ | exact False.elim (live rfl) |
      exfalso; revert same; decide +kernel
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,by decide +kernel⟩

def capture (first : Bool) : Fr gTwo gTwo :=
  .grid _ (.mk (0,0) first (if first then leftPort else rightPort) true)
def captureAddress (first : Bool) : Rec gTwo :=
  Sum.inl (TiedGrid.wayRec first (0,0) (if first then leftPort else rightPort) true)

/-- A real native making can register either way of that remote packet on
either prewrite trial at one address. Making that record immediately prevents
the original pair write. Doing the original write first prevents this making. -/
theorem physical_capture (r a first : Bool) :
    let x := WriterBoundary.arrival r a
    let y := act (capture first) x
    step gTwo gTwo (capture first) x y ∧ ¬ runs (writer site) y ∧
    ¬ runs (capture first) (RouteService.cut r a) ∧
    charge (Word.single (capture first)) = {captureAddress first} := by
  dsimp only
  have raw := (actual r a).1
  have enabled : runs (capture first) (WriterBoundary.arrival r a) := by
    cases first with
    | false =>
      change ∃ p, TwoWays.secondOpen true ((WriterBoundary.arrival r a).1.2 p rightPort)
      refine ⟨leftPort,?_⟩
      rw [raw]
      simp [TwoWays.secondOpen,MarkWorld.SideOpen,remote]
    | true =>
      change ∃ q, TwoWays.firstOpen true ((WriterBoundary.arrival r a).1.2 leftPort q)
      refine ⟨rightPort,?_⟩
      rw [raw]
      simp [TwoWays.firstOpen,remote]
  refine ⟨⟨enabled,rfl⟩,?_,?_,?_⟩
  · cases first <;> change ¬ gainPair false _ ≠ zeroJ <;> exact fun h => h rfl
  · have left (q : V3) : (RouteService.cut r a).1.2 leftPort q = zeroJ := by
      change CornerScalar.joint (LoadedResult.scale r) (onlyAtJ site site TwoWays.singlet leftPort q) = zeroJ
      rw [show onlyAtJ site site TwoWays.singlet leftPort q = zeroJ by
        simp [onlyAtJ,show leftPort ≠ site by decide +kernel]]
      cases r <;> rfl
    have right (p : V3) : (RouteService.cut r a).1.2 p rightPort = zeroJ := by
      change CornerScalar.joint (LoadedResult.scale r) (onlyAtJ site site TwoWays.singlet p rightPort) = zeroJ
      rw [show onlyAtJ site site TwoWays.singlet p rightPort = zeroJ by
        simp [onlyAtJ,show rightPort ≠ site by decide +kernel]]
      cases r <;> rfl
    cases first with
    | true =>
      rintro ⟨q,present⟩
      change TwoWays.firstOpen true ((RouteService.cut r a).1.2 leftPort q) at present
      rw [left] at present
      exact present rfl
    | false =>
      rintro ⟨p,present⟩
      change TwoWays.secondOpen true ((RouteService.cut r a).1.2 p rightPort) at present
      rw [right] at present
      exact (by simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] : ¬ TwoWays.secondOpen true zeroJ) present
  · change (Finset.map (inlE gTwo) {TiedGrid.wayRec first (0,0) (if first then leftPort else rightPort) true}) ∪ ∅ = _
    simp [captureAddress,inlE]


/-- The proposed remote making names a fourth address relative to the three
carried by the original server. In the actual prewrite state its own bit was
blank and the enabling making sets that particular bit. -/
theorem capture_fresh (r a first : Bool) :
    captureAddress first ∉ resource gTwo (pKeepTwo site).val ∧
    (WriterBoundary.arrival r a).1.1 (TiedGrid.wayRec first (0,0) (if first then leftPort else rightPort) true) = false ∧
    (act (capture first) (WriterBoundary.arrival r a)).1.1
      (TiedGrid.wayRec first (0,0) (if first then leftPort else rightPort) true) = true := by
  refine ⟨?_,rfl,?_⟩
  · rw [ServingMotion.original_records]
    intro h
    rcases Finset.mem_union.mp h with grid|marks
    · obtain ⟨_,hm,e⟩ := Finset.mem_map.mp grid
      obtain rfl := Finset.mem_singleton.mp hm
      cases e
    · obtain ⟨_,_,e⟩ := Finset.mem_map.mp marks
      cases e
  · let k := TiedGrid.wayRec first (0,0) (if first then leftPort else rightPort) true
    change Function.update (WriterBoundary.arrival r a).1.1 k true k = true
    rw [Function.update_self]

end APFOne.PrewriteReference
#print axioms APFOne.PrewriteReference.remote_packet
#print axioms APFOne.PrewriteReference.split_local
#print axioms APFOne.PrewriteReference.chart_agreement
#print axioms APFOne.PrewriteReference.actual
#print axioms APFOne.PrewriteReference.no_postwrite_factor
#print axioms APFOne.PrewriteReference.every_local_coordinate_changes
#print axioms APFOne.PrewriteReference.original_window
#print axioms APFOne.PrewriteReference.unique_common_joint
#print axioms APFOne.PrewriteReference.physical_capture

#print axioms APFOne.PrewriteReference.capture_fresh
