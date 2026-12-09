import PrewriteReference

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
namespace APFOne.GridInterface

/- Paper 1 Supplement v9.28 fixes the original complete process and addresses.
Paper 5 Supplement v7.33 requires a physical composite embedding. Paper 37
Supplement v0.17 requires registration at the claimed boundary. The bank's
parked FP4 process defender tests observable completion separately from raw
history. OccupiedFlight.formation_field already constrains flights after a
record. PrewriteReference finds the independent first input before the record.
Here the varying field is carried through arbitrary fixed native prefixes. -/

def Blank {g : Ctx} (x : St g) := ∀ k, x.1.1 k = false
private def gridMotion {g h : TiedGrid.Ctx} (f : TiedGrid.Fr g h) : Prop := by
  cases f with
  | tick1 | tick2 => exact True
  | rd | rdPair | mk | mkPair => exact False

def Motion {g h : Ctx} (f : Fr g h) : Prop := by
  cases f with
  | marks | knockBoth => exact True
  | grid _ a => exact gridMotion a

def Motions : {g h : Ctx} → Word Fr g h → Prop
  | _,_,.nil _ => True
  | _,_,.cons f w => Motion f ∧ Motions w

private theorem update_keeps (b : TiedGrid.Rc → Bool) (k i : TiedGrid.Rc) (h : b i=true) :
    Function.update b k true i = true := by
  by_cases e : i=k
  · subst i; rw [Function.update_self]
  · rw [Function.update_of_ne e,h]

private theorem step_keeps {g h : Ctx} (f : Fr g h) (x : St g) (k : TiedGrid.Rc)
    (hx : x.1.1 k=true) : (act f x).1.1 k=true := by
  cases f with
  | marks | knockBoth => exact hx
  | grid b f =>
    cases f with
    | mk | mkPair => exact update_keeps _ _ _ hx
    | rd | rdPair | tick1 | tick2 => exact hx

theorem book_monotone {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (go : Executes step w x y) (k : TiedGrid.Rc) (hx : x.1.1 k = true) : y.1.1 k = true := by
  induction w with
  | nil => cases go;exact hx
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := go
    exact ih tail (step_keeps f _ k hx)

private theorem paid_grid_token (k : TiedGrid.Rc) (has : Sum.inl k ∈ resource gTwo (pKeepTwo site).val) :
    k = pairKey site := by
  rw [ServingMotion.original_records] at has
  rcases Finset.mem_union.mp has with grid|marks
  · obtain ⟨i,hi,e⟩ := Finset.mem_map.mp grid
    exact (Sum.inl_injective e).symm.trans (Finset.mem_singleton.mp hi)
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp marks
    cases e

private theorem allowed {g h : Ctx} (f : Fr g h) (x : St g) (blank : Blank x) (enabled : runs f x)
    (paid : keptFrag gTwo g h f ⊆ resource gTwo (pKeepTwo site).val)
    (noPair : (act f x).1.1 (pairKey site) = false) : Motion f ∧ Blank (act f x) := by
  cases f with
  | marks | knockBoth => exact ⟨trivial,blank⟩
  | grid b f =>
    cases f with
    | tick1 | tick2 => exact ⟨trivial,blank⟩
    | rd way p s => exact False.elim (Bool.false_ne_true ((blank _).symm.trans enabled))
    | rdPair p s => exact False.elim (Bool.false_ne_true ((blank _).symm.trans enabled))
    | mk way p s =>
      have tok := paid_grid_token _ (paid (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      exact False.elim (Sum.inl_ne_inr tok)
    | mkPair p s =>
      have tok := paid_grid_token _ (paid (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      change Function.update x.1.1 (TiedGrid.pairRec _ p s) true (pairKey site) = false at noPair
      rw [tok,Function.update_self] at noPair
      contradiction

/-- At any earlier cut where the original pair bit is still blank, the
literal three-address budget and execution from a blank grid rule out every
grid read or making. Arbitrarily interleaved marks and free motions remain. -/
theorem prefix_before_first {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h} (blank : Blank x)
    (paid : charge w ⊆ resource gTwo (pKeepTwo site).val)
    (go : Executes step w x y) (noPair : y.1.1 (pairKey site) = false) : Motions w ∧ Blank y := by
  induction w with
  | nil => cases go; exact ⟨trivial,blank⟩
  | cons f w ih =>
    obtain ⟨_,⟨enabled,rfl⟩,tail⟩ := go
    have noNow : (act f x).1.1 (pairKey site) = false := by
      cases bit : (act f x).1.1 (pairKey site) with
      | false => rfl
      | true => exact False.elim (Bool.false_ne_true (noPair.symm.trans (book_monotone w tail _ bit)))
    obtain ⟨motion,fresh⟩ := allowed f x blank enabled (Finset.Subset.trans Finset.subset_union_left paid) noNow
    obtain ⟨rest,out⟩ := ih fresh (Finset.Subset.trans Finset.subset_union_right paid) tail noPair
    exact ⟨⟨motion,rest⟩,out⟩

def SameMemory {g : Ctx} (x y : St g) : Prop := x.1.1 = y.1.1 ∧ x.2 = y.2

private theorem fragment_memory {g h : Ctx} (f : Fr g h) {x y : St g} (same : SameMemory x y) :
    SameMemory (act f x) (act f y) := by
  rcases x with ⟨⟨bx,X⟩,mx⟩
  rcases y with ⟨⟨byy,Y⟩,myy⟩
  change bx=byy ∧ mx=myy at same
  obtain ⟨rfl,rfl⟩ := same
  cases f with
  | marks _ f => cases f <;> exact ⟨rfl,rfl⟩
  | knockBoth => exact ⟨rfl,rfl⟩
  | grid _ f => cases f <;> exact ⟨rfl,rfl⟩

/-- On any two successful runs, a fixed typed native program carries matching
initial books and complete modulator memories to matching final ones even
when the incident fields differ. No budget restriction is needed. -/
theorem word_memory {g h : Ctx} (w : Word Fr g h) {x y : St g} {u v : St h}
    (same : SameMemory x y) (a : Executes step w x u) (b : Executes step w y v) : SameMemory u v := by
  induction w with
  | nil => cases a;cases b;exact same
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := a
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := b
    exact ih (fragment_memory f same) tail rest

/-- Once the literal original writer retains the same opposed joint, even
the raw state following that write agrees. This includes both hidden mark
memories and the *whole* field and book, for every preceding common word. -/
theorem equal_written_states {g : Ctx} (w : Word Fr g gTwo) {x y : St g} {u v cut cut' : St gTwo}
    (same : SameMemory x y) (a : Executes step w x u) (b : Executes step w y v)
    (write : step gTwo gTwo (writer site) u cut) (write' : step gTwo gTwo (writer site) v cut')
    (eq : cut.1.2 site site = cut'.1.2 site site) : cut = cut' := by
  obtain ⟨books,marks⟩ := word_memory w same a b
  rw [(WriterBoundary.writer_rule site _ _).mp write |>.2,
    (WriterBoundary.writer_rule site _ _).mp write' |>.2] at eq ⊢
  simp only [onlyAtJ,if_true,and_self] at eq
  rw [books,marks,eq]


abbrev Amp := IndependentInlet.Amp
def first (swap : Bool) : Amp := if swap then (1,-1) else (1,1)
def second (swap : Bool) : Amp := if swap then (1,1) else (1,-1)
def seed (swap : Bool) := GeometricPackets.source (first swap) (second swap)
def initial (swap : Bool) := RouteService.start (seed swap)
def sourceRef (swap : Bool) :=
  PrewriteReference.formatRef (2*(first swap).1,2*(first swap).2)
def here (swap a : Bool) := RouteService.arrival (seed swap) false a
def retained := CornerScalar.joint (2,0) TwoWays.singlet

theorem actual_inlets (swap a : Bool) :
    PrewriteReference.remoteRef ((here swap a).1.2 PrewriteReference.leftPort PrewriteReference.rightPort) =
      sourceRef swap ∧ gainPair false ((here swap a).1.2 site site) = retained ∧
    Executes step (RouteService.preparation false a) (initial swap) (here swap a) := by
  refine ⟨(PrewriteReference.chart_agreement (first swap) (second swap) false).2,?_,
    (RouteService.prepare (seed swap) false a).2.2.2⟩
  cases swap <;> rfl

/-- Two nonzero signed packet sources of the same component magnitudes. The
old word is actually admitted for each, with its full task, original raw
finish and original address set. Their proposed retained reference differs. -/
theorem both_original_services (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (swap a : Bool) :
    let cut := CornerScalar.state (2,0) (FirstPairRecord.target site (LoadedResult.ctrl a).2)
    let finish := ServingMotion.finish cut
    let server := FirstPairRecord.fullProtocol site
    let word := PortService.history a a false
    step gTwo gTwo (writer site) (here swap a) cut ∧
    Executes step server.val.2 (here swap a) finish ∧
    server ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) finish) = true) ∧
    Executes step word (initial swap) finish ∧ InClass C gTwo (initial swap) ⟨gTwo,word⟩ ∧
    resource gTwo ⟨gTwo,word⟩ = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,word⟩) = 3 ∧ sourceRef false ≠ sourceRef true := by
  dsimp only
  obtain ⟨_,_,write,_,_,_,_,joint,run,_,tasks,_,_,_⟩ :=
    ScaledService.service_from_scaled_filter C hc hr site (here swap a).1.2 (2,0) (by decide +kernel)
      (actual_inlets swap a).2.1 (LoadedResult.ctrl a).2
  have go := (PortService.same_endpoints (seed swap) a a false _).mpr
    ((GuardedService.runs_iff (seed swap) a a false _).mpr ⟨rfl,run⟩)
  have bill := PortService.billed a a false
  exact ⟨write,run,joint,tasks,go,⟨⟨_,go⟩,bill ▸
    (ServingMotion.admitted_from_start C hc site Finset.univ).2⟩,bill,
    bill ▸ ServingMotion.exact_bill site,by decide +kernel⟩

/-- Runs may carry arbitrary grid amplitudes before the original write.
A common native word cannot both preserve the required opposed output and
leave the incident reference available at that cut through any decoding
of the *whole* new state, even with no restriction on decoder or budget. -/
theorem no_common_tap {g : Ctx} (xs : Bool → St g) (mem : SameMemory (xs false) (xs true))
    (pre : Word Fr g gTwo) (decode : St gTwo → TwoWays.Joint2) :
    ¬ ∀ i : Bool, ∃ u cut, Executes step pre (xs i) u ∧ step gTwo gTwo (writer site) u cut ∧
      cut.1.2 site site = retained ∧ decode cut = sourceRef i := by
  intro tap
  obtain ⟨u,z,run,written,held,h0⟩ := tap false
  obtain ⟨v,t,other,written',held',h1⟩ := tap true
  have same := equal_written_states pre mem run other written written' (held.trans held'.symm)
  have neq : sourceRef false ≠ sourceRef true := by decide +kernel
  exact neq (h0.symm.trans ((congrArg decode same).trans h1))

theorem no_tap_from_original_sources (pre : Word Fr gTwo gTwo) (decode : St gTwo → TwoWays.Joint2) :
    ¬ ∀ i : Bool, ∃ u cut, Executes step pre (initial i) u ∧ step gTwo gTwo (writer site) u cut ∧
      cut.1.2 site site = retained ∧ decode cut = sourceRef i :=
  no_common_tap initial ⟨rfl,rfl⟩ pre decode

theorem no_tap_from_actual_arrivals (a : Bool) (pre : Word Fr gTwo gTwo) (decode : St gTwo → TwoWays.Joint2) :
    ¬ ∀ i : Bool, ∃ u cut, Executes step pre (here i a) u ∧ step gTwo gTwo (writer site) u cut ∧
      cut.1.2 site site = retained ∧ decode cut = sourceRef i :=
  no_common_tap (fun i => here i a) ⟨rfl,rfl⟩ pre decode


private theorem motion_enabled {g h : Ctx} (f : Fr g h) {x y : St g} (m : Motion f)
    (same : SameMemory x y) (go : runs f x) : runs f y := by
  rcases x with ⟨⟨bx,X⟩,mx⟩
  rcases y with ⟨⟨byy,Y⟩,myy⟩
  change bx=byy ∧ mx=myy at same
  obtain ⟨rfl,rfl⟩ := same
  cases f with
  | marks _ f => cases f <;> exact go
  | knockBoth => exact trivial
  | grid _ f =>
    cases f with
    | tick1 | tick2 => exact trivial
    | rd | rdPair | mk | mkPair => exact False.elim m

theorem relay_same_word {g h : Ctx} (w : Word Fr g h) {x y : St g} {u : St h}
    (allowed : Motions w) (same : SameMemory x y) (go : Executes step w x u) :
    ∃ v, Executes step w y v ∧ SameMemory u v := by
  induction w with
  | nil => cases go;exact ⟨y,rfl,same⟩
  | cons f w ih =>
    obtain ⟨_,⟨enabled,rfl⟩,tail⟩ := go
    obtain ⟨v,rest,mem⟩ := ih allowed.2 (fragment_memory f same) tail
    exact ⟨v,⟨_,⟨motion_enabled f allowed.1 same enabled,rfl⟩,rest⟩,mem⟩

/-- No successful prefix under the complete original bill can use a failed
field-dependent grid guard to distinguish another input with the same book
and marks before the original first write. It runs on the other field, ending
with exactly the same complete memory. -/
theorem full_bill_prefix_replays (pre : Word Fr gTwo gTwo) {x y cut : St gTwo}
    (blank : Blank x) (same : SameMemory x y) (go : Executes step pre x cut)
    (noPair : cut.1.1 (pairKey site) = false)
    (bill : charge (pre.append (FirstPairRecord.fullProtocol site).val.2) = resource gTwo (pKeepTwo site).val) :
    Motions pre ∧ Blank cut ∧ ∃ cut', Executes step pre y cut' ∧ SameMemory cut cut' := by
  have within : charge pre ⊆ resource gTwo (pKeepTwo site).val := by
    rw [← bill,charge_append]
    exact Finset.subset_union_left
  obtain ⟨free,empty⟩ := prefix_before_first pre blank within go noPair
  exact ⟨free,empty,relay_same_word pre free same go⟩

end APFOne.GridInterface
#print axioms APFOne.GridInterface.book_monotone
#print axioms APFOne.GridInterface.prefix_before_first
#print axioms APFOne.GridInterface.word_memory
#print axioms APFOne.GridInterface.equal_written_states
#print axioms APFOne.GridInterface.actual_inlets
#print axioms APFOne.GridInterface.both_original_services
#print axioms APFOne.GridInterface.no_tap_from_original_sources
#print axioms APFOne.GridInterface.no_tap_from_actual_arrivals
#print axioms APFOne.GridInterface.full_bill_prefix_replays
