import GridFollower

set_option autoImplicit false
set_option maxRecDepth 40000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.ReferenceEmitter

/- The Paper 6 relay in TicksBeforePair and the installed TiedGrid first-way
writer supply the steps. Paper 5 v7.33 and Paper 37 v0.17 require an actual
recombination and admitted readout, and Paper 1 v9.28 the whole word's bill.
The parked fp4_process_defender.py distinguishes native histories from a
completion statistic. SpatialReceiver gives an input specification. This
derives that port's full field on a second ordinary B06 grid. -/

def mid : V3 := ⟨-1,1,1⟩
def port : V3 := ⟨0,2,0⟩
def seed := CornerScalar.joint (2,2) TwoWays.singlet
def one : TwoWays.Joint2 := (⟨0,0,0,0⟩,⟨2,-2,2,2⟩)
def two : TwoWays.Joint2 := (⟨-2,2,-2,-2⟩,⟨0,0,0,0⟩)
def three : TwoWays.Joint2 := (⟨0,0,0,0⟩,⟨-2,-2,2,-2⟩)
def reference : TwoWays.Joint2 := (⟨2,2,-2,2⟩,⟨0,0,0,0⟩)

def sample (src dst : V3) (s : Bool) (j : TwoWays.Joint2) :=
  TwoWays.gainFirst s (TicksBeforePair.lap (onlyAtJ src site j) dst site)

theorem step_values :
    sample site mid false seed = one ∧ sample mid port true one = two ∧
    sample port mid false two = three ∧ sample mid port true three = reference :=
  ⟨rfl,rfl,rfl,rfl⟩

def make (p : V3) (s : Bool) : Fr gTwo gTwo := .grid _ (.mk (0,0) true p s)
def key (p : V3) (s : Bool) := TiedGrid.wayRec true (0,0) p s
def address (p : V3) (s : Bool) : Rec gTwo := Sum.inl (key p s)
def chunk (p : V3) (s : Bool) := TicksBeforePair.ticks.append (Word.single (make p s))
def word := (chunk mid false).append ((chunk port true).append ((chunk mid false).append (chunk port true)))
def network (a : Bool) := (PortService.history a a false).append word

abbrev Book := TiedGrid.Rc → Bool
abbrev Marks := APFMark.Words.St APFMark.Inside.twoModulators

def put (b : Book) (p : V3) (s : Bool) : Book := Function.update b (key p s) true
def book (b : Book) := put (put (put (put b mid false) port true) mid false) port true
def pose (b : Book) (m : Marks) (p : V3) (j : TwoWays.Joint2) : St gTwo :=
  ((b,onlyAtJ p site j),m)

private theorem away (src : V3) (j : TwoWays.Joint2) (p q : V3) (hq : q ≠ site) :
    TicksBeforePair.lap (onlyAtJ src site j) p q = zeroJ := by
  simp [TicksBeforePair.lap,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,onlyAtJ,hq,zeroJ]

private theorem capture (src dst : V3) (s : Bool) (j : TwoWays.Joint2) :
    madeFirstF dst s (TicksBeforePair.lap (onlyAtJ src site j)) =
      onlyAtJ dst site (sample src dst s j) := by
  funext p q
  by_cases hp : p = dst
  · subst p
    by_cases hq : q = site
    · subst q
      simp [madeFirstF,onlyAtJ,sample]
    · rw [show madeFirstF dst s (TicksBeforePair.lap (onlyAtJ src site j)) dst q =
          TwoWays.gainFirst s (TicksBeforePair.lap (onlyAtJ src site j) dst q) by simp [madeFirstF],
        away src j dst q hq]
      cases s <;> simp [onlyAtJ,hq,TwoWays.gainFirst,zeroJ]
  · simp [madeFirstF,onlyAtJ,hp]

private theorem live {s : Bool} {j : TwoWays.Joint2} (h : TwoWays.gainFirst s j ≠ zeroJ) :
    TwoWays.firstOpen s j := by
  cases s <;> intro eq <;> apply h <;> simp [TwoWays.gainFirst,eq,zeroJ]

private theorem stage_run (b : Book) (m : Marks) (src dst : V3) (s : Bool) (j k : TwoWays.Joint2)
    (sampled : sample src dst s j = k) (nz : k ≠ zeroJ) :
    Executes step (chunk dst s) (pose b m src j) (pose (put b dst s) m dst k) := by
  let F := TicksBeforePair.lap (onlyAtJ src site j)
  let x : St gTwo := ((b,F),m)
  have flown : Executes step TicksBeforePair.ticks (pose b m src j) x :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have active : runs (make dst s) x := by
    refine ⟨site,live ?_⟩
    change sample src dst s j ≠ zeroJ
    rw [sampled]
    exact nz
  have shape := (capture src dst s j).trans (congrArg (onlyAtJ dst site) sampled)
  have written : step gTwo gTwo (make dst s) x (pose (put b dst s) m dst k) :=
    ⟨active,Prod.ext (Prod.ext rfl shape.symm) rfl⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,flown,_,written,rfl⟩

theorem four_stages (b : Book) (m : Marks) :
    Executes step word (pose b m site seed) (pose (book b) m port reference) := by
  have s1 := stage_run b m site mid false seed one step_values.1 (by decide +kernel)
  have s2 := stage_run (put b mid false) m mid port true one two step_values.2.1 (by decide +kernel)
  have s3 := stage_run (put (put b mid false) port true) m port mid false two three
    step_values.2.2.1 (by decide +kernel)
  have s4 := stage_run (put (put (put b mid false) port true) mid false) m mid port true three reference
    step_values.2.2.2 (by decide +kernel)
  exact (executes_append step _ _ _ _).mpr ⟨_,s1,(executes_append step _ _ _ _).mpr
    ⟨_,s2,(executes_append step _ _ _ _).mpr ⟨_,s3,s4⟩⟩⟩

abbrev initial (a : Bool) := GridFollower.terminal false a
def endState (a : Bool) := pose (book (initial a).1.1) (initial a).2 port reference

theorem recorded (a : Bool) :
    (initial a).1.1 (key mid false) = false ∧ (initial a).1.1 (key port true) = false ∧
    (endState a).1.1 (key mid false) = true ∧ (endState a).1.1 (key port true) = true ∧
    (endState a).1.1 (pairKey site) = true ∧ (endState a).2 = (initial a).2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem output_field (a : Bool) : (endState a).1.2 = onlyAtJ port site reference := rfl

theorem deliver (a : Bool) : Executes step word (initial a) (endState a) := by
  have start : initial a = pose (initial a).1.1 (initial a).2 site seed :=
    Prod.ext (Prod.ext rfl (CornerScalar.localized (2,2) site site TwoWays.singlet).symm) rfl
  exact (show Executes step word (pose (initial a).1.1 (initial a).2 site seed) (endState a) from
    four_stages (initial a).1.1 (initial a).2) |> fun h => start.symm ▸ h

theorem chunk_price (p : V3) (s : Bool) : charge (chunk p s) = {address p s} := by
  rw [chunk,charge_append,TicksBeforePair.free,Finset.empty_union]
  change (Finset.map (inlE gTwo) {key p s}) ∪ ∅ = _
  simp [address,inlE]

theorem emitter_price : charge word = {address mid false,address port true} := by
  simp [word,charge_append,chunk_price]

private theorem fresh (p : V3) (s : Bool) : address p s ∉ resource gTwo (pKeepTwo site).val := by
  rw [ServingMotion.original_records]
  intro h
  rcases Finset.mem_union.mp h with grid | marks
  · obtain ⟨_,hm,e⟩ := Finset.mem_map.mp grid
    obtain rfl := Finset.mem_singleton.mp hm
    cases e
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp marks
    cases e

theorem total_bill (a : Bool) :
    resource gTwo ⟨gTwo,network a⟩ =
      insert (address mid false) (insert (address port true) (resource gTwo (pKeepTwo site).val)) ∧
    calibration gTwo (resource gTwo ⟨gTwo,network a⟩) = 5 := by
  have base : charge (PortService.history a a false) = resource gTwo (pKeepTwo site).val :=
    PortService.billed a a false
  have se : resource gTwo ⟨gTwo,network a⟩ =
      insert (address mid false) (insert (address port true) (resource gTwo (pKeepTwo site).val)) := by
    change charge ((PortService.history a a false).append word) = _
    rw [charge_append,base,emitter_price,Finset.union_comm]
    simp
  refine ⟨se,?_⟩
  rw [se]
  have distinct : address mid false ≠ address port true := by decide +kernel
  have newMid : address mid false ∉ insert (address port true) (resource gTwo (pKeepTwo site).val) := by
    simpa only [Finset.mem_insert,not_or] using And.intro distinct (fresh mid false)
  have old := ServingMotion.exact_bill site
  unfold calibration at old ⊢
  rw [Finset.card_insert_of_notMem newMid,Finset.card_insert_of_notMem (fresh port true),
    Nat.cast_add,Nat.cast_add,Nat.cast_one,old]
  norm_num

theorem attached (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a : Bool) :
    Executes step (PortService.history a a false) (RouteService.start GeometricService.source) (initial a) ∧
    Executes step word (initial a) (endState a) ∧
    Executes step (network a) (RouteService.start GeometricService.source) (endState a) ∧
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) (endState a)) = true) ∧
    (InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,network a⟩ ↔ 3 ≤ C) := by
  have old := (PortService.full_service C hc hr a false).2.2.2.2.2.2.2.2.2.1
  have go := (executes_append step _ _ _ _).mpr ⟨_,old,deliver a⟩
  let raw := pose (book (initial a).1.1) (LoadedResult.ctrl a).2 port reference
  have held : raw.1.1 (pairKey site) = true := by rfl
  have done := FamilyRepair.established C hr site raw held
  refine ⟨old,deliver a,go,done,?_⟩
  have capEq : cap C gTwo = C + 2 := rfl
  constructor
  · intro pay
    have room := pay.2
    rw [(total_bill a).2,capEq] at room
    exact le_of_add_le_add_right (show (3 : NNReal) + 2 ≤ C + 2 from (by norm_num : (3 : NNReal) + 2 = 5) ▸ room)
  · intro room
    refine ⟨⟨_,go⟩,?_⟩
    rw [(total_bill a).2,capEq]
    calc (5 : NNReal) = 3 + 2 := by norm_num
         _ ≤ C + 2 := add_le_add room le_rfl

end APFOne.ReferenceEmitter
#print axioms APFOne.ReferenceEmitter.step_values
#print axioms APFOne.ReferenceEmitter.four_stages
#print axioms APFOne.ReferenceEmitter.recorded
#print axioms APFOne.ReferenceEmitter.output_field
#print axioms APFOne.ReferenceEmitter.deliver
#print axioms APFOne.ReferenceEmitter.emitter_price
#print axioms APFOne.ReferenceEmitter.total_bill
#print axioms APFOne.ReferenceEmitter.attached
