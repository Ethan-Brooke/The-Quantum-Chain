import GridFollower
import FieldContinuation

set_option autoImplicit false
set_option maxRecDepth 18000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)

namespace APFOne.SpatialReceiver

def port : V3 := ⟨0,2,0⟩
def receiver : V3 := ⟨1,1,1⟩
def reference : TwoWays.Joint2 := (⟨2,2,-2,2⟩,⟨0,0,0,0⟩)

def signal (r : Bool) := CornerScalar.joint (LoadedResult.scale r) TwoWays.singlet

/-- A state specification at two disjoint spatial ports. Only the second
port must be filled across the physical handoff. The second way stays at the origin. -/
def ports (s u : TwoWays.Joint2) : JField := fun p q =>
  if q = site then (if p = site then s else if p = port then u else zeroJ) else zeroJ

def loaded (r a : Bool) : St gTwo :=
  (((GridFollower.terminal r a).1.1,ports (signal r) reference),(GridFollower.terminal r a).2)

theorem actual_signal (r a : Bool) : (GridFollower.terminal r a).1.2 = ports (signal r) zeroJ := by
  funext p q
  change CornerScalar.joint (LoadedResult.scale r) (onlyAtJ site site TwoWays.singlet p q) = _
  by_cases hp : p = site <;> by_cases hq : q = site <;>
    simp [onlyAtJ,ports,signal,hp,hq]
  all_goals cases r <;> rfl

theorem only_reference_changes (r a : Bool) :
    (loaded r a).1.2 port site = reference ∧
    (GridFollower.terminal r a).1.2 port site = zeroJ ∧
    (∀ p q, (p,q) ≠ (port,site) → (loaded r a).1.2 p q = (GridFollower.terminal r a).1.2 p q) ∧
    (loaded r a).1.1 = (GridFollower.terminal r a).1.1 ∧ (loaded r a).2 = (GridFollower.terminal r a).2 := by
  rw [actual_signal]
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro p q h
  change ports _ _ p q = _
  by_cases hq : q = site
  · subst q
    have hp : p ≠ port := fun e => h (by rw [e])
    simp [ports,hp]
  · simp [ports,hq]

/-- The two physically separated inputs meet via three already installed first-way grid ticks.
Only the positive first-way heading is needed for this endpoint test. -/
def output (s u : TwoWays.Joint2) (q : V3) := (TicksBeforePair.lap (ports s u) receiver q).1

theorem receiver_values :
    output (signal false) reference site = ⟨0,0,0,0⟩ ∧
    output (signal true) reference site = ⟨0,2,-2,0⟩ ∧
    output (signal false) zeroJ site = ⟨2,-2,2,2⟩ ∧
    output (signal true) zeroJ site = ⟨2,0,0,2⟩ ∧
    output zeroJ reference site = ⟨-2,2,-2,-2⟩ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem away (q : V3) (hq : q ≠ site) (s u : TwoWays.Joint2) :
    output s u q = ⟨0,0,0,0⟩ := by
  simp [output,TicksBeforePair.lap,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,ports,hq,zeroJ]

def arrived (r a : Bool) : St gTwo := (((loaded r a).1.1,TicksBeforePair.lap (loaded r a).1.2),(loaded r a).2)
def make : Fr gTwo gTwo := .grid _ (.mk (0,0) true receiver true)
def readOut : Fr gTwo gTwo := .grid _ (.rd (0,0) true receiver true)
def key := TiedGrid.wayRec true (0,0) receiver true
def address : Rec gTwo := Sum.inl key
def after (r a : Bool) := act make (arrived r a)
def detect : Word Fr gTwo gTwo := .cons make (Word.single readOut)
def word := TicksBeforePair.ticks.append detect

theorem three_ticks (r a : Bool) : Executes step TicksBeforePair.ticks (loaded r a) (arrived r a) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem guard (r a : Bool) : runs make (arrived r a) ↔ r = true := by
  change (∃ q, output (signal r) reference q ≠ (⟨0,0,0,0⟩ : Num4)) ↔ _
  cases r with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨site,by rw [receiver_values.2.1]; decide⟩⟩
  | false =>
    refine ⟨?_,fun h => Bool.noConfusion h⟩
    rintro ⟨q,ne⟩
    by_cases eq : q = site
    · exact (ne (eq ▸ receiver_values.1)).elim
    · exact (ne (away q eq _ _)).elim

theorem registered (r a : Bool) :
    (arrived r a).1.1 key = false ∧ (after r a).1.1 key = true ∧
    ((∃ y, Executes step word (loaded r a) y) ↔ r = true) ∧
    (r = true → Executes step word (loaded r a) (after r a) ∧ step gTwo gTwo readOut (after r a) (after r a)) := by
  have lit : (after r a).1.1 key = true := by
    change Function.update (arrived r a).1.1 key true key = true
    exact Function.update_self ..
  have bright (ok : r = true) : Executes step word (loaded r a) (after r a) :=
    (executes_append step _ _ _ _).mpr ⟨_,three_ticks r a,_,⟨(guard r a).mpr ok,rfl⟩,_,⟨lit,rfl⟩,rfl⟩
  refine ⟨rfl,lit,⟨?_,fun h => ⟨_,bright h⟩⟩,fun h => ⟨bright h,lit,rfl⟩⟩
  rintro ⟨y,run⟩
  obtain ⟨z,fly,_,⟨yes,_⟩,_⟩ := (executes_append step TicksBeforePair.ticks detect _ _).mp run
  obtain ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩ := fly
  exact (guard r a).mp yes


theorem bill : charge word = {address} := by
  rw [word,charge_append,TicksBeforePair.free,Finset.empty_union]
  change ({key} : Finset _).map (inlE gTwo) ∪ (({key} : Finset _).map (inlE gTwo) ∪ ∅) = _
  simp [address,inlE]

theorem fresh : address ∉ resource gTwo (pKeepTwo site).val := by
  rw [ServingMotion.original_records]
  intro h
  rcases Finset.mem_union.mp h with grid | marks
  · obtain ⟨_,hm,e⟩ := Finset.mem_map.mp grid
    cases Finset.mem_singleton.mp hm
    cases e
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp marks
    cases e

/-- All known fragments are priced independently of the missing interface. -/
theorem receiver_bill (r a : Bool) :
    (resource gTwo ⟨gTwo,PortService.history a a r⟩ ∪ charge word) =
      insert address (resource gTwo (pKeepTwo site).val) ∧
    calibration gTwo (insert address (resource gTwo (pKeepTwo site).val)) = 4 := by
  constructor
  · rw [PortService.billed,bill,Finset.union_comm]
    simp
  · have base := ServingMotion.exact_bill site
    unfold calibration at base ⊢
    rw [Finset.card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,base]
    norm_num

theorem task (C : NNReal) (hr : Respects C) (a : Bool) :
    ∀ t ∈ (alignTwo C hr site).carried,
    t.val (APFB01.physicalClass (InClass C gTwo) (after true a)) = true := by
  let y : St gTwo := ((after true a).1,(RouteService.cut true a).2)
  have paid : y.1.1 (pairKey site) = true := by
    change Function.update (arrived true a).1.1 key true (pairKey site) = true
    rw [Function.update_of_ne (show pairKey site ≠ key by decide +kernel)]
    rfl
  exact FamilyRepair.established C hr site y paid

theorem loaded_admitted (C : NNReal) (r a : Bool) :
    InClass C gTwo (loaded r a) ⟨gTwo,word⟩ ↔ r = true := by
  refine ⟨fun h => (registered r a).2.2.1.mp h.1,fun hr => ⟨(registered r a).2.2.1.mpr hr,?_⟩⟩
  change calibration gTwo (charge word) ≤ cap C gTwo
  rw [bill]
  have one : calibration gTwo ({address} : Finset (Rec gTwo)) = 1 := by
    unfold calibration
    rw [Finset.card_singleton,Nat.cast_one]
  rw [one]
  change 1 ≤ C + 2
  exact le_trans (by norm_num : (1 : NNReal) ≤ 2) (le_add_of_nonneg_left (show 0 ≤ C by positivity))

/-- Even operationally equivalent two-port inputs cannot both be supplied by
one native word from the two original finishes with the same mark memory. -/
theorem no_common_loader (C : NNReal) (a : Bool) (w : Word Fr gTwo gTwo) :
    ¬ (∀ r : Bool, ∃ y, Executes step w (GridFollower.terminal r a) y ∧
      APFB01.physicalClass (InClass C gTwo) y = APFB01.physicalClass (InClass C gTwo) (loaded r a)) := by
  intro both
  obtain ⟨yf,ef,cf⟩ := both false
  obtain ⟨yt,et,ct⟩ := both true
  let tail := (pKeepTwo site).val.2.append w
  have keep (r : Bool) : Executes step (pKeepTwo site).val.2 (RouteService.cut r a) (GridFollower.terminal r a) :=
    (ServingMotion.executes_iff site _ _).mpr ⟨rfl,rfl⟩
  have et' : Executes step tail (RouteService.cut true a) yt :=
    (executes_append step _ _ _ _).mpr ⟨_,keep true,et⟩
  have ef' : Executes step tail (RouteService.cut false a) yf :=
    (executes_append step _ _ _ _).mpr ⟨_,keep false,ef⟩
  obtain ⟨_,z,_,_,ez,_,_,_,_,_,c⟩ := FieldContinuation.routed_suffix C true false a tail et'
  have unique {g h : Ctx} (u : Word Fr g h) {x : St g} {y z : St h}
      (left : Executes step u x y) (right : Executes step u x z) : y = z := by
    induction u with
    | nil => exact left.symm.trans right
    | cons f u ih =>
      obtain ⟨_,⟨_,rfl⟩,left⟩ := left
      obtain ⟨_,⟨_,rfl⟩,right⟩ := right
      exact ih left right
  obtain rfl := unique tail ez ef'
  let test : APFB01.PhysicalState (InClass C gTwo) → Prop :=
    Quot.lift (fun x => InClass C gTwo x ⟨gTwo,word⟩) (fun _ _ eq => congrFun eq _)
  have same := congrArg test (ct.symm.trans (c.trans cf))
  change InClass C gTwo (loaded true a) ⟨gTwo,word⟩ = InClass C gTwo (loaded false a) ⟨gTwo,word⟩ at same
  exact Bool.false_ne_true ((loaded_admitted C false a).mp (same.mp ((loaded_admitted C true a).mpr rfl)))

end APFOne.SpatialReceiver
#print axioms APFOne.SpatialReceiver.only_reference_changes
#print axioms APFOne.SpatialReceiver.receiver_values
#print axioms APFOne.SpatialReceiver.registered

#print axioms APFOne.SpatialReceiver.receiver_bill
#print axioms APFOne.SpatialReceiver.task
#print axioms APFOne.SpatialReceiver.no_common_loader
