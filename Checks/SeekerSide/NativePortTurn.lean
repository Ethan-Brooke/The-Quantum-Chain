import JointObservation
import DonorCalibration

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.PortExchange
open APFOne.TicksBeforePair (site)
open APFMark.Inside (twoModulators)

namespace APFOne.NativePortTurn

abbrev J := TwoWays.Joint2
abbrev Pair := J × J
def negative (a : Num4) : Num4 := ⟨-a.r,-a.x,-a.y,-a.z⟩
def neg (a : J) : J := (negative a.1,negative a.2)
def oriented (v : Pair) : Pair := (v.2,neg v.1)

/-- Two full owner joints take sixteen integer coordinates. The chart
interleaves owners into the four real quarter-turn planes of two grid joints. -/
def lane (u v : Num4) : J := (⟨v.r,u.r,v.x,u.x⟩,⟨v.y,u.y,v.z,u.z⟩)
def left (c : J) : Num4 := ⟨c.1.x,c.1.z,c.2.x,c.2.z⟩
def right (c : J) : Num4 := ⟨c.1.r,c.1.y,c.2.r,c.2.y⟩
def pack (v : Pair) : JField := SpatialReceiver.ports (lane v.1.1 v.2.1) (lane v.1.2 v.2.2)
def unpack (F : JField) : Pair :=
  let c := F site site
  let d := F SpatialReceiver.port site
  ((left c,left d),(right c,right d))

theorem exact_chart (v : Pair) : unpack (pack v) = v := rfl

private theorem lane_turn (u v : Num4) : turnJ (lane u v) = lane v (negative u) := by
  apply Prod.ext <;> apply Num4.ext <;> simp [turnJ,turnInPlace,uTurn,qmul,lane,negative]

theorem packed_turn (v : Pair) : turnField (pack v) = pack (oriented v) := by
  have separated : SpatialReceiver.port ≠ site := by decide +kernel
  funext p q
  by_cases h : q = site <;> by_cases m : p = site <;> by_cases n : p = SpatialReceiver.port <;>
    simp [turnField,pack,SpatialReceiver.ports,h,m,n,separated,oriented,neg,lane_turn] <;> rfl

def blankMarks : APFMark.Words.St twoModulators := (fun _ => .blank,fun _ => .blank)
def clearWire : APFMark.Inside.Wire twoModulators.dims := (fun _ => .blank,fun _ => .blank)
def clear : Fr gTwo gTwo := .marks _ (.wire twoModulators clearWire)
def word : Word Fr gTwo gTwo := .cons knock (.cons clear (.nil _))
def carrier (v : Pair) : St gTwo := (((fun _ => false),pack v),blankMarks)

/-- Both steps are unconditional in the actual context. The second step
redraws the ancillary blank marks after the first step has knocked both rings. -/
theorem run (v : Pair) : Executes step word (carrier v) (carrier (oriented v)) := by
  refine ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,?_⟩
  exact Prod.ext (Prod.ext rfl (packed_turn v)) rfl

def sockets (x : PairState) : Pair :=
  (x.1.1.2 SpatialReceiver.port site,x.2.1.2 SpatialReceiver.port site)
def install (x : PairState) (v : Pair) := (replacePort x.1 v.1,replacePort x.2 v.2)
def shell (x : PairState) := install x (zeroJ,zeroJ)
def decode (s : PairState) (F : JField) := install s (unpack F)

private theorem overlay (x : St gTwo) (v w : J) : replacePort (replacePort x v) w = replacePort x w := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  by_cases h : p = SpatialReceiver.port ∧ q = site <;> simp [replacePort,h]

private theorem reinstall (x : St gTwo) : replacePort x (x.1.2 SpatialReceiver.port site) = x := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  by_cases h : p = SpatialReceiver.port ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    simp [replacePort]
  · simp [replacePort,h]

theorem shell_blank (x : PairState) : sockets (shell x) = (zeroJ,zeroJ) := by
  simp [sockets,shell,install,replacePort]

theorem round_trip (x : PairState) : decode (shell x) (pack (sockets x)) = x := by
  simpa [decode,shell,install,exact_chart,sockets,overlay] using
    Prod.ext (reinstall x.1) (reinstall x.2)

theorem decoded_action (x : PairState) :
    decode (shell x) (turnField (pack (sockets x))) = install x (oriented (sockets x)) := by
  simp [packed_turn,decode,exact_chart,shell,install,overlay]

theorem spectators (x : PairState) :
    let y := decode (shell x) (turnField (pack (sockets x)))
    y.1.1.1 = x.1.1.1 ∧ y.2.1.1 = x.2.1.1 ∧ y.1.2 = x.1.2 ∧ y.2.2 = x.2.2 ∧
    ∀ p q, ¬(p = SpatialReceiver.port ∧ q = site) →
      y.1.1.2 p q = x.1.1.2 p q ∧ y.2.1.2 p q = x.2.1.2 p q := by
  dsimp only
  rw [decoded_action]
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro p q h
  simp [install,replacePort,h]

/-- The reverse sign multiplies the original receiver port, which is zero
at every actual signal finish. The decoded pair is exactly the raw swap there. -/
theorem actual_pair (r a b : Bool) :
    let x := JointObservation.input r a b
    decode (shell x) (turnField (pack (sockets x))) = swap x := by
  dsimp only
  rw [decoded_action]
  have empty := (SpatialReceiver.only_reference_changes r a).2.1
  change (_,replacePort _ (neg ((GridFollower.terminal r a).1.2 SpatialReceiver.port site))) =
    (_,replacePort _ ((GridFollower.terminal r a).1.2 SpatialReceiver.port site))
  rw [empty]
  rfl

theorem actual_read (C : NNReal) (r a b : Bool) :
    let x := JointObservation.input r a b
    let y := decode (shell x) (turnField (pack (sockets x)))
    y.1 = SpatialReceiver.loaded r a ∧
      (InClass C gTwo y.1 ⟨gTwo,SpatialReceiver.word⟩ ↔ r = true) := by
  dsimp only
  rw [actual_pair]
  exact ⟨JointObservation.loaded r a b,JointObservation.actual_decision C r a b⟩

def addresses := (Finset.univ : Finset (Fin (twoModulators.dims.1+1))).map (inrE gTwo)

private theorem clear_price : keptFrag gTwo gTwo gTwo clear = addresses := by
  classical
  have full : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators clearWire) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,rfl,i.isLt,((fun _ => .blank),(fun _ => LawsOfForm.marked)),?_⟩
    fin_cases i <;> decide +kernel
  exact congrArg (Finset.map (inrE gTwo)) full

theorem price : charge word = addresses := by
  change keptFrag _ _ _ knock ∪ (keptFrag _ _ _ clear ∪ ∅) = _
  rw [clear_price,Finset.union_empty]
  apply Finset.union_eq_right.mpr
  intro r h
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
  exact Finset.mem_map_of_mem _ (Finset.mem_univ i)

theorem address_count : addresses.card = 2 := by
  simp only [addresses,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  rfl

theorem admitted (C : NNReal) (v : Pair) : InClass C gTwo (carrier v) ⟨gTwo,word⟩ := by
  refine ⟨⟨_,run v⟩,?_⟩
  change calibration gTwo (charge word) ≤ cap C gTwo
  rw [price]
  change ((addresses.card : ℕ) : NNReal) ≤ C + 2
  rw [address_count]
  exact le_add_of_nonneg_left (show (0 : NNReal) ≤ C from bot_le)

theorem covered : charge word ⊆ resource gTwo (pKeepTwo site).val := by
  rw [price,ServingMotion.original_records]
  exact Finset.subset_union_right

private theorem twice_zero (n : Num4) (h : turnInPlace uTurn (turnInPlace uTurn n) = n) :
    n = (⟨0,0,0,0⟩ : Num4) := by
  have hr := congrArg Num4.r h
  have hx := congrArg Num4.x h
  have hy := congrArg Num4.y h
  have hz := congrArg Num4.z h
  simp [turnInPlace,uTurn,qmul] at hr hx hy hz
  apply Num4.ext <;> dsimp <;> omega

/-- A fixed exact chart cannot conjugate the unrestricted involution X to
one native knock: two knocks give minus the carrier over the integers. -/
theorem no_faithful_bare_swap (E : Pair → JField) (injective : Function.Injective E) :
    ¬ ∀ v : Pair, turnField (E v) = E (v.2,v.1) := by
  intro swaps
  have vanishes (v : Pair) : E v = fun _ _ => zeroJ := by
    have twice : turnField (turnField (E v)) = E v :=
      (congrArg turnField (swaps v)).trans (swaps (v.2,v.1))
    funext p q
    have atCell := congrFun (congrFun twice p) q
    exact Prod.ext (twice_zero _ (congrArg Prod.fst atCell)) (twice_zero _ (congrArg Prod.snd atCell))
  have distinct : (zeroJ,SpatialReceiver.reference) ≠ ((zeroJ,zeroJ) : Pair) := by decide +kernel
  exact distinct (injective ((vanishes _).trans (vanishes _).symm))

private theorem determined {g h : Ctx} (w : Word Fr g h) (x : St g) (y z : St h)
    (hy : Executes step w x y) (hz : Executes step w x z) : y = z := by
  induction w with
  | nil => exact hy.symm.trans hz
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,hy⟩ := hy
    obtain ⟨_,⟨_,rfl⟩,hz⟩ := hz
    exact ih _ _ _ hy hz

/-- Even upstream packing of the shared field onto the receiver cannot be
one local schedule when the same served receiver meets two actual native
donor preparations. Both donor settings are reachable by the existing calibration word. -/
theorem no_separate_packing (r a b : Bool) (s : LocalSchedule) :
    ¬ ∀ n : Fin 4,
      let x : PairState := (GridFollower.terminal r a,DonorCalibration.calibrated b n)
      ∃ y : PairState, s.run x y ∧ y.1.1.2 = pack (sockets x) := by
  intro prepares
  obtain ⟨y,ry,fy⟩ := prepares 0
  obtain ⟨z,rz,fz⟩ := prepares 1
  have equal := determined s.receiver (GridFollower.terminal r a) y.1 z.1
    (project s _ _ ry) (project s _ _ rz)
  have same := congrArg unpack (fy.symm.trans ((congrArg (fun t : St gTwo => t.1.2) equal).trans fz))
  rw [exact_chart,exact_chart] at same
  have second := congrArg Prod.snd same
  change (DonorCalibration.calibrated b 0).1.2 ReferenceEmitter.port site =
    (DonorCalibration.calibrated b 1).1.2 ReferenceEmitter.port site at second
  rw [DonorCalibration.port_value,DonorCalibration.port_value] at second
  exact (by decide +kernel :
    CornerScalar.joint (DonorCalibration.gain 0) ReferenceEmitter.reference ≠
    CornerScalar.joint (DonorCalibration.gain 1) ReferenceEmitter.reference) second

/-- Even for the same actual donor and both signal routes a fixed schedule
on the isolated original grids cannot supply the decoded loaded class. -/
theorem no_separate_contact (C : NNReal) (a b : Bool) (s : LocalSchedule) :
    ¬ ∀ r, let x := JointObservation.input r a b
      ∃ y, s.run x y ∧ APFB01.physicalClass (InClass C gTwo) y.1 =
        APFB01.physicalClass (InClass C gTwo) (decode (shell x) (turnField (pack (sockets x)))).1 := by
  intro all
  apply separate_schedules_insufficient C a s (fun _ => ReferenceEmitter.endState b)
  intro r
  obtain ⟨y,run,eq⟩ := all r
  exact ⟨y,run,by simpa only [actual_pair,JointObservation.loaded] using eq⟩

#print axioms exact_chart
#print axioms run
#print axioms spectators
#print axioms actual_pair
#print axioms actual_read
#print axioms price
#print axioms admitted
#print axioms covered
#print axioms no_faithful_bare_swap
#print axioms no_separate_packing
#print axioms no_separate_contact
end APFOne.NativePortTurn
