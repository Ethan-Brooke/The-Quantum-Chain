import PhaseLock
import JointObservation

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.PortExchange (PairState replacePort)

namespace APFOne.TwistedExchange

abbrev Gain := ℤ × ℤ
def mul (u v : Gain) : Gain := (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
def conj (u : Gain) : Gain := (u.1,-u.2)
def normSq (u : Gain) := u.1^2 + u.2^2
def unit (u : Gain) : Prop := normSq u = 1

private theorem assoc (u v w : Gain) : mul (mul u v) w = mul u (mul v w) := by
  apply Prod.ext <;> simp [mul] <;> ring
private theorem comm (u v : Gain) : mul u v = mul v u := by
  apply Prod.ext <;> simp [mul] <;> ring
private theorem right_one (u : Gain) : mul u (1,0) = u := by cases u; simp [mul]
private theorem conjugate_product (u v : Gain) : conj (mul u v) = mul (conj v) (conj u) := by
  apply Prod.ext <;> simp [mul,conj] <;> ring
private theorem twice (u : Gain) : conj (conj u) = u := by cases u; simp [conj]
private theorem inverse (u : Gain) (h : unit u) : mul (conj u) u = (1,0) := by
  change u.1^2 + u.2^2 = 1 at h
  apply Prod.ext <;> simp [mul,conj] <;> nlinarith

private theorem scalar_mul (u v : Gain) (j : TwoWays.Joint2) :
    CornerScalar.joint u (CornerScalar.joint v j) = CornerScalar.joint (mul u v) j := by
  apply Prod.ext <;> apply Num4.ext <;> simp [mul,CornerScalar.joint,CornerScalar.num,TwoWays.cmul] <;> ring

private theorem scalar_one (j : TwoWays.Joint2) : CornerScalar.joint (1,0) j = j := by
  apply Prod.ext <;> apply Num4.ext <;> simp [CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

private theorem scalar_zero (u : Gain) : CornerScalar.joint u zeroJ = zeroJ := by
  simp [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ]

theorem weight_scaled (u : Gain) (j : TwoWays.Joint2) :
    TwoWays.jweight (CornerScalar.joint u j) = normSq u * TwoWays.jweight j := by
  simp [TwoWays.jweight,weight,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,normSq]
  ring

def atPort (z : St gTwo) := z.1.2 SpatialReceiver.port site

/-- Relative calibration on entry, opposite calibration on return. Like the
original raw exchange this specifies a candidate joint action only. -/
def exchange (u : Gain) (x : PairState) : PairState :=
  (replacePort x.1 (CornerScalar.joint u (atPort x.2)),
   replacePort x.2 (CornerScalar.joint (conj u) (atPort x.1)))

theorem straight (x : PairState) : exchange (1,0) x = PortExchange.swap x := by
  change (replacePort _ (CornerScalar.joint (1,0) _),replacePort _ (CornerScalar.joint (1,0) _)) = _
  rw [scalar_one,scalar_one]
  rfl

theorem transferred (u : Gain) (x : PairState) :
    atPort (exchange u x).1 = CornerScalar.joint u (atPort x.2) ∧
    atPort (exchange u x).2 = CornerScalar.joint (conj u) (atPort x.1) := by
  simp [exchange,replacePort,atPort]

theorem locality (u : Gain) (x : PairState) :
    (exchange u x).1.1.1 = x.1.1.1 ∧ (exchange u x).2.1.1 = x.2.1.1 ∧
    (exchange u x).1.2 = x.1.2 ∧ (exchange u x).2.2 = x.2.2 ∧
    ∀ p q, ¬ (p = SpatialReceiver.port ∧ q = site) →
      (exchange u x).1.1.2 p q = x.1.1.2 p q ∧ (exchange u x).2.1.2 p q = x.2.1.2 p q := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro p q elsewhere
  simp [exchange,replacePort,elsewhere]

private theorem reset (z : St gTwo) (v : TwoWays.Joint2) : replacePort (replacePort z v) (atPort z) = z := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  by_cases h : p = SpatialReceiver.port ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    simp [replacePort,atPort]
  · simp [replacePort,h]

theorem involutive (u : Gain) (hu : unit u) (x : PairState) : exchange u (exchange u x) = x := by
  obtain ⟨l,r⟩ := transferred u x
  have rev : mul u (conj u) = (1,0) := (comm _ _).trans (inverse u hu)
  apply Prod.ext
  · change replacePort _ (CornerScalar.joint u (atPort (exchange u x).2)) = _
    rw [r,scalar_mul,rev,scalar_one]
    exact reset _ _
  · change replacePort _ (CornerScalar.joint (conj u) (atPort (exchange u x).1)) = _
    rw [l,scalar_mul,inverse u hu,scalar_one]
    exact reset _ _

theorem conserved (u : Gain) (hu : unit u) (x : PairState) :
    TwoWays.jweight (atPort (exchange u x).1) = TwoWays.jweight (atPort x.2) ∧
    TwoWays.jweight (atPort (exchange u x).2) = TwoWays.jweight (atPort x.1) := by
  have hc : normSq (conj u) = normSq u := by simp [normSq,conj]
  obtain ⟨l,r⟩ := transferred u x
  change normSq u = 1 at hu
  rw [l,r,weight_scaled,weight_scaled,hc,hu,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

theorem nonzero_transferred (u : Gain) (hu : unit u) (x : PairState) :
    (atPort (exchange u x).1 ≠ zeroJ ↔ atPort x.2 ≠ zeroJ) ∧
    (atPort (exchange u x).2 ≠ zeroJ ↔ atPort x.1 ≠ zeroJ) := by
  have nz (k h : Gain) (inv : mul h k = (1,0)) (j : TwoWays.Joint2) :
      CornerScalar.joint k j ≠ zeroJ ↔ j ≠ zeroJ := by
    constructor
    · intro non eq
      exact non (eq ▸ scalar_zero k)
    · intro non eq
      have z := congrArg (CornerScalar.joint h) eq
      rw [scalar_mul,inv,scalar_one,scalar_zero] at z
      exact non z
  rw [(transferred u x).1,(transferred u x).2]
  exact ⟨nz _ _ (inverse u hu) _,nz _ _ ((comm _ _).trans (inverse u hu)) _⟩

def gauges (l r : Gain) (x : PairState) : PairState :=
  (CornerScalar.state l x.1,CornerScalar.state r x.2)

private theorem scaled_replace (z : St gTwo) (g : Gain) (j : TwoWays.Joint2) :
    replacePort (CornerScalar.state g z) (CornerScalar.joint g j) = CornerScalar.state g (replacePort z j) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  by_cases h : p = SpatialReceiver.port ∧ q = site <;> simp [replacePort,CornerScalar.state,CornerScalar.field,h]

/-- One common gain commutes with every member of the family on all raw states. -/
theorem common_action (k g : Gain) (x : PairState) : exchange k (gauges g g x) = gauges g g (exchange k x) := by
  have c (s : Gain) (j : TwoWays.Joint2) :
      CornerScalar.joint s (CornerScalar.joint g j) = CornerScalar.joint g (CornerScalar.joint s j) := by
    rw [scalar_mul,scalar_mul,comm s g]
  apply Prod.ext
  · change replacePort (CornerScalar.state g _) (CornerScalar.joint k (CornerScalar.joint g _)) = _
    rw [c]
    exact scaled_replace _ _ _
  · change replacePort (CornerScalar.state g _) (CornerScalar.joint (conj k) (CornerScalar.joint g _)) = _
    rw [c]
    exact scaled_replace _ _ _

def transported (l k r : Gain) := mul (mul l k) (conj r)

/-- Separate unit choices for the two local frames transport the relative
calibration by l k conjugate(r). This equality is independent of all B06 trials. -/
theorem independent_frames (k l r : Gain) (hl : unit l) (hr : unit r) (x : PairState) :
    exchange (transported l k r) (gauges l r x) = gauges l r (exchange k x) := by
  have gainL : mul (transported l k r) r = mul l k := by
    rw [transported,assoc,inverse r hr,right_one]
  have gainR : mul (conj (transported l k r)) l = mul r (conj k) := by
    rw [transported,conjugate_product,conjugate_product,twice,assoc,assoc,inverse l hl,right_one]
  apply Prod.ext
  · change replacePort (CornerScalar.state l _) (CornerScalar.joint _ (CornerScalar.joint r _)) = _
    rw [scalar_mul,gainL,← scalar_mul]
    exact scaled_replace _ _ _
  · change replacePort (CornerScalar.state r _) (CornerScalar.joint _ (CornerScalar.joint l _)) = _
    rw [scalar_mul,gainR,← scalar_mul]
    exact scaled_replace _ _ _

private theorem zero_components (u v : Gain) (diff : u ≠ v) (x y : ℤ)
    (re : u.1*x-u.2*y = v.1*x-v.2*y) (im : u.1*y+u.2*x = v.1*y+v.2*x) : x = 0 ∧ y = 0 := by
  by_contra bad
  have nz : x*x+y*y ≠ 0 := by
    intro e
    have ax : x*x = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    have ay : y*y = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    exact bad ⟨(mul_eq_zero.mp ax).elim id id,(mul_eq_zero.mp ay).elim id id⟩
  have a : (u.1-v.1)*(x*x+y*y) = 0 := by linear_combination x*re + y*im
  have b : (u.2-v.2)*(x*x+y*y) = 0 := by linear_combination x*im - y*re
  exact diff (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right nz))
    (sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right nz)))

private theorem zero_number (u v : Gain) (diff : u ≠ v) (q : Num4)
    (eq : CornerScalar.num u q = CornerScalar.num v q) : q = ⟨0,0,0,0⟩ := by
  obtain ⟨r,x⟩ := zero_components u v diff q.r q.x (congrArg Num4.r eq) (congrArg Num4.x eq)
  obtain ⟨y,z⟩ := zero_components u v diff q.y q.z (congrArg Num4.y eq) (congrArg Num4.z eq)
  exact Num4.ext r x y z

/-- A single nonzero joint calibrates the raw relative gain independently of
a detector or a B06 target. Its full amplitude is the observable in this lemma. -/
theorem one_nonzero_reference (u v : Gain) (j : TwoWays.Joint2) (nz : j ≠ zeroJ) :
    CornerScalar.joint u j = CornerScalar.joint v j ↔ u = v := by
  refine ⟨?_,fun eq => eq ▸ rfl⟩
  intro same
  by_contra diff
  exact nz (Prod.ext (zero_number u v diff j.1 (congrArg Prod.fst same))
    (zero_number u v diff j.2 (congrArg Prod.snd same)))

theorem transported_iff (l k r c : Gain) (hr : unit r) (j : TwoWays.Joint2) (nz : j ≠ zeroJ) :
    CornerScalar.joint c (CornerScalar.joint r j) = CornerScalar.joint l (CornerScalar.joint k j) ↔
      c = transported l k r := by
  rw [scalar_mul,scalar_mul,one_nonzero_reference _ _ j nz]
  constructor
  · intro eq
    calc
      c = mul (mul c r) (conj r) := by rw [assoc,(comm r (conj r)).trans (inverse r hr),right_one]
      _ = transported l k r := congrArg (fun u => mul u (conj r)) eq
  · rintro rfl
    rw [transported,assoc,inverse r hr,right_one]

def received (k : Gain) (r a b : Bool) := (exchange k (JointObservation.input r a b)).1

theorem actual_ports (k : Gain) (r a b : Bool) : received k r a b = PhaseLock.incoming r a (1,0) k := by
  have supply : atPort (ReferenceEmitter.endState b) = SpatialReceiver.reference := by
    unfold atPort
    rw [ReferenceEmitter.output_field]
    rfl
  have separate : SpatialReceiver.port ≠ site := by decide +kernel
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  change (if p = SpatialReceiver.port ∧ q = site then CornerScalar.joint k (atPort (ReferenceEmitter.endState b))
    else (GridFollower.terminal r a).1.2 p q) =
    SpatialReceiver.ports (CornerScalar.joint (1,0) (SpatialReceiver.signal r))
      (CornerScalar.joint k SpatialReceiver.reference) p q
  rw [supply,SpatialReceiver.actual_signal,scalar_one]
  by_cases h : q = site <;> by_cases i : p = site <;> by_cases j : p = SpatialReceiver.port <;>
    simp [SpatialReceiver.ports,h,i,j,separate,Ne.symm separate]

theorem calibrated_iff (k : Gain) (a b : Bool) :
    (∀ r, Executes step SpatialReceiver.word (received k r a b)
      (act SpatialReceiver.make (PhaseLock.arrived r a (1,0) k)) ↔ r = true) ↔ k = (1,0) := by
  simp only [actual_ports]
  exact PhaseLock.correct_pattern_iff a k

/-- Both native receiver words now create and positively read the same fresh
address, including the route that was dark under the straight exchange. -/
theorem quarter_records_both (r a b : Bool) :
    let t := PhaseLock.arrived r a (1,0) (0,1)
    let y := act SpatialReceiver.make t
    t.1.1 SpatialReceiver.key = false ∧ Executes step SpatialReceiver.word (received (0,1) r a b) y ∧
    y.1.1 SpatialReceiver.key = true ∧ step gTwo gTwo SpatialReceiver.readOut y y := by
  have lit : PhaseLock.row r (1,0) (0,1) ≠ PhaseLock.empty := by
    cases r
    · rw [PhaseLock.relative_quarter.1]
      decide +kernel
    · rw [PhaseLock.relative_quarter.2]
      decide +kernel
  dsimp only
  rw [actual_ports]
  obtain ⟨word,dark,read⟩ := PhaseLock.actual_read_iff r a (1,0) (0,1)
  exact ⟨dark,word.mpr lit,read lit⟩

/-- Same raw named finish and donor, same spatial port, same detector word.
On the unturned signal the straight coupling produces no accepted word,
whereas the quarter-calibrated coupling produces an actual fresh read. -/
theorem different_decisions (a b : Bool) :
    (¬ ∃ y, Executes step SpatialReceiver.word (PortExchange.swap (JointObservation.input false a b)).1 y) ∧
    ∃ y, Executes step SpatialReceiver.word (received (0,1) false a b) y ∧
      y.1.1 SpatialReceiver.key = true ∧ step gTwo gTwo SpatialReceiver.readOut y y := by
  refine ⟨?_,?_⟩
  · rw [JointObservation.loaded]
    intro e
    exact Bool.false_ne_true ((SpatialReceiver.registered false a).2.2.1.mp e)
  · obtain ⟨_,w,key,read⟩ := quarter_records_both false a b
    exact ⟨_,w,key,read⟩

#print axioms different_decisions
#print axioms involutive
#print axioms locality
#print axioms conserved
#print axioms nonzero_transferred
#print axioms common_action
#print axioms independent_frames
#print axioms one_nonzero_reference
#print axioms transported_iff
#print axioms actual_ports
#print axioms calibrated_iff
#print axioms quarter_records_both
end APFOne.TwistedExchange
