import AddressedExchange

/-! The Codebank greybody check applies [[√G,√(1−G)],[√(1−G),−√G]] to two
channels. Apply that formula at a specified pair of grid cells, componentwise, and
only reinstall outputs that exactly represent integer grid joints. -/
set_option autoImplicit false
set_option maxRecDepth 30000
noncomputable section
open APFPaper6 APFPaper6.TwoWaysGrid APFSib.Place
open APFOne.AddressedExchange APFOne.PortExchange APFOne.CodedReceiver
open APFOne.TicksBeforePair (low high)
namespace APFOne.ChannelContact

abbrev Rails := Corners × Corners

def chart (z : Values) : Rails := (toC z.1,toC z.2)
def mix (G : ℝ) (v : Rails) : Rails :=
  (fun i => (Real.sqrt G : ℂ) * v.1 i + (Real.sqrt (1-G) : ℂ) * v.2 i,
   fun i => (Real.sqrt (1-G) : ℂ) * v.1 i - (Real.sqrt G : ℂ) * v.2 i)

private def sample (v : Rails) : Values := (TaggedReturn.integerJoint v.1,TaggedReturn.integerJoint v.2)
private def checked (v : Rails) : Option Values := by
  classical
  exact if chart (sample v) = v then some (sample v) else none

private theorem inverse (z : Values) : sample (chart z) = z := by
  simp [chart,sample,TaggedReturn.integral_inverse]

private theorem check_spec (v : Rails) (z : Values) : checked v = some z ↔ chart z = v := by
  classical
  unfold checked
  split
  · rename_i h
    constructor
    · rintro e
      exact (congrArg chart (Option.some.inj e)).symm.trans h
    · intro e
      exact congrArg some ((congrArg sample e).symm.trans (inverse z))
  · rename_i h
    constructor
    · intro e; cases e
    · rintro rfl
      exact (h (congrArg chart (inverse z))).elim

/-- Reinstall the *exact* integral channel outputs into the two selected slots. -/
def applyAt (G : ℝ) (k : Addr) (x : PairState) : Option PairState :=
  (checked (mix G (chart (data k x)))).map (patch k x)

theorem zero_action (v : Rails) : mix 0 v = v.swap := by
  apply Prod.ext <;> funext i <;> simp [mix]

theorem exchange (k : Addr) (x : PairState) : applyAt 0 k x = some (slot k x) := by
  have eq : checked (mix 0 (chart (data k x))) = some (data k x).swap :=
    (check_spec _ _).2 (by rw [zero_action] <;> rfl)
  simp [applyAt,eq,slot]

theorem remainder (j k : Addr) (x : PairState) (other : j ≠ k) :
    data j (slot k x) = data j x ∧
    TaggedReturn.bookPair (slot k x) = TaggedReturn.bookPair x ∧
    TaggedReturn.markPair (slot k x) = TaggedReturn.markPair x :=
  ⟨by simp [action,other],rfl,rfl⟩

theorem reverse (k : Addr) (x : PairState) :
    applyAt 0 k (slot k x) = some x := by
  rw [exchange]
  apply congrArg some
  symm
  apply (uniquely k (slot k x) x).2
  refine ⟨rfl,rfl,?_⟩
  intro j
  by_cases h : j = k <;> simp [action,h]

theorem receiver_port (x : PairState) : applyAt 0 receiver x = some (PortExchange.swap x) := by
  rw [exchange,port]

private theorem chart_read {G : ℝ} {k : Addr} {x y : PairState} (served : applyAt G k x = some y) :
    chart (data k y) = mix G (chart (data k x)) := by
  let v := mix G (chart (data k x))
  change (checked v).map (patch k x) = some y at served
  cases h : checked v with
  | none => simp [h] at served
  | some z =>
    have ey : patch k x z = y := by simpa [h] using served
    subst y
    have read : data k (patch k x z) = z := by
      obtain ⟨p,q⟩ := k
      simp [patch,data,put]
    rw [read]
    exact (check_spec v z).1 h

/-- On a nonempty input facing a vacancy the first output can be exactly zero
only if the Codebank transmission parameter is zero. -/
theorem vacancy (G : ℝ) (hG : G ∈ Set.Icc (0:ℝ) 1) (v : Corners) (nz : v ≠ 0) :
    mix G (v,0) = (0,v) ↔ G = 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! all
      exact nz (funext all)
    have eq := congrFun (congrArg Prod.fst h) i
    have m : (Real.sqrt G : ℂ) * v i = 0 := by simpa [mix] using eq
    have z : (Real.sqrt G : ℂ) = 0 := (mul_eq_zero.mp m).resolve_right hi
    have zr : Real.sqrt G = 0 := by exact_mod_cast z
    nlinarith [Real.sq_sqrt hG.1]
  · rintro rfl
    exact zero_action _

private theorem toC_zero : toC zeroJ = 0 := by
  funext w
  obtain ⟨a,b⟩ := w
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> norm_num [toC,cpart,zeroJ]

theorem physical_vacancy (G : ℝ) (hG : G ∈ Set.Icc (0:ℝ) 1) (k : Addr) (x : PairState)
    (vacant : (data k x).2 = zeroJ) (occupied : (data k x).1 ≠ zeroJ) :
    applyAt G k x = some (slot k x) ↔ G = 0 := by
  constructor
  · intro h
    have e := (chart_read h).symm
    rw [action,if_pos rfl] at e
    change mix G (toC (data k x).1,toC (data k x).2) = (toC (data k x).2,toC (data k x).1) at e
    rw [vacant,toC_zero] at e
    apply (vacancy G hG _ ?_).1 e
    intro eq
    apply occupied
    have := congrArg TaggedReturn.integerJoint (eq.trans toC_zero.symm)
    simpa only [TaggedReturn.integral_inverse] using this
  · rintro rfl
    exact exchange k x

theorem named_aperture : ((low,high) : Addr) ∈ RemotePartition.apertures := by decide +kernel

/-- At this installed aperture the turned original prewrite input has a second-row
real component of two. The second full grid starts blank. -/
theorem turned_aperture (G : ℝ) (hG : G ∈ Set.Icc (0:ℝ) 1) (a : Bool) (m : ReferenceEmitter.Marks) :
    let k : Addr := (low,high)
    let x : PairState := (WriterBoundary.arrival true a, RemoteSwitch.empty m)
    applyAt G k x = some (slot k x) ↔ G = 0 := by
  dsimp only
  apply physical_vacancy G hG _ _ rfl
  intro eq
  have e := congrArg (fun j : TwoWays.Joint2 => j.2.r) eq
  change (2 : ℤ) = 0 at e
  omega

end APFOne.ChannelContact
#print axioms APFOne.ChannelContact.exchange
#print axioms APFOne.ChannelContact.reverse
#print axioms APFOne.ChannelContact.remainder
#print axioms APFOne.ChannelContact.receiver_port
#print axioms APFOne.ChannelContact.physical_vacancy
#print axioms APFOne.ChannelContact.turned_aperture
