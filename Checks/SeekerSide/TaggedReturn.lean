import CodedReceiver
import ReferenceNetwork

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
noncomputable section
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFSib.Place APFSib.CZResource APFSib.MTree APFSib.WorldInst APFSib.WorldJoin
open APFOne.QuarterWord APFOne.QuarterRaw APFOne.RegisterTransfer APFOne.CodedReceiver
open APFOne.PortExchange APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.TaggedReturn
abbrev J := TwoWays.Joint2
abbrev Three := J × J × J

private theorem twononzero : scale 2 ≠ 0 := by
  intro zero
  have bad := CodedReceiver.scale_two
  rw [zero] at bad
  norm_num at bad

def integerRow (c : Corners) (a : Fin 2) : Num4 :=
  ⟨⌊(c (a,0)).re⌋,⌊(c (a,0)).im⌋,⌊(c (a,1)).re⌋,⌊(c (a,1)).im⌋⟩
def integerJoint (c : Corners) : J := (integerRow c 0,integerRow c 1)

theorem integral_inverse (j : J) : integerJoint (toC j) = j := by
  rcases j with ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩
  simp [integerJoint,integerRow,toC,cpart]

def tripleCode (v : Three) := encode (toC v.1) (toC v.2.1) (toC v.2.2)
def sample (v : Vector) : Three :=
  (integerJoint (fun h => v ((0,0),h)),integerJoint (fun h => v ((1,0),h)),
   integerJoint (fun h => v ((0,1),h) / scale 2))

theorem raw_inverse (v : Three) : sample (tripleCode v) = v := by
  have third : (fun h => (tripleCode v) ((0,1),h) / scale 2) = toC v.2.2 := by
    funext h
    change (scale 2 * toC v.2.2 h) / scale 2 = _
    exact mul_div_cancel_left₀ _ twononzero
  change (_,_,integerJoint _) = _
  rw [third,integral_inverse]
  change (integerJoint (toC v.1),integerJoint (toC v.2.1),v.2.2) = v
  rw [integral_inverse,integral_inverse]

/-- Any off-code or nonintegral vector is rejected by exact re-encoding,
including a mismatch between the two stored copies of the signal. -/
def checked (v : Vector) : Option Three := by
  classical
  exact if tripleCode (sample v) = v then some (sample v) else none

theorem checked_exact (v : Vector) (t : Three) : checked v = some t ↔ tripleCode t = v := by
  classical
  unfold checked
  split
  next same =>
    constructor
    · intro h
      exact (congrArg tripleCode (Option.some.inj h)).symm.trans same
    · intro h
      rw [← h,raw_inverse]
  next absent =>
    constructor
    · intro bad
      cases bad
    · intro same
      subst v
      exact (absent (congrArg tripleCode (raw_inverse t))).elim

inductive Tag where | moved | held
deriving DecidableEq

def index : Tag → Fin 32 | .moved => 25 | .held => 19
def gain : Tag → ℂ | .moved => scale 48 | .held => -scale 48
def changeTriple : Tag → Three → Three
  | .moved,v => (v.2.1,v.1,v.2.2)
  | .held,v => v
def effect : Tag → PairState → PairState | .moved,x => swap x | .held,x => x

theorem gain_nonzero (t : Tag) : gain t ≠ 0 := by
  have nz : scale 48 ≠ 0 := by
    intro zero
    have bad := branch_scale
    rw [zero] at bad
    norm_num at bad
  cases t <;> simp [gain,nz]

def normalize (tag : Tag) (v : Vector) := (gain tag)⁻¹ • v
theorem extract_branch (tag : Tag) (v : Three) :
    checked (normalize tag (branch (index tag) (tripleCode v))) = some (changeTriple tag v) := by
  apply (checked_exact _ _).mpr
  have equation : branch (index tag) (tripleCode v) = gain tag • tripleCode (changeTriple tag v) := by
    cases tag
    · exact branch25 _ _ _
    · exact branch19 _ _ _
  rw [normalize,equation,smul_smul,inv_mul_cancel₀ (gain_nonzero tag),one_smul]

def dataOf (x : PairState) : Three :=
  (TwistedExchange.atPort x.1,TwistedExchange.atPort x.2,x.1.1.2 site site)
def patch (x : PairState) (v : Three) : PairState :=
  (((x.1.1.1, fun p q =>
    if p = SpatialReceiver.port ∧ q = site then v.1 else
    if p = site ∧ q = site then v.2.2 else x.1.1.2 p q),x.1.2),
    replacePort x.2 v.2.1)
def shell (x : PairState) := patch x (zeroJ,zeroJ,zeroJ)

theorem shell_empty (x : PairState) : dataOf (shell x) = (zeroJ,zeroJ,zeroJ) := rfl

private theorem put_back (tag : Tag) (x : PairState) :
    patch (shell x) (changeTriple tag (dataOf x)) = effect tag x := by
  cases tag <;> apply Prod.ext <;> refine Prod.ext (Prod.ext rfl ?_) rfl <;> funext p q
  all_goals
    by_cases hp : p = SpatialReceiver.port <;> by_cases hs : p = site <;> by_cases hq : q = site <;>
      simp_all [patch,shell,effect,changeTriple,dataOf,PortExchange.swap,replacePort,TwistedExchange.atPort]

def restore (tag : Tag) (retained : PairState) (v : Vector) : Option PairState :=
  (checked (normalize tag v)).map (patch retained)

/-- An exact partial raw decoder on every raw original owner pair. -/
theorem exact_return (tag : Tag) (x : PairState) :
    restore tag (shell x) (branch (index tag) (represented x)) = some (effect tag x) := by
  change (checked (normalize tag (branch (index tag) (tripleCode (dataOf x))))).map _ = _
  rw [extract_branch]
  exact congrArg some (put_back tag x)

theorem same_leaf (tag : Tag) (σ : Fin 4 → Sit) (atOrigin : σ 0 = start) (x : PairState) :
    restore tag (shell x) (Matrix.mulVec (leafKM (oneStep σ) (branchLeaf σ (index tag))) (represented x)) =
      some (effect tag x) := by
  rw [(native_leaf σ (index tag)).1,atOrigin]
  exact exact_return tag x

def bookPair (x : PairState) := (x.1.1.1,x.2.1.1)
def markPair (x : PairState) := (x.1.2,x.2.2)
def bits (x : PairState) := (LawsOfForm.value (x.1.2.2 13),LawsOfForm.value (x.2.2.2 13))

theorem owner_ledgers (tag : Tag) (x : PairState) :
    bookPair (effect tag x) = bookPair x ∧ markPair (effect tag x) = markPair x := by
  cases tag <;> exact ⟨rfl,rfl⟩

theorem setting_bits (tag : Tag) (r a b : Bool) :
    bits (effect tag (JointObservation.input r a b)) = (a,b) := by
  cases tag <;> cases r <;> cases a <;> cases b <;> rfl

/-- The two settings change the physical memories even on the actual
source family. The record books themselves coincide on that family. -/
theorem books_on_trials (r a b u c d : Bool) :
    bookPair (JointObservation.input r a b) = bookPair (JointObservation.input u c d) := rfl

theorem no_register_only_marks (tag : Tag) (r : Bool) :
    ¬ ∃ decode : Vector → Bool × Bool, ∀ a b : Bool,
      decode (branch (index tag) (represented (JointObservation.input r a b))) =
        bits (effect tag (JointObservation.input r a b)) := by
  rintro ⟨read,works⟩
  have left := works false false
  have right := works true true
  rw [CodedReceiver.actual_source,setting_bits] at left right
  cases left.symm.trans right

/-- For arbitrary pairs the original register encoding can also forget an
owner's ledger. Flip one actual grid-book cell while leaving every mode alone. -/
theorem no_register_only_books (tag : Tag) :
    ¬ ∃ read : Vector → Bool, ∀ x : PairState,
      read (branch (index tag) (represented x)) = (effect tag x).1.1.1 SpatialReceiver.key := by
  rintro ⟨read,works⟩
  let x := JointObservation.input false false false
  let y : PairState := (((Function.update x.1.1.1 SpatialReceiver.key true,x.1.1.2),x.1.2),x.2)
  have a := works x
  have b := works y
  have dark : (effect tag x).1.1.1 SpatialReceiver.key = false := by cases tag <;> rfl
  have lit : (effect tag y).1.1.1 SpatialReceiver.key = true := by
    cases tag <;> change Function.update x.1.1.1 SpatialReceiver.key true SpatialReceiver.key = true <;>
      rw [Function.update_self]
  rw [dark] at a
  rw [lit] at b
  exact Bool.false_ne_true (a.symm.trans b)

theorem original_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (r a b : Bool) :
    let x := JointObservation.input r a b
    let y := effect .moved x
    let z := RouteService.start GeometricService.source
    Executes step (PortService.history a a r) z x.1 ∧
    Executes step (ReferenceEmitter.network b) z x.2 ∧
    restore .moved (shell x) (branch 25 (represented x)) = some y ∧
    y.1 = SpatialReceiver.loaded r a ∧
    ((∃ w, Executes step SpatialReceiver.word y.1 w) ↔ r = true) ∧
    (r = true → Executes step SpatialReceiver.word y.1 (SpatialReceiver.after r a) ∧
      step gTwo gTwo SpatialReceiver.readOut (SpatialReceiver.after r a) (SpatialReceiver.after r a) ∧
      ∀ t ∈ (alignTwo C hr site).carried,
        t.val (APFB01.physicalClass (InClass C gTwo) (SpatialReceiver.after r a)) = true) ∧
    resource gTwo ⟨gTwo,PortService.history a a r⟩ = resource gTwo (pKeepTwo site).val ∧
    (ReferenceNetwork.known r a b).card = 9 := by
  dsimp only
  obtain ⟨serve,_,emit,_,load,_,guard,ran⟩ := ReferenceNetwork.trial C hc hr r a b
  exact ⟨serve,emit,exact_return .moved _,load,guard,ran,PortService.billed a a r,ReferenceNetwork.known_bill r a b⟩

#print axioms integral_inverse
#print axioms checked_exact
#print axioms same_leaf
#print axioms exact_return
#print axioms owner_ledgers
#print axioms no_register_only_marks
#print axioms books_on_trials
#print axioms no_register_only_books
#print axioms original_service
end APFOne.TaggedReturn
