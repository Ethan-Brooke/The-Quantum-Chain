import MaintenanceChoice

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter APFOne.OccupiedFlight
namespace APFOne.FirstPairRecord

/-- A product of two independently specified one-way numbers. Reversing the
two discarded entries leaves the two retained entries fixed. -/
def rawJoint (flip : Bool) : TwoWays.Joint2 :=
  if flip then TwoWays.pairOf ⟨1,0,1,0⟩ ⟨-1,0,1,0⟩
  else TwoWays.pairOf ⟨1,0,-1,0⟩ ⟨1,0,1,0⟩

/-- The grid record book is empty and the only occupied cell holds the product.
The two spectator modulators can carry any original preparation. -/
def start (p : V3) (flip : Bool) (marks : APFMark.Words.St twoModulators) : St gTwo :=
  ((fun _ => false, onlyAtJ p p (rawJoint flip)), marks)

def target (p : V3) (marks : APFMark.Words.St twoModulators) : St gTwo :=
  (TiedGrid.occ p, marks)

/-- The actual opposed parity operation copies the two off-diagonal amplitude
entries of any joint; the four scalar coordinates are never added together. -/
theorem filter_entries (J : TwoWays.Joint2) :
    gainPair false J = (⟨0,0,J.1.y,J.1.z⟩,⟨J.2.r,J.2.x,0,0⟩) := rfl

theorem genuine_formation (flip : Bool) :
    (∀ a b, TiedGrid.canBe (rawJoint flip) (a,b)) ∧
    (∀ u, pairOpen u (rawJoint flip)) ∧
    gainPair false (rawJoint flip) = TwoWays.singlet ∧
    (∀ a b, TiedGrid.canBe (TwoWays.singlet) (a,b) ↔ b = !a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b
    cases flip <;> cases a <;> cases b <;>
      simp [TiedGrid.canBe,rawJoint,TwoWays.pairOf,TwoWays.cmul,TwoWays.firstOpen,
        TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen]
  · intro u
    cases flip <;> cases u <;> simp [pairOpen,gainPair,rawJoint,TwoWays.pairOf,TwoWays.cmul,zeroJ]
  · cases flip <;> rfl
  · intro a b
    cases a <;> cases b <;> simp [TiedGrid.canBe,TwoWays.singlet,TwoWays.firstOpen,
      TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen]

theorem distinct_products : rawJoint false ≠ rawJoint true := by decide +kernel

private theorem writes (p : V3) (flip : Bool) (marks : APFMark.Words.St twoModulators) :
    step gTwo gTwo (writer p) (start p flip marks) (target p marks) := by
  constructor
  · change pairOpen false (onlyAtJ p p (rawJoint flip) p p)
    simpa only [onlyAtJ,true_and,if_true] using (genuine_formation flip).2.1 false
  · symm
    refine Prod.ext ?_ rfl
    apply Prod.ext
    · change Function.update (fun _ => false) (pairKey p) true =
        fun r => decide (r = pairKey p)
      funext r
      by_cases h : r = pairKey p
      · subst r; simp
      · simp [h]
    · change madePairF p false (onlyAtJ p p (rawJoint flip)) = tiedAt p
      simp [madePairF,onlyAtJ,tiedAt,(genuine_formation flip).2.2.1]

/-- From this raw product, the very first executed fragment creates the
original opposed-pair record. The unchanged full named server then runs on
the precise target and achieves the whole carried task at its own price. -/
theorem first_writer_full_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (p : V3) (flip : Bool) (marks : APFMark.Words.St twoModulators) :
    let a := start p flip marks
    let x := target p marks
    let y := ServingMotion.finish x
    (∀ r, a.1.1 r = false) ∧ x.1.1 (pairKey p) = true ∧
    step gTwo gTwo (writer p) a x ∧ x.2 = a.2 ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    Executes step (pKeepTwo p).val.2 x y ∧
    InClass C gTwo x (pKeepTwo p).val ∧
    Executes step (writeServe p) a y ∧ InClass C gTwo a ⟨gTwo,writeServe p⟩ ∧
    (∀ t ∈ (alignTwo C hr p).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    resource gTwo ⟨gTwo,writeServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,writeServe p⟩) = 3 := by
  dsimp only
  have paid : (target p marks).1.1 (pairKey p) = true := decide_eq_true rfl
  have write := writes p flip marks
  have serve := (ServingMotion.executes_iff p _ _).mpr ⟨paid,rfl⟩
  have whole : Executes step (writeServe p) (start p flip marks) (ServingMotion.finish (target p marks)) :=
    ⟨_,write,serve⟩
  have bill := bill_at_every_phase 0 p
  have price := (ServingMotion.admitted_from_start C hc p Finset.univ).2
  refine ⟨fun _ => rfl,paid,write,rfl,InstalledUse.full_joint_with_actual_use C hr p,serve,
    ⟨⟨_,serve⟩,price⟩,whole,⟨⟨_,whole⟩,bill ▸ price⟩,
    FamilyRepair.established C hr p _ paid,bill,?_⟩
  change calibration gTwo (resource gTwo ⟨gTwo,afterKnocks 0 (writeServe p)⟩) = 3
  rw [bill]
  exact ServingMotion.exact_bill p

/-- With the named marks the intermediate raw state really is the specified
occupant. With both listed marks blank the very same word raises all three
carried readings, starting with no grid book entries. -/
theorem named_and_blank (p : V3) (flip : Bool) :
    step gTwo gTwo (writer p) (start p flip (occTwo p).2) (occTwo p) ∧
    (∀ i, (dMarksTwo i).val (start p flip (ServingMotion.start p ∅).2) = false ∧
      (dMarksTwo i).val (ServingMotion.finish (ServingMotion.start p ∅)) = true) ∧
    (dGridTwo p).val (start p flip (ServingMotion.start p ∅).2) = false ∧
    (dGridTwo p).val (ServingMotion.finish (ServingMotion.start p ∅)) = true := by
  exact ⟨writes p flip _,(ServingMotion.both_sides_change p).2.2,rfl,decide_eq_true rfl⟩

/-- The complete writer-and-keeper word itself qualifies as an original
protocol. Both its first grid operation and its read keep the one named
grid record; the original marks suffix is unchanged. -/
def fullProtocol (p : V3) : Pr gTwo :=
  ⟨⟨gTwo, writeServe p⟩, by
    let gridWord : Word TiedGrid.Fr (0,0) (0,0) :=
      .cons (.mkPair (0,0) p false) (TiedGrid.pKeep p).val.2
    refine ⟨⟨(0,0),gridWord⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr
    change r ∈ ({pairKey p} : Finset _) ∪ ({pairKey p} ∪ ∅) at hr
    have key : r = pairKey p := by simpa using hr
    exact ⟨Sum.inr (p,false),key⟩⟩

/-- The complete word and its named serving suffix have exactly the same
record support for *every* original distinction. Both belong to the original
full actual-use joint task. -/
theorem complete_joint (C : NNReal) (hr : Respects C) (p : V3) :
    (∀ D : Dist gTwo, supportOf gTwo (fullProtocol p) D = supportOf gTwo (pKeepTwo p) D) ∧
    fullProtocol p ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried := by
  have bill : resource gTwo (fullProtocol p).val = resource gTwo (pKeepTwo p).val :=
    bill_at_every_phase 0 p
  have maintained : maint gTwo (fullProtocol p) = maint gTwo (pKeepTwo p) :=
    congrArg (fun rs : Finset (Rec gTwo) => (rs : Set (Rec gTwo))) bill
  have support (D : Dist gTwo) : supportOf gTwo (fullProtocol p) D = supportOf gTwo (pKeepTwo p) D := by
    simp only [supportOf,maintained]
  refine ⟨support,?_⟩
  intro t ht
  obtain ⟨w,sub,read,use⟩ := InstalledUse.full_joint_with_actual_use C hr p t ht
  refine ⟨w,maintained.symm ▸ sub,read,?_⟩
  exact use.trans (support _).symm

/-- Keep the same physical relative-sign change in the two opposed
contributions. The native parity filter copies both amplitudes; its recorded
side and retained weight are identical for either sign. A later two-way
change of basis can distinguish the signs, so the retained states differ. -/
def controlInput (negative : Bool) : TwoWays.Joint2 :=
  TwoWays.pairOf ⟨1,0,if negative then -1 else 1,0⟩ ⟨1,0,1,0⟩

theorem control_sign (negative : Bool) :
    let selected := gainPair false (controlInput negative)
    (∀ b, pairOpen b (controlInput negative)) ∧ TwoWays.jweight selected = 2 ∧
    selected.1.y = 1 ∧ selected.2.r = (if negative then -1 else 1) ∧
    (∀ b, pairOpen b (TwoWays.turnBoth selected) ↔ b = !negative) := by
  cases negative <;>
    refine ⟨?_,rfl,rfl,rfl,?_⟩
  all_goals intro b
  all_goals cases b <;> simp [pairOpen,controlInput,gainPair,zeroJ,TwoWays.turnBoth,
    TwoWays.actFirst,TwoWays.actSecond,TwoWays.opOn,TwoWays.cmul,TwoWays.pairOf,
    APFPaper6.TurnRule3.nadd]

/-- The literal keeper reads the token upon entry. When the pair book is
empty it cannot be the word that formed the pair. Observing the successful
combined protocol never identifies it with the named suffix. -/
theorem keeper_cannot_start_before_write (C : NNReal) (hc : 1 ≤ C) (p : V3)
    (flip : Bool) (marks : APFMark.Words.St twoModulators) :
    ¬ InClass C gTwo (start p flip marks) (pKeepTwo p).val ∧
    ¬ ∃ y, Executes step (pKeepTwo p).val.2 (start p flip marks) y := by
  constructor
  · intro h
    exact Bool.noConfusion ((BookPersistence.full_service_detects_bit C hc p _).mp h)
  · rintro ⟨y,h⟩
    exact Bool.noConfusion ((ServingMotion.executes_iff p _ y).mp h).1

/-- Connect the construction to the original named carrier of the installed
proposed B06 reading under the same cap. Both the composite and its exact
serving suffix belong to that alignment's full joint class. -/
theorem at_scoped_witness (C : NNReal) (hc : 1 ≤ C) (p : V3) (flip : Bool) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let a := Retarget.alignment C hr p (tiedAt p)
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧
    a.carrier = APFB01.physicalClass (InClass C gTwo) (occTwo p) ∧
    step gTwo gTwo (writer p) (start p flip (occTwo p).2) (occTwo p) ∧
    fullProtocol p ∈ Retarget.joints C hr gTwo a.carried ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo a.carried := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  have installed := Retarget.field_transfer_from_pass223 C hc p (tiedAt p)
  exact ⟨installed.1,rfl,(named_and_blank p flip).1,(complete_joint C hr p).2,installed.2.1⟩

#print axioms at_scoped_witness

#print axioms keeper_cannot_start_before_write

#print axioms control_sign

#print axioms complete_joint

#print axioms filter_entries
#print axioms genuine_formation
#print axioms distinct_products
#print axioms first_writer_full_service
#print axioms named_and_blank
end APFOne.FirstPairRecord
