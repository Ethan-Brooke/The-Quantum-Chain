import TurnWriter

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.TurnWriter

abbrev pairKey (p : V3) := APFPaper6.TiedGrid.pairRec (0,0) p false
def mate (p : V3) (x : St gTwo) : St gTwo :=
  ((Function.update x.1.1 (pairKey p) false,x.1.2),x.2)

private theorem field_of_an_output_is_fixed (p : V3) (x : St gTwo) :
    madePairF p false (act (writer p) x).1.2 = (act (writer p) x).1.2 := by
  change madePairF p false (madePairF p false x.1.2) = madePairF p false x.1.2
  funext v w
  simp [madePairF,onlyAtJ,gainPair]

private theorem restores (p : V3) (x : St gTwo) (paid : x.1.1 (pairKey p) = true)
    (fixed : madePairF p false x.1.2 = x.1.2) : act (writer p) (mate p x) = x := by
  refine Prod.ext (Prod.ext ?_ fixed) rfl
  change Function.update (Function.update x.1.1 (pairKey p) false) (pairKey p) true = x.1.1
  funext r
  by_cases h : r = pairKey p
  · subst r
    simpa only [Function.update_self] using paid.symm
  · simp [Function.update_of_ne h]

/-- A phase detour reaches exactly the original state iff the unturned writer
already repairs the mate and the detour fixes the whole target, including its marks. -/
theorem exact_cut_iff (p : V3) (x : St gTwo) (paid : x.1.1 (pairKey p) = true) (n : Nat) :
    Executes step (afterKnocks n (Word.single (writer p))) (mate p x) x ↔
      openPairAt p false x.1.2 ∧ madePairF p false x.1.2 = x.1.2 ∧ orbit n x = x := by
  constructor
  · intro he
    obtain ⟨guard,ep⟩ := (writer_after_knocks_iff n p _ _).mp he
    have endState : x = act (writer p) (orbit n (mate p x)) :=
      ep.trans (commutes_at_every_phase n p (mate p x)).symm
    have fixed : madePairF p false x.1.2 = x.1.2 := by
      conv => lhs; rw [endState]
      exact (field_of_an_output_is_fixed p _).trans (congrArg (fun z : St gTwo => z.1.2) endState.symm)
    rw [restores p x paid fixed] at ep
    exact ⟨guard,fixed,ep.symm⟩
  · rintro ⟨guard,fixed,phase⟩
    apply (writer_after_knocks_iff n p _ _).mpr
    exact ⟨guard,by rw [restores p x paid fixed,phase]⟩

theorem some_phase_iff_direct (p : V3) (x : St gTwo) (paid : x.1.1 (pairKey p) = true) :
    (∃ n, Executes step (afterKnocks n (Word.single (writer p))) (mate p x) x) ↔
      Executes step (Word.single (writer p)) (mate p x) x := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨guard,fixed,_⟩ := (exact_cut_iff p x paid n).mp run
    exact (exact_cut_iff p x paid 0).mpr ⟨guard,fixed,rfl⟩
  · exact fun run => ⟨0,run⟩

/-- A target with both pair sides supported. Only its field differs from the
builder's named state. Its original book and two-modulator preparation are retained. -/
def bothField (p : V3) : JField :=
  onlyAtJ p p (⟨1,0,1,0⟩,⟨1,0,0,0⟩)

noncomputable def mixedTarget (p : V3) : St gTwo :=
  (((occTwo p).1.1,bothField p),(occTwo p).2)

def equalTest (p : V3) : WordFrom Fr gTwo :=
  ⟨gTwo,Word.single (.grid _ (.mkPair (0,0) p true))⟩

theorem test_iff (C : NNReal) (hC : 1 ≤ C) (p : V3) (x : St gTwo) :
    InClass C gTwo x (equalTest p) ↔ openPairAt p true x.1.2 := by
  constructor
  · rintro ⟨⟨_,_,⟨hg,_⟩,_⟩,_⟩
    exact hg
  · intro hg
    refine ⟨⟨_,_,⟨hg,rfl⟩,rfl⟩,?_⟩
    change ((((( {APFPaper6.TiedGrid.pairRec (0,0) p true} : Finset _).map (inlE gTwo)) ∪ ∅).card : ℕ) : NNReal) ≤ _
    simpa [cap] using hC.trans (le_add_of_nonneg_right (show (0 : NNReal) ≤ APFMark.Words.cap gTwo.2 by positivity))

private theorem no_equal_after_write (p : V3) (x : St gTwo) :
    ¬ openPairAt p true (act (writer p) x).1.2 := by
  change ¬ openPairAt p true (madePairF p false x.1.2)
  simp [openPairAt,pairOpen,madePairF,onlyAtJ,gainPair,zeroJ]

private theorem mixed_open (p : V3) (b : Bool) : openPairAt p b (bothField p) := by
  cases b <;> simp [openPairAt,pairOpen,bothField,onlyAtJ,gainPair,zeroJ]

/-- From the literal mate the same paid writer and full serving word work at
every phase, yet every writer cut is physically distinguishable from this target.
The common test is available separately and is not included in the service bill. -/
theorem mixed_serves_but_misses (C : NNReal) (hC : 1 ≤ C) (p : V3) (n : Nat) :
    let x := mixedTarget p
    let z := mate p x
    InClass C gTwo x (pKeepTwo p).val ∧
    InClass C gTwo z ⟨gTwo,afterKnocks n (writeServe p)⟩ ∧
    resource gTwo ⟨gTwo,afterKnocks n (writeServe p)⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,afterKnocks n (writeServe p)⟩) = 3 ∧
    ∀ y, Executes step (afterKnocks n (Word.single (writer p))) z y →
      InClass C gTwo y ≠ InClass C gTwo x := by
  dsimp only
  refine ⟨⟨⟨_,(ServingMotion.executes_iff _ _ _).mpr ⟨decide_eq_true rfl,rfl⟩⟩,
    (ServingMotion.admitted_from_start C hC p Finset.univ).2⟩,
    (write_serve_iff C hC n p _).mpr (mixed_open p false), bill_at_every_phase n p,?_,?_⟩
  · rw [bill_at_every_phase,ServingMotion.exact_bill]
  · intro y run eq
    have ey := ((writer_after_knocks_iff n p _ _).mp run).2.trans (commutes_at_every_phase n p _).symm
    have ht : InClass C gTwo (mixedTarget p) (equalTest p) := (test_iff C hC p _).mpr (mixed_open p true)
    rw [← eq] at ht
    exact no_equal_after_write p _ (ey ▸ (test_iff C hC p y).mp ht)

#print axioms some_phase_iff_direct
#print axioms exact_cut_iff
#print axioms mixed_serves_but_misses
end APFOne.TurnWriter
