import OriginalFlights

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.RecordedArrival

namespace APFOne.OccupiedFlight

/-- Compile a field evolution to the original creating word and two motion
constructors. The chosen final book and marks are restored exactly. -/
theorem execute_flight (p : V3) {g : GCtx} {F : JField} (h : Flight p g F)
    (book : TiedGrid.Rc → Bool) (has : book (pairKey p) = true)
    (marks : APFMark.Words.St gTwo.2) :
    ∃ (w : Word Fr gTwo (g,gTwo.2)) (z : St gTwo),
      z.1.1 (pairKey p) = false ∧
      Executes step w z ((book,F),marks) ∧ charge w = {Sum.inl (pairKey p)} := by
  induction h with
  | meeting J opens =>
    let z : St gTwo := ((Function.update book (pairKey p) false,onlyAtJ p p J),marks)
    refine ⟨Word.single (writer p),z,Function.update_self ..,?_,?_⟩
    · have here : onlyAtJ p p J p p = J := by simp [onlyAtJ]
      have raised : Function.update (Function.update book (pairKey p) false) (pairKey p) true = book := by
        funext r
        by_cases same : r = pairKey p
        · subst r; simpa using has.symm
        · simp [Function.update_of_ne same]
      refine ⟨act (writer p) z,⟨?_,rfl⟩,?_⟩
      · change pairOpen false (onlyAtJ p p J p p)
        simpa only [here] using opens
      · change ((Function.update (Function.update book (pairKey p) false) (pairKey p) true,
          onlyAtJ p p (gainPair false (onlyAtJ p p J p p))),marks) = _
        rw [raised,here]
    · change ({pairKey p} : Finset _).map (inlE gTwo) ∪ ∅ = _
      simp [inlE]
  | @first g F prior ih =>
    obtain ⟨w,z,absent,run,bill⟩ := ih
    let t := Fr.grid gTwo.2 (TiedGrid.Fr.tick1 g)
    refine ⟨w.append (Word.single t),z,absent,
      (executes_append step _ _ _ _).mpr ⟨_,run,_,⟨trivial,rfl⟩,rfl⟩,?_⟩
    rw [charge_append,bill]
    change _ ∪ ((∅ : Finset _).map (inlE gTwo) ∪ ∅) = _
    simp
  | @second g F prior ih =>
    obtain ⟨w,z,absent,run,bill⟩ := ih
    let t := Fr.grid gTwo.2 (TiedGrid.Fr.tick2 g)
    refine ⟨w.append (Word.single t),z,absent,
      (executes_append step _ _ _ _).mpr ⟨_,run,_,⟨trivial,rfl⟩,rfl⟩,?_⟩
    rw [charge_append,bill]
    change _ ∪ ((∅ : Finset _).map (inlE gTwo) ∪ ∅) = _
    simp

/-- Exact criterion for every physical carrier in the original serving
context. Only a nonzero opposed joint and the original two free tick rules
enter the field test. The book, marks, full protocol and paid set stay intact. -/
theorem paid_arrival_iff_flight (C : NNReal) (hC : 1 ≤ C) (p : V3) (t : St gTwo) :
    paidArrival C p t ↔
      ∃ y : St gTwo, APFB01.physicalClass (InClass C gTwo) y =
        APFB01.physicalClass (InClass C gTwo) t ∧ y.1.1 (pairKey p) = true ∧ Flight p (0,0) y.1.2 := by
  constructor
  · rintro ⟨w,z,y,absent,run,same,suffix,_,bill,_⟩
    have present := ((ServingMotion.executes_iff p y _).mp suffix).1
    change charge (w.append (pKeepTwo p).val.2) = _ at bill
    rw [charge_append] at bill
    have bound := Finset.union_eq_right.mp bill
    exact ⟨y,same,present,formation_field p w z y bound run (by simp [absent]) present⟩
  · rintro ⟨y,same,present,generated⟩
    obtain ⟨w,z,absent,run,price⟩ := execute_flight p generated y.1.1 present y.2
    have suffix := (ServingMotion.executes_iff p y _).mpr ⟨present,rfl⟩
    have paid : resource gTwo ⟨gTwo,w.append (pKeepTwo p).val.2⟩ =
        resource gTwo (pKeepTwo p).val := by
      change charge (w.append (pKeepTwo p).val.2) = _
      rw [charge_append,price]
      apply Finset.union_eq_right.mpr
      rw [Finset.singleton_subset_iff]
      change _ ∈ resource gTwo (pKeepTwo p).val
      rw [ServingMotion.original_records]
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩)
    refine ⟨w,z,y,absent,run,same,suffix,⟨⟨_,(executes_append step _ _ _ _).mpr ⟨y,run,suffix⟩⟩,?_⟩,
      paid,paid ▸ ServingMotion.exact_bill p⟩
    rw [paid]
    exact (ServingMotion.admitted_from_start C hC p Finset.univ).2

/-- The actual singleton shipped by the builder is an unconditional case of
the same criterion in its supplied world. -/
theorem actual_singleton_has_origin (C : NNReal) (hC : 1 ≤ C) (p : V3)
    (a : Retarget.Align C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) gTwo)
    (actual : (⟨gTwo,a⟩ : Sigma (Retarget.Align C _)) ∈ actualJointTwo C _ p)
    (t : St gTwo) (rep : APFB01.physicalClass (InClass C gTwo) t = a.carrier) :
    paidArrival C p t := by
  have eq := Set.mem_singleton_iff.mp actual
  have sig : a = alignTwo C _ p := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  subst a
  obtain ⟨w,z,y,absent,run,there,remaining⟩ := named_arrives C hC p
  exact ⟨w,z,y,absent,run,there.trans rep.symm,remaining⟩

#print axioms execute_flight
#print axioms paid_arrival_iff_flight
#print axioms actual_singleton_has_origin
end APFOne.OccupiedFlight
