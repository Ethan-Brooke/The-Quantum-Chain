import RelativeRecombination
import PhaseRepair

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.OccupiedFlight

namespace APFOne.ServiceMemory

abbrev Inside := Fin (twoModulators.dims.2 + 1)

/-- The complete server sets its listed own cells and passes each internal cell through. -/
theorem inside_through_service (s : St gTwo) (j : Inside) :
    (ServingMotion.finish s).2.2 j = s.2.2 j :=
  a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 j

private theorem own_through_service (s : St gTwo) (i : Fin (twoModulators.dims.1 + 1)) :
    value ((ServingMotion.finish s).2.1 i) = true := by
  change value (drawCell twoModulators.dims s.2
    (.beside (embed (marksAt twoModulators Finset.univ i)) (.var i.val))) = true
  rw [show marksAt twoModulators Finset.univ i = marked by simp [marksAt, APFMark.Listed.marksAt]]
  rfl

/-- On a fixed original grid the exact physical information remaining after full service
is the tuple of internal values, with no condition on the two entering own cells. -/
theorem same_after_service_iff (C : NNReal) (x y : St gTwo) (grid : x.1 = y.1) :
    APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish x) =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish y) ↔
    ∀ j : Inside, value (x.2.2 j) = value (y.2.2 j) := by
  constructor
  · intro same j
    have profile := congrArg (Quot.lift (InClass C gTwo) (fun _ _ k => k)) same
    simpa only [inside_through_service] using
      (ReturnTest.same_profile_reads_all_cells C _ _ profile).2 j
  · intro inside
    apply Quot.sound
    exact ReturnTest.agree_gives_same_profile C _ _ ⟨grid,
      fun i => (own_through_service x i).trans (own_through_service y i).symm,
      fun j => by simpa only [inside_through_service] using inside j⟩

theorem represented_through_service (s : St gTwo) :
    RelativeRecombination.represented (ServingMotion.finish s) =
      RelativeRecombination.represented s := by rfl

/-- The word contains the literal full server first, then a marks-only continuation. -/
def later (p : V3) {m : MCtx} (w : Word APFMark.Words.Fr twoModulators m) :
    Word Fr gTwo ((0,0),m) := (pKeepTwo p).val.2.append (liftMarks (0,0) w)

/-- This holds for *every* later marks experiment, regardless of its length. -/
theorem later_bill (p : V3) {m : MCtx} (w : Word APFMark.Words.Fr twoModulators m) :
    resource gTwo ⟨_,later p w⟩ = resource gTwo (pKeepTwo p).val := by
  change charge ((pKeepTwo p).val.2.append (liftMarks (0,0) w)) = _
  have sub : keptByFragments (Rec := Rec) keptFrag gTwo (@liftMarks (0,0) twoModulators m w) ⊆
      resource gTwo (pKeepTwo p).val := by
    rw [a_carried_marks_word_keeps_what_it_keeps_alone,ServingMotion.original_records]
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact (charge_append ((pKeepTwo p).val.2 : Word Fr gTwo gTwo) (liftMarks (0,0) w)).trans
    (Finset.union_eq_left.mpr sub)

/-- Admission of the complete paid experiment is precisely admission of its later test
from the original service endpoint, once its entering pair record is present. -/
theorem later_runs (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (w : WordFrom APFMark.Words.Fr twoModulators) :
    InClass C gTwo s ⟨_,later p w.2⟩ ↔
    APFMark.Words.InClass twoModulators (ServingMotion.finish s).2 w := by
  rw [← ReturnTest.marks_test C gTwo (ServingMotion.finish s) w]
  have serviceRun := (ServingMotion.executes_iff p s _).mpr ⟨paid,rfl⟩
  constructor
  · rintro ⟨⟨out,run⟩,_⟩
    obtain ⟨cut,service,tail⟩ := (executes_append step _ _ _ _).mp run
    obtain ⟨_,rfl⟩ := (ServingMotion.executes_iff p s cut).mp service
    apply (ReturnTest.marks_test C gTwo _ w).mpr
    apply (APFMark.Words.a_word_can_follow_exactly_when_it_runs _ _ _).mpr
    exact ⟨out.2,((a_marks_word_runs_in_the_one_world_exactly_as_alone _ _ _ _ out).mp tail).1⟩
  · rintro ⟨⟨out,tail⟩,_⟩
    exact ⟨⟨out,(executes_append step _ _ _ _).mpr ⟨_,serviceRun,tail⟩⟩,
      (later_bill p w.2) ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩

/-- A paid single-way grid record is outside the original full bill at any site and heading. -/
theorem way_unbilled (p q : V3) (a : GCtx) (way side : Bool) :
    (Sum.inl (APFPaper6.TiedGrid.wayRec way a q side) : Rec gTwo) ∉
      resource gTwo (pKeepTwo p).val := by
  rw [ServingMotion.original_records]
  simp [inlE,inrE,APFPaper6.TiedGrid.wayRec,APFPaper6.TiedGrid.pairRec]

/-- In particular a single-way grid making anywhere inside a proposed recombiner
irrevocably changes the whole resource account. -/
theorem way_making_changes_bill {a : GCtx} {m : MCtx} {h : Ctx} (p q : V3) (way side : Bool)
    (before : Word Fr gTwo (a,m)) (afterWord : Word Fr (a,m) h) :
    resource gTwo ⟨_,before.append (.cons (.grid m (.mk a way q side)) afterWord)⟩ ≠
    resource gTwo (pKeepTwo p).val := by
  intro same
  apply way_unbilled p q a way side
  rw [← same]
  change Sum.inl _ ∈ charge (before.append _)
  rw [charge_append]
  apply Finset.mem_union_right
  change Sum.inl _ ∈ (keptFrag gTwo _ _ (.grid m (.mk a way q side)) ∪ _)
  exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩)

#print axioms same_after_service_iff
#print axioms represented_through_service
#print axioms later_bill
#print axioms later_runs
#print axioms way_making_changes_bill
end APFOne.ServiceMemory
