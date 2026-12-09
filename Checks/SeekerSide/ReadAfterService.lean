import ServiceMemory

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.ServiceMemory
namespace APFOne.ReadAfterService

/-- Borrow one listed mark as the guarded read's answer, leaving every internal cell alone. -/
def showOnOwn (e : Expr) : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then e else .var i.val, fun j => .var (2+j.val))

def test (e : Expr) : Word APFMark.Words.Fr twoModulators twoModulators :=
  .cons (.wire twoModulators (showOnOwn e)) (.single (.read twoModulators 0))

def written (s : St gTwo) (e : Expr) : St gTwo :=
  (s.1,runWire _ (showOnOwn e) s.2)

def checkAndReturn (p : V3) (e : Expr) : Word Fr gTwo gTwo :=
  (later p (test e)).append (pKeepTwo p).val.2

private theorem test_runs (e : Expr) (s out : St gTwo) :
    Executes step (liftMarks (0,0) (test e)) s out ↔
      value (drawCell _ s.2 e) = true ∧ out = written s e := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨ok,rfl⟩,rfl⟩

theorem check_bill (p : V3) (e : Expr) :
    resource gTwo ⟨_,checkAndReturn p e⟩ = resource gTwo (pKeepTwo p).val := by
  have bill := later_bill p (test e)
  change charge (later p (test e)) = charge (pKeepTwo p).val.2 at bill
  exact (charge_append (later p (test e)) ((pKeepTwo p).val.2 : Word Fr gTwo gTwo)).trans
    ((congrArg (fun k => k ∪ charge (pKeepTwo p).val.2) bill).trans (Finset.union_self _))

/-- The read takes place after the unmodified full server. The second execution of the
same server restores its original physical endpoint on the successful branch. -/
theorem reads_after_full_service (C : NNReal) (hc : 1 ≤ C) (p : V3) (e : Expr)
    (s : St gTwo) (paid : s.1.1 (pairKey p) = true) :
    let cut := ServingMotion.finish s
    let out := ServingMotion.finish (written cut e)
    APFB01.physicalClass (InClass C gTwo) out = APFB01.physicalClass (InClass C gTwo) cut ∧
    (Executes step (checkAndReturn p e) s out ↔ value (drawCell _ cut.2 e) = true) ∧
    (InClass C gTwo s ⟨gTwo,checkAndReturn p e⟩ ↔ value (drawCell _ cut.2 e) = true) ∧
    resource gTwo ⟨gTwo,checkAndReturn p e⟩ = resource gTwo (pKeepTwo p).val := by
  dsimp only
  let cut := ServingMotion.finish s
  let out := ServingMotion.finish (written cut e)
  have firstRun := (ServingMotion.executes_iff p s cut).mpr ⟨paid,rfl⟩
  have finalRun := (ServingMotion.executes_iff p (written cut e) out).mpr ⟨paid,rfl⟩
  have restored : APFB01.physicalClass (InClass C gTwo) out = APFB01.physicalClass (InClass C gTwo) cut := by
    apply (same_after_service_iff C (written cut e) s rfl).mpr
    intro j
    exact congrArg value ((a_cell_off_the_list_drawn_is_that_cell twoModulators.dims cut.2 j).trans
      (inside_through_service s j))
  have extract (z : St gTwo) (run : Executes step (checkAndReturn p e) s z) :
      value (drawCell _ cut.2 e) = true := by
    obtain ⟨mid,h,_⟩ := (executes_append step _ _ _ _).mp run
    obtain ⟨entry,service,readRun⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨_,rfl⟩ := (ServingMotion.executes_iff p s entry).mp service
    exact ((test_runs e cut mid).mp readRun).1
  have build (ok : value (drawCell _ cut.2 e) = true) : Executes step (checkAndReturn p e) s out :=
    (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,firstRun,(test_runs e cut _).mpr ⟨ok,rfl⟩⟩,finalRun⟩
  refine ⟨restored,⟨extract out,build⟩,⟨?_,?_⟩,check_bill p e⟩
  · rintro ⟨⟨z,h⟩,_⟩
    exact extract z h
  · intro ok
    exact ⟨⟨_,build ok⟩,(check_bill p e) ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩

#print axioms check_bill
#print axioms reads_after_full_service
end APFOne.ReadAfterService
