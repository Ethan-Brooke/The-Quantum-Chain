import ActualUse
import Definitions.Def_APFB06_SentenceElevenReadNarrowOffTheHistory

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.ServingMotion

namespace APFOne.Retarget

abbrev domain (C : NNReal) (hr : Respects C) (g : Ctx) :=
  APFB06.physicalDomain (InClass C g) (Delta g) (hr g)

abbrev tasks (C : NNReal) (hr : Respects C) (g : Ctx) :=
  APFB06.taskEquiv (InClass C g) (Delta g) (hr g)

abbrev Align (C : NNReal) (hr : Respects C) (g : Ctx) :=
  APFB06.OriginalAlignment (InClass C g) (domain C hr g)

abbrev joints (C : NNReal) (hr : Respects C) (g : Ctx) :=
  APFB06.extensionalJoint (maint g)
    (fun p s t => suff g p s (tasks C hr g t))
    (fun p t s => usesActual g p (tasks C hr g t) s)

abbrev Proposed (C : NNReal) (hr : Respects C) (actual : Set (Sigma (Align C hr))) : Prop :=
  APFB06.AmendedB06_proposed_bill_on_processes_narrow (Record := Rec) step resource calibration (cap C)
    (domain C hr) protocols (joints C hr) actual keptFrag
    (fun g p s t => suff g p s (tasks C hr g t))
    (fun g p t s => usesActual g p (tasks C hr g t) s)
    (fun _ _ => True) (fun _ => 1)

abbrev Wide (C : NNReal) (hr : Respects C) (actual : Set (Sigma (Align C hr))) : Prop :=
  APFB06.AmendedB06_proposed_bill_on_processes (Record := Rec) step resource calibration (cap C)
    (domain C hr) protocols (joints C hr) actual keptFrag
    (fun g p s t => suff g p s (tasks C hr g t))
    (fun g p t s => usesActual g p (tasks C hr g t) s)
    (fun _ _ => True) (fun _ => 1)

/-- Keep the original complete existential protocol witness through the transfer. -/
theorem transfer (C : NNReal) (hr : Respects C) (g : Ctx) (a b : Align C hr g)
    (same : b.carried = a.carried)
    (src : Proposed C hr {⟨g,a⟩}) : Proposed C hr {⟨g,b⟩} := by
  obtain ⟨⟨o,member,facts⟩,laws⟩ := src
  obtain rfl := Set.mem_singleton_iff.mp member
  refine ⟨⟨⟨g,b⟩,Set.mem_singleton _,?_⟩,laws⟩
  simpa only [same] using facts

noncomputable def stateAt (p0 : V3) (F : JField) : St gTwo :=
  (((occTwo p0).1.1, F), (occTwo p0).2)

noncomputable def alignment (C : NNReal) (hr : Respects C) (p0 : V3) (F : JField) :
    Align C hr gTwo where
  carrier := APFB01.physicalClass (InClass C gTwo) (stateAt p0 F)
  carried := (alignTwo C hr p0).carried
  active := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    have old := (alignTwo C hr p0).active ((tasks C hr gTwo).symm d)
      (Finset.mem_map.mpr ⟨d,hd,rfl⟩)
    rcases Finset.mem_insert.mp hd with h | h
    · subst d
      exact old
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact old

theorem field_transfer (C : NNReal) (hC : 1 ≤ C) (hr : Respects C) (p0 : V3) (F : JField)
    (src : Wide C hr (actualJointTwo C hr p0)) :
    Proposed C hr {⟨gTwo,alignment C hr p0 F⟩} ∧
    pKeepTwo p0 ∈ joints C hr gTwo (alignment C hr p0 F).carried ∧
    InClass C gTwo (stateAt p0 F) (pKeepTwo p0).val ∧
    Executes step (pKeepTwo p0).val.2 (stateAt p0 F) (finish (stateAt p0 F)) ∧
    calibration gTwo (resource gTwo (pKeepTwo p0).val) = 3 := by
  have he := (executes_iff p0 (stateAt p0 F) _).mpr ⟨decide_eq_true rfl,rfl⟩
  have orig := admitted_from_start C hC p0 Finset.univ
  obtain ⟨occupant,account,stable⟩ := src
  exact ⟨transfer C hr gTwo (alignTwo C hr p0) _ rfl
    ⟨occupant,account,fun g _ w _ x y _ hk run t _ => stable g w x y hk run t.val t.property⟩,
    InstalledUse.full_joint_with_actual_use C hr p0,⟨⟨_,he⟩,orig.2⟩,he,exact_bill p0⟩

#print axioms transfer
#print axioms alignment
#print axioms field_transfer

/-- Even an arbitrary representative of any active carrier with the same three
    tasks can run the original pKeepTwo. Its carried pair task witnesses the
    exact bit inspected by the serving protocol's only dynamic grid guard. -/
theorem serves_every_representative (C : NNReal) (hC : 1 ≤ C) (hr : Respects C)
    (p0 : V3) (a : Align C hr gTwo) (same : a.carried = (alignTwo C hr p0).carried)
    (x : St gTwo) (carrier : APFB01.physicalClass (InClass C gTwo) x = a.carrier) :
    pKeepTwo p0 ∈ joints C hr gTwo a.carried ∧
    Executes step (pKeepTwo p0).val.2 x (finish x) ∧
    InClass C gTwo x (pKeepTwo p0).val ∧ calibration gTwo (resource gTwo (pKeepTwo p0).val) = 3 := by
  let t := (tasks C hr gTwo).symm (dGridTwo p0)
  have member : t ∈ a.carried := by
    rw [same]
    exact Finset.mem_map.mpr ⟨dGridTwo p0,Finset.mem_insert_self _ _,rfl⟩
  have present := (congrArg t.val carrier).trans (a.active t member)
  have exec := (executes_iff p0 x (finish x)).mpr ⟨present,rfl⟩
  rw [same]
  exact ⟨InstalledUse.full_joint_with_actual_use C hr p0,exec,
    ⟨⟨_,exec⟩,(admitted_from_start C hC p0 Finset.univ).2⟩,exact_bill p0⟩

#print axioms serves_every_representative
end APFOne.Retarget

