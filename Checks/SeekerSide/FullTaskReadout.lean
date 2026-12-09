import ProtocolPhase
import Retarget

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open LawsOfForm APFMark.Inside

namespace APFOne.FullTaskReadout

private abbrev GridWord := WordFrom TiedGrid.Fr (0,0)
private abbrev Row := APFMark.Places.Row twoModulators.dims.1
private abbrev paired (g : GridWord) (a : Row) :=
  pairWord g (APFMark.Words.pOf twoModulators a).val

/-- Each carried mark has a unique reading record. Full joint membership requires
the original process to include both records in its fragment resource. -/
theorem keeps_both (C : NNReal) (hr : Respects C) (site : V3) (p : Pr gTwo)
    (member : p ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried)
    (i : Fin (twoModulators.dims.1+1)) : Sum.inr i ∈ maint gTwo p := by
  let e := Retarget.tasks C hr gTwo
  have carried : e.symm (dMarksTwo i) ∈ (alignTwo C hr site).carried := by
    apply Finset.mem_map.mpr
    exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),rfl⟩
  obtain ⟨s,subset,⟨r,mem,reads⟩,_⟩ := member _ carried
  change Reads gTwo r (e (e.symm (dMarksTwo i))).val at reads
  rw [e.apply_symm_apply] at reads
  have eq := a_distinction_has_one_record gTwo r (Sum.inr i) _ reads (the_places_record_reads_dMarksTwo i)
  exact eq ▸ subset mem

/-- A canonical row can bill a listed record only when that row bit is marked. -/
theorem kept_forces_row (g : GridWord) (a : Row) (i : Fin (twoModulators.dims.1+1))
    (kept : Sum.inr i ∈ resource gTwo (paired g a)) : value (a i) = true := by
  let _ : DecidableEq (TiedGrid.Rc ⊕ Fin (twoModulators.dims.1+1)) := instDecEqRec gTwo
  change Sum.inr i ∈ keptByFragments (Rec := Rec) keptFrag ((0,0),twoModulators) (pairWord g _).2 at kept
  rw [what_a_paired_word_keeps] at kept
  rcases Finset.mem_union.mp kept with left | right
  · obtain ⟨r,_,eq⟩ := Finset.mem_map.mp left
    cases eq
  · obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp right
    have ji : j = i := Sum.inr.inj eq
    subst j
    change i ∈ APFMark.Words.keptFrag twoModulators _ _ (.wire _ (prWire _ a)) ∪ ∅ at hj
    rw [Finset.union_empty] at hj
    obtain ⟨z,changed⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp hj
    cases bit : value (a i) with
    | false =>
      exact False.elim (changed (by rw [OriginalProtocolPhase.listed_side_after_row,bit]; rfl))
    | true => rfl

/-- Decompose any actual execution of an original paired protocol. -/
private theorem endpoint (g : GridWord) (a : Row) (x : St gTwo) (v : St (g.1,twoModulators)) :
    Executes step (paired g a).2 x v ↔ Executes TiedGrid.step g.2 x.1 v.1 ∧
      v.2 = runWire _ (prWire _ a) x.2 := by
  change Executes step ((liftGrid twoModulators g.2).append
    (.cons (.marks g.1 (.wire twoModulators (prWire twoModulators.dims a))) (.nil _))) x v ↔ _
  rw [executes_append]
  constructor
  · rintro ⟨mid,grid,z,⟨_,rfl⟩,rfl⟩
    obtain ⟨run,fixed⟩ := (a_grid_word_runs_in_the_one_world_exactly_as_alone _ _ x.2 x.1 mid).mp grid
    exact ⟨run,congrArg (runWire twoModulators.dims (prWire twoModulators.dims a)) fixed⟩
  · rintro ⟨grid,out⟩
    exact ⟨(v.1,x.2),(a_grid_word_runs_in_the_one_world_exactly_as_alone _ _ x.2 x.1 _).mpr ⟨grid,rfl⟩,
      v,⟨trivial,Prod.ext rfl out⟩,rfl⟩

private theorem grid_unique {c d : GCtx} (w : Word TiedGrid.Fr c d) (x v z : TiedGrid.St)
    (first : Executes TiedGrid.step w x v) (second : Executes TiedGrid.step w x z) : v = z := by
  induction w generalizing x with
  | nil => exact first.symm.trans second
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,r⟩ := first
    obtain ⟨_,⟨_,rfl⟩,s⟩ := second
    exact ih _ r s

private theorem admission_transfer (C : NNReal) (g : GridWord) (a : Row)
    (x y : St gTwo) (eq : x.1 = y.1) (admit : InClass C gTwo x (paired g a)) :
    InClass C gTwo y (paired g a) := by
  obtain ⟨⟨v,run⟩,price⟩ := admit
  refine ⟨⟨(v.1,_),(endpoint g a y _).mpr ⟨?_,rfl⟩⟩,price⟩
  rw [←eq]
  exact ((endpoint g a x v).mp run).1

/-- For every original full-task server, each listed mark is marked at every
actual endpoint, without a hypothesis about the input marks or the cap. -/
theorem endpoint_saturation (C : NNReal) (hr : Respects C) (site : V3) (p : Pr gTwo)
    (member : p ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried)
    (x : St gTwo) (v : St p.val.1) (run : Executes step p.val.2 x v) :
    ∀ i, marksSide p.val.1 i v = true := by
  have kept := keeps_both C hr site p member
  rcases p with ⟨w,g,_,m,⟨a,rfl⟩,rfl⟩
  intro i
  change sideAt _ twoModulators.content i v.2 = true
  rw [((endpoint g a x v).mp run).2]
  exact (OriginalProtocolPhase.listed_side_after_row a x.2 i).trans
    (by rw [kept_forces_row g a i (kept i)]; rfl)

/-- For any two inputs with the same original grid, the same full-task server
has identical admission and agrees on every declared result on matched runs.
The mark preparations may differ at every listed and internal cell. -/
theorem full_family_forgets_ring (C : NNReal) (hr : Respects C) (site : V3) (p : Pr gTwo)
    (member : p ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried)
    (x y : St gTwo) (grid : x.1 = y.1) :
    (InClass C gTwo x p.val ↔ InClass C gTwo y p.val) ∧
    ∀ (v z : St p.val.1), Executes step p.val.2 x v → Executes step p.val.2 y z →
      ∀ d : Dist p.val.1, d.val v = d.val z := by
  have saturates := endpoint_saturation C hr site p member
  rcases p with ⟨w,g,_,m,⟨a,rfl⟩,rfl⟩
  refine ⟨⟨admission_transfer C g a x y grid,admission_transfer C g a y x grid.symm⟩,?_⟩
  intro v z r s
  have gr := ((endpoint g a x v).mp r).1
  have gs := ((endpoint g a y z).mp s).1
  rw [←grid] at gs
  have eq := grid_unique g.2 x.1 v.1 z.1 gr gs
  rintro ⟨_,⟨d,rfl⟩ | ⟨i,rfl⟩⟩
  · exact congrArg (TiedGrid.readSide g.1 d) eq
  · exact (saturates x v r i).trans (saturates y z s i).symm

#print axioms keeps_both
#print axioms kept_forces_row
#print axioms endpoint_saturation
#print axioms full_family_forgets_ring
end APFOne.FullTaskReadout
