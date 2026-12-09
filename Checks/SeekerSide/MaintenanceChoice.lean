import OriginalKeeper
import ShortRetraction

set_option autoImplicit false
set_option maxRecDepth 10000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm APFMark.Inside
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.ServiceMemory APFOne.RelativeRead
open APFOne.GateSymmetry APFOne.PaidRelativeTurn APFOne.QuarterCriterion APFOne.RepairCapacity
open APFPaper5.K1.SideAndRing (held)
namespace APFOne.MaintenanceChoice

private abbrev sweeps := GateOrder.settlingOrder ++ GateOrder.settlingOrder

/-- Both options use only pre-existing marks operations. Neither draws an
extra record. The unchanged originally selected full protocol follows them. -/
def prefixWord : Bool → Word Fr gTwo gTwo
  | false => Word.single (wired ShortRetraction.wire)
  | true => GateWord.word sweeps

def prepared (long : Bool) (s : St gTwo) : St gTwo :=
  if long then GateWord.preparedBy sweeps s else ShortRetraction.after s

private theorem prefix_spec (long : Bool) (s : St gTwo) :
    Executes step (prefixWord long) s (prepared long s) ∧
    charge (prefixWord long) = ∅ ∧ (prepared long s).1 = s.1 ∧
    (held (two (GateWord.ring (prepared long s))) ↔ long = true) := by
  cases long with
  | false =>
    exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,ShortRetraction.empty_resource,
      (ShortRetraction.preserved_spectators s).1,
      ⟨fun h => (ShortRetraction.short_after s h).elim,fun h => Bool.noConfusion h⟩⟩
  | true =>
    obtain ⟨ran,free,grid,_,_⟩ := GateWord.preparation_run sweeps s
    have h := with_the_ring_settled_knocks_leave_it_settled 2
      (secondOf (GateWord.preparedBy sweeps s).2) (GateWord.settles_preserving_held s).1
    rw [knocks_given_the_cell_read_as_the_archives_knocks] at h
    exact ⟨ran,free,grid,⟨fun _ => rfl,fun _ => h⟩⟩

/-- Keep the damage word, the *chosen* full server, all its results on the
declared domain, its endpoint grid and its full resource set. When the
original server runs on the damaged state, both native ring regimes remain
possible with that exact suffix. Its terminal grid context need not be gTwo. -/
theorem both_with_selected_server (C : NNReal) (hr : Respects C) (p : V3) (q : Pr gTwo)
    (joint : q ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried)
    (w : Word Fr gTwo gTwo) (x y : St gTwo) (z : St q.val.1)
    (damage : Executes step w x y) (covers : charge w ⊆ resource gTwo q.val)
    (service : Executes step q.val.2 y z) (admit : InClass C gTwo y q.val) (long : Bool) :
    let complete := w.append ((prefixWord long).append q.val.2)
    ∃ v : St q.val.1, Executes step q.val.2 (prepared long y) v ∧
      Executes step complete x v ∧ InClass C gTwo x ⟨q.val.1,complete⟩ ∧
      resource gTwo ⟨q.val.1,complete⟩ = resource gTwo q.val ∧
      v.1 = z.1 ∧ (∀ d : Dist q.val.1, d.val v = d.val z) ∧
      ∃ e : q.val.1.2 = twoModulators, held (two (readsCell (secondOf
        (cast (congrArg APFMark.Words.St e) v.2)))) ↔ long = true := by
  obtain ⟨pre,free,grid,which⟩ := prefix_spec long y
  have gratis : charge (prefixWord long) ⊆ resource gTwo q.val := free ▸ Finset.empty_subset _
  obtain ⟨v,server,continuation,_,price,field,readings,e,ring⟩ :=
    OriginalKeeper.preserve_original_server C hr p q joint service admit (prefixWord long) pre grid gratis
  have complete := (executes_append step w ((prefixWord long).append q.val.2) x v).mpr ⟨y,damage,continuation⟩
  have exactPrice : resource gTwo ⟨q.val.1,w.append ((prefixWord long).append q.val.2)⟩ =
      resource gTwo q.val :=
    (charge_append w ((prefixWord long).append q.val.2)).trans
      ((congrArg (fun r => charge w ∪ r) price).trans (Finset.union_eq_right.mpr covers))
  refine ⟨v,server,complete,⟨⟨_,complete⟩,exactPrice ▸ admit.2⟩,exactPrice,field,readings,e,?_⟩
  rwa [ring]

/-- From the very same damaged state, after every covered executable word on
a paid grid, full recovery at the original named bill is compatible with either
served physical period. No assumption on the damaged gate values is needed. -/
theorem every_covered_disturbance (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p : V3)
    (w : Word Fr gTwo gTwo) {x y : St gTwo} (paid : x.1.1 (pairKey p) = true)
    (damage : Executes step w x y) (covers : charge w ⊆ resource gTwo (pKeepTwo p).val)
    (long : Bool) :
    let q := pKeepTwo p
    let complete := w.append ((prefixWord long).append q.val.2)
    ∃ v : St gTwo, Executes step q.val.2 (prepared long y) v ∧
      Executes step complete x v ∧ InClass C gTwo x ⟨gTwo,complete⟩ ∧
      resource gTwo ⟨gTwo,complete⟩ = resource gTwo q.val ∧
      v.1 = (ServingMotion.finish y).1 ∧
      (∀ t ∈ (alignTwo C hr p).carried, t.val (APFB01.physicalClass (InClass C gTwo) v) = true) ∧
      servedPhase C v 6 = servedPhase C v 2 ∧ servedPhase C v 3 ≠ servedPhase C v 2 ∧
      (servedPhase C v 4 ≠ servedPhase C v 2 ↔ long = true) := by
  have present := BookPersistence.existing_pair_survives w x y (0,0) p false damage paid
  have service := (ServingMotion.executes_iff p y _).mpr ⟨present,rfl⟩
  obtain ⟨v,suffix,path,admit,price,field,reads,e,which⟩ := both_with_selected_server C hr p (pKeepTwo p)
    (InstalledUse.full_joint_with_actual_use C hr p) w x y _ damage covers service
    ((BookPersistence.full_service_detects_bit C hc p y).mpr present) long
  have pv : v.1.1 (pairKey p) = true := (congrArg (fun g : TiedGrid.St => g.1 (pairKey p)) field).trans present
  have per := paid_bit_decides_physical_turn C hc p v pv true
  have test := (physical_four_iff_survives C hc p v pv).trans (held_iff_asymmetry_survives _).symm
  have hwhich : held (two (GateWord.ring v)) ↔ long = true := which
  refine ⟨v,suffix,path,admit,price,field,?_,per.1,per.2.1,test.trans hwhich⟩
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val v = true
  exact (reads d).trans (FamilyRepair.established C hr p y present _ (Finset.mem_map.mpr ⟨d,hd,rfl⟩))

#print axioms both_with_selected_server
#print axioms every_covered_disturbance
end APFOne.MaintenanceChoice
