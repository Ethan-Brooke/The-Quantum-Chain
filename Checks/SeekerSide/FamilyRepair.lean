import BookPersistence
import PaidRelativeTurn
import Price

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.ServingMotion

namespace APFOne.FamilyRepair

/-- The literal complete service follows the original typed disturbance. -/
def repair (p : V3) (w : Word Fr gTwo gTwo) : Word Fr gTwo gTwo := w.append (pKeepTwo p).val.2

theorem exact_records_iff (p : V3) (w : Word Fr gTwo gTwo) :
    resource gTwo ⟨gTwo,repair p w⟩ = resource gTwo (pKeepTwo p).val ↔
      resource gTwo ⟨gTwo,w⟩ ⊆ resource gTwo (pKeepTwo p).val := by
  change charge (w.append _) = charge (pKeepTwo p).val.2 ↔ charge w ⊆ charge (pKeepTwo p).val.2
  have bill := charge_append w ((pKeepTwo p).val.2 : Word Fr gTwo gTwo)
  exact ⟨fun same => Finset.union_eq_right.mp (bill.symm.trans same),
    fun subset => bill.trans (Finset.union_eq_right.mpr subset)⟩

/-- All carried tasks read true at the service endpoint, independently of ring state. -/
theorem established (C : NNReal) (hr : Respects C) (p : V3) (y : St gTwo)
    (paid : y.1.1 (pairKey p) = true) :
    ∀ t ∈ (alignTwo C hr p).carried,
      t.val (APFB01.physicalClass (InClass C gTwo) (finish y)) = true := by
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (finish y) = true
  rcases Finset.mem_insert.mp hd with h | h
  · subst d; exact paid
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact finish_side y i

/-- No closed executable disturbance can prevent full-task re-establishment
on a paid grid. The service is admitted after every such history. The whole
experiment inherits the exact resource set and cap if the prefix is covered. -/
theorem after_every_closed_disturbance (C : NNReal) (hC : 1 ≤ C) (hr : Respects C)
    (p : V3) (x y : St gTwo) (w : Word Fr gTwo gTwo)
    (paid : x.1.1 (pairKey p) = true) (run : Executes step w x y) :
    pKeepTwo p ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    InClass C gTwo y (pKeepTwo p).val ∧
    Executes step (repair p w) x (finish y) ∧
    (∀ t ∈ (alignTwo C hr p).carried, t.val (APFB01.physicalClass (InClass C gTwo) (finish y)) = true) ∧
    calibration gTwo (resource gTwo (pKeepTwo p).val) = 3 ∧
    (∀ u ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried,
       3 ≤ calibration gTwo (resource gTwo u.val)) ∧
    (resource gTwo ⟨gTwo,w⟩ ⊆ resource gTwo (pKeepTwo p).val →
      InClass C gTwo x ⟨gTwo,repair p w⟩ ∧
      resource gTwo ⟨gTwo,repair p w⟩ = resource gTwo (pKeepTwo p).val) := by
  have present := BookPersistence.existing_pair_survives w x y (0,0) p false run paid
  have service := (BookPersistence.full_service_detects_bit C hC p y).mpr present
  have path := (executes_append step w (pKeepTwo p).val.2 x (finish y)).mpr
    ⟨y,run,(executes_iff p y _).mpr ⟨present,rfl⟩⟩
  refine ⟨InstalledUse.full_joint_with_actual_use C hr p,service,path,established C hr p y present,
    exact_bill p,fun u hu => (RemoteRepair.full_service_minimum_iff_same_records C hr p p u hu).1,?_⟩
  intro subset
  have same := (exact_records_iff p w).mpr subset
  exact ⟨⟨⟨_,path⟩,same ▸ service.2⟩,same⟩

/-- One closed marks wire clears the two own cells and writes both drive
cells marked. Every other internal cell passes through unchanged. -/
def disruptWire : Wire twoModulators.dims :=
  (fun _ => .blank, fun j => if j.val == 0 || j.val == 9 then .cross .blank
     else .var (twoModulators.dims.1 + 1 + j.val))

def disturb : Word Fr gTwo gTwo := Word.single (.marks (0,0) (.wire twoModulators disruptWire))

def damaged (s : St gTwo) : St gTwo := (s.1,runWire twoModulators.dims disruptWire s.2)

theorem damage (s : St gTwo) :
    Executes step disturb s (damaged s) ∧ ∀ i, (dMarksTwo i).val (damaged s) = false := by
  refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,?_⟩
  intro i
  fin_cases i <;> rfl

theorem covered (p : V3) :
    resource gTwo ⟨gTwo,disturb⟩ ⊆ resource gTwo (pKeepTwo p).val := by
  intro r mem
  change r ∈ _ ∪ ∅ at mem
  rw [Finset.union_empty] at mem
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp mem
  rw [original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

/-- Use exactly the same word and original minimal server after every relative
history, in particular the two- and four-knock visits. Each of the two carried
mark distinctions genuinely changes and the grid pair remains paid. -/
theorem same_damage_and_repair_at_every_visit (C : NNReal) (hC : 1 ≤ C) (hr : Respects C)
    (p : V3) (s : St gTwo) (paid : s.1.1 (pairKey p) = true) (n : Nat) :
    let visit := finish (RelativeRead.moved s 0 n)
    Executes step (PaidRelativeTurn.history n) s (RelativeRead.moved s 0 n) ∧
    Executes step (pKeepTwo p).val.2 (RelativeRead.moved s 0 n) visit ∧
    Executes step disturb visit (damaged visit) ∧
    (∀ i, (dMarksTwo i).val visit = true ∧ (dMarksTwo i).val (damaged visit) = false) ∧
    Executes step (repair p disturb) visit (finish (damaged visit)) ∧
    (∀ t ∈ (alignTwo C hr p).carried,
      t.val (APFB01.physicalClass (InClass C gTwo) (finish (damaged visit))) = true) ∧
    InClass C gTwo visit ⟨gTwo,repair p disturb⟩ ∧
    resource gTwo ⟨gTwo,repair p disturb⟩ = resource gTwo (pKeepTwo p).val := by
  dsimp only
  let k := finish (RelativeRead.moved s 0 n)
  have repairAll := after_every_closed_disturbance C hC hr p k (damaged k) disturb paid (damage k).1
  have within := repairAll.2.2.2.2.2.2 (covered p)
  exact ⟨(PaidRelativeTurn.history_exact n s _).mpr rfl,
    (executes_iff p _ _).mpr ⟨paid,rfl⟩,(damage k).1,
    fun i => ⟨finish_side _ i,(damage k).2 i⟩,repairAll.2.2.1,repairAll.2.2.2.1,within⟩


/-- The full witness from one paid starting state includes the relative history,
the first service, the same damaging wire, and the final original service. -/
def experiment (p : V3) (n : Nat) : Word Fr gTwo gTwo :=
  (PaidRelativeTurn.history n).append ((pKeepTwo p).val.2.append (repair p disturb))

theorem complete_experiment (C : NNReal) (hC : 1 ≤ C) (hr : Respects C) (p : V3)
    (s : St gTwo) (paid : s.1.1 (pairKey p) = true) (n : Nat) :
    let out := finish (damaged (finish (RelativeRead.moved s 0 n)))
    Executes step (experiment p n) s out ∧ InClass C gTwo s ⟨gTwo,experiment p n⟩ ∧
    resource gTwo ⟨gTwo,experiment p n⟩ = resource gTwo (pKeepTwo p).val := by
  dsimp only
  obtain ⟨advance,first,_,_,tail,_,_,tailPrice⟩ :=
    same_damage_and_repair_at_every_visit C hC hr p s paid n
  have path : Executes step (experiment p n) s _ :=
    (executes_append step _ _ _ _).mpr ⟨_,advance,(executes_append step _ _ _ _).mpr ⟨_,first,tail⟩⟩
  have sub : charge (PaidRelativeTurn.history n) ⊆ resource gTwo (pKeepTwo p).val := by
    have known := PaidRelativeTurn.measured_bill p true n
    change charge ((PaidRelativeTurn.history n).append _) = _ at known
    intro r mem
    rw [←known,charge_append]
    exact Finset.mem_union_left _ mem
  have account : resource gTwo ⟨gTwo,experiment p n⟩ = resource gTwo (pKeepTwo p).val := by
    have appendq := charge_append ((pKeepTwo p).val.2 : Word Fr gTwo gTwo) (repair p disturb)
    have old : charge (repair p disturb) = charge ((pKeepTwo p).val.2 : Word Fr gTwo gTwo) := tailPrice
    have final : charge ((pKeepTwo p).val.2.append (repair p disturb)) =
        resource gTwo (pKeepTwo p).val :=
      appendq.trans (Finset.union_eq_left.mpr (le_of_eq old))
    have app := charge_append (PaidRelativeTurn.history n) ((pKeepTwo p).val.2.append (repair p disturb))
    exact app.trans ((congrArg (fun t => charge (PaidRelativeTurn.history n) ∪ t) final).trans
      (Finset.union_eq_right.mpr sub))
  exact ⟨path,⟨⟨_,path⟩,account ▸ (admitted_from_start C hC p Finset.univ).2⟩,account⟩

#print axioms complete_experiment

#print axioms exact_records_iff
#print axioms after_every_closed_disturbance
#print axioms same_damage_and_repair_at_every_visit
end APFOne.FamilyRepair
