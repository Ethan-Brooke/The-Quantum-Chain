import QuarterCriterion

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.ServiceMemory APFOne.TurnWriter APFOne.OccupiedFlight APFOne.PaidRelativeTurn
open APFOne.QuarterCriterion APFOne.RelativeRead

namespace APFOne.OneGateFormation

/-- The maker runs into the exact raw target for every assignment of marks
on the original occupied grid, starting with only the original pair absent. -/
theorem formation_on_original_grid (C : NNReal) (hc : 1 ≤ C) (p : V3) (x : St gTwo)
    (grid : x.1 = (occTwo p).1) :
    (mate p x).1.1 (pairKey p) = false ∧ x.1.1 (pairKey p) = true ∧
    Executes step (Word.single (writer p)) (mate p x) x ∧
    Executes step (pKeepTwo p).val.2 x (ServingMotion.finish x) ∧
    InClass C gTwo (mate p x) ⟨gTwo,writeServe p⟩ ∧
    resource gTwo ⟨gTwo,writeServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,writeServe p⟩) = 3 := by
  obtain ⟨formed,_,_,bill,price⟩ := named_repair_by_member_reversal p C hc
  have original : (occTwo p).1.1 (pairKey p) = true := decide_eq_true rfl
  have present : x.1.1 (pairKey p) = true := grid ▸ original
  have feed := (exact_cut_iff p (occTwo p) original 0).mp formed
  have run : Executes step (Word.single (writer p)) (mate p x) x := by
    apply (exact_cut_iff p x present 0).mpr
    exact ⟨grid ▸ feed.1,grid ▸ feed.2.1,rfl⟩
  have serve := (ServingMotion.executes_iff p x (ServingMotion.finish x)).mpr ⟨present,rfl⟩
  have word := (executes_append step _ _ _ _).mpr ⟨x,run,serve⟩
  exact ⟨Function.update_self ..,present,run,serve,
    ⟨⟨_,word⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill,price⟩

/-- Keep the grid, both own cells, both drives and every other inside cell fixed. -/
noncomputable def target (p : V3) (seed : Bool) : St gTwo :=
  ((occTwo p).1,(fun _ => marked,fun j => if seed && j.val == 10 then marked else Form.blank))

theorem one_cell (p : V3) :
    RecordedArrival.sides (target p false) = RecordedArrival.sides (target p true) ∧
    (target p false).1 = (target p true).1 ∧
    (target p false).2.1 = (target p true).2.1 ∧
    (∀ j, j ≠ 10 → (target p false).2.2 j = (target p true).2.2 j) ∧
    value ((target p false).2.2 10) = false ∧ value ((target p true).2.2 10) = true := by
  refine ⟨?_,rfl,rfl,?_,rfl,rfl⟩
  · funext d
    rcases d with ⟨_,⟨k,rfl⟩ | ⟨i,rfl⟩⟩
    · rfl
    · fin_cases i <;> rfl
  · intro j hj
    have ne : j.val ≠ 10 := fun h => hj (Fin.ext h)
    simp [target,ne]

noncomputable def alignment (C : NNReal) (hr : Respects C) (p : V3) (seed : Bool) :
    Retarget.Align C hr gTwo where
  carrier := APFB01.physicalClass (InClass C gTwo) (target p seed)
  carried := (alignTwo C hr p).carried
  active := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    rcases Finset.mem_insert.mp hd with h | h
    · subst d; exact decide_eq_true rfl
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      cases seed <;> fin_cases i <;> rfl

private theorem after_second_knocks (s : St gTwo) :
    readsCell (secondOf (moved s 0 2).2) =
      APFPaper5.K1.SideAndRing.knock^[2] (readsCell (secondOf s.2)) :=
  (congrArg readsCell (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 2 s.2).2).trans
    (knocks_given_the_cell_read_as_the_archives_knocks 2 _)

private theorem seed_iff_held (p : V3) (seed : Bool) :
    APFPaper5.K1.SideAndRing.held (readsCell (secondOf (moved (target p seed) 0 2).2)) ↔ seed = true := by
  rw [after_second_knocks]
  cases seed
  · constructor
    · intro h
      exact Bool.noConfusion (show true = false from congrFun h (3 : Fin 8))
    · intro h; contradiction
  · exact iff_of_true (by funext i; fin_cases i <;> rfl) rfl

/-- In both occupied candidates the identical original maker reaches the exact
carrier, the original full service runs, and the history's bill is its original
three records. Their second-ring physical periods differ by just one entrance bit. -/
theorem matched_formations (C : NNReal) (hc : 1 ≤ C) (p : V3) (seed : Bool) :
    let x := target p seed
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let a := alignment C hr p seed
    Retarget.Proposed C hr {⟨gTwo,a⟩} ∧
    a.carrier = APFB01.physicalClass (InClass C gTwo) x ∧ a.carried = (alignTwo C hr p).carried ∧
    pKeepTwo p ∈ Retarget.joints C hr gTwo a.carried ∧
    (mate p x).1.1 (pairKey p) = false ∧ x.1.1 (pairKey p) = true ∧
    Executes step (Word.single (writer p)) (mate p x) x ∧
    Executes step (pKeepTwo p).val.2 x (ServingMotion.finish x) ∧
    InClass C gTwo (mate p x) ⟨gTwo,writeServe p⟩ ∧
    resource gTwo ⟨gTwo,writeServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,writeServe p⟩) = 3 ∧
    servedPhase C x 6 = servedPhase C x 2 ∧ servedPhase C x 3 ≠ servedPhase C x 2 ∧
    (servedPhase C x 4 ≠ servedPhase C x 2 ↔ seed = true) := by
  dsimp only
  let x := target p seed
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let a := alignment C hr p seed
  have prior := Retarget.field_transfer_from_pass223 C hc p (occTwo p).1.2
  have selected := Retarget.transfer C hr gTwo (Retarget.alignment C hr p (occTwo p).1.2) a rfl prior.1
  have member := (Retarget.serves_every_representative C hc hr p a rfl x rfl).1
  obtain ⟨missing,paid,make,serve,whole,bill,price⟩ := formation_on_original_grid C hc p x rfl
  have cycle := paid_bit_decides_physical_turn C hc p x paid true
  exact ⟨selected,rfl,rfl,member,missing,paid,make,serve,whole,bill,price,cycle.1,cycle.2.1,
    cycle.2.2.1.symm.trans (cycle.2.2.2.trans (seed_iff_held p seed))⟩

/-- Route the original second mark's crossed drive to gate zero instead of
the drive cell used by the prescribed knock. This is one original wire. -/
def seedWire := feedBack twoModulators 1 10
def seedFragment : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators seedWire)
def seedWord : Word Fr gTwo gTwo := Word.single seedFragment

theorem seed_value (s : St gTwo) :
    value ((act seedFragment s).2.2 10) = !(value (s.2.2 9)) := rfl

theorem seed_resource : charge seedWord = ∅ := by
  have none : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators seedWire) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i mem
    obtain ⟨x,change⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp mem
    apply change
    fin_cases i <;> rfl
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators seedWire)).map (inrE gTwo) ∪ ∅ = ∅
  rw [none]
  simp

private theorem seed_exact (p : V3) :
    Executes step seedWord (mate p (target p false)) (mate p (target p true)) := by
  refine ⟨_,⟨trivial,rfl⟩,?_⟩
  refine Prod.ext rfl (Prod.ext (funext ?_) (funext ?_))
  · intro i; fin_cases i <;> rfl
  · intro j; fin_cases j <;> rfl

/-- From a single missing-record preparation, one optional native feedback
fragment sources the one seed bit from the crossed drive. The same complete
maker and server then run at the same original budget and resource set. -/
theorem one_feedback_before_formation (C : NNReal) (hc : 1 ≤ C) (p : V3) :
    let source := mate p (target p false)
    let seeded := mate p (target p true)
    let full := seedWord.append (writeServe p)
    Executes step seedWord source seeded ∧
    Executes step (writeServe p) source (ServingMotion.finish (target p false)) ∧
    Executes step full source (ServingMotion.finish (target p true)) ∧
    InClass C gTwo source ⟨gTwo,full⟩ ∧
    resource gTwo ⟨gTwo,full⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,full⟩) = 3 := by
  dsimp only
  have run (b : Bool) : Executes step (writeServe p) (mate p (target p b))
      (ServingMotion.finish (target p b)) := by
    obtain ⟨_,_,maker,server,_⟩ := formation_on_original_grid C hc p (target p b) rfl
    exact (executes_append step _ _ _ _).mpr ⟨_,maker,server⟩
  have longRun := (executes_append step seedWord (writeServe p) _ _).mpr
    ⟨_,seed_exact p,run true⟩
  have bill : resource gTwo ⟨gTwo,seedWord.append (writeServe p)⟩ = resource gTwo (pKeepTwo p).val := by
    change charge (seedWord.append (writeServe p)) = _
    rw [charge_append,seed_resource,Finset.empty_union]
    exact bill_at_every_phase 0 p
  exact ⟨seed_exact p,run false,longRun,⟨⟨_,longRun⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,
    bill,(congrArg (calibration gTwo) bill).trans (ServingMotion.exact_bill p)⟩

/-- The diagnostic also starts from the actual final state of the maker and
full server, since none of the original internal gate values was overwritten. -/
theorem after_complete_service (C : NNReal) (hc : 1 ≤ C) (p : V3) (seed : Bool) :
    let y := ServingMotion.finish (target p seed)
    servedPhase C y 6 = servedPhase C y 2 ∧ servedPhase C y 3 ≠ servedPhase C y 2 ∧
    (servedPhase C y 4 ≠ servedPhase C y 2 ↔ seed = true) := by
  let x := target p seed
  let y := ServingMotion.finish x
  have sameRing (z : St gTwo) : readsCell (secondOf (ServingMotion.finish z).2) = readsCell (secondOf z.2) := by
    let read : (Inside → Form) → APFPaper5.K1.SideAndRing.St := fun off =>
      (value (off 9),fun i => value (off ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩))
    change read ((ServingMotion.finish z).2.2) = read (z.2.2)
    exact congrArg read (funext (inside_through_service z))
  have sameCut : readsCell (secondOf (moved y 0 2).2) = readsCell (secondOf (moved x 0 2).2) :=
    (after_second_knocks y).trans ((congrArg (APFPaper5.K1.SideAndRing.knock^[2]) (sameRing x)).trans
      (after_second_knocks x).symm)
  have paid : y.1.1 (pairKey p) = true := decide_eq_true rfl
  have m := paid_bit_decides_physical_turn C hc p y paid true
  have chosen := m.2.2.1.symm.trans m.2.2.2
  rw [sameCut] at chosen
  exact ⟨m.1,m.2.1,chosen.trans (seed_iff_held p seed)⟩

#print axioms after_complete_service

#print axioms seed_value
#print axioms seed_resource
#print axioms one_feedback_before_formation

#print axioms formation_on_original_grid
#print axioms one_cell
#print axioms matched_formations
end APFOne.OneGateFormation
