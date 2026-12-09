import DriveMatchedWord

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.RepairCapacity APFOne.OccupiedFlight APFOne.ServiceMemory APFOne.TurnWriter

namespace APFOne.DriveMatchedWord

open PairHistory (Action)
open PairHistory.Action

def wire : Action → Wire twoModulators.dims
  | .knock => knockSecondWire
  | .update i => gate i

def actOn (a : Action) (s : St gTwo) := wireState (wire a) s

def prepare (l : List Action) (s : St gTwo) := l.foldl (fun x a => actOn a x) s

def word : List Action → Word Fr gTwo gTwo
  | [] => .nil _
  | a :: rest => .cons (wired (wire a)) (word rest)

private def ringAction (a : Action) (z : Ring) : Ring :=
  match a with
  | .knock => K z
  | .update i => response i z

private theorem read_step (a : Action) (s : St gTwo) : ring (actOn a s) = ringAction a (ring s) := by
  cases a with
  | update i => exact gate_reads i s
  | knock =>
    have parts := (APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2).1
    have w := (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).2
    exact (congrArg (fun z => readsCell (secondOf z)) w).trans
      ((congrArg readsCell parts).trans (a_knock_given_the_cell_reads_as_the_archives_knock _))

private theorem reads (l : List Action) (s : St gTwo) :
    ring (prepare l s) = l.foldl (fun z a => ringAction a z) (ring s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    exact (ih (actOn a s)).trans (congrArg (fun v => l.foldl (fun z b => ringAction b z) v) (read_step a s))

def schedule := PairHistory.schedule

def ringRun (i j : Fin 8) (z : Ring) : Ring :=
  GateSymmetry.two (response j (K (response i (GateSymmetry.two z))))

private theorem service_ring (s : St gTwo) : ring (ServingMotion.finish s) = ring s := by
  let read : (Fin 18 → Form) → Ring := fun cells =>
    (value (cells 9),fun i => value (cells ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩))
  change read ((ServingMotion.finish s).2.2) = read s.2.2
  exact congrArg read (funext (inside_through_service s))

theorem actual_ring_run (i j : Fin 8) (s : St gTwo) :
    ring (ServingMotion.finish (prepare (schedule i j) (ServingMotion.finish s))) =
      ringRun i j (ring s) :=
  (service_ring _).trans ((reads (schedule i j) (ServingMotion.finish s)).trans
    (congrArg (ringRun i j) (service_ring s)))

def guarded (p : V3) (l : List Action) := (pKeepTwo p).val.2.append ((word l).append (pKeepTwo p).val.2)

private theorem localRun (p : V3) (l : List Action) (s : St gTwo) :
    Executes step (word l) s (prepare l s) ∧ (prepare l s).1 = s.1 ∧
    (prepare l s).2.1 = s.2.1 ∧ charge (word l) ⊆ resource gTwo (pKeepTwo p).val := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,Finset.empty_subset _⟩
  | cons a l ih =>
    obtain ⟨run,grid,own,chargeRest⟩ := ih (actOn a s)
    have ownA : (actOn a s).2.1 = s.2.1 := by
      cases a with
      | knock => funext k; fin_cases k <;> rfl
      | update i => exact (raw_cells i s).2.1
    exact ⟨⟨_,⟨trivial,rfl⟩,run⟩,grid,own.trans ownA,Finset.union_subset (covered p (wire a)) chargeRest⟩

/-- Both sides of the fixed word use the literal server. Preparation has the original bill
after service, and every carried distinction is still established at every prefix. -/
theorem paid_word (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (l : List Action) :
    let start := ServingMotion.finish s
    let out := ServingMotion.finish (prepare l start)
    pKeepTwo p ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    Executes step (guarded p l) s out ∧ InClass C gTwo s ⟨gTwo,guarded p l⟩ ∧
    resource gTwo ⟨gTwo,guarded p l⟩ = resource gTwo (pKeepTwo p).val ∧
    (∀ k : Nat, ∀ t ∈ (alignTwo C hr p).carried,
      t.val (APFB01.physicalClass (InClass C gTwo) (prepare (l.take k) start)) = true) := by
  let x := ServingMotion.finish s
  obtain ⟨mid,grid,_,sub⟩ := localRun p l x
  have paidMid : (prepare l x).1.1 (pairKey p) = true :=
    (congrArg (fun g : APFPaper6.TiedGrid.St => g.1 (pairKey p)) grid).trans paid
  have first := (ServingMotion.executes_iff p s x).mpr ⟨paid,rfl⟩
  have last := (ServingMotion.executes_iff p (prepare l x) _).mpr ⟨paidMid,rfl⟩
  have run := (executes_append step (pKeepTwo p).val.2 ((word l).append (pKeepTwo p).val.2) s _).mpr
    ⟨x,first,(executes_append step (word l) (pKeepTwo p).val.2 x _).mpr ⟨_,mid,last⟩⟩
  have bill : resource gTwo ⟨gTwo,guarded p l⟩ = resource gTwo (pKeepTwo p).val := by
    have lastCharge : charge ((word l).append (pKeepTwo p).val.2) = resource gTwo (pKeepTwo p).val :=
      (charge_append (word l) (pKeepTwo p).val.2).trans (Finset.union_eq_right.mpr sub)
    exact (charge_append (pKeepTwo p).val.2 ((word l).append (pKeepTwo p).val.2)).trans
      ((congrArg (fun z => charge (pKeepTwo p).val.2 ∪ z) lastCharge).trans (Finset.union_self _))
  refine ⟨InstalledUse.full_joint_with_actual_use C hr p,run,
    ⟨⟨_,run⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill,?_⟩
  intro k t ht
  let y := prepare (l.take k) x
  have facts :=  localRun p (l.take k) x
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ht
  change a.val y = true
  rcases Finset.mem_insert.mp ha with h | h
  · subst a
    exact (congrArg (fun g : APFPaper6.TiedGrid.St => g.1 (pairKey p)) facts.2.1).trans paid
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    change (value (y.2.1 i) || _) = true
    have ownY : y.2.1 i = x.2.1 i := congrFun facts.2.2.1 i
    rw [ownY]
    change (value (drawCell twoModulators.dims s.2
      (.beside (embed (APFMark.Inside.marksAt twoModulators Finset.univ i)) (.var i.val))) || _) = true
    have hm : APFMark.Inside.marksAt twoModulators Finset.univ i = marked := if_pos (Finset.mem_univ i)
    rw [hm]; rfl

/-- Across one conditional local visit the full original B01 continuation
profile changes precisely when a ring reading changes. Idle wiring is
therefore invisible even to continuations that probe the hidden gates. -/
theorem same_profile_iff_no_response (C : NNReal) (i : Fin 8) (s : St gTwo) :
    InClass C gTwo (wireState (gate i) s) = InClass C gTwo s ↔ response i (ring s) = ring s := by
  let v := wireState (gate i) s
  have g := raw_cells i s
  rw [← gate_reads]
  constructor
  · intro eq
    have cells := (ReturnTest.same_profile_reads_all_cells C v s eq).2
    let read : (Fin 18 → Bool) → Ring := fun f =>
      (f 9,fun k => f ⟨k.succ.val+9,Nat.add_lt_add_right k.succ.isLt 9⟩)
    exact congrArg read (funext cells)
  · intro h
    apply ReturnTest.agree_gives_same_profile
    refine ⟨g.1,fun k => congrArg value (congrFun g.2.1 k),?_⟩
    intro j
    by_cases eq : j.val = 10 + i.val
    · have address : j = (⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩ : Fin 18) :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      subst j
      exact congrArg (fun z : Ring => z.2 i) h
    · exact congrArg value (g.2.2 j eq)

#print axioms same_profile_iff_no_response

#print axioms actual_ring_run
#print axioms paid_word
end APFOne.DriveMatchedWord
