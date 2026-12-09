import ReferenceEmitter

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1200000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.ReferenceEmitter (Book Marks port mid chunk make key address pose sample reference endState)

namespace APFOne.DonorCalibration

def gain (i : Fin 4) : ℤ × ℤ :=
  if i = 0 then (1,0) else if i = 1 then (0,-1) else if i = 2 then (-1,0) else (0,1)

def packet (i : Fin 4) := CornerScalar.joint (gain i) reference
def calibrated (b : Bool) (i : Fin 4) := pose (endState b).1.1 (endState b).2 port (packet i)

/-- Both filters, and every intervening tick, are those in the final two
stages of the existing emitter. Neither filter changes its already-paid bit. -/
def loop : Word Fr gTwo gTwo := (chunk mid false).append (chunk port true)

def repeats : Nat → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => (repeats n).append loop

def whole (b : Bool) (n : Nat) := (ReferenceEmitter.network b).append (repeats n)

theorem port_value (b : Bool) (i : Fin 4) :
    (calibrated b i).1.2 port site = CornerScalar.joint (gain i) reference := by
  simp [calibrated,pose,onlyAtJ,packet]

theorem maintains (b : Bool) (i : Fin 4) :
    (calibrated b i).1.1 = (endState b).1.1 ∧ (calibrated b i).2 = (endState b).2 ∧
    (calibrated b i).1.2 = onlyAtJ port site (CornerScalar.joint (gain i) reference) := ⟨rfl,rfl,rfl⟩

theorem initial_phase (b : Bool) : calibrated b 0 = endState b := rfl

theorem unit_gain (i : Fin 4) : (gain i).1^2 + (gain i).2^2 = 1 := by
  fin_cases i <;> decide +kernel

theorem covers_units (u : ℤ × ℤ) (unit : u.1^2 + u.2^2 = 1) : ∃ i : Fin 4, gain i = u := by
  obtain ⟨x,y⟩ := u
  change x^2 + y^2 = 1 at unit
  have xlo : -1 ≤ x := by nlinarith [sq_nonneg (x+1),sq_nonneg y]
  have xhi : x ≤ 1 := by nlinarith [sq_nonneg (x-1),sq_nonneg y]
  have ylo : -1 ≤ y := by nlinarith [sq_nonneg (y+1),sq_nonneg x]
  have yhi : y ≤ 1 := by nlinarith [sq_nonneg (y-1),sq_nonneg x]
  have xx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have yy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases xx with rfl | rfl | rfl <;> rcases yy with rfl | rfl | rfl <;> norm_num at unit
  all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩

private theorem paid_chunk (book : Book) (m : Marks) (src dst : V3) (s : Bool) (j : TwoWays.Joint2)
    (paid : book (key dst s) = true) (present : sample src dst s j ≠ zeroJ) :
    Executes step (chunk dst s) (pose book m src j) (pose book m dst (sample src dst s j)) := by
  let F := TicksBeforePair.lap (onlyAtJ src site j)
  let arrival : St gTwo := ((book,F),m)
  have ticks : Executes step TicksBeforePair.ticks (pose book m src j) arrival :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have enabled : runs (make dst s) arrival := by
    refine ⟨site,?_⟩
    cases s <;> intro absent <;> apply present <;>
      simp only [sample,TwoWays.gainFirst,zeroJ] <;> rw [show _ = _ from absent]
  have bookEq : Function.update book (key dst s) true = book := by
    funext k
    by_cases h : k = key dst s
    · subst k
      rw [Function.update_self,paid]
    · rw [Function.update_of_ne h]
  have kept : madeFirstF dst s F = onlyAtJ dst site (sample src dst s j) := by
    funext p q
    by_cases atDst : p = dst
    · subst p
      by_cases atSite : q = site
      · subst q
        simp [F,madeFirstF,onlyAtJ,sample]
      · have empty : F dst q = zeroJ := by
          simp [F,TicksBeforePair.lap,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,onlyAtJ,atSite,zeroJ]
        rw [show madeFirstF dst s F dst q = TwoWays.gainFirst s (F dst q) by simp [madeFirstF],empty]
        cases s <;> simp [onlyAtJ,atSite,TwoWays.gainFirst,zeroJ]
    · simp [madeFirstF,onlyAtJ,atDst]
  have finish : step gTwo gTwo (make dst s) arrival (pose book m dst (sample src dst s j)) :=
    ⟨enabled,Prod.ext (Prod.ext bookEq.symm kept.symm) rfl⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,ticks,_,finish,rfl⟩

theorem step_packet (i : Fin 4) :
    sample port mid false (packet i) ≠ zeroJ ∧
    sample mid port true (sample port mid false (packet i)) = packet (i+1) ∧
    packet (i+1) ≠ zeroJ := by
  fin_cases i <;> exact ⟨by decide +kernel,rfl,by decide +kernel⟩

theorem one_loop (b : Bool) (i : Fin 4) :
    Executes step loop (calibrated b i) (calibrated b (i+1)) := by
  obtain ⟨one,eq,two⟩ := step_packet i
  obtain ⟨_,_,midOn,portOn,_,_⟩ := ReferenceEmitter.recorded b
  let book := (endState b).1.1
  let marks := (endState b).2
  have hop := paid_chunk book marks port mid false (packet i) midOn one
  have back := paid_chunk book marks mid port true (sample port mid false (packet i)) portOn (eq ▸ two)
  rw [eq] at back
  exact (executes_append step _ _ _ _).mpr ⟨_,hop,back⟩

def index : Nat → Fin 4
  | 0 => 0
  | n+1 => index n + 1

theorem index_mod (n : Nat) : (index n).val = n % 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((index n).val + 1) % 4 = (n+1) % 4
    rw [ih]
    omega

theorem index_value (i : Fin 4) : index i.val = i := by fin_cases i <;> rfl

theorem run (b : Bool) (n : Nat) : Executes step (repeats n) (endState b) (calibrated b (index n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pair := (executes_append step _ _ _ _).mpr ⟨_,ih,one_loop b (index n)⟩
    exact pair

theorem run_index (b : Bool) (i : Fin 4) : Executes step (repeats i.val) (endState b) (calibrated b i) := by
  simpa only [index_value] using run b i.val

theorem four_return (b : Bool) : Executes step (repeats 4) (endState b) (endState b) := run b 4

theorem same_class (C : NNReal) (b : Bool) (i : Fin 4) :
    APFB01.physicalClass (InClass C gTwo) (calibrated b i) =
      APFB01.physicalClass (InClass C gTwo) (endState b) := by
  have eq : calibrated b i = CornerScalar.state (gain i) (endState b) :=
    Prod.ext (Prod.ext rfl (CornerScalar.localized _ port site reference)) rfl
  have nz : gain i ≠ (0,0) := by fin_cases i <;> decide +kernel
  rw [eq,CornerScalar.physical C _ nz]

theorem loop_charge : charge loop = {address mid false,address port true} := by
  rw [loop,charge_append,ReferenceEmitter.chunk_price,ReferenceEmitter.chunk_price]
  simp

private theorem covered (n : Nat) : charge (repeats n) ⊆ {address mid false,address port true} := by
  induction n with
  | zero =>
    change (∅ : Finset (Rec gTwo)) ⊆ _
    exact Finset.empty_subset _
  | succ n ih =>
    change charge ((repeats n).append loop) ⊆ _
    rw [charge_append,loop_charge]
    exact Finset.union_subset ih (Finset.Subset.refl _)

private theorem unchanged (b : Bool) (n : Nat) :
    charge (whole b n) = charge (ReferenceEmitter.network b) := by
  have previous : charge (ReferenceEmitter.network b) =
      insert (address mid false) (insert (address port true) (resource gTwo (pKeepTwo site).val)) :=
    (ReferenceEmitter.total_bill b).1
  have sub : charge (repeats n) ⊆ charge (ReferenceEmitter.network b) := by
    rw [previous]
    intro k hk
    rcases Finset.mem_insert.mp (covered n hk) with e | other
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp other))))
  exact (charge_append (ReferenceEmitter.network b) (repeats n)).trans (Finset.union_eq_left.mpr sub)

theorem whole_bill (b : Bool) (n : Nat) :
    resource gTwo ⟨gTwo,whole b n⟩ = resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩ ∧
    calibration gTwo (resource gTwo ⟨gTwo,whole b n⟩) = 5 :=
  ⟨unchanged b n,(congrArg (calibration gTwo) (unchanged b n)).trans (ReferenceEmitter.total_bill b).2⟩

theorem full_service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : Nat) :
    let source := RouteService.start GeometricService.source
    let y := calibrated b (index n)
    Executes step (whole b n) source y ∧
    (InClass C gTwo source ⟨gTwo,whole b n⟩ ↔ 3 ≤ C) ∧
    (∀ task ∈ (alignTwo C hr site).carried, task.val (APFB01.physicalClass (InClass C gTwo) y) = true) ∧
    resource gTwo ⟨gTwo,whole b n⟩ = resource gTwo ⟨gTwo,ReferenceEmitter.network b⟩ ∧
    calibration gTwo (resource gTwo ⟨gTwo,whole b n⟩) = 5 := by
  dsimp only
  obtain ⟨_,_,old,tasks,room⟩ := ReferenceEmitter.attached C hc hr b
  obtain ⟨bill,cost⟩ := whole_bill b n
  have newRun : Executes step (whole b n) (RouteService.start GeometricService.source) (calibrated b (index n)) :=
    (executes_append step _ _ _ _).mpr ⟨_,old,run b n⟩
  have budget : InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,whole b n⟩ ↔
      InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,ReferenceEmitter.network b⟩ :=
    ⟨fun h => ⟨⟨_,old⟩,le_trans (congrArg (calibration gTwo) bill).symm.le h.2⟩,
     fun h => ⟨⟨_,newRun⟩,le_trans (congrArg (calibration gTwo) bill).le h.2⟩⟩
  have done : ∀ t ∈ (alignTwo C hr site).carried,
      t.val (APFB01.physicalClass (InClass C gTwo) (calibrated b (index n))) = true :=
    fun t ht => (congrArg t.val (same_class C b (index n))).trans (tasks t ht)
  exact ⟨newRun,budget.trans room,done,bill,cost⟩

#print axioms covers_units
#print axioms step_packet
#print axioms one_loop
#print axioms run
#print axioms four_return
#print axioms same_class
#print axioms whole_bill
#print axioms full_service
end APFOne.DonorCalibration
