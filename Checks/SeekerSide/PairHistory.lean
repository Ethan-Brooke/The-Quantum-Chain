import ReciprocalPair
import GateWord

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.RepairCapacity APFOne.OccupiedFlight APFOne.ServiceMemory APFOne.TurnWriter

namespace APFOne.PairHistory

inductive Action | knock | update (gate : Fin 8)
open Action

def wire : Action → Wire twoModulators.dims
  | .knock => knockSecondWire
  | .update i => GateWord.wire i

def actOn (a : Action) (s : St gTwo) : St gTwo := wireState (wire a) s

def prepare (l : List Action) (s : St gTwo) : St gTwo := l.foldl (fun z a => actOn a z) s

def word : List Action → Word Fr gTwo gTwo
  | [] => .nil _
  | a :: rest => .cons (wired (wire a)) (word rest)

def schedule (i j : Fin 8) : List Action := [knock,knock,update i,knock,update j,knock,knock]

/-- This expansion identifies the literal five original knocks and two singleton
gate words, including their time order. -/
theorem schedule_word (i j : Fin 8) :
    word (schedule i j) = (PaidRelativeTurn.history 2).append ((GateWord.word [i]).append
      ((PaidRelativeTurn.history 1).append ((GateWord.word [j]).append (PaidRelativeTurn.history 2)))) := rfl

abbrev ring := GateWord.ring

private def ringAction (a : Action) (z : GateOrder.RingState) : GateOrder.RingState :=
  match a with
  | .knock => APFPaper5.K1.SideAndRing.knock z
  | .update i => GateOrder.refresh i z

private theorem read_step (a : Action) (s : St gTwo) :
    ring (actOn a s) = ringAction a (ring s) := by
  cases a with
  | update i => exact GateWord.prepared_ring [i] s
  | knock =>
    have parts := (APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2).1
    have w := (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).2
    exact (congrArg (fun z => readsCell (secondOf z)) w).trans
      ((congrArg readsCell parts).trans (a_knock_given_the_cell_reads_as_the_archives_knock _))

private theorem ring_after (l : List Action) (s : St gTwo) :
    ring (prepare l s) = l.foldl (fun z a => ringAction a z) (ring s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a rest ih =>
    exact (ih (actOn a s)).trans (congrArg (fun z => rest.foldl (fun v b => ringAction b v) z) (read_step a s))

theorem ring_schedule (i j : Fin 8) (s : St gTwo) :
    ring (prepare (schedule i j) s) = ReciprocalPair.prepare i j (ring s) := ring_after (schedule i j) s

private theorem through_service (s : St gTwo) : ring (ServingMotion.finish s) = ring s := by
  let read : (Fin 18 → Form) → GateOrder.RingState := fun cells =>
    (value (cells 9),fun i => value (cells ⟨i.succ.val+9,Nat.add_lt_add_right i.succ.isLt 9⟩))
  exact congrArg read (funext (inside_through_service s))

theorem executes_word (l : List Action) (s : St gTwo) :
    Executes step (word l) s (prepare l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a rest ih => exact ⟨_,⟨trivial,rfl⟩,ih _⟩

theorem grid_same (l : List Action) (s : St gTwo) : (prepare l s).1 = s.1 := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (actOn a s)

private theorem charge_subset (l : List Action) (p : V3) :
    charge (word l) ⊆ resource gTwo (pKeepTwo p).val := by
  induction l with
  | nil => exact Finset.empty_subset _
  | cons a l ih => exact Finset.union_subset (covered p (wire a)) ih

def whole (p : V3) (l : List Action) := (word l).append (pKeepTwo p).val.2

/-- The literal full original service runs after any sequence of these moves
at its existing three-record bill. In particular this applies to each schedule. -/
theorem admitted_full_service (C : NNReal) (hc : 1 ≤ C) (p : V3) (l : List Action)
    (s : St gTwo) (paid : s.1.1 (pairKey p) = true) :
    let ready := prepare l s
    Executes step (pKeepTwo p).val.2 ready (ServingMotion.finish ready) ∧
      Executes step (whole p l) s (ServingMotion.finish ready) ∧
      InClass C gTwo s ⟨gTwo,whole p l⟩ ∧
      resource gTwo ⟨gTwo,whole p l⟩ = resource gTwo (pKeepTwo p).val := by
  let ready := prepare l s
  have present : ready.1.1 (pairKey p) = true :=
    (congrArg (fun grid : APFPaper6.TiedGrid.St => grid.1 (pairKey p)) (grid_same l s)).trans paid
  have server := (ServingMotion.executes_iff p ready (ServingMotion.finish ready)).mpr ⟨present,rfl⟩
  have run : Executes step (whole p l) s (ServingMotion.finish ready) :=
    (executes_append step (word l) (pKeepTwo p).val.2 s (ServingMotion.finish ready)).mpr
      ⟨ready,executes_word l s,server⟩
  have bill : resource gTwo ⟨gTwo,whole p l⟩ = resource gTwo (pKeepTwo p).val :=
    (charge_append (word l) (pKeepTwo p).val.2).trans (Finset.union_eq_right.mpr (charge_subset l p))
  exact ⟨server,run,⟨⟨_,run⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill⟩

private theorem own_after_step (a : Action) (x : St gTwo) (i : Fin 2) :
    value ((actOn a x).2.1 i) = value (x.2.1 i) := by
  cases a <;> fin_cases i <;> rfl

private theorem own_after (l : List Action) (x : St gTwo) (i : Fin 2) :
    value ((prepare l x).2.1 i) = value (x.2.1 i) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => exact (ih (actOn a x)).trans (own_after_step a x i)

private theorem own_served (x : St gTwo) (i : Fin 2) :
    value ((ServingMotion.finish x).2.1 i) = true := by
  change value (drawCell twoModulators.dims x.2
    (.beside (embed (APFMark.Inside.marksAt twoModulators Finset.univ i)) (.var i.val))) = true
  have hm : APFMark.Inside.marksAt twoModulators Finset.univ i = marked := by
    exact if_pos (Finset.mem_univ i)
  rw [hm]; rfl

private theorem listed (x : St gTwo) (i : Fin 2) (h : value (x.2.1 i) = true) :
    (dMarksTwo i).val x = true := by
  change (value (x.2.1 i) || _) = true
  rw [h]; rfl

/-- Every carried physical distinction remains established after any number of
these two original moves, including each finite prefix of the preparation. -/
theorem full_family_at_every_cut (C : NNReal) (hr : Respects C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (l : List Action) :
    let y := prepare l (ServingMotion.finish s)
    ∀ t ∈ (alignTwo C hr p).carried, t.val (APFB01.physicalClass (InClass C gTwo) y) = true := by
  dsimp only
  let x := ServingMotion.finish s
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (prepare l x) = true
  rcases Finset.mem_insert.mp hd with h | h
  · subst d
    exact (congrArg (fun grid : APFPaper6.TiedGrid.St => grid.1 (pairKey p)) (grid_same l x)).trans paid
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact listed _ i ((own_after l x i).trans (own_served s i))

def guarded (p : V3) (l : List Action) : Word Fr gTwo gTwo :=
  (pKeepTwo p).val.2.append (whole p l)

/-- Run the same full original server on both sides of the wire history,
with the complete record union equal to that of one ordinary service. -/
theorem both_services (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (l : List Action) :
    let out := ServingMotion.finish (prepare l (ServingMotion.finish s))
    pKeepTwo p ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    Executes step (guarded p l) s out ∧ InClass C gTwo s ⟨gTwo,guarded p l⟩ ∧
    resource gTwo ⟨gTwo,guarded p l⟩ = resource gTwo (pKeepTwo p).val := by
  let x := ServingMotion.finish s
  let out := ServingMotion.finish (prepare l x)
  have first := (ServingMotion.executes_iff p s x).mpr ⟨paid,rfl⟩
  have second := admitted_full_service C hc p l x paid
  have bill : resource gTwo ⟨gTwo,guarded p l⟩ = resource gTwo (pKeepTwo p).val :=
    (charge_append (pKeepTwo p).val.2 (whole p l)).trans
      ((congrArg (fun z => charge (pKeepTwo p).val.2 ∪ z) second.2.2.2).trans (Finset.union_self _))
  have run : Executes step (guarded p l) s out :=
    (executes_append step (pKeepTwo p).val.2 (whole p l) s out).mpr ⟨x,first,second.2.1⟩
  exact ⟨InstalledUse.full_joint_with_actual_use C hr p,run,
    ⟨⟨_,run⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill⟩


/-- For each independent choice of partners the same original server brackets a
concrete word on the original state. At every prefix all carried distinctions
hold. The final ring realizes exactly the chosen preparation and is settled. -/
theorem paid_pair_history (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) (a b : Bool) :
    let i := ReciprocalPair.pickGate a
    let j := ReciprocalPair.pickGate b
    let l := schedule i j
    let x := ServingMotion.finish s
    let out := ServingMotion.finish (prepare l x)
    pKeepTwo p ∈ Retarget.joints C hr gTwo (alignTwo C hr p).carried ∧
    Executes step (guarded p l) s out ∧ InClass C gTwo s ⟨gTwo,guarded p l⟩ ∧
    resource gTwo ⟨gTwo,guarded p l⟩ = resource gTwo (pKeepTwo p).val ∧
    (∀ (n : Nat), ∀ t ∈ (alignTwo C hr p).carried,
      t.val (APFB01.physicalClass (InClass C gTwo) (prepare (l.take n) x)) = true) ∧
    ring out = ReciprocalPair.prepare i j (ring s) ∧ APFPaper5.K1.SideAndRing.held (ring out) := by
  let i := ReciprocalPair.pickGate a
  let j := ReciprocalPair.pickGate b
  let l := schedule i j
  let x := ServingMotion.finish s
  let out := ServingMotion.finish (prepare l x)
  obtain ⟨joint,runs,admitted,bill⟩ := both_services C hc hr p s paid l
  have same : ring out = ReciprocalPair.prepare i j (ring s) :=
    (through_service (prepare l x)).trans ((ring_schedule i j x).trans
      (congrArg (ReciprocalPair.prepare i j) (through_service s)))
  exact ⟨joint,runs,admitted,bill,fun n => full_family_at_every_cut C hr p s paid (l.take n),
    same,same.symm ▸ ReciprocalPair.every_choice_settles (ring s) a b⟩

/-- Allow any number of ordinary second knocks between the two singleton visits. -/
def separated (i j : Fin 8) (n : Nat) : List Action :=
  knock :: knock :: update i :: (List.replicate n Action.knock ++ [update j,knock,knock])

theorem one_separation (i j : Fin 8) : separated i j 1 = schedule i j := rfl

private theorem knocked_tail_word (n : Nat) (t : List Action) :
    word (List.replicate n Action.knock ++ t) = (PaidRelativeTurn.history n).append (word t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (fun v => Word.cons RelativeRecombination.secondKnock v) ih

theorem separated_word (i j : Fin 8) (n : Nat) :
    word (separated i j n) = (PaidRelativeTurn.history 2).append ((GateWord.word [i]).append
      ((PaidRelativeTurn.history n).append ((GateWord.word [j]).append (PaidRelativeTurn.history 2)))) :=
  congrArg (fun v => Word.cons RelativeRecombination.secondKnock
    (Word.cons RelativeRecombination.secondKnock (Word.cons (GateWord.fragment i) v)))
    (knocked_tail_word n [update j,knock,knock])

private theorem repeated_ring (n : Nat) (z : GateOrder.RingState) :
    (List.replicate n Action.knock).foldl (fun v a => ringAction a v) z =
      APFPaper5.K1.SideAndRing.knock^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ih (APFPaper5.K1.SideAndRing.knock z)

def separatedRing (i j : Fin 8) (n : Nat) (z : GateOrder.RingState) : GateOrder.RingState :=
  GateSymmetry.two (GateOrder.refresh j (APFPaper5.K1.SideAndRing.knock^[n]
    (GateOrder.refresh i (GateSymmetry.two z))))

theorem reads_separated (i j : Fin 8) (n : Nat) (s : St gTwo) :
    ring (prepare (separated i j n) s) = separatedRing i j n (ring s) := by
  rw [ring_after]
  simp only [separated,List.foldl_cons,List.foldl_append,List.foldl_nil,repeated_ring]
  rfl

/-- The two complete services leave the exact ring calculation intact at every separation.
The admission, bill and every-cut results apply to this same action list. -/
theorem reads_served_separated (i j : Fin 8) (n : Nat) (s : St gTwo) :
    ring (ServingMotion.finish (prepare (separated i j n) (ServingMotion.finish s))) =
      separatedRing i j n (ring s) :=
  (through_service _).trans ((reads_separated i j n _).trans
    (congrArg (separatedRing i j n) (through_service s)))

#print axioms separated_word
#print axioms reads_served_separated

#print axioms schedule_word
#print axioms ring_schedule
#print axioms paid_pair_history
end APFOne.PairHistory
