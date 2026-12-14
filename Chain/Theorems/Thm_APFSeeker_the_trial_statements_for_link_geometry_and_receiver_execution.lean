/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_trial_statements_for_link_geometry_and_receiver_execution
title: Trial in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Trial142.lean and its original source and build records.
statement: Any later word is checked at the actual reached endpoint and against the resources of the entire executed prefix.
-/
import Definitions.Def_APFSeeker_TheTrialForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Trial142

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.TrialField140 (liftRoom)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

theorem flightRun (n : Nat) (x : StQ gTwo) :
    Executes stepQO (flight n) x (reached n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (executes_append stepQO _ _ _ _).mpr ⟨_,ih,_,⟨True.intro,rfl⟩,rfl⟩

theorem flightCharge (n : Nat) : charge (flight n) = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flight,charge_append,ih]
    simp [charge,Word.single,tick,keptByFragments,keptFrag,TiedGrid.kf]

theorem carried (n : Nat) (x : StQ gTwo) :
    (reached n x).1.1.1 = x.1.1.1 ∧ (reached n x).2 = x.2 ∧
    (reached n x).1.2 = x.1.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => exact ih

private theorem phase (n : Nat) : clock n + 1 = Native142.axis n := by
  have a : ∀ k : Nat, (clock k).val = k % 3 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change ((clock k).val + 1) % 3 = (k+1)%3
      rw [ih]
      omega
  apply Fin.ext
  change ((clock n).val + 1) % 3 = (n+1)%3
  rw [a]
  omega

private theorem fieldFrom (n : Nat) (L : LinksQ) (x : StQ gTwo)
    (seed : x.1.1.2 = Native142.state 0 L) (links : x.1.2.1 = L) :
    (reached n x).1.1.2 = Native142.state n L := by
  induction n with
  | zero => exact seed
  | succ n ih =>
    change APFSib.Links.tickFirstThrough (clock n + 1)
      ((reached n x).1.2.1 (clock n + 1)) (reached n x).1.1.2 = _
    rw [(carried n x).2.2,links,ih,phase]
    exact Native142.law L n

private theorem liftField (x : St gTwo) (L : LinksQ) :
    (liftRoom L x).1.1.2 = x.1.2 := rfl

private theorem liftFirst (x : St gTwo) (L : LinksQ) :
    (liftRoom L x).1.2.1 = L := rfl

private theorem liftSeed (L : LinksQ) (k : Fin 2) :
    (liftRoom L (served k)).1.1.2 = Native142.state 0 L := by
  rw [liftField,served,Native142.seedAtFinish]
  rfl

theorem physicalField (n : Nat) (L : LinksQ) (k : Fin 2) :
    (reached n (liftRoom L (served k))).1.1.2 = Native142.state n L :=
  fieldFrom n L (liftRoom L (served k)) (liftSeed L k) (liftFirst (served k) L)

theorem acquireIff (x : StQ (context 20)) (z : StQ gTwo) :
    Executes stepQO acquire x z ↔ TwoWaysGrid.openFirstAt probe true x.1.1.2 ∧ z = terminal x := by
  constructor
  · rintro ⟨_,⟨opened,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨opened,rfl⟩
  · rintro ⟨opened,rfl⟩
    have bit : runsQO read (actQO make x) := by
      change Function.update x.1.1.1 entry true entry = true
      exact Function.update_self ..
    exact ⟨_,⟨opened,rfl⟩,_,⟨bit,rfl⟩,_,⟨True.intro,rfl⟩,rfl⟩

theorem uniqueEnd {g h : Ctx} (v : Word Fr g h) {x : StQ g} {y z : StQ h}
    (left : Executes stepQO v x y) (right : Executes stepQO v x z) : y = z := by
  induction v with
  | nil => exact left.symm.trans right
  | cons f v ih =>
    obtain ⟨_,⟨_,rfl⟩,left⟩ := left
    obtain ⟨_,⟨_,rfl⟩,right⟩ := right
    exact ih left right

theorem experimentIff (L : LinksQ) (k : Fin 2) (z : StQ gTwo) :
    Executes stepQO experiment (liftRoom L (served k)) z ↔
    TwoWaysGrid.openFirstAt probe true (Native142.state 20 L) ∧ z = output L k := by
  rw [experiment,executes_append]
  constructor
  · rintro ⟨m,hf,ha⟩
    have e := uniqueEnd _ hf (flightRun 20 _)
    subst m
    exact ⟨(physicalField 20 L k) ▸ ((acquireIff _ _).mp ha).1,((acquireIff _ _).mp ha).2⟩
  · intro h
    refine ⟨_,flightRun 20 _,(acquireIff _ _).mpr ⟨?_,h.2⟩⟩
    rw [physicalField]
    exact h.1

theorem scanCharge : charge experiment = {address} := by
  rw [experiment,charge_append,flightCharge]
  simp [acquire,charge,Word.single,make,read,tick,keptByFragments,keptFrag,
    TiedGrid.kf,address,entry,inlE,context]

theorem freshAddress : address ∉ keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl, ServingMotion.original_records]
  simp [address,entry,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]

theorem cost : calibration gTwo (insert address keys) = 4 := by
  have old := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at old
  change ((insert address keys).card : NNReal) = 4
  rw [Finset.card_insert_of_notMem freshAddress,Nat.cast_add,old]
  norm_num

private theorem terminalData (x : StQ (context 20)) :
    (terminal x).1.1.1 = Function.update x.1.1.1 entry true ∧
    (terminal x).2 = x.2 := ⟨rfl,rfl⟩

private theorem flightData (x : StQ gTwo) :
    (terminal (reached 20 x)).1.1.1 = Function.update x.1.1.1 entry true ∧
    (terminal (reached 20 x)).2 = x.2 := by
  obtain ⟨book,marks⟩ := terminalData (reached 20 x)
  exact ⟨book.trans (congrArg (fun t => Function.update t entry true) (carried 20 x).1),
    marks.trans (carried 20 x).2.1⟩

private theorem liftedData (L : LinksQ) (x : St gTwo) :
    Function.update (liftRoom L x).1.1.1 entry true = Function.update x.1.1 entry true ∧
    (liftRoom L x).2 = x.2 := ⟨rfl,rfl⟩

theorem bookAtOutput (L : LinksQ) (k : Fin 2) :
    (output L k).1.1.1 = Function.update (served k).1.1 entry true ∧
    (output L k).2 = (served k).2 := by
  unfold output
  obtain ⟨book,marks⟩ := flightData (liftRoom L (served k))
  obtain ⟨lb,lm⟩ := liftedData L (served k)
  exact ⟨book.trans lb,marks.trans lm⟩

theorem keptTask (C : NNReal) (hr : Respects C) (L : LinksQ) (k : Fin 2)
    (before : satisfies C hr (served k)) :
    satisfies C hr ((output L k).1.1,(output L k).2) := by
  intro t ht
  have ok := before t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (served k) = true at ok
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with e | rest
  · subst d
    change (output L k).1.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [(bookAtOutput L k).1, Function.update_of_ne (by simp [entry,TiedGrid.pairRec,TiedGrid.wayRec])]
    exact ok
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
    change APFMark.Inside.sideAt _ _ j (output L k).2 = true
    rw [(bookAtOutput L k).2]
    exact ok

theorem blankAndLit (L : LinksQ) (k : Fin 2) :
    (reached 20 (liftRoom L (served k))).1.1.1 entry = false ∧
    (output L k).1.1.1 entry = true := by
  rw [(carried 20 _).1,(bookAtOutput L k).1,Function.update_self]
  exact ⟨rfl,rfl⟩

/-- Any later word is checked at the actual reached endpoint and against the resources
of the entire executed prefix. -/
theorem suffix (C : NNReal) (w : Word Fr gTwo gTwo) {x y : StQ gTwo}
    (run : Executes stepQO w x y) {h : Ctx} (u : Word Fr gTwo h) :
    InClassQO C gTwo x ⟨h,w.append u⟩ ↔
    (∃ t, Executes stepQO u y t) ∧ calibration gTwo (charge w ∪ charge u) ≤ cap C gTwo := by
  constructor
  · rintro ⟨⟨v,both⟩,budget⟩
    obtain ⟨m,hm,ht⟩ := (executes_append stepQO w u x v).mp both
    have e := uniqueEnd w hm run
    subst m
    change calibration gTwo (charge (w.append u)) ≤ cap C gTwo at budget
    exact ⟨⟨v,ht⟩,by simpa only [charge_append] using budget⟩
  · rintro ⟨⟨v,tail⟩,budget⟩
    refine ⟨⟨v,(executes_append stepQO w u x v).mpr ⟨y,run,tail⟩⟩,?_⟩
    change calibration gTwo (charge (w.append u)) ≤ cap C gTwo
    rwa [charge_append]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (L : LinksQ) :
    let x := liftRoom L (start site b named83)
    let active := TwoWaysGrid.openFirstAt probe true (Native142.state 20 L)
    let y := output L k
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x (liftRoom L (served k)) ∧
    InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    (∀ z, Executes stepQO (full k) x z ↔ active ∧ z = y) ∧
    charge (full k) = insert address keys ∧
    (∀ ε : NNReal, Price086.bill86 ε (full k) = 4*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ active ∧ 4 ≤ cap C gTwo) ∧
    (active → satisfies C hr (y.1.1,y.2) ∧ y.1.1.1 entry = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
        (∃ t, Executes stepQO u y t) ∧ calibration gTwo (insert address keys ∪ charge u) ≤ cap C gTwo) := by
  intro x active y
  obtain ⟨service,allLinks⟩ := TrialField140.named C hc hr b k
  obtain ⟨before,ad,_⟩ := allLinks L
  have facts := service
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,task,_,spent,_,_⟩ := facts
  have whole : ∀ z, Executes stepQO (full k) x z ↔ active ∧ z = y := by
    intro z
    change Executes stepQO ((Knock132.wholeWord k).append experiment) x z ↔ _
    rw [executes_append]
    constructor
    · rintro ⟨m,hf,ht⟩
      have e := uniqueEnd _ hf before
      subst m
      exact (experimentIff L k z).mp ht
    · intro h
      exact ⟨_,before,(experimentIff L k z).mpr h⟩
  have paid : charge (full k) = insert address keys := by
    rw [full,charge_append,spent,scanCharge,Finset.union_comm,Finset.singleton_union]
  refine ⟨service,before,ad,whole,paid,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (full k)) = 4 * ε
    rw [paid,cost,mul_comm]
  · change ((∃ z, Executes stepQO (full k) x z) ∧ calibration gTwo (charge (full k)) ≤ cap C gTwo) ↔ _
    rw [paid,cost]
    constructor
    · rintro ⟨⟨z,run⟩,budget⟩
      exact ⟨((whole z).mp run).1,budget⟩
    · rintro ⟨a,budget⟩
      exact ⟨⟨y,(whole y).mpr ⟨a,rfl⟩⟩,budget⟩
  · intro a
    refine ⟨keptTask C hr L k task,(blankAndLit L k).2,?_⟩
    intro h u
    simpa only [paid] using suffix C (full k) ((whole y).mpr ⟨a,rfl⟩) u

end Seeker.Trial142
