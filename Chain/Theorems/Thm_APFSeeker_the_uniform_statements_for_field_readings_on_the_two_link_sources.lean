/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_uniform_statements_for_field_readings_on_the_two_link_sources
title: Uniform in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Uniform144.lean and its original source and build records.
statement: Exact four addresses, original service, full task, and readback of the uniform-positive choice. Starting geometry is supplied throughout.
-/
import Definitions.Def_APFSeeker_TheUniformForFieldReadingsOnTheTwoLinkSources

set_option autoImplicit false

namespace Seeker.Uniform144

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.TrialField140 (liftRoom)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

open Seeker.Trial142 (context tick flight reached served carried flightCharge flightRun physicalField uniqueEnd suffix)

theorem acquireIff (x : StQ (context 13)) (z : StQ gTwo) :
    Executes stepQO acquire x z ↔ TwoWaysGrid.openFirstAt probe false x.1.1.2 ∧ z = terminal x := by
  constructor
  · rintro ⟨_,⟨opened,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨opened,rfl⟩
  · rintro ⟨opened,rfl⟩
    have bit : runsQO read (actQO make x) := by
      change Function.update x.1.1.1 entry true entry = true
      exact Function.update_self ..
    exact ⟨_,⟨opened,rfl⟩,_,⟨bit,rfl⟩,_,⟨True.intro,rfl⟩,_,⟨True.intro,rfl⟩,rfl⟩

theorem experimentIff (L : LinksQ) (k : Fin 2) (z : StQ gTwo) :
    Executes stepQO experiment (liftRoom L (served k)) z ↔
    TwoWaysGrid.openFirstAt probe false (Native142.state 13 L) ∧ z = output L k := by
  rw [experiment,executes_append]
  constructor
  · rintro ⟨m,hf,ha⟩
    have e := uniqueEnd _ hf (flightRun 13 _)
    subst m
    exact ⟨(physicalField 13 L k) ▸ ((acquireIff _ _).mp ha).1,((acquireIff _ _).mp ha).2⟩
  · intro h
    refine ⟨_,flightRun 13 _,(acquireIff _ _).mpr ⟨?_,h.2⟩⟩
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

private theorem terminalData (x : StQ (context 13)) :
    (terminal x).1.1.1 = Function.update x.1.1.1 entry true ∧
    (terminal x).2 = x.2 := ⟨rfl,rfl⟩

private theorem flightData (x : StQ gTwo) :
    (terminal (reached 13 x)).1.1.1 = Function.update x.1.1.1 entry true ∧
    (terminal (reached 13 x)).2 = x.2 := by
  obtain ⟨book,marks⟩ := terminalData (reached 13 x)
  exact ⟨book.trans (congrArg (fun t => Function.update t entry true) (carried 13 x).1),
    marks.trans (carried 13 x).2.1⟩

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
    (reached 13 (liftRoom L (served k))).1.1.1 entry = false ∧
    (output L k).1.1.1 entry = true := by
  rw [(carried 13 _).1,(bookAtOutput L k).1,Function.update_self]
  exact ⟨rfl,rfl⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (L : LinksQ) :
    let x := liftRoom L (start site b named83)
    let active := TwoWaysGrid.openFirstAt probe false (Native142.state 13 L)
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

open Seeker.Native142 (value atNamed outside)

open Seeker.Sides143 (table)

private theorem row6_m2_0_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,0,-2⟩ = (⟨0,0,0,0⟩,⟨-8,0,0,0⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_m2_0_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,0,0⟩ = TwoWaysGrid.zeroJ := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_m2_0_2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,0,2⟩ = (⟨0,0,0,0⟩,⟨-8,0,0,0⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_m2_2_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,2,-2⟩ = (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_m2_2_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,2,0⟩ = (⟨0,0,0,0⟩,⟨-8,0,0,-8⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_m2_2_2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨-2,2,2⟩ = (⟨0,0,0,0⟩,⟨0,-4,4,0⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_0_0_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,0,-2⟩ = (if rev then (⟨8,0,0,0⟩,⟨-4,-4,-4,-4⟩) else (⟨8,0,0,0⟩,⟨4,-4,-4,4⟩)) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_0_0_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,0,0⟩ = (if rev then (⟨0,0,-16,0⟩,⟨8,8,-8,-8⟩) else (⟨0,0,-16,0⟩,⟨8,-8,8,-8⟩)) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_0_0_2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,0,2⟩ = (if rev then (⟨-8,0,0,0⟩,⟨4,4,4,4⟩) else (⟨-8,0,0,0⟩,⟨-4,4,4,-4⟩)) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_0_2_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,2,-2⟩ = (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_0_2_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,2,0⟩ = TwoWaysGrid.zeroJ := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_0_2_2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨0,2,2⟩ = (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_2_0_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,0,-2⟩ = (if rev then (⟨4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩)) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_2_0_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,0,0⟩ = TwoWaysGrid.zeroJ := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_2_0_2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,0,2⟩ = (if rev then (⟨4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩)) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_2_2_m2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,2,-2⟩ = (⟨4,0,0,4⟩,⟨0,0,0,0⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_2_2_0 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,2,0⟩ = (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row6_2_2_2 (checker rev : Bool) :
    value (table checker rev) 6 ⟨2,2,2⟩ = (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) := by
  cases checker <;> cases rev <;> decide +kernel

private theorem row7_m2_1_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,1,-2⟩ = (if checker then (if rev then (⟨-8,0,0,0⟩,⟨4,0,0,4⟩) else (⟨8,0,0,0⟩,⟨4,0,0,4⟩)) else (if rev then (⟨8,0,0,0⟩,⟨4,0,0,4⟩) else (⟨-8,0,0,0⟩,⟨4,0,0,4⟩))) := by
  exact atNamed (table checker rev) 6 ⟨-2,1,-2⟩ ⟨-2,0,-2⟩ ⟨-2,2,-2⟩
    (⟨0,0,0,0⟩,⟨-8,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) (if checker then (if rev then (⟨-8,0,0,0⟩,⟨4,0,0,4⟩) else (⟨8,0,0,0⟩,⟨4,0,0,4⟩)) else (if rev then (⟨8,0,0,0⟩,⟨4,0,0,4⟩) else (⟨-8,0,0,0⟩,⟨4,0,0,4⟩)))
    (by decide +kernel) (by decide +kernel) (row6_m2_0_m2 checker rev) (row6_m2_2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_m2_1_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,1,0⟩ = (⟨0,0,0,0⟩,⟨0,8,-8,0⟩) := by
  exact atNamed (table checker rev) 6 ⟨-2,1,0⟩ ⟨-2,0,0⟩ ⟨-2,2,0⟩
    TwoWaysGrid.zeroJ (⟨0,0,0,0⟩,⟨-8,0,0,-8⟩) (⟨0,0,0,0⟩,⟨0,8,-8,0⟩)
    (by decide +kernel) (by decide +kernel) (row6_m2_0_0 checker rev) (row6_m2_2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_m2_1_2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,1,2⟩ = (if checker then (if rev then (⟨-8,0,0,0⟩,⟨-4,0,0,-4⟩) else (⟨8,0,0,0⟩,⟨-4,0,0,-4⟩)) else (if rev then (⟨8,0,0,0⟩,⟨-4,0,0,-4⟩) else (⟨-8,0,0,0⟩,⟨-4,0,0,-4⟩))) := by
  exact atNamed (table checker rev) 6 ⟨-2,1,2⟩ ⟨-2,0,2⟩ ⟨-2,2,2⟩
    (⟨0,0,0,0⟩,⟨-8,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-4,4,0⟩) (if checker then (if rev then (⟨-8,0,0,0⟩,⟨-4,0,0,-4⟩) else (⟨8,0,0,0⟩,⟨-4,0,0,-4⟩)) else (if rev then (⟨8,0,0,0⟩,⟨-4,0,0,-4⟩) else (⟨-8,0,0,0⟩,⟨-4,0,0,-4⟩)))
    (by decide +kernel) (by decide +kernel) (row6_m2_0_2 checker rev) (row6_m2_2_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_m2_3_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,3,-2⟩ = (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 6 ⟨-2,3,-2⟩ ⟨-2,2,-2⟩ ⟨-2,4,-2⟩
    (⟨0,0,0,0⟩,⟨0,4,-4,0⟩) TwoWaysGrid.zeroJ (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (row6_m2_2_m2 checker rev) (outside (table checker rev) 6 ⟨-2,4,-2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_m2_3_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,3,0⟩ = (if rev then (⟨8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 6 ⟨-2,3,0⟩ ⟨-2,2,0⟩ ⟨-2,4,0⟩
    (⟨0,0,0,0⟩,⟨-8,0,0,-8⟩) TwoWaysGrid.zeroJ (if rev then (⟨8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (row6_m2_2_0 checker rev) (outside (table checker rev) 6 ⟨-2,4,0⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_m2_3_2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨-2,3,2⟩ = (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 6 ⟨-2,3,2⟩ ⟨-2,2,2⟩ ⟨-2,4,2⟩
    (⟨0,0,0,0⟩,⟨0,-4,4,0⟩) TwoWaysGrid.zeroJ (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (row6_m2_2_2 checker rev) (outside (table checker rev) 6 ⟨-2,4,2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_0_1_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,1,-2⟩ = (if rev then (⟨12,-4,4,-4⟩,⟨0,0,0,0⟩) else (⟨12,4,-4,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 6 ⟨0,1,-2⟩ ⟨0,0,-2⟩ ⟨0,2,-2⟩
    (if rev then (⟨8,0,0,0⟩,⟨-4,-4,-4,-4⟩) else (⟨8,0,0,0⟩,⟨4,-4,-4,4⟩)) (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩) (if rev then (⟨12,-4,4,-4⟩,⟨0,0,0,0⟩) else (⟨12,4,-4,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (row6_0_0_m2 checker rev) (row6_0_2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_0_1_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,1,0⟩ = (if rev then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 6 ⟨0,1,0⟩ ⟨0,0,0⟩ ⟨0,2,0⟩
    (if rev then (⟨0,0,-16,0⟩,⟨8,8,-8,-8⟩) else (⟨0,0,-16,0⟩,⟨8,-8,8,-8⟩)) TwoWaysGrid.zeroJ (if rev then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (row6_0_0_0 checker rev) (row6_0_2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_0_1_2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,1,2⟩ = (if rev then (⟨-12,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-12,-4,4,4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 6 ⟨0,1,2⟩ ⟨0,0,2⟩ ⟨0,2,2⟩
    (if rev then (⟨-8,0,0,0⟩,⟨4,4,4,4⟩) else (⟨-8,0,0,0⟩,⟨-4,4,4,-4⟩)) (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩) (if rev then (⟨-12,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-12,-4,4,4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (row6_0_0_2 checker rev) (row6_0_2_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_0_3_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,3,-2⟩ = (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 6 ⟨0,3,-2⟩ ⟨0,2,-2⟩ ⟨0,4,-2⟩
    (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩) TwoWaysGrid.zeroJ (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (row6_0_2_m2 checker rev) (outside (table checker rev) 6 ⟨0,4,-2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_0_3_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,3,0⟩ = TwoWaysGrid.zeroJ := by
  exact atNamed (table checker rev) 6 ⟨0,3,0⟩ ⟨0,2,0⟩ ⟨0,4,0⟩
    TwoWaysGrid.zeroJ TwoWaysGrid.zeroJ TwoWaysGrid.zeroJ
    (by decide +kernel) (by decide +kernel) (row6_0_2_0 checker rev) (outside (table checker rev) 6 ⟨0,4,0⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_0_3_2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨0,3,2⟩ = (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 6 ⟨0,3,2⟩ ⟨0,2,2⟩ ⟨0,4,2⟩
    (⟨0,-4,4,0⟩,⟨-4,0,0,-4⟩) TwoWaysGrid.zeroJ (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (row6_0_2_2 checker rev) (outside (table checker rev) 6 ⟨0,4,2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_2_1_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,1,-2⟩ = (if rev then (⟨4,-4,4,-4⟩,⟨4,0,0,4⟩) else (⟨-4,-4,4,4⟩,⟨4,0,0,4⟩)) := by
  exact atNamed (table checker rev) 6 ⟨2,1,-2⟩ ⟨2,0,-2⟩ ⟨2,2,-2⟩
    (if rev then (⟨4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩)) (⟨4,0,0,4⟩,⟨0,0,0,0⟩) (if rev then (⟨4,-4,4,-4⟩,⟨4,0,0,4⟩) else (⟨-4,-4,4,4⟩,⟨4,0,0,4⟩))
    (by decide +kernel) (by decide +kernel) (row6_2_0_m2 checker rev) (row6_2_2_m2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_2_1_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,1,0⟩ = (⟨0,0,0,0⟩,⟨0,-8,8,0⟩) := by
  exact atNamed (table checker rev) 6 ⟨2,1,0⟩ ⟨2,0,0⟩ ⟨2,2,0⟩
    TwoWaysGrid.zeroJ (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-8,8,0⟩)
    (by decide +kernel) (by decide +kernel) (row6_2_0_0 checker rev) (row6_2_2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_2_1_2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,1,2⟩ = (if rev then (⟨4,-4,4,-4⟩,⟨-4,0,0,-4⟩) else (⟨-4,-4,4,4⟩,⟨-4,0,0,-4⟩)) := by
  exact atNamed (table checker rev) 6 ⟨2,1,2⟩ ⟨2,0,2⟩ ⟨2,2,2⟩
    (if rev then (⟨4,4,4,4⟩,⟨0,0,0,0⟩) else (⟨-4,4,4,-4⟩,⟨0,0,0,0⟩)) (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) (if rev then (⟨4,-4,4,-4⟩,⟨-4,0,0,-4⟩) else (⟨-4,-4,4,4⟩,⟨-4,0,0,-4⟩))
    (by decide +kernel) (by decide +kernel) (row6_2_0_2 checker rev) (row6_2_2_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_2_3_m2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,3,-2⟩ = (if checker then (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 6 ⟨2,3,-2⟩ ⟨2,2,-2⟩ ⟨2,4,-2⟩
    (⟨4,0,0,4⟩,⟨0,0,0,0⟩) TwoWaysGrid.zeroJ (if checker then (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (row6_2_2_m2 checker rev) (outside (table checker rev) 6 ⟨2,4,-2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_2_3_0 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,3,0⟩ = (if checker then (if rev then (⟨8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨8,0,0,8⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 6 ⟨2,3,0⟩ ⟨2,2,0⟩ ⟨2,4,0⟩
    (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) TwoWaysGrid.zeroJ (if checker then (if rev then (⟨8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨8,0,0,8⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (row6_2_2_0 checker rev) (outside (table checker rev) 6 ⟨2,4,0⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row7_2_3_2 (checker rev : Bool) :
    value (table checker rev) 7 ⟨2,3,2⟩ = (if checker then (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 6 ⟨2,3,2⟩ ⟨2,2,2⟩ ⟨2,4,2⟩
    (⟨-4,0,0,-4⟩,⟨0,0,0,0⟩) TwoWaysGrid.zeroJ (if checker then (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (row6_2_2_2 checker rev) (outside (table checker rev) 6 ⟨2,4,2⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_m2_1_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨-2,1,-1⟩ = (if checker then (if rev then (⟨-8,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨8,4,-4,0⟩,⟨8,0,0,8⟩)) else (if rev then (⟨8,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨-8,4,-4,0⟩,⟨8,0,0,8⟩))) := by
  exact atNamed (table checker rev) 7 ⟨-2,1,-1⟩ ⟨-2,1,-2⟩ ⟨-2,1,0⟩
    (if checker then (if rev then (⟨-8,0,0,0⟩,⟨4,0,0,4⟩) else (⟨8,0,0,0⟩,⟨4,0,0,4⟩)) else (if rev then (⟨8,0,0,0⟩,⟨4,0,0,4⟩) else (⟨-8,0,0,0⟩,⟨4,0,0,4⟩))) (⟨0,0,0,0⟩,⟨0,8,-8,0⟩) (if checker then (if rev then (⟨-8,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨8,4,-4,0⟩,⟨8,0,0,8⟩)) else (if rev then (⟨8,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨-8,4,-4,0⟩,⟨8,0,0,8⟩)))
    (by decide +kernel) (by decide +kernel) (row7_m2_1_m2 checker rev) (row7_m2_1_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_m2_1_1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨-2,1,1⟩ = (if checker then (if rev then (⟨-8,0,0,-8⟩,⟨-8,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨8,4,-4,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨8,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨-8,4,-4,0⟩))) := by
  exact atNamed (table checker rev) 7 ⟨-2,1,1⟩ ⟨-2,1,0⟩ ⟨-2,1,2⟩
    (⟨0,0,0,0⟩,⟨0,8,-8,0⟩) (if checker then (if rev then (⟨-8,0,0,0⟩,⟨-4,0,0,-4⟩) else (⟨8,0,0,0⟩,⟨-4,0,0,-4⟩)) else (if rev then (⟨8,0,0,0⟩,⟨-4,0,0,-4⟩) else (⟨-8,0,0,0⟩,⟨-4,0,0,-4⟩))) (if checker then (if rev then (⟨-8,0,0,-8⟩,⟨-8,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨8,4,-4,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨8,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨-8,4,-4,0⟩)))
    (by decide +kernel) (by decide +kernel) (row7_m2_1_0 checker rev) (row7_m2_1_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_m2_3_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨-2,3,-1⟩ = (if rev then (⟨0,-4,4,0⟩,⟨8,0,0,8⟩) else (⟨0,4,-4,0⟩,⟨-8,0,0,-8⟩)) := by
  exact atNamed (table checker rev) 7 ⟨-2,3,-1⟩ ⟨-2,3,-2⟩ ⟨-2,3,0⟩
    (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩)) (if rev then (⟨8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩)) (if rev then (⟨0,-4,4,0⟩,⟨8,0,0,8⟩) else (⟨0,4,-4,0⟩,⟨-8,0,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (row7_m2_3_m2 checker rev) (row7_m2_3_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_m2_3_1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨-2,3,1⟩ = (if rev then (⟨8,0,0,8⟩,⟨0,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨0,-4,4,0⟩)) := by
  exact atNamed (table checker rev) 7 ⟨-2,3,1⟩ ⟨-2,3,0⟩ ⟨-2,3,2⟩
    (if rev then (⟨8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩)) (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) (if rev then (⟨8,0,0,8⟩,⟨0,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨0,-4,4,0⟩))
    (by decide +kernel) (by decide +kernel) (row7_m2_3_0 checker rev) (row7_m2_3_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_0_1_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨0,1,-1⟩ = (if rev then (⟨12,-4,4,-4⟩,⟨-8,8,-8,-8⟩) else (⟨12,4,-4,-4⟩,⟨8,8,-8,8⟩)) := by
  exact atNamed (table checker rev) 7 ⟨0,1,-1⟩ ⟨0,1,-2⟩ ⟨0,1,0⟩
    (if rev then (⟨12,-4,4,-4⟩,⟨0,0,0,0⟩) else (⟨12,4,-4,-4⟩,⟨0,0,0,0⟩)) (if rev then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) (if rev then (⟨12,-4,4,-4⟩,⟨-8,8,-8,-8⟩) else (⟨12,4,-4,-4⟩,⟨8,8,-8,8⟩))
    (by decide +kernel) (by decide +kernel) (row7_0_1_m2 checker rev) (row7_0_1_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_0_1_1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨0,1,1⟩ = (if rev then (⟨-8,8,-8,-8⟩,⟨-12,4,-4,4⟩) else (⟨8,8,-8,8⟩,⟨-12,-4,4,4⟩)) := by
  exact atNamed (table checker rev) 7 ⟨0,1,1⟩ ⟨0,1,0⟩ ⟨0,1,2⟩
    (if rev then (⟨-8,8,-8,-8⟩,⟨0,0,0,0⟩) else (⟨8,8,-8,8⟩,⟨0,0,0,0⟩)) (if rev then (⟨-12,4,-4,4⟩,⟨0,0,0,0⟩) else (⟨-12,-4,4,4⟩,⟨0,0,0,0⟩)) (if rev then (⟨-8,8,-8,-8⟩,⟨-12,4,-4,4⟩) else (⟨8,8,-8,8⟩,⟨-12,-4,4,4⟩))
    (by decide +kernel) (by decide +kernel) (row7_0_1_0 checker rev) (row7_0_1_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_0_3_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨0,3,-1⟩ = (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) := by
  exact atNamed (table checker rev) 7 ⟨0,3,-1⟩ ⟨0,3,-2⟩ ⟨0,3,0⟩
    (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) TwoWaysGrid.zeroJ (⟨0,-8,8,0⟩,⟨0,0,0,0⟩)
    (by decide +kernel) (by decide +kernel) (row7_0_3_m2 checker rev) (row7_0_3_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_0_3_1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨0,3,1⟩ = (⟨0,0,0,0⟩,⟨0,-8,8,0⟩) := by
  exact atNamed (table checker rev) 7 ⟨0,3,1⟩ ⟨0,3,0⟩ ⟨0,3,2⟩
    TwoWaysGrid.zeroJ (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) (⟨0,0,0,0⟩,⟨0,-8,8,0⟩)
    (by decide +kernel) (by decide +kernel) (row7_0_3_0 checker rev) (row7_0_3_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_2_1_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨2,1,-1⟩ = (if rev then (⟨4,0,0,-4⟩,⟨-8,0,0,-8⟩) else (⟨-4,0,0,4⟩,⟨-8,0,0,-8⟩)) := by
  exact atNamed (table checker rev) 7 ⟨2,1,-1⟩ ⟨2,1,-2⟩ ⟨2,1,0⟩
    (if rev then (⟨4,-4,4,-4⟩,⟨4,0,0,4⟩) else (⟨-4,-4,4,4⟩,⟨4,0,0,4⟩)) (⟨0,0,0,0⟩,⟨0,-8,8,0⟩) (if rev then (⟨4,0,0,-4⟩,⟨-8,0,0,-8⟩) else (⟨-4,0,0,4⟩,⟨-8,0,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (row7_2_1_m2 checker rev) (row7_2_1_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_2_1_1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨2,1,1⟩ = (if rev then (⟨8,0,0,8⟩,⟨4,0,0,-4⟩) else (⟨8,0,0,8⟩,⟨-4,0,0,4⟩)) := by
  exact atNamed (table checker rev) 7 ⟨2,1,1⟩ ⟨2,1,0⟩ ⟨2,1,2⟩
    (⟨0,0,0,0⟩,⟨0,-8,8,0⟩) (if rev then (⟨4,-4,4,-4⟩,⟨-4,0,0,-4⟩) else (⟨-4,-4,4,4⟩,⟨-4,0,0,-4⟩)) (if rev then (⟨8,0,0,8⟩,⟨4,0,0,-4⟩) else (⟨8,0,0,8⟩,⟨-4,0,0,4⟩))
    (by decide +kernel) (by decide +kernel) (row7_2_1_0 checker rev) (row7_2_1_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_2_3_m1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨2,3,-1⟩ = (if checker then (if rev then (⟨0,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨0,-4,4,0⟩,⟨-8,0,0,-8⟩)) else (if rev then (⟨0,-4,4,0⟩,⟨-8,0,0,-8⟩) else (⟨0,4,-4,0⟩,⟨8,0,0,8⟩))) := by
  exact atNamed (table checker rev) 7 ⟨2,3,-1⟩ ⟨2,3,-2⟩ ⟨2,3,0⟩
    (if checker then (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨8,0,0,8⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨0,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨0,-4,4,0⟩,⟨-8,0,0,-8⟩)) else (if rev then (⟨0,-4,4,0⟩,⟨-8,0,0,-8⟩) else (⟨0,4,-4,0⟩,⟨8,0,0,8⟩)))
    (by decide +kernel) (by decide +kernel) (row7_2_3_m2 checker rev) (row7_2_3_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row8_2_3_1 (checker rev : Bool) :
    value (table checker rev) 8 ⟨2,3,1⟩ = (if checker then (if rev then (⟨8,0,0,8⟩,⟨0,-4,4,0⟩) else (⟨-8,0,0,-8⟩,⟨0,4,-4,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨0,4,-4,0⟩) else (⟨8,0,0,8⟩,⟨0,-4,4,0⟩))) := by
  exact atNamed (table checker rev) 7 ⟨2,3,1⟩ ⟨2,3,0⟩ ⟨2,3,2⟩
    (if checker then (if rev then (⟨8,0,0,8⟩,⟨0,0,0,0⟩) else (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨0,0,0,0⟩) else (⟨8,0,0,8⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨0,-4,4,0⟩,⟨0,0,0,0⟩) else (⟨0,4,-4,0⟩,⟨0,0,0,0⟩)) else (if rev then (⟨0,4,-4,0⟩,⟨0,0,0,0⟩) else (⟨0,-4,4,0⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨8,0,0,8⟩,⟨0,-4,4,0⟩) else (⟨-8,0,0,-8⟩,⟨0,4,-4,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨0,4,-4,0⟩) else (⟨8,0,0,8⟩,⟨0,-4,4,0⟩)))
    (by decide +kernel) (by decide +kernel) (row7_2_3_0 checker rev) (row7_2_3_2 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row9_m1_1_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-1,1,-1⟩ = (if checker then (if rev then (⟨-8,12,-12,0⟩,⟨20,4,-4,4⟩) else (⟨8,12,-12,0⟩,⟨20,-4,4,4⟩)) else (if rev then (⟨8,12,-12,0⟩,⟨20,4,-4,4⟩) else (⟨-8,12,-12,0⟩,⟨20,-4,4,4⟩))) := by
  exact atNamed (table checker rev) 8 ⟨-1,1,-1⟩ ⟨-2,1,-1⟩ ⟨0,1,-1⟩
    (if checker then (if rev then (⟨-8,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨8,4,-4,0⟩,⟨8,0,0,8⟩)) else (if rev then (⟨8,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨-8,4,-4,0⟩,⟨8,0,0,8⟩))) (if rev then (⟨12,-4,4,-4⟩,⟨-8,8,-8,-8⟩) else (⟨12,4,-4,-4⟩,⟨8,8,-8,8⟩)) (if checker then (if rev then (⟨-8,12,-12,0⟩,⟨20,4,-4,4⟩) else (⟨8,12,-12,0⟩,⟨20,-4,4,4⟩)) else (if rev then (⟨8,12,-12,0⟩,⟨20,4,-4,4⟩) else (⟨-8,12,-12,0⟩,⟨20,-4,4,4⟩)))
    (by decide +kernel) (by decide +kernel) (row8_m2_1_m1 checker rev) (row8_0_1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row9_m1_1_1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-1,1,1⟩ = (if checker then (if rev then (⟨-12,-8,0,-12⟩,⟨-4,20,-4,-4⟩) else (⟨-12,8,0,-12⟩,⟨4,20,-4,4⟩)) else (if rev then (⟨-12,8,0,-12⟩,⟨-4,20,-4,-4⟩) else (⟨-12,-8,0,-12⟩,⟨4,20,-4,4⟩))) := by
  exact atNamed (table checker rev) 8 ⟨-1,1,1⟩ ⟨-2,1,1⟩ ⟨0,1,1⟩
    (if checker then (if rev then (⟨-8,0,0,-8⟩,⟨-8,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨8,4,-4,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨8,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨-8,4,-4,0⟩))) (if rev then (⟨-8,8,-8,-8⟩,⟨-12,4,-4,4⟩) else (⟨8,8,-8,8⟩,⟨-12,-4,4,4⟩)) (if checker then (if rev then (⟨-12,-8,0,-12⟩,⟨-4,20,-4,-4⟩) else (⟨-12,8,0,-12⟩,⟨4,20,-4,4⟩)) else (if rev then (⟨-12,8,0,-12⟩,⟨-4,20,-4,-4⟩) else (⟨-12,-8,0,-12⟩,⟨4,20,-4,4⟩)))
    (by decide +kernel) (by decide +kernel) (row8_m2_1_1 checker rev) (row8_0_1_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row9_m1_3_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-1,3,-1⟩ = (if rev then (⟨0,4,-4,0⟩,⟨0,-8,8,0⟩) else (⟨0,-4,4,0⟩,⟨0,-8,8,0⟩)) := by
  exact atNamed (table checker rev) 8 ⟨-1,3,-1⟩ ⟨-2,3,-1⟩ ⟨0,3,-1⟩
    (if rev then (⟨0,-4,4,0⟩,⟨8,0,0,8⟩) else (⟨0,4,-4,0⟩,⟨-8,0,0,-8⟩)) (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) (if rev then (⟨0,4,-4,0⟩,⟨0,-8,8,0⟩) else (⟨0,-4,4,0⟩,⟨0,-8,8,0⟩))
    (by decide +kernel) (by decide +kernel) (row8_m2_3_m1 checker rev) (row8_0_3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row9_m1_3_1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨-1,3,1⟩ = (if rev then (⟨4,0,0,4⟩,⟨-8,0,0,-8⟩) else (⟨-4,0,0,-4⟩,⟨-8,0,0,-8⟩)) := by
  exact atNamed (table checker rev) 8 ⟨-1,3,1⟩ ⟨-2,3,1⟩ ⟨0,3,1⟩
    (if rev then (⟨8,0,0,8⟩,⟨0,4,-4,0⟩) else (⟨-8,0,0,-8⟩,⟨0,-4,4,0⟩)) (⟨0,0,0,0⟩,⟨0,-8,8,0⟩) (if rev then (⟨4,0,0,4⟩,⟨-8,0,0,-8⟩) else (⟨-4,0,0,-4⟩,⟨-8,0,0,-8⟩))
    (by decide +kernel) (by decide +kernel) (row8_m2_3_1 checker rev) (row8_0_3_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row9_1_1_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨1,1,-1⟩ = (if rev then (⟨4,-12,12,-12⟩,⟨4,8,-8,-4⟩) else (⟨4,12,-12,-12⟩,⟨-4,8,-8,4⟩)) := by
  exact atNamed (table checker rev) 8 ⟨1,1,-1⟩ ⟨0,1,-1⟩ ⟨2,1,-1⟩
    (if rev then (⟨12,-4,4,-4⟩,⟨-8,8,-8,-8⟩) else (⟨12,4,-4,-4⟩,⟨8,8,-8,8⟩)) (if rev then (⟨4,0,0,-4⟩,⟨-8,0,0,-8⟩) else (⟨-4,0,0,4⟩,⟨-8,0,0,-8⟩)) (if rev then (⟨4,-12,12,-12⟩,⟨4,8,-8,-4⟩) else (⟨4,12,-12,-12⟩,⟨-4,8,-8,4⟩))
    (by decide +kernel) (by decide +kernel) (row8_0_1_m1 checker rev) (row8_2_1_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row9_1_1_1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨1,1,1⟩ = (if rev then (⟨-12,-4,-12,-12⟩,⟨8,-4,-4,8⟩) else (⟨12,-4,-12,12⟩,⟨8,4,4,8⟩)) := by
  exact atNamed (table checker rev) 8 ⟨1,1,1⟩ ⟨0,1,1⟩ ⟨2,1,1⟩
    (if rev then (⟨-8,8,-8,-8⟩,⟨-12,4,-4,4⟩) else (⟨8,8,-8,8⟩,⟨-12,-4,4,4⟩)) (if rev then (⟨8,0,0,8⟩,⟨4,0,0,-4⟩) else (⟨8,0,0,8⟩,⟨-4,0,0,4⟩)) (if rev then (⟨-12,-4,-12,-12⟩,⟨8,-4,-4,8⟩) else (⟨12,-4,-12,12⟩,⟨8,4,4,8⟩))
    (by decide +kernel) (by decide +kernel) (row8_0_1_1 checker rev) (row8_2_1_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row9_1_3_m1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨1,3,-1⟩ = (if checker then (if rev then (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩) else (⟨0,-8,8,0⟩,⟨0,4,-4,0⟩)) else (if rev then (⟨0,-8,8,0⟩,⟨0,4,-4,0⟩) else (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩))) := by
  exact atNamed (table checker rev) 8 ⟨1,3,-1⟩ ⟨0,3,-1⟩ ⟨2,3,-1⟩
    (⟨0,-8,8,0⟩,⟨0,0,0,0⟩) (if checker then (if rev then (⟨0,4,-4,0⟩,⟨8,0,0,8⟩) else (⟨0,-4,4,0⟩,⟨-8,0,0,-8⟩)) else (if rev then (⟨0,-4,4,0⟩,⟨-8,0,0,-8⟩) else (⟨0,4,-4,0⟩,⟨8,0,0,8⟩))) (if checker then (if rev then (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩) else (⟨0,-8,8,0⟩,⟨0,4,-4,0⟩)) else (if rev then (⟨0,-8,8,0⟩,⟨0,4,-4,0⟩) else (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩)))
    (by decide +kernel) (by decide +kernel) (row8_0_3_m1 checker rev) (row8_2_3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row9_1_3_1 (checker rev : Bool) :
    value (table checker rev) 9 ⟨1,3,1⟩ = (if checker then (if rev then (⟨8,0,0,8⟩,⟨4,0,0,4⟩) else (⟨8,0,0,8⟩,⟨-4,0,0,-4⟩)) else (if rev then (⟨8,0,0,8⟩,⟨-4,0,0,-4⟩) else (⟨8,0,0,8⟩,⟨4,0,0,4⟩))) := by
  exact atNamed (table checker rev) 8 ⟨1,3,1⟩ ⟨0,3,1⟩ ⟨2,3,1⟩
    (⟨0,0,0,0⟩,⟨0,-8,8,0⟩) (if checker then (if rev then (⟨8,0,0,8⟩,⟨0,-4,4,0⟩) else (⟨-8,0,0,-8⟩,⟨0,4,-4,0⟩)) else (if rev then (⟨-8,0,0,-8⟩,⟨0,4,-4,0⟩) else (⟨8,0,0,8⟩,⟨0,-4,4,0⟩))) (if checker then (if rev then (⟨8,0,0,8⟩,⟨4,0,0,4⟩) else (⟨8,0,0,8⟩,⟨-4,0,0,-4⟩)) else (if rev then (⟨8,0,0,8⟩,⟨-4,0,0,-4⟩) else (⟨8,0,0,8⟩,⟨4,0,0,4⟩)))
    (by decide +kernel) (by decide +kernel) (row8_0_3_1 checker rev) (row8_2_3_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row10_m1_2_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-1,2,-1⟩ = (if checker then (if rev then (⟨-12,32,-16,-4⟩,⟨-8,4,-4,-8⟩) else (⟨12,32,-16,4⟩,⟨-8,-4,4,-8⟩)) else (if rev then (⟨4,32,-16,-4⟩,⟨-8,4,-4,-8⟩) else (⟨-4,32,-16,4⟩,⟨-8,-4,4,-8⟩))) := by
  exact atNamed (table checker rev) 9 ⟨-1,2,-1⟩ ⟨-1,1,-1⟩ ⟨-1,3,-1⟩
    (if checker then (if rev then (⟨-8,12,-12,0⟩,⟨20,4,-4,4⟩) else (⟨8,12,-12,0⟩,⟨20,-4,4,4⟩)) else (if rev then (⟨8,12,-12,0⟩,⟨20,4,-4,4⟩) else (⟨-8,12,-12,0⟩,⟨20,-4,4,4⟩))) (if rev then (⟨0,4,-4,0⟩,⟨0,-8,8,0⟩) else (⟨0,-4,4,0⟩,⟨0,-8,8,0⟩)) (if checker then (if rev then (⟨-12,32,-16,-4⟩,⟨-8,4,-4,-8⟩) else (⟨12,32,-16,4⟩,⟨-8,-4,4,-8⟩)) else (if rev then (⟨4,32,-16,-4⟩,⟨-8,4,-4,-8⟩) else (⟨-4,32,-16,4⟩,⟨-8,-4,4,-8⟩)))
    (by decide +kernel) (by decide +kernel) (row9_m1_1_m1 checker rev) (row9_m1_3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row10_m1_2_1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-1,2,1⟩ = (if checker then (if rev then (⟨-32,-12,4,-16⟩,⟨4,8,-8,4⟩) else (⟨-32,12,-4,-16⟩,⟨-4,8,-8,-4⟩)) else (if rev then (⟨-32,4,4,-16⟩,⟨4,8,-8,4⟩) else (⟨-32,-4,-4,-16⟩,⟨-4,8,-8,-4⟩))) := by
  exact atNamed (table checker rev) 9 ⟨-1,2,1⟩ ⟨-1,1,1⟩ ⟨-1,3,1⟩
    (if checker then (if rev then (⟨-12,-8,0,-12⟩,⟨-4,20,-4,-4⟩) else (⟨-12,8,0,-12⟩,⟨4,20,-4,4⟩)) else (if rev then (⟨-12,8,0,-12⟩,⟨-4,20,-4,-4⟩) else (⟨-12,-8,0,-12⟩,⟨4,20,-4,4⟩))) (if rev then (⟨4,0,0,4⟩,⟨-8,0,0,-8⟩) else (⟨-4,0,0,-4⟩,⟨-8,0,0,-8⟩)) (if checker then (if rev then (⟨-32,-12,4,-16⟩,⟨4,8,-8,4⟩) else (⟨-32,12,-4,-16⟩,⟨-4,8,-8,-4⟩)) else (if rev then (⟨-32,4,4,-16⟩,⟨4,8,-8,4⟩) else (⟨-32,-4,-4,-16⟩,⟨-4,8,-8,-4⟩)))
    (by decide +kernel) (by decide +kernel) (row9_m1_1_1 checker rev) (row9_m1_3_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row10_m1_4_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-1,4,-1⟩ = (if rev then (⟨8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 9 ⟨-1,4,-1⟩ ⟨-1,3,-1⟩ ⟨-1,5,-1⟩
    (if rev then (⟨0,4,-4,0⟩,⟨0,-8,8,0⟩) else (⟨0,-4,4,0⟩,⟨0,-8,8,0⟩)) TwoWaysGrid.zeroJ (if rev then (⟨8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (row9_m1_3_m1 checker rev) (outside (table checker rev) 9 ⟨-1,5,-1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row10_m1_4_1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨-1,4,1⟩ = (if rev then (⟨4,-8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩)) := by
  exact atNamed (table checker rev) 9 ⟨-1,4,1⟩ ⟨-1,3,1⟩ ⟨-1,5,1⟩
    (if rev then (⟨4,0,0,4⟩,⟨-8,0,0,-8⟩) else (⟨-4,0,0,-4⟩,⟨-8,0,0,-8⟩)) TwoWaysGrid.zeroJ (if rev then (⟨4,-8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩))
    (by decide +kernel) (by decide +kernel) (row9_m1_3_1 checker rev) (outside (table checker rev) 9 ⟨-1,5,1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row10_1_2_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨1,2,-1⟩ = (if checker then (if rev then (⟨-4,-8,16,-20⟩,⟨-8,4,-4,-8⟩) else (⟨-4,8,-16,-20⟩,⟨8,4,-4,8⟩)) else (if rev then (⟨-4,-8,16,-20⟩,⟨8,4,-4,8⟩) else (⟨-4,8,-16,-20⟩,⟨-8,4,-4,-8⟩))) := by
  exact atNamed (table checker rev) 9 ⟨1,2,-1⟩ ⟨1,1,-1⟩ ⟨1,3,-1⟩
    (if rev then (⟨4,-12,12,-12⟩,⟨4,8,-8,-4⟩) else (⟨4,12,-12,-12⟩,⟨-4,8,-8,4⟩)) (if checker then (if rev then (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩) else (⟨0,-8,8,0⟩,⟨0,4,-4,0⟩)) else (if rev then (⟨0,-8,8,0⟩,⟨0,4,-4,0⟩) else (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩))) (if checker then (if rev then (⟨-4,-8,16,-20⟩,⟨-8,4,-4,-8⟩) else (⟨-4,8,-16,-20⟩,⟨8,4,-4,8⟩)) else (if rev then (⟨-4,-8,16,-20⟩,⟨8,4,-4,8⟩) else (⟨-4,8,-16,-20⟩,⟨-8,4,-4,-8⟩)))
    (by decide +kernel) (by decide +kernel) (row9_1_1_m1 checker rev) (row9_1_3_m1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row10_1_2_1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨1,2,1⟩ = (if checker then (if rev then (⟨-8,4,-20,-16⟩,⟨-4,-8,8,-4⟩) else (⟨8,4,-20,16⟩,⟨-4,8,-8,-4⟩)) else (if rev then (⟨-8,4,-20,-16⟩,⟨-4,8,-8,-4⟩) else (⟨8,4,-20,16⟩,⟨-4,-8,8,-4⟩))) := by
  exact atNamed (table checker rev) 9 ⟨1,2,1⟩ ⟨1,1,1⟩ ⟨1,3,1⟩
    (if rev then (⟨-12,-4,-12,-12⟩,⟨8,-4,-4,8⟩) else (⟨12,-4,-12,12⟩,⟨8,4,4,8⟩)) (if checker then (if rev then (⟨8,0,0,8⟩,⟨4,0,0,4⟩) else (⟨8,0,0,8⟩,⟨-4,0,0,-4⟩)) else (if rev then (⟨8,0,0,8⟩,⟨-4,0,0,-4⟩) else (⟨8,0,0,8⟩,⟨4,0,0,4⟩))) (if checker then (if rev then (⟨-8,4,-20,-16⟩,⟨-4,-8,8,-4⟩) else (⟨8,4,-20,16⟩,⟨-4,8,-8,-4⟩)) else (if rev then (⟨-8,4,-20,-16⟩,⟨-4,8,-8,-4⟩) else (⟨8,4,-20,16⟩,⟨-4,-8,8,-4⟩)))
    (by decide +kernel) (by decide +kernel) (row9_1_1_1 checker rev) (row9_1_3_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row10_1_4_m1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨1,4,-1⟩ = (if checker then (if rev then (⟨4,-8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 9 ⟨1,4,-1⟩ ⟨1,3,-1⟩ ⟨1,5,-1⟩
    (if checker then (if rev then (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩) else (⟨0,-8,8,0⟩,⟨0,4,-4,0⟩)) else (if rev then (⟨0,-8,8,0⟩,⟨0,4,-4,0⟩) else (⟨0,-8,8,0⟩,⟨0,-4,4,0⟩))) TwoWaysGrid.zeroJ (if checker then (if rev then (⟨4,-8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (row9_1_3_m1 checker rev) (outside (table checker rev) 9 ⟨1,5,-1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row10_1_4_1 (checker rev : Bool) :
    value (table checker rev) 10 ⟨1,4,1⟩ = (if checker then (if rev then (⟨8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨8,-4,4,8⟩,⟨0,0,0,0⟩) else (⟨8,4,-4,8⟩,⟨0,0,0,0⟩))) := by
  exact atNamed (table checker rev) 9 ⟨1,4,1⟩ ⟨1,3,1⟩ ⟨1,5,1⟩
    (if checker then (if rev then (⟨8,0,0,8⟩,⟨4,0,0,4⟩) else (⟨8,0,0,8⟩,⟨-4,0,0,-4⟩)) else (if rev then (⟨8,0,0,8⟩,⟨-4,0,0,-4⟩) else (⟨8,0,0,8⟩,⟨4,0,0,4⟩))) TwoWaysGrid.zeroJ (if checker then (if rev then (⟨8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨8,-4,4,8⟩,⟨0,0,0,0⟩) else (⟨8,4,-4,8⟩,⟨0,0,0,0⟩)))
    (by decide +kernel) (by decide +kernel) (row9_1_3_1 checker rev) (outside (table checker rev) 9 ⟨1,5,1⟩ (by decide +kernel))
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row11_m1_2_0 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-1,2,0⟩ = (if checker then (if rev then (⟨-16,24,-8,-8⟩,⟨-24,-16,8,-8⟩) else (⟨16,24,-8,8⟩,⟨-24,16,-8,-8⟩)) else (if rev then (⟨0,24,-8,-8⟩,⟨-24,0,8,-8⟩) else (⟨0,24,-8,8⟩,⟨-24,0,-8,-8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨-1,2,0⟩ ⟨-1,2,-1⟩ ⟨-1,2,1⟩
    (if checker then (if rev then (⟨-12,32,-16,-4⟩,⟨-8,4,-4,-8⟩) else (⟨12,32,-16,4⟩,⟨-8,-4,4,-8⟩)) else (if rev then (⟨4,32,-16,-4⟩,⟨-8,4,-4,-8⟩) else (⟨-4,32,-16,4⟩,⟨-8,-4,4,-8⟩))) (if checker then (if rev then (⟨-32,-12,4,-16⟩,⟨4,8,-8,4⟩) else (⟨-32,12,-4,-16⟩,⟨-4,8,-8,-4⟩)) else (if rev then (⟨-32,4,4,-16⟩,⟨4,8,-8,4⟩) else (⟨-32,-4,-4,-16⟩,⟨-4,8,-8,-4⟩))) (if checker then (if rev then (⟨-16,24,-8,-8⟩,⟨-24,-16,8,-8⟩) else (⟨16,24,-8,8⟩,⟨-24,16,-8,-8⟩)) else (if rev then (⟨0,24,-8,-8⟩,⟨-24,0,8,-8⟩) else (⟨0,24,-8,8⟩,⟨-24,0,-8,-8⟩)))
    (by decide +kernel) (by decide +kernel) (row10_m1_2_m1 checker rev) (row10_m1_2_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row11_m1_4_0 (checker rev : Bool) :
    value (table checker rev) 11 ⟨-1,4,0⟩ = (if rev then (⟨8,4,-4,8⟩,⟨4,-8,8,4⟩) else (⟨8,-4,4,8⟩,⟨-4,-8,8,-4⟩)) := by
  exact atNamed (table checker rev) 10 ⟨-1,4,0⟩ ⟨-1,4,-1⟩ ⟨-1,4,1⟩
    (if rev then (⟨8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) (if rev then (⟨4,-8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩)) (if rev then (⟨8,4,-4,8⟩,⟨4,-8,8,4⟩) else (⟨8,-4,4,8⟩,⟨-4,-8,8,-4⟩))
    (by decide +kernel) (by decide +kernel) (row10_m1_4_m1 checker rev) (row10_m1_4_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row11_1_2_0 (checker rev : Bool) :
    value (table checker rev) 11 ⟨1,2,0⟩ = (if checker then (if rev then (⟨-8,-16,24,-24⟩,⟨-16,8,-24,-24⟩) else (⟨-8,16,-24,-24⟩,⟨16,8,-24,24⟩)) else (if rev then (⟨-8,0,8,-24⟩,⟨0,8,-24,-8⟩) else (⟨-8,0,-8,-24⟩,⟨0,8,-24,8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨1,2,0⟩ ⟨1,2,-1⟩ ⟨1,2,1⟩
    (if checker then (if rev then (⟨-4,-8,16,-20⟩,⟨-8,4,-4,-8⟩) else (⟨-4,8,-16,-20⟩,⟨8,4,-4,8⟩)) else (if rev then (⟨-4,-8,16,-20⟩,⟨8,4,-4,8⟩) else (⟨-4,8,-16,-20⟩,⟨-8,4,-4,-8⟩))) (if checker then (if rev then (⟨-8,4,-20,-16⟩,⟨-4,-8,8,-4⟩) else (⟨8,4,-20,16⟩,⟨-4,8,-8,-4⟩)) else (if rev then (⟨-8,4,-20,-16⟩,⟨-4,8,-8,-4⟩) else (⟨8,4,-20,16⟩,⟨-4,-8,8,-4⟩))) (if checker then (if rev then (⟨-8,-16,24,-24⟩,⟨-16,8,-24,-24⟩) else (⟨-8,16,-24,-24⟩,⟨16,8,-24,24⟩)) else (if rev then (⟨-8,0,8,-24⟩,⟨0,8,-24,-8⟩) else (⟨-8,0,-8,-24⟩,⟨0,8,-24,8⟩)))
    (by decide +kernel) (by decide +kernel) (row10_1_2_m1 checker rev) (row10_1_2_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row11_1_4_0 (checker rev : Bool) :
    value (table checker rev) 11 ⟨1,4,0⟩ = (if checker then (if rev then (⟨4,-8,8,4⟩,⟨8,4,-4,8⟩) else (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩)) else (if rev then (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩) else (⟨4,-8,8,4⟩,⟨8,4,-4,8⟩))) := by
  exact atNamed (table checker rev) 10 ⟨1,4,0⟩ ⟨1,4,-1⟩ ⟨1,4,1⟩
    (if checker then (if rev then (⟨4,-8,8,4⟩,⟨0,0,0,0⟩) else (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩)) else (if rev then (⟨-4,-8,8,-4⟩,⟨0,0,0,0⟩) else (⟨4,-8,8,4⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨8,4,-4,8⟩,⟨0,0,0,0⟩) else (⟨8,-4,4,8⟩,⟨0,0,0,0⟩)) else (if rev then (⟨8,-4,4,8⟩,⟨0,0,0,0⟩) else (⟨8,4,-4,8⟩,⟨0,0,0,0⟩))) (if checker then (if rev then (⟨4,-8,8,4⟩,⟨8,4,-4,8⟩) else (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩)) else (if rev then (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩) else (⟨4,-8,8,4⟩,⟨8,4,-4,8⟩)))
    (by decide +kernel) (by decide +kernel) (row10_1_4_m1 checker rev) (row10_1_4_1 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row12_0_2_0 (checker rev : Bool) :
    value (table checker rev) 12 ⟨0,2,0⟩ = TwoWaysGrid.zeroJ := by
  exact atNamed (table checker rev) 11 ⟨0,2,0⟩ ⟨-1,2,0⟩ ⟨1,2,0⟩
    (if checker then (if rev then (⟨-16,24,-8,-8⟩,⟨-24,-16,8,-8⟩) else (⟨16,24,-8,8⟩,⟨-24,16,-8,-8⟩)) else (if rev then (⟨0,24,-8,-8⟩,⟨-24,0,8,-8⟩) else (⟨0,24,-8,8⟩,⟨-24,0,-8,-8⟩))) (if checker then (if rev then (⟨-8,-16,24,-24⟩,⟨-16,8,-24,-24⟩) else (⟨-8,16,-24,-24⟩,⟨16,8,-24,24⟩)) else (if rev then (⟨-8,0,8,-24⟩,⟨0,8,-24,-8⟩) else (⟨-8,0,-8,-24⟩,⟨0,8,-24,8⟩))) TwoWaysGrid.zeroJ
    (by decide +kernel) (by decide +kernel) (row11_m1_2_0 checker rev) (row11_1_2_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row12_0_4_0 (checker rev : Bool) :
    value (table checker rev) 12 ⟨0,4,0⟩ = (if checker then (if rev then (⟨16,8,-8,16⟩,⟨8,-16,16,8⟩) else (⟨16,-8,8,16⟩,⟨-8,-16,16,-8⟩)) else (if rev then (⟨16,8,-8,16⟩,⟨-8,-16,16,-8⟩) else (⟨16,-8,8,16⟩,⟨8,-16,16,8⟩))) := by
  exact atNamed (table checker rev) 11 ⟨0,4,0⟩ ⟨-1,4,0⟩ ⟨1,4,0⟩
    (if rev then (⟨8,4,-4,8⟩,⟨4,-8,8,4⟩) else (⟨8,-4,4,8⟩,⟨-4,-8,8,-4⟩)) (if checker then (if rev then (⟨4,-8,8,4⟩,⟨8,4,-4,8⟩) else (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩)) else (if rev then (⟨-4,-8,8,-4⟩,⟨8,-4,4,8⟩) else (⟨4,-8,8,4⟩,⟨8,4,-4,8⟩))) (if checker then (if rev then (⟨16,8,-8,16⟩,⟨8,-16,16,8⟩) else (⟨16,-8,8,16⟩,⟨-8,-16,16,-8⟩)) else (if rev then (⟨16,8,-8,16⟩,⟨-8,-16,16,-8⟩) else (⟨16,-8,8,16⟩,⟨8,-16,16,8⟩)))
    (by decide +kernel) (by decide +kernel) (row11_m1_4_0 checker rev) (row11_1_4_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem row13_0_3_0 (checker rev : Bool) :
    value (table checker rev) 13 ⟨0,3,0⟩ = (if checker then TwoWaysGrid.zeroJ else (if rev then (⟨0,0,0,0⟩,⟨0,16,-16,0⟩) else (⟨0,0,0,0⟩,⟨0,-16,16,0⟩))) := by
  exact atNamed (table checker rev) 12 ⟨0,3,0⟩ ⟨0,2,0⟩ ⟨0,4,0⟩
    TwoWaysGrid.zeroJ (if checker then (if rev then (⟨16,8,-8,16⟩,⟨8,-16,16,8⟩) else (⟨16,-8,8,16⟩,⟨-8,-16,16,-8⟩)) else (if rev then (⟨16,8,-8,16⟩,⟨-8,-16,16,-8⟩) else (⟨16,-8,8,16⟩,⟨8,-16,16,8⟩))) (if checker then TwoWaysGrid.zeroJ else (if rev then (⟨0,0,0,0⟩,⟨0,16,-16,0⟩) else (⟨0,0,0,0⟩,⟨0,-16,16,0⟩)))
    (by decide +kernel) (by decide +kernel) (row12_0_2_0 checker rev) (row12_0_4_0 checker rev)
    (by cases checker <;> cases rev <;> decide +kernel)

private theorem sourceValue (checker rev : Bool) :
    Native142.value (Sides143.table checker rev) 13 probe =
      (if checker then TwoWaysGrid.zeroJ else
        (Pickup142.zeroN,if rev then ⟨0,16,-16,0⟩ else ⟨0,-16,16,0⟩)) := by
  unfold probe
  rw [row13_0_3_0]
  cases checker <;> cases rev <;> rfl

theorem guard (checker rev : Bool) :
    TwoWaysGrid.openFirstAt probe false (Native142.state 13 (Sides143.table checker rev)) ↔
      checker = false := by
  rw [Native142.openIff,sourceValue]
  cases checker <;> cases rev <;> simp [TwoWays.firstOpen,TwoWaysGrid.zeroJ]

/-- Exact four addresses, original service, full task, and readback of the
uniform-positive choice. Starting geometry is supplied throughout. -/
theorem filter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b checker rev : Bool) (k : Fin 2) :
    let L := Sides143.table checker rev
    let x := Trial143.launch L b
    let y := output L k
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x (Trial143.serviceEnd L k) ∧
    InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    (∀ z, Executes stepQO (full k) x z ↔ checker = false ∧ z = y) ∧
    charge (full k) = insert address keys ∧
    (∀ ε : NNReal, Price086.bill86 ε (full k) = 4*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ checker = false ∧ 4 ≤ cap C gTwo) ∧
    (checker = false → satisfies C hr (y.1.1,y.2) ∧ y.1.1.1 entry = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
       (∃ z, Executes stepQO u y z) ∧
        calibration gTwo (insert address keys ∪ charge u) ≤ cap C gTwo) := by
  intro L x y
  simpa only [guard,L,x,y,Trial143.launch,Trial143.serviceEnd] using
    named C hc hr b k (Sides143.table checker rev)

end Seeker.Uniform144
