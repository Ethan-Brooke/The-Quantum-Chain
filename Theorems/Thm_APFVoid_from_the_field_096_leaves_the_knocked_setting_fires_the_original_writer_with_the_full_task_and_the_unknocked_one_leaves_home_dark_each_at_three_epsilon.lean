/-
name: APFVoid_from_the_field_096_leaves_the_knocked_setting_fires_the_original_writer_with_the_full_task_and_the_unknocked_one_leaves_home_dark_each_at_three_epsilon
title: From the field 096 leaves, the knocked setting fires the original writer with the full task, and the unknocked one leaves home dark, each at three epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 The imports are replaced as the Seeker directs (354). Definitions are placed apart from theorems, and raised compute limits are
 dropped where they are not needed. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. One start, one service, six ticks. The second ring is then knocked twice, or left alone. One tap shows which, and is restored.
 2. The relative read then allows the timing that matches and no other: serve at once after the two knocks, or wait three ticks.
 3. Served at once, home holds the whole returned joint and the original writer fires, with the full task. After the wait home is
    dark, and the writer refuses.
 4. Each whole history costs three epsilon. The decision tree of 094 is unchanged: it answers in the first setting and gives no
    answer in the second.
note: A refusal leaves no record of its own. The settings and the timing are choices of the instrument, and no input selects them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoSettingsAfterTheEmissionOf096AndTheirWholeHistories
import Theorems.Thm_APFSeeker_the_094_tap_restores_what_it_reads_two_knocks_of_the_second_ring_run_on_the_original_keys_and_the_096_emission_runs_on_the_original_trial_at_three_epsilon
import Definitions.Def_APFSeeker_TheWordsOfTrial094AndTheEmissionOf096ThatTheTwoEmissionFilesUse

set_option autoImplicit false

namespace Astra.EmissionChoice096
noncomputable section

open APFPaper1.Continuation APFPaper6 APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TurnWriter (writer writeServe pairKey)

open APFOne.FieldContinuation (terminal answer)

open TwoWaysGrid (gainPair zeroJ)

open APFOccupant.HeldRing (H3)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord flatFinish)

open Seeker.Pair083 (named83 reached83)

open Seeker.Lineage091 (nextSix91 atSix91 move91 sixRuns91 lapRuns91 flightWord91 wholeHome91)

open Seeker.Held094

open Seeker.Choice094 (path94 returnWord94 policy94)

open Seeker.Handoff094 (before94)

open Seeker.Coupling (motion)

open Seeker.Price086 (bill86)

private theorem followed {a b : W} {x y z : Room}
    (h : Executes step a x y) (k : Executes step b y z) : Executes step (a.append b) x z :=
  (executes_append step _ _ _ _).mpr ⟨_,h,k⟩

private theorem first : Executes step sameWord.val.2 launch (flatFinish named83) := by
  exact (Seeker.Note156.onOriginalTrial 3 (by norm_num)
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 3 (by norm_num)) false).2.2.1

theorem prepare (late : Bool) : Executes step (settingPath late) launch (arm late) := by
  have emit : Executes step nextSix91 (flatFinish named83) emission := (sixRuns91 _ _).1.mpr rfl
  have init : Executes step common launch chart :=
    followed (followed first emit) (setMemory94 H3 H3 emission).1
  apply followed init
  cases late
  · exact toggleRun94 _
  · rfl

/-- The original tap, restoration and relative probe operate on the reached memory. -/
theorem select (late : Bool) :
    Executes step tap94 (arm late) (shown late) ∧
    SignInputs.listed (shown late) d94 = late ∧
    Executes step reset94 (shown late) (reset late) ∧ reset late = arm late ∧
    RelativeRead.code (reset late) = (late,late) := by
  cases late with
  | false =>
    have restored := congrArg (fun s : Room => s.2) Seeker.RawPath094.resetRaw94.1
    exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,rfl,⟨_,⟨trivial,rfl⟩,rfl⟩,Prod.ext rfl restored,rfl⟩
  | true =>
    have restored := reached83 _ (resetRun94 emission.1 true)
    exact ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,rfl,⟨_,⟨trivial,rfl⟩,rfl⟩,restored,rfl⟩

theorem timing (actual offered : Bool) (y : Room) :
    Executes step (before94 offered) (reset actual) y ↔
    actual = offered ∧ y = handoff actual := by
  have code := (select actual).2.2.2.2
  cases offered with
  | false =>
    rw [show before94 false = RelativeRead.probe (false,false) from rfl,RelativeRead.probe_executes,code]
    cases actual <;> simp [handoff,tested]
  | true =>
    rw [show before94 true = (RelativeRead.probe (true,true)).append flightWord91 from rfl,executes_append]
    simp only [RelativeRead.probe_executes,code,Prod.mk.injEq,and_self,(lapRuns91 _ _).1]
    cases actual <;> simp [handoff,tested]

theorem reaches (late : Bool) : Executes step (flight late) launch (prewriter late) := by
  obtain ⟨tap,_,back,_,_⟩ := select late
  exact followed (followed (prepare late) (followed tap (followed back
    ((timing late late _).mpr ⟨rfl,rfl⟩)))) ((sixRuns91 _ _).1.mpr rfl)

/-- The complete joint at home, before the second making. -/
theorem home (late : Bool) :
    (prewriter late).1.2 site site = if late then zeroJ else wholeHome91 := by
  cases late with
  | false => exact Seeker.Lineage091.homeValue91 named83
  | true =>
    let F := (flatFinish named83).1.2
    have loc : F = TwoWaysGrid.onlyAtJ site site
        (CornerScalar.joint Seeker.Derivation.zeroGain TwoWays.singlet) := by
      change CornerScalar.field _ (TwoWaysGrid.onlyAtJ site site TwoWays.singlet) = _
      rw [CornerScalar.localized]
    change LoadedInlet.fly (LoadedInlet.fly (LoadedInlet.fly (LoadedInlet.fly (LoadedInlet.fly F)))) site site = zeroJ
    rw [loc]; decide_cbv

theorem opens (late : Bool) : runs (writer site) (prewriter late) ↔ late = false := by
  change gainPair false ((prewriter late).1.2 site site) ≠ zeroJ ↔ _
  rw [home]; cases late <;> decide +kernel

private theorem serveWhen (late : Bool) :
    (∃ t, Executes step sameWord.val.2 (handoff late) t) ↔ late = false := by
  constructor
  · rintro ⟨t,go⟩
    obtain ⟨u,move,_,make,_⟩ := (executes_append step motion (writeServe site) _ _).mp go
    have eq : u = prewriter late := (sixRuns91 _ _).1.mp move
    exact (opens late).mp (eq ▸ make.1)
  · intro ok
    let v := act (writer site) (prewriter late)
    have key : v.1.1 (pairKey site) = true := by
      change Function.update (prewriter late).1.1 (pairKey site) true (pairKey site) = true
      exact Function.update_self ..
    exact ⟨_,(executes_append step motion (writeServe site) _ _).mpr
      ⟨_,(sixRuns91 _ _).1.mpr rfl,v,⟨(opens late).mpr ok,rfl⟩,
      (ServingMotion.executes_iff site v _).mpr ⟨key,rfl⟩⟩⟩

private theorem atHandoff (late : Bool) :
    Executes step (tap94.append (reset94.append (before94 late))) (arm late) (handoff late) :=
  followed (select late).1 (followed (select late).2.2.1 ((timing late late _).mpr ⟨rfl,rfl⟩))

theorem outcomes (late : Bool) :
    (∃ z, Executes step (whole late) launch z) ↔ late = false := by
  have e : whole late = (((settingPath late).append
      (tap94.append (reset94.append (before94 late)))).append sameWord.val.2) := by
    change (settingPath late).append (tap94.append (reset94.append
      ((before94 late).append Seeker.Coupling.trial))) = ((settingPath late).append
      (tap94.append (reset94.append (before94 late)))).append Seeker.Coupling.trial
    simp only [Word.append_assoc]
  rw [e]
  have pre := followed (prepare late) (atHandoff late)
  constructor
  · rintro ⟨z,go⟩
    obtain ⟨v,earlier,done⟩ := (executes_append step _ _ _ _).mp go
    have eq := (reached83 _ earlier).symm.trans (reached83 _ pre)
    rw [eq] at done
    exact (serveWhen _).mp ⟨z,done⟩
  · intro ok
    obtain ⟨z,done⟩ := (serveWhen _).mpr ok
    exact ⟨z,followed pre done⟩

private theorem headCost (late : Bool) : charge (settingPath late) = keys := by
  have sc : charge Seeker.Coupling.trial = keys := Seeker.Coupling.cost.2.1
  have tc := (setMemory94 H3 H3 emission).2
  have cc : charge (choose late) ⊆ keys := by
    cases late
    · exact toggleKeys94
    · exact Finset.empty_subset _
  rw [settingPath,common,charge_append,charge_append,charge_append,sc,(sixRuns91 emission emission).2,
    Finset.union_empty,Finset.union_eq_left.mpr tc,Finset.union_eq_left.mpr cc]

theorem price (late : Bool) :
    charge (flight late) = keys ∧ charge (whole late) = keys ∧
    ∀ ε, bill86 ε (flight late) = 3*ε ∧ bill86 ε (whole late) = 3*ε := by
  have limits := Finset.union_subset tapCost94 (Finset.union_subset resetCost94
    (Seeker.Handoff094.beforeCharge94 late))
  have pre : charge (flight late) = keys := by
    simp only [flight,charge_append,headCost,(sixRuns91 emission emission).2,Finset.union_empty]
    exact Finset.union_eq_left.mpr limits
  have full : charge (whole late) = keys := by
    rw [whole,charge_append,headCost,show charge (body late) = keys from Seeker.Choice094.pathCharge94 late,
      Finset.union_self]
  refine ⟨pre,full,?_⟩
  intro ε
  change ε * calibration gTwo (charge (flight late)) = _ ∧ ε * calibration gTwo (charge (whole late)) = _
  rw [pre,full,show calibration gTwo keys = 3 from ServingMotion.exact_bill site,mul_comm]
  exact ⟨rfl,rfl⟩

theorem paid (late : Bool) : InClass 3 gTwo launch ⟨gTwo,whole late⟩ ↔ late = false := by
  change ((_ ∧ calibration gTwo (charge (whole late)) ≤ cap 3 gTwo) ↔ _)
  rw [(price late).2.1,and_iff_left (ServingMotion.admitted_from_start 3 (by norm_num) site Finset.univ).2]
  exact outcomes late

private theorem returnPaid (late : Bool) :
    InClass 3 gTwo (shown late) ⟨gTwo,returnWord94 late⟩ ↔ late = false := by
  let head := reset94.append (before94 late)
  have stage : Executes step head (shown late) (handoff late) :=
    followed (select late).2.2.1 ((timing late late _).mpr ⟨rfl,rfl⟩)
  have word : returnWord94 late = head.append sameWord.val.2 := by
    simp [head,returnWord94,Seeker.Handoff094.full94,Word.append_assoc]
  constructor
  · rintro ⟨⟨v,go⟩,_⟩
    rw [word] at go
    obtain ⟨u,before,serve⟩ := (executes_append step _ _ _ _).mp go
    have eq := (reached83 _ before).symm.trans (reached83 _ stage)
    rw [eq] at serve
    exact (serveWhen _).mp ⟨v,serve⟩
  · intro on
    obtain ⟨v,sv⟩ := (serveWhen _).mpr on
    refine ⟨⟨v,word ▸ followed stage sv⟩,?_⟩
    change calibration gTwo (charge (returnWord94 late)) ≤ cap 3 gTwo
    rw [Seeker.Choice094.returnCharge94]
    exact (ServingMotion.admitted_from_start 3 (by norm_num) site Finset.univ).2

/-- The unchanged 094 decision tree reads the exposed bit on the emitted field. -/
theorem decision (late : Bool) : answer (policy94 3) (arm late) =
    if late then none else some false := by
  have ta : InClass 3 gTwo (arm late) ⟨gTwo,tap94⟩ := by
    refine ⟨⟨_,(select late).1⟩,?_⟩
    change (↑(charge tap94).card : NNReal) ≤ cap 3 gTwo
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card tapCost94))
      (ServingMotion.admitted_from_start 3 (by norm_num) site Finset.univ).2
  simp only [policy94,answer,if_pos ta,show terminal tap94 (arm late) = shown late from rfl,
    (select late).2.1]
  cases late <;> simp [Seeker.Choice094.branch94,answer]
  · exact (returnPaid false).mpr rfl
  · exact fun h => Bool.noConfusion ((returnPaid true).mp h)

theorem served : ∃ y, Executes step (whole false) launch y ∧
    Seeker.Return.satisfies 3
      (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 3 (by norm_num)) y := by
  let v := act (writer site) (prewriter false)
  have key : v.1.1 (pairKey site) = true := by
    change Function.update (prewriter false).1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have svc : Executes step sameWord.val.2 (handoff false) (ServingMotion.finish v) :=
    (executes_append step motion (writeServe site) _ _).mpr
      ⟨_,(sixRuns91 _ _).1.mpr rfl,v,⟨(opens false).mpr rfl,rfl⟩,
      (ServingMotion.executes_iff site v _).mpr ⟨key,rfl⟩⟩
  refine ⟨_,?_,FamilyRepair.established 3 _ site v key⟩
  have all := followed (a:=((settingPath false).append
    (tap94.append (reset94.append (before94 false))))) (b:=Seeker.Coupling.trial)
    (followed (prepare false) (atHandoff false)) svc
  change Executes step ((settingPath false).append (tap94.append (reset94.append
    ((before94 false).append Seeker.Coupling.trial)))) launch _
  simpa only [Word.append_assoc] using all

end

end Astra.EmissionChoice096
