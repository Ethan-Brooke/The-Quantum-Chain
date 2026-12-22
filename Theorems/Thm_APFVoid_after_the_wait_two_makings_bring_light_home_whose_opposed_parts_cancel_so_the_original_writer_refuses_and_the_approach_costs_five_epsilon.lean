/-
name: APFVoid_after_the_wait_two_makings_bring_light_home_whose_opposed_parts_cancel_so_the_original_writer_refuses_and_the_approach_costs_five_epsilon
title: After the wait, two makings bring light home whose opposed parts cancel, so the original writer refuses, and the approach costs five epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 The imports are replaced as the Seeker directs (354). Definitions are placed apart from theorems, and raised compute limits are
 dropped where they are not needed. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. In the setting that waits, two native makings pick one part, -24i, out of what has arrived. Nine more ticks and the six of the
    service bring light home.
 2. The field before the service is a sum of two parts. One brings -24i to the entry the writer reads and the other +24i. Together
    they are nought there, though home is lit.
 3. So the original writer refuses, and no run of the whole offer exists. The approach runs, at two addresses more than the three
    original keys: five epsilon. The offer served at once stays at three.
 4. One decision tree, reading one tapped mark, holds both: it answers in the first setting and gives no answer in the second.
note: The two parts are used to read the proof; the flight carries the whole field. The refusal leaves no negative record. The two addresses are choices of the instrument, and whether a cheaper one exists is open. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoMakingsAfterTheWaitAndThePartsOfTheFieldThatCancelAtHome
import Theorems.Thm_APFVoid_from_the_field_096_leaves_the_knocked_setting_fires_the_original_writer_with_the_full_task_and_the_unknocked_one_leaves_home_dark_each_at_three_epsilon
import Definitions.Def_APFVoid_TheTwoSettingsAfterTheEmissionOf096AndTheirWholeHistories

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.EmissionCancel096
noncomputable section

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open APFOne.Seeker.TicksBeforePair (low)

open TwoWaysGrid (JField onlyAtJ zeroJ madeSecondF madeFirstF gainPair)

open TwoWays (Joint2)

open LoadedInlet (fly)

open OccupiedFlight (charge charge_append)

open TurnWriter (writer writeServe)

open Seeker.Dispatch (Room keys)

open Seeker.Pair083 (reached83 named83)

open Seeker.Lineage091 (nextSix91 atSix91 sixRuns91 nineWord91 nineState91 nineRuns91)

open Seeker.Held094 (tap94 reset94)

open Seeker.Handoff094 (before94)

open EmissionChoice096 (W launch settingPath handoff arm shown reset select timing prepare)

private theorem followed {a b : W} {x y z : Room}
    (ha : Executes step a x y) (hb : Executes step b y z) : Executes step (a.append b) x z :=
  (executes_append step _ _ _ _).mpr ⟨_,ha,hb⟩

private theorem choice : Executes step chosen launch (handoff true) :=
  followed (prepare true) (followed (select true).1
    (followed (select true).2.2.1 ((timing true true _).mpr ⟨rfl,rfl⟩)))

theorem arrived : (handoff true).1.2 site low = incoming := by
  let F := (Seeker.Derivation.flatFinish named83).1.2
  have loc : F = onlyAtJ site site (CornerScalar.joint Seeker.Derivation.zeroGain TwoWays.singlet) := by
    change CornerScalar.field _ (onlyAtJ site site TwoWays.singlet) = _
    rw [CornerScalar.localized]
  change fly (fly (fly F)) site low = incoming
  rw [loc]; decide_cbv

theorem makes : Executes step pickup (handoff true) picked := by
  refine ⟨_,⟨?_,rfl⟩,_,⟨?_,rfl⟩,rfl⟩
  · change ∃ p, TwoWays.secondOpen false ((handoff true).1.2 p low)
    exact ⟨site,arrived ▸ (by unfold TwoWays.secondOpen MarkWorld.SideOpen; decide +kernel :
      TwoWays.secondOpen false incoming)⟩
  · change ∃ q, TwoWays.firstOpen true (madeSecondF low false (handoff true).1.2 site q)
    refine ⟨low,?_⟩
    simp only [madeSecondF,arrived]
    change (TwoWays.gainSecond false incoming).1 ≠ (⟨0,0,0,0⟩ : Num4)
    decide +kernel

theorem localized : picked.1.2 = focus := by
  funext p q
  change madeFirstF site true (madeSecondF low false (handoff true).1.2) p q = _
  by_cases hp : p=site <;> by_cases hq : q=low <;>
    simp [focus,component,madeFirstF,madeSecondF,onlyAtJ,hp,hq,arrived,incoming,TwoWays.gainFirst,
      TwoWays.gainSecond,MarkWorld.partOn,zeroJ]

theorem atCut : drift.1.2 = spread := by
  change fly (fly (fly picked.1.2)) = _
  rw [localized]; rfl

theorem reaches : Executes step beforeWrite launch (atSix91 drift) :=
  followed (followed (followed choice makes) ((nineRuns91 _ _).1.mpr rfl)) ((sixRuns91 _ _).1.mpr rfl)

theorem rawHome : (atSix91 drift).1.2 site site = light := by
  change fly (fly drift.1.2) site site = _
  rw [atCut]; decide_cbv

/-- A partition of the actual pre-service field used only for diagnosis. Each part
    has a nonzero opposed return. Their signed contributions cancel at the writer. -/
theorem cancellation :
    drift.1.2 = WriterBoundary.addField piece rest ∧
    gainPair false (fly (fly piece) site site) = (⟨0,0,0,-24⟩,⟨0,0,0,0⟩) ∧
    gainPair false (fly (fly rest) site site) = (⟨0,0,0,24⟩,⟨0,0,0,0⟩) ∧
    gainPair false ((atSix91 drift).1.2 site site) = zeroJ := by
  refine ⟨?_,by decide_cbv,by decide_cbv,by rw [rawHome]; decide +kernel⟩
  rw [atCut]; funext p q
  by_cases h : p=site ∧ q=corner
  · obtain ⟨rfl,rfl⟩ := h
    apply Prod.ext <;> apply Num4.ext <;> simp [WriterBoundary.addField,rest,piece,onlyAtJ,TwoWays.jadd,nadd,zeroJ]
  · apply Prod.ext <;> apply Num4.ext <;> simp [WriterBoundary.addField,rest,piece,onlyAtJ,h,TwoWays.jadd,nadd,zeroJ]

theorem refused : ¬ ∃ z, Executes step lateOffer launch z := by
  have goal : lateOffer = beforeWrite.append (writeServe site) := by
    simp only [lateOffer,beforeWrite,Seeker.Coupling.trial,Word.append_assoc]
    rfl
  rintro ⟨z,h⟩
  rw [goal] at h
  obtain ⟨u,pre,_,make,_⟩ := (executes_append step _ _ _ _).mp h
  have eq := (reached83 _ pre).symm.trans (reached83 _ reaches)
  rw [eq] at make
  exact make.1 cancellation.2.2.2

theorem price :
    charge beforeWrite = keys ∪ extras ∧ charge lateOffer = keys ∪ extras ∧
    (keys ∪ extras).card = 5 := by
  have cost : charge chosen = keys := by
    have e := (EmissionChoice096.price true).1
    change charge (chosen.append nextSix91) = keys at e
    rwa [charge_append,(sixRuns91 drift drift).2,Finset.union_empty] at e
  have extra : charge pickup = extras := by
    change ({_} : Finset (Rec gTwo)) ∪ ({_} ∪ ∅) = extras
    simp only [Finset.union_empty,Finset.singleton_union]; rfl
  have n := (nineRuns91 picked drift).2
  refine ⟨?_,?_,?_⟩
  · rw [beforeWrite,charge_append,charge_append,charge_append,cost,extra,n,(sixRuns91 drift drift).2]
    simp
  · rw [lateOffer,charge_append,charge_append,charge_append,cost,extra,n,Seeker.Coupling.cost.2.1]
    simp [Finset.union_comm,Finset.union_left_comm]
  · rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide +kernel

theorem contrast (late : Bool) :
    (InClass 3 gTwo launch ⟨gTwo,offer late⟩ ↔ late = false) ∧
    ∀ ε, Seeker.Price086.bill86 ε (offer late) = if late then 5*ε else 3*ε := by
  cases late with
  | false => exact ⟨EmissionChoice096.paid false,fun ε => ((EmissionChoice096.price false).2.2 ε).2⟩
  | true =>
    refine ⟨⟨fun h => (refused h.1).elim,fun h => Bool.noConfusion h⟩,?_⟩
    intro ε
    change ε * ((charge lateOffer).card : NNReal) = 5*ε
    rw [price.2.1,price.2.2]; norm_num [mul_comm]

theorem paidApproach : InClass 3 gTwo launch ⟨gTwo,beforeWrite⟩ := by
  refine ⟨⟨_,reaches⟩,?_⟩
  change ((charge beforeWrite).card : NNReal) ≤ cap 3 gTwo
  rw [price.1,price.2.2]
  change (5 : NNReal) ≤ 3 + ((1+1 : ℕ) : NNReal)
  norm_num

open FieldContinuation (answer Tree terminal)

open Seeker.Choice094 (policy94 branch94)

theorem decision (late : Bool) : answer experiment (arm late) = if late then none else some false := by
  classical
  have ta : InClass 3 gTwo (arm late) ⟨gTwo,tap94⟩ := by
    refine ⟨⟨_,(select late).1⟩,?_⟩
    change (↑(charge tap94).card : NNReal) ≤ cap 3 gTwo
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card Seeker.Held094.tapCost94))
      (ServingMotion.admitted_from_start 3 (by norm_num) site Finset.univ).2
  have obs := (select late).2.1
  change SignInputs.listed (terminal tap94 (arm late)) Seeker.Held094.d94 = late at obs
  simp only [experiment,answer,if_pos ta,obs]
  cases late with
  | false =>
    have old := EmissionChoice096.decision false
    simpa only [policy94,answer,if_pos ta,obs,Bool.false_eq_true,if_false] using old
  | true =>
    have no : ¬ InClass 3 gTwo (shown true) ⟨gTwo,darkReturn⟩ := by
      rintro ⟨⟨z,go⟩,_⟩
      have all := followed (followed (prepare true) (select true).1) go
      apply refused
      refine ⟨z,?_⟩
      simpa only [darkReturn,lateOffer,chosen,Word.append_assoc] using all
    change (if InClass 3 gTwo (shown true) ⟨gTwo,darkReturn⟩ then some true else none) = none
    rw [if_neg no]

end

end Astra.EmissionCancel096
