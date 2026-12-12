/-
APF Foundation Ledger — Seeker 099 reconstruction.
name: APFSeeker_the_full_field_returns_to_the_original_writer_after_a_native_knock_at_the_whole_three_key_price
title: The six-tick field returns to the original writer after one native coupled knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 099 full-field return, trial 091, and Sib 325 item 4.
status: Physical execution on the supplied named trial.
statement: The two entire ports contribute zero at home. The complement supplies the full
 arrival. The original service writes the turned result and keeps its full three-address charge.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_native_knock_rotates_every_field_entry_and_the_six_tick_field_has_its_exact_support
import Theorems.Thm_APFSeeker_the_known_memory_trial_executes_both_original_services_at_their_named_finishes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2 jadd)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickSecond)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.LoadedInlet (fly)
open APFOne.FirstPairRecord (start)
open APFOne.WriterBoundary (addField)
open Seeker.Lineage091 Seeker.Lineage092
open Seeker.Note156 (portCell)
open Seeker.Ports093 (arrival93 port93)
open Seeker.Dispatch (keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatFinish sameWord)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)
open Seeker.Support099 (six99 reachedSix99)
open Seeker.Whole099 (arrivalTurn99 filterTurn99)

namespace Seeker.Return099

private theorem portAt (r : Bool) : six99 site (port93 r) = portCell := by
  cases r <;> decide +kernel

/-- The two complete emitted cells and their actual complement reassemble to the original field. -/
theorem split99 : six99 = addField two99 other99 := by
  funext p q
  have different : port93 true ≠ port93 false := by decide
  by_cases h : p = site
  · subst p
    by_cases a : q = port93 false
    · subst q
      apply Prod.ext <;> apply Num4.ext <;>
        simp [two99,other99,addField,onlyAtJ,different.symm,portAt,jadd,nadd,zeroJ]
    · by_cases b : q = port93 true
      · subst q
        apply Prod.ext <;> apply Num4.ext <;>
          simp [two99,other99,addField,onlyAtJ,different,portAt,jadd,nadd,zeroJ]
      · apply Prod.ext <;> apply Num4.ext <;>
          simp [two99,other99,addField,onlyAtJ,a,b,jadd,nadd,zeroJ]
  · apply Prod.ext <;> apply Num4.ext <;> simp [two99,other99,addField,onlyAtJ,h,jadd,nadd,zeroJ]

private theorem secondAdd (k : Fin 3) (F G : JField) :
    tickSecond k (addField F G) = addField (tickSecond k F) (tickSecond k G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [addField,jadd,nadd,tickSecond,MarkGrid.tickField,MarkWorld.relay] <;> ring

private theorem addArrival (F G : JField) :
    arrival93 (addField F G) = jadd (arrival93 F) (arrival93 G) := by
  unfold arrival93
  simp only [fly,secondAdd]
  rfl

/-- The actual return at home is carried by the whole complementary field. The same
relation holds after the native common turn, before the writer projects its input. -/
theorem propagated99 : arrival93 two99 = zeroJ ∧ arrival93 six99 = wholeHome91 ∧
    arrival93 other99 = wholeHome91 ∧
    arrival93 (turnField two99) = zeroJ ∧
    arrival93 (turnField other99) = CornerScalar.joint (0,1) wholeHome91 ∧
    arrival93 (turnField six99) = CornerScalar.joint (0,1) wholeHome91 := by
  have z : arrival93 two99 = zeroJ := by decide +kernel
  have full : arrival93 six99 = wholeHome91 := by
    rw [←reachedSix99 named83]
    exact homeValue91 _
  have parts := (congrArg arrival93 split99).trans (addArrival _ _)
  rw [z,full] at parts
  have zeroLeft (j : Joint2) : jadd zeroJ j = j := by
    apply Prod.ext <;> apply Num4.ext <;> simp [zeroJ,jadd,nadd]
  have rest := (parts.trans (zeroLeft _)).symm
  exact ⟨z,full,rest,by rw [arrivalTurn99,z]; rfl,by rw [arrivalTurn99,rest],by rw [arrivalTurn99,full]⟩

/-- Start from either named original preparation. Reach the actual six-tick cut, insert the
native coupled knock, then execute the original complete service with its physical
post-knock memory. The entire history is allowed and is priced on the three original keys. -/
theorem namedTurn99 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let initial := start site b named83
    let p := atSix91 (flatFinish named83)
    let y := normal92 (act knock p) afterTurn99
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step prefix99 initial p ∧ step gTwo gTwo knock p (act knock p) ∧
    Executes step sameWord.val.2 (act knock p) y ∧ homeJoint92 y = afterTurn99 ∧
    satisfies C hr y ∧ Executes step turnedWord99 initial y ∧ InClass C gTwo initial ⟨gTwo,turnedWord99⟩ ∧
    charge turnedWord99 = keys ∧ ∀ ε, bill86 ε turnedWord99 = 3 * ε := by
  intro initial p y
  obtain ⟨actual,word,_,_,first,_,_,_,_,_,_,flight,_⟩ := namedReturn91 C hc hr b
  have pre : Executes step prefix99 initial p :=
    (executes_append step _ _ _ _).2 ⟨_,first,flight⟩
  have turn : step gTwo gTwo knock p (act knock p) := ⟨trivial,rfl⟩
  have target : filterInput92 (act knock p) = afterTurn99 :=
    (filterTurn99 p).trans (congrArg (CornerScalar.joint (0,1)) (homeFilter91 named83).1)
  have live : filterInput92 (act knock p) ≠ zeroJ := by rw [target]; decide +kernel
  obtain ⟨_,_,_,run,met⟩ := Seeker.Endpoints105.service C hc hr (act knock p) live
  have reached : Seeker.Endpoints105.endAt (act knock p) = y :=
    congrArg (normal92 (act knock p)) target
  rw [reached] at run met
  have readback : homeJoint92 y = afterTurn99 := by
    change onlyAtJ site site afterTurn99 site site = _
    simp [onlyAtJ]
  have whole : Executes step turnedWord99 initial y :=
    (executes_append step _ _ _ _).2 ⟨_,pre,_,turn,run⟩
  have prefixCost : charge prefix99 = keys := by
    change charge (Seeker.Coupling.trial.append nextSix91) = keys
    rw [charge_append,Seeker.Coupling.cost.2.1,(sixRuns91 p p).2,Finset.union_empty]
  have knockCost : keptFrag gTwo gTwo gTwo knock ⊆ keys := by
    have h := bill_at_every_phase 1 site
    change keptFrag gTwo gTwo gTwo knock ∪ _ = keys at h
    exact h ▸ Finset.subset_union_left
  have price : charge turnedWord99 = keys := by
    unfold turnedWord99
    rw [charge_append,prefixCost]
    change keys ∪ (keptFrag gTwo gTwo gTwo knock ∪ charge Seeker.Coupling.trial) = keys
    rw [Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr knockCost,Finset.union_self]
  have allowed : InClass C gTwo initial ⟨gTwo,turnedWord99⟩ := by
    refine ⟨⟨_,whole⟩,?_⟩
    change calibration gTwo (charge turnedWord99) ≤ _
    rw [price]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  exact ⟨actual,word,pre,turn,run,readback,met,whole,allowed,price,Seeker.Service097.priced97 _ price⟩

end Seeker.Return099
