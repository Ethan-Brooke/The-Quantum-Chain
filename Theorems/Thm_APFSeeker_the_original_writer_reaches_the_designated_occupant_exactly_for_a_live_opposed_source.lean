/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_the_original_writer_reaches_the_designated_occupant_exactly_for_a_live_opposed_source
title: The complete service reaches the designated first-write class precisely for nonzero opposite entries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The complete service reaches the designated first-write class precisely for nonzero opposite entries. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_designated_first_write_class_requires_opposite_entries_on_every_localized_served_field
import Theorems.Thm_APFSeeker_the_writer_is_open_on_the_nonzero_opposed_sector_and_its_output_has_the_calculated_common_scale

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

theorem required (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room)
    (j : Joint2) (loc : x.1.2 = onlyAtJ site site j) (hitTarget : reaches C hr x) :
    opposed j ∧ alive j := by
  obtain ⟨_,_,st,eq⟩ := hitTarget
  have rel := mustOppose C hc hr (written x) _ _ _ _ (fieldAtWrite x j loc) eq
  have go := (opens x j loc).mp st.1
  unfold opposed alive
  simp only [ne_eq,Prod.mk.injEq]
  omega

theorem iffTarget (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (j : Joint2) :
    reaches C hr (initial j) ↔ opposed j ∧ alive j := by
  refine ⟨required C hc hr _ j rfl,?_⟩
  rintro ⟨opp,nz⟩
  have go := (opens (initial j) j rfl).mpr (fun h => nz (Prod.ext h.1 h.2.1))
  obtain ⟨adm,task,st⟩ := fullRun C hc hr _ go
  refine ⟨adm,task,st,?_⟩
  rw [rescale j opp]
  exact (CornerScalar.physical C _ nz (flatWrite named83)).trans
    (Homes223.original C hc hr true).2.2.2.2.2.2.1

theorem matchingIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    reaches C hr (cross i j) ↔ i = j := by
  change reaches C hr (initial (factors i j)) ↔ _
  rw [iffTarget C hc hr]
  cases i <;> cases j <;> simp [opposed,alive,factors,pairOf,TwoWays.cmul]

theorem exactClass (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    Return.cls C (written (cross i j)) = (alignTwo C hr site).carrier ↔ i = j := by
  obtain ⟨srv,adm,task⟩ := runProducts C hc hr i j
  exact ⟨fun h => (matchingIff C hc hr i j).mp ⟨adm,task,srv.2.1,h⟩,
    fun h => ((matchingIff C hc hr i j).mpr h).2.2.2⟩

theorem paired (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Bool) :
    reaches C hr (start i) ∧ ¬ reaches C hr (cross i (!i)) ∧
    (∀ {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo (start i) ⟨g,Coupling.trial.append u⟩ ↔
      InClass C gTwo (cross i (!i)) ⟨g,Coupling.trial.append u⟩) ↔ cap C gTwo < 4 := by
  have yes : reaches C hr (start i) := by
    rw [← originalFactor]
    exact (matchingIff C hc hr _ _).mpr rfl
  have no : ¬ reaches C hr (cross i (!i)) := by
    rw [matchingIff C hc hr]
    cases i <;> decide
  exact ⟨fun h => (sharp C hc hr i).mp h.2.2,
    fun h => ⟨yes,no,(sharp C hc hr i).mpr h⟩⟩

end Seeker.Source241
