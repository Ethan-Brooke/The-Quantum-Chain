/-
APF Foundation Ledger — private research, Seeker 227
name: APFSeeker_the_original_joint_class_and_all_carried_questions_hold_at_the_linked_return
title: The original protocol serves the transported full task and returns to the original projected carrier
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 target 1, Tube038 and the original sameWord.
statement: The original protocol serves the transported full task and returns to the original projected carrier. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_make_and_the_two_linked_flights_reach_the_original_writer

set_option autoImplicit false

namespace Seeker.Return227

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)

open Seeker.Derivation (qJoint family met carry qt)
open Seeker.Return (satisfies cls)

theorem sameFamily (C : NNReal) (hr : Respects C) (hq : RespectsQ C) :
    sameWord ∈ qJoint C hq (family C hr hq) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
  have e : renameQ gTwo (qt C hq (carry C hr hq u)) = Retarget.tasks C hr gTwo u := by
    simp [carry]
  obtain ⟨s,a,b,c⟩ := (Derivation.exactTask C hr).1 _ hu
  refine ⟨s,a,?_,?_⟩
  · change suff gTwo sameWord s (renameQ gTwo (qt C hq (carry C hr hq u)))
    rw [e]; exact b
  · change usesActual gTwo sameWord (renameQ gTwo (qt C hq (carry C hr hq u))) s
    rw [e]; exact c

theorem questions (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) :
    WriterBoundary.ServesAt C hr (before m) (written m) ∧
    satisfies C hr (finish m) ∧ met C hr hq (seat T (finish m)) := by
  have srv := (FullLinkedService.service_iff C hc hr (before m)).mpr (lastMake m).1
  rw [← (lastMake m).2] at srv
  have ok : satisfies C hr (finish m) := srv.2.2.2.2.2.1
  refine ⟨srv,ok,?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
  exact ok u hu

theorem carrier (C : NNReal) (m : Memory) :
    cls C (written m) = cls C (target site m) ∧
    cls C (finish m) = cls C (ServingMotion.finish (target site m)) :=
  ⟨CornerScalar.physical C gain live.1 (g := gTwo) (target site m),
    CornerScalar.physical C gain live.1 (g := gTwo) (ServingMotion.finish (target site m))⟩

theorem matchesFlat (C : NNReal) (m : Memory) :
    cls C (written m) = cls C (Derivation.flatWrite m) ∧
    cls C (finish m) = cls C (Derivation.flatFinish m) := by
  have e : Derivation.zeroGain ≠ (0,0) := by decide
  exact ⟨(carrier C m).1.trans
    (CornerScalar.physical C Derivation.zeroGain e (g := gTwo) (target site m)).symm,
    (carrier C m).2.trans
    (CornerScalar.physical C Derivation.zeroGain e (g := gTwo)
      (ServingMotion.finish (target site m))).symm⟩

end Seeker.Return227
