/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_after_any_number_of_exchanges_every_paid_word_question_has_the_common_turn_blind_tally_reading
title: Sib’s class criterion applies to every paid suffix after any finite exchange run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Sib’s class criterion applies to every paid suffix after any finite exchange run. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheReadingOfAPaidQuestionFromARepresentedTwoRingTally

set_option autoImplicit false

namespace Seeker.Receiver311
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Persistence307 (paid finish)
open APFOccupant.Retains507 APFSib.ScopeSteps
open Seeker.HeldEnd097 (reading97)
open Seeker.Families090 (cellTest90)

open APFOriented

theorem reflects (r : Setting) : reading97 (present r) = phaseClass (tally r) := by
  apply (jtSum_eq_iff _ _).mpr
  refine ⟨1,?_⟩
  rw [one_smul,List.sum_singleton,tally,Numbers098.familySum98]

theorem actual (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory)
    (n : Nat) (r : Setting) (q : WordFrom Fr gTwo) :
    question C q (tally (now n r)) ↔ future C (start site b m) (history r n) q.1 q.2 := by
  unfold future
  rw [(paidRun C hc hr b m r n).2.2.2.2.2 q.2]
  constructor
  · rintro ⟨t,eq,run,fit⟩
    have e := (both t (now n r)).mpr (eq.trans (reflects _).symm)
    rw [← e]
    exact ⟨run,fit⟩
  · exact fun h => ⟨now n r,reflects _,h⟩

theorem oriented (C : NNReal) (q : WordFrom Fr gTwo) :
    ReadsOnlyOrientedMultiplicity oppN (question C q) := by
  intro t t' h
  have e := (APFSib.GaussianFromOM.two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity
    t t').mpr h
  unfold question phaseClass
  rw [e]

theorem blind (C : NNReal) (q : WordFrom Fr gTwo) (t : WayN 2 → ℤ) :
    question C q (knockedN t) = question C q t := by
  let i : GaussianIntˣ := ⟨⟨0,1⟩,⟨0,-1⟩,by decide,by decide⟩
  have e : phaseClass (knockedN t) = phaseClass t := by
    apply (jtSum_eq_iff _ _).mpr
    refine ⟨i,?_⟩
    rw [List.sum_singleton,List.sum_singleton]
    funext j
    rw [units_smul_apply,a_knocked_tallys_number_is_i_times]
  unfold question
  rw [e]

theorem sameRun (n : Nat) (r : Setting) : runOps (List.replicate n swap) r = now n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change swap (runOps (List.replicate n swap) r) = _
    rw [ih]
    unfold now
    rw [Function.iterate_succ_apply']

theorem fromScope (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b d : Bool) (m o : Memory) (r t : Setting)
    (h : omult oppN (tally r) = omult oppN (tally t)) (n : Nat)
    (q : WordFrom Fr gTwo) :
    future C (start site b m) (history r n) q.1 q.2 ↔
      future C (start site d o) (history t n) q.1 q.2 := by
  have steps : ∀ F ∈ List.replicate n swap, KeepsTheDomain Set.univ F ∧
      ActsOnTheHeldPart Set.univ room F := by
    intro F hF
    rw [(List.mem_replicate.mp hF).2]
    exact current
  have e := inside_both_halves_with_records_blind_to_the_common_knock_one_oriented_multiplicity_reads_alike_after_every_run
    Set.univ present reading97 room tally retained.1 retained.2
    (fun _ _ _ _ => jointPhase _ _) (List.replicate n swap) steps
    (question C) (oriented C) (blind C) r t (Set.mem_univ _) (Set.mem_univ _) h q
  rw [sameRun,sameRun] at e
  exact (actual C hc hr b m n r q).symm.trans ((Iff.of_eq e).trans (actual C hc hr d o n t q))

end Seeker.Receiver311
