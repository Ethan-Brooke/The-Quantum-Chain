/-
APF Foundation Ledger — private research, Seeker 228
name: APFSeeker_the_tube_products_execute_the_unchanged_service_sweep_and_ring_knock
title: The actual second table gives distinct first writes and the existing sweep and selected knock run on each
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 563 target 1a, Tube038, Seeker 226 and 227.
statement: The actual second table gives distinct first writes and the existing sweep and selected knock run on each. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheUnprefixedProductAndTheTwoLinkedDetectorPaths

set_option autoImplicit false

namespace Seeker.Return228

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
open Seeker.Trial142 (clock tick served reached context flight)
open APFPaper6.TwoWays (firstOpen gainFirst)
open Seeker.Native142 (slice)
open Seeker.Tube226
open Seeker.Domain089 (afterService89 context89)
open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter (pairKey)
open Seeker.Derivation (qJoint met family)

theorem onProduct (b : Bool) (m : Memory) :
    step gTwo gTwo (writer site) (cut b m) (made b m) := by
  have e : gainPair false ((cut b m).1.2 site site) = kept b := Return227.originalAlone b
  constructor
  · change gainPair false ((cut b m).1.2 site site) ≠ zeroJ
    rw [e]
    cases b <;> decide
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change (fun r => decide (r = pairKey site)) =
      Function.update (fun _ => false) (pairKey site) true
    funext r
    by_cases ne : r = pairKey site
    · subst r; simp
    · simp [ne]
  · exact congrArg (onlyAtJ site site) e.symm

theorem fresh (b : Bool) (m : Memory) :
    (cut b m).1.1 (pairKey site) = false ∧ (made b m).1.1 (pairKey site) = true ∧
    (made b m).1.2 site site = kept b := by
  refine ⟨rfl,?_,?_⟩
  · change decide (pairKey site = pairKey site) = true
    exact decide_eq_true rfl
  · change onlyAtJ site site (kept b) site site = _
    simp [onlyAtJ]

theorem server (b : Bool) (m : Memory) :
    Executes stepQO motion (seat T (start site b m)) (seat T (cut b m)) ∧
    stepQO gTwo gTwo (writer site) (seat T (cut b m)) (seat T (made b m)) ∧
    Executes stepQO (pKeepTwo site).val.2 (seat T (made b m)) (seat T (keptEnd b m)) := by
  have pay := (fresh b m).2.1
  exact ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    ⟨(onProduct b m).1,congrArg (seat T) (onProduct b m).2⟩,
    _,⟨pay,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem direct (b : Bool) (m : Memory) :
    Executes stepQO sameWord.val.2 (seat T (start site b m)) (seat T (keptEnd b m)) := by
  obtain ⟨a,c,d⟩ := server b m
  exact (executes_append stepQO motion (writeServe site) _ _).mpr ⟨_,a,_,c,d⟩

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (b : Bool) (m : Memory) :
    Tube038.serveT C hr hq T (start site b m) ∧
    WriterBoundary.ServesAt C hr (cut b m) (made b m) ∧
    Return.satisfies C hr (keptEnd b m) ∧ met C hr hq (seat T (keptEnd b m)) := by
  have e := onProduct b m
  have srv := (FullLinkedService.service_iff C hc hr (cut b m)).mpr e.1
  rw [← e.2] at srv
  have ok : Return.satisfies C hr (keptEnd b m) := srv.2.2.2.2.2.1
  have q : met C hr hq (seat T (keptEnd b m)) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
    exact ok u hu
  refine ⟨?_,srv,ok,q⟩
  have endEq : ClosureTest.finishAt T (start site b m) = keptEnd b m :=
    congrArg ServingMotion.finish e.2.symm
  unfold Tube038.serveT
  rw [endEq]
  refine ⟨direct b m,?_,q⟩
  change WriterBoundary.ServesAt C hr (cut b m) (act (writer site) (cut b m))
  rw [← e.2]
  exact srv

theorem passQ (l : List (Fin 8)) (x : Room) (s : Room) :
    Executes stepQO (Return.pass l) (seat T (x.1,s.2))
      (seat T (x.1,(Return.settle l s).2)) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact ⟨_,⟨trivial,rfl⟩,ih (Return.update i s)⟩

theorem sweep (b : Bool) :
    Executes stepQO Load084.sweep84 (seat T (keptEnd b named83)) (seat T (resting b)) :=
  passQ Return.order (made b named83) (Derivation.flatFinish named83)

theorem move (b : Bool) (k : Fin 2) :
    Executes stepQO (Knock132.nativeWord k) (seat T (resting b)) (seat T (launched b k)) := by
  have h := APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two (resting b).2
  refine ⟨_,⟨trivial,?_⟩,rfl⟩
  refine Prod.ext rfl ?_
  fin_cases k
  · exact h.1.symm
  · exact h.2.symm

theorem run (b : Bool) (k : Fin 2) :
    Executes stepQO (Knock132.wholeWord k) (init b) (seat T (launched b k)) :=
  join (join (direct b named83) (sweep b)) (move b k)

end Seeker.Return228
