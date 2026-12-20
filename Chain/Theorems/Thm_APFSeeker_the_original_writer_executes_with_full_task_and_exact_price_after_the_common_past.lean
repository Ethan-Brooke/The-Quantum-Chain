/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_original_writer_executes_with_full_task_and_exact_price_after_the_common_past
title: The matched window and the original serving suffix occur on the same admitted three-key history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The matched window and the original serving suffix occur on the same admitted three-key history. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_sweep_matches_a_rank_one_input_for_every_starting_memory_without_consulting_the_writer

set_option autoImplicit false

namespace Seeker.Past245

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

theorem feed (C : NNReal) (p : Joint2) {s : Room}
    (g : s.1 = ((initial p).1.1,inlet p)) :
    Executes step (reset.append (FieldLap130.lap false)) s (launch p) ∧
      charge (reset.append (FieldLap130.lap false)) ⊆ keys := by
  obtain ⟨r,d⟩ := resetRun s
  have a : (s.1,named83) = prior (initial p) := Prod.ext g rfl
  rw [a] at r
  obtain ⟨free,e,_⟩ := focus C (initial p)
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,r,e⟩,?_⟩
  rw [charge_append,free,Finset.union_empty]
  exact d

theorem completeService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (p : Joint2) (o : opposed p) (a : alive p)
    {t : Room} (e : Executes step walk (source m p) t) (g : t.1 = (source m p).1) :
    Executes step closeWord t (ready (launch p)) ∧ reaches C hr (launch p) ∧
    InClass C gTwo (source m p) ⟨gTwo,whole⟩ ∧
    history C hr (source m p) whole (ready (launch p)) keys 3 := by
  have h : reaches C hr (launch p) := (scaled C hc hr p).mpr ⟨o,a⟩
  obtain ⟨b,k⟩ := feed C p g
  let q := reset.append (FieldLap130.lap false)
  have r : Executes step (walk.append q) (source m p) (launch p) :=
    (executes_append step _ _ _ _).mpr ⟨t,e,b⟩
  have cost : charge (walk.append q) ⊆ keys := by
    rw [charge_append]
    exact Finset.union_subset (walkRun (source m p)).1 k
  have paid := full C hc hr _ _ _ r cost h
  have l : whole = (walk.append q).append Coupling.trial := by
    simp only [whole,closeWord,q,Word.append_assoc]
  have j : closeWord = q.append Coupling.trial := (Word.append_assoc _ _ _).symm
  rw [l,j]
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,b,h.2.1.1⟩,h,paid⟩

theorem named245 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (p : Joint2) (h : fits p) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    ∃ t, Executes step walk (source m p) t ∧ t.1 = (source m p).1 ∧
      hit walk (source m p) t ∧ Executes step closeWord t (ready (launch p)) ∧
      reaches C hr (launch p) ∧ InClass C gTwo (source m p) ⟨gTwo,whole⟩ ∧
      history C hr (source m p) whole (ready (launch p)) keys 3 := by
  obtain ⟨i,j,k,_⟩ := named241 C hc hr true 0
  obtain ⟨t,e,g,_,_,matchAt⟩ := encounter m p h
  have a : alive p := by
    obtain ⟨a,b,c,d,rfl⟩ := h.1
    exact (liveAxis a b c d).1
  exact ⟨i,j,k,t,e,g,matchAt,completeService C hc hr m p h.2.1 a e g⟩

end Seeker.Past245
