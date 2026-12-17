/-
APF Foundation Ledger — private research, Seeker 219
name: APFSeeker_one_original_trial_supplies_opposite_counted_mixtures_and_the_matching_paid_receivers
title: The unchanged original service followed by a shared two-place transfer and a chosen paid test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 218 and Sib 529.
statement: The unchanged original service followed by a shared two-place transfer and a chosen paid test. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_matched_native_word_alone_can_finish_and_keep_both_original_and_new_records
import Theorems.Thm_APFSeeker_the_two_exact_signed_rows_recover_the_source_and_sort_its_next_forward_heading

set_option autoImplicit false

namespace Seeker.Join219
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

open Seeker.Relay211 (firstFour nextTwo rowsOf)
open APFOne.SibsCarryingByComplexMultiples (add4)
open APFOne.AWaysCarrying (tick_add)
open APFPaper6.MarkGrid (onlyAt)

theorem named219 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f : Bool) :
    HeldGrid138.OriginalRun C hr f 0 ∧ Complete C hr f trial served ∧
    Executes stepQO trial (start f) (put table served) ∧
    InClassQO C gTwo (start f) ⟨gTwo,trial⟩ ∧
    WriterBoundary.ServesAt C hr (cutQ table (launch f)) (flatWrite named83) ∧
    satisfies C hr served ∧
    Executes stepQO stem (start f) ten ∧ InClassQO C gTwo (start f) ⟨atY,stem⟩ ∧
    charge stem = keys ∧
    ten.1.1.2 site plus = rowsOf (mix 1) origin ∧
    ten.1.1.2 site minus = rowsOf (mix (-1)) origin ∧
    Executes stepQO nextTwo ten (put table finish) ∧
    Executes stepQO free (start f) (put table finish) ∧
    InClassQO C gTwo (start f) ⟨gTwo,free⟩ ∧ satisfies C hr finish ∧
    charge free = keys ∧ (∀ ε, Price086.bill86 ε free = 3*ε) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (start f) ⟨t,free.append u⟩ ↔
      (∃ v, Executes stepQO u (put table finish) v) ∧
      calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) ∧
    ∀ a b, InClassQO C gTwo (start f) ⟨gTwo,observed a b⟩ ↔
      a = b ∧ 5 ≤ cap C gTwo := by
  obtain ⟨old,plain,_⟩ := named215 C hc hr f
  obtain ⟨go,ad,wr,met⟩ := serviceHere C hc hr f
  obtain ⟨x,y,z,r,h,m,p,b,s⟩ := through C hc hr f
  have t := twin origin
  rw [count.1,count.2.1] at t
  exact ⟨old,plain,go,ad,wr,met,x,y,paid.1,t.1,t.2,z,r,h,m,p,b,s,admitted C hc hr f⟩

theorem received219 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (f a : Bool) :
    Executes stepQO (branch a a) ten (received a a) ∧
    Executes stepQO (observed a a) (start f) (received a a) ∧
    (InClassQO C gTwo (start f) ⟨gTwo,observed a a⟩ ↔ 5 ≤ cap C gTwo) ∧
    (¬ ∃ v, Executes stepQO (observed a (!a)) (start f) v) ∧
    satisfies C hr (receiver a a) ∧
    ten.1.1.1 (rowTag a) = false ∧ ten.1.1.1 (faceTag a) = false ∧
    runsQO (readRow a) (afterRow a) ∧ runsQO (reread a) (posted a a) ∧
    (received a a).1.1.1 (rowTag a) = true ∧ (received a a).1.1.1 (faceTag a) = true ∧
    charge (observed a a) = insert (rowKey a) (insert (faceKey a) keys) ∧
    (∀ ε, Price086.bill86 ε (observed a a) = 5*ε) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (start f) ⟨t,(observed a a).append u⟩ ↔
      (∃ v, Executes stepQO u (received a a) v) ∧
      calibration gTwo (insert (rowKey a) (insert (faceKey a) keys) ∪ charge u) ≤ cap C gTwo := by
  have lead := (through C hc hr f).1
  have run : Executes stepQO (observed a a) (start f) (received a a) :=
    (executes_append stepQO stem (branch a a) _ _).mpr ⟨_,lead,take a⟩
  obtain ⟨x,y,_⟩ := fresh a a
  obtain ⟨r,s,h,j⟩ := kept a a
  obtain ⟨p,_,v⟩ := wholeCost a a
  refine ⟨take a,run,?_,?_,stays C hr (serviceHere C hc hr f).2.2.2 a a,
    x,y,r,s,h,j,p,v,?_⟩
  · rw [admitted C hc hr f, and_iff_right rfl]
  · rw [actual C hc hr f]
    cases a <;> decide
  · intro t u
    exact (suffix C _ run u).trans (by rw [p])

end

end Seeker.Join219
