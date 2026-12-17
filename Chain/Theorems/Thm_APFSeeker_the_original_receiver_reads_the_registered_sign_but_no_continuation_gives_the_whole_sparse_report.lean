/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_original_receiver_reads_the_registered_sign_but_no_continuation_gives_the_whole_sparse_report
title: One preparation supports every timed sign test with the complete task and bill but the sparse target has no common aligned realization
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: One preparation supports every timed sign test with the complete task and bill but the sparse target has no common aligned realization. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_aligned_native_word_reproduces_all_real_momentum_reports_of_the_first_live_sparse_knock

set_option autoImplicit false

namespace Seeker.Mark216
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
noncomputable section

theorem original216 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Fin 4, atPhase 0 (startAt a.val) 0 ∧
    ∀ (b : Bool) (j : ℕ),
    let w := path a.val j
    let x := room a.val j
    let s := gateSeven x
    let paidWord := w.append (offer s)
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b w x ∧ x.1 = (endpoint j).1 ∧
    Executes step (offer s) x x ∧ Complete C hr b paidWord x ∧
    (∀ u q, let z := rowAt x u q
       signedValue u s z = (signAt q : ℂ) • z ∧
       (z ≠ 0 → (signedValue u s z = z ↔ signAt q = 1)) ∧
       readKnock u s z = toC (siteKnock q (selectRow u (x.1.2 site q)))) ∧
    (∀ {g : Ctx} (v : Word Fr gTwo g), g.1.2 = 0 →
      (InClass C gTwo (launch b) ⟨g,paidWord.append v⟩ ↔
       (∃ y, Executes step v x y) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo) ∧
      (∀ y, Executes step v x y → ∀ L, 3 ≤ L → ∀ d : ℂ, d ≠ 0 → ∀ l r,
         ¬ matchesAll (sampleRow y) (sparse L) d l r)) := by
  obtain ⟨a,init,cert⟩ := named216 C hc hr
  refine ⟨a,init,?_⟩
  intro b j w x s paidWord
  obtain ⟨orig,bill,run,g,_,_,e,t,info,_⟩ := cert b j
  exact ⟨orig,bill,run,g,e,t,info,fun {g} v k =>
    ⟨t.2.2.2.2.2 v,fun _ ev _ h _ n l r => noCommonAfter k a.val j v ev h n l r⟩⟩

end

end Seeker.Mark216
