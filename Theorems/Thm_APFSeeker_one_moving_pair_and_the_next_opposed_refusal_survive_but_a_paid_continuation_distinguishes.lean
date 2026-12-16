/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_one_moving_pair_and_the_next_opposed_refusal_survive_but_a_paid_continuation_distinguishes
title: One trial realizes the two moving readings and the opposed refusal, then executes an additional distinguishing continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: One trial realizes the two moving readings and the opposed refusal, then executes an additional distinguishing continuation. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_new_trial_and_the_sparse_exchange_agree_at_both_mirror_momenta
import Theorems.Thm_APFSeeker_a_single_typed_detector_word_separates_the_matching_reports_and_keeps_its_record
import Theorems.Thm_APFSeeker_no_link_table_can_match_the_full_momentum_family_after_this_opposed_writer_and_six_ticks

set_option autoImplicit false

namespace Seeker.Next218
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

theorem quiet (n : ℕ) : ¬ runsQO (writer site) (offer n) := by
  change ¬ gainPair false (placedKnock (cube n) (endpoint 2).1.2 site site) ≠ zeroJ
  apply not_not.mpr
  change gainPair false (placedKnock (cube n) (fly (fly served.1.2)) site site) = zeroJ
  rw [ground,placedKnock,if_pos (by simp [cube,site]),Profile210.twoAtHome]
  rfl

theorem named218 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {n : ℕ} (h : 3 ≤ n) :
    (∀ f : Bool, HeldGrid138.OriginalRun C hr f 0 ∧ Complete C hr f trial served ∧
      Executes stepQO trial (loaded f) (put net (ready f)) ∧
      InClassQO C gTwo (loaded f) ⟨gTwo,trial⟩ ∧
      WriterBoundary.ServesAt C hr (firstCut f) (written f) ∧
      satisfies C hr (ready f) ∧ ready f ≠ served ∧
      Executes stepQO totalWord (loaded f) (arrival f) ∧
      InClassQO C gTwo (loaded f) ⟨gTwo,totalWord⟩ ∧
      satisfies C hr (dest f) ∧ charge totalWord = keys ∧
      (∀ ε, Price086.bill86 ε totalWord = 3*ε) ∧
      ¬ runsQO (writer site) (arrival f) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClassQO C gTwo (loaded f) ⟨t,totalWord.append u⟩ ↔
        (∃ v, Executes stepQO u (arrival f) v) ∧
          calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) ∧
    reportAt traceRow id mode = reportAt (sparse n) id mode ∧
    ¬ runsQO (writer site) (offer n) ∧
    outlets (rowOut net (seed false)) = 128 ∧
    ¬ (∃ v, Executes stepQO witness (offer n) v) ∧
    Executes stepQO watched (loaded false) lastRoom ∧
    (InClassQO C gTwo (loaded false) ⟨gTwo,watched⟩ ↔ 4 ≤ cap C gTwo) ∧
    satisfies C hr lastBase ∧ entering.1.1.1 tag = false ∧
    runsQO listen posted ∧ lastRoom.1.1.1 tag = true ∧ fourthKey ∉ keys ∧
    charge watched = insert fourthKey keys ∧ (∀ ε, Price086.bill86 ε watched = 4*ε) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClassQO C gTwo (loaded false) ⟨t,watched.append u⟩ ↔
      (∃ v, Executes stepQO u lastRoom v) ∧
        calibration gTwo (insert fourthKey keys ∪ charge u) ≤ cap C gTwo := by
  refine ⟨?_,(matchPair h).1,quiet n,sharp.2,(distinguishes h).2,whole C hc hr⟩
  intro f
  obtain ⟨orig,bill,_⟩ := named215 C hc hr f
  obtain ⟨go,ad,pre,task⟩ := prepare C hc hr f
  obtain ⟨run,admission,met,_,_,costs,paid,no,next⟩ := route C hc hr f
  exact ⟨orig,bill,go,ad,pre,task,changed f,run,admission,met,costs,paid,no,next⟩

end

end Seeker.Next218
