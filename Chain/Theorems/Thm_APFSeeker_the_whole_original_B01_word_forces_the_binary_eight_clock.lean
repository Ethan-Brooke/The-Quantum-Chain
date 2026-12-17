/-
APF Foundation Ledger — private research, Seeker 186
name: APFSeeker_the_whole_original_B01_word_forces_the_binary_eight_clock
title: A single original word question selects the binary eight with four equal arrival times
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The named unmonitored original histories and the exact first-arrival classification.
statement: The whole launch class fixes the observation. An answer function on the running eight marks alone exists exactly for E4 with equal times. No terminal-only observation or free clock is substituted.
-/
import Theorems.Thm_APFSeeker_the_original_service_reaches_all_five_stages_under_the_same_three_keys

set_option autoImplicit false

namespace Seeker.Profile186
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)


open Seeker.Erase151 (bare)

/-- Pull every original suffix back to the launch. The state need only predict
    admission, with no requirement on any specific internal gate or sign convention. -/
theorem allQuestions (C : NNReal) (hr : Respects C) (bit : Bool) (k : Fin 2)
    (w : LocalWord) (s : Room) (hp : atPhase k s 0)
    (done : ∀ t, Complete C hr bit (w.append (bare k t)) (cut k s t))
    (net : Net 8) (bin : Force184.binary net) (h : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (a : Halves net h) (b : ReadByTwo h p q)
    (r : QuarterTurns h p q) (sym : HalfTurn net h) :
    (∃ d : (Fin 8 → Bool) → WordFrom Fr gTwo → Prop,
      ∀ t u, d (run net true (h 0) t) u ↔
        profileReading step resource calibration (cap C) gTwo
          ⟨u.1,(w.append (bare k t)).append u.2⟩ (cls C (launch bit)) = true) ↔
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ net = e4Net) ∧
      ∀ c t, run net (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t := by
  have fit := budget C hr bit _ _ (done 0)
  rw [← chargedIff C k s hp fit net bin h p q a b r sym]
  have eq (t : ℕ) := Cells151.fromPrefix C _ _ _ (done t).1 (done t).2.2.2.1
  constructor
  · rintro ⟨d,back⟩
    refine ⟨d,fun t => ?_⟩
    funext u
    apply propext
    rw [back,reads,← eq]
  · rintro ⟨d,back⟩
    refine ⟨d,fun t u => ?_⟩
    rw [reads,back,← eq]

/-- One fixed question suffices on the original rise, and the same answer function
    has to work at every cut. All histories here start at the original launch.
    There is no premise equating a candidate bit to the measured sign. -/
theorem selection (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) :
    ∃ n : Fin 4, ∀ bit : Bool,
      let s := reached k n.val home
      let w := startLeg k n.val
      HeldGrid138.OriginalRun C hr bit k ∧
      Complete C hr bit (pairTrial k n.val) (after k (after k s)) ∧
      (∀ t, Complete C hr bit (w.append (bare k t)) (cut k s t)) ∧
      (∀ t, charge ((w.append (bare k t)).append (ask k 0 false)) = keys) ∧
      ∀ (net : Net 8) (_ : Force184.binary net) (h : Fin 4 → Fin 8 → Bool)
        (p q : Fin 8), Halves net h → ReadByTwo h p q → QuarterTurns h p q → HalfTurn net h →
        ((∃ d : (Fin 8 → Bool) → Prop, ∀ t, d (run net true (h 0) t) ↔
          profileReading step resource calibration (cap C) gTwo
            ⟨gTwo,(w.append (bare k t)).append (ask k 0 false)⟩ (cls C (launch bit)) = true) ↔
        (∃ τ : Equiv.Perm (Fin 8), relabelNet τ net = e4Net) ∧
          ∀ c t, run net (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t) := by
  obtain ⟨n,trials⟩ := named C hc hr k
  refine ⟨n,?_⟩
  intro bit
  obtain ⟨orig,pair,_,test,cuts,_⟩ := trials bit
  let w := startLeg k n.val
  have key (t : ℕ) : charge ((w.append (bare k t)).append (ask k 0 false)) = keys := by
    rw [charge_append,(cuts t).2.2.2.1]
    exact Finset.union_eq_left.mpr (Tap150.calibratedCost _ _ _)
  refine ⟨orig,pair,cuts,key,?_⟩
  intro net bin h p q a b r sym
  constructor
  · rintro ⟨d,back⟩
    have yes := (paidRead C hr bit _ _ (cuts 3) (ask k 0 false) (Tap150.calibratedCost _ _ _)
      _ (test.2.2.2.2.2.1 false)).2.2.mpr rfl
    have no := (paidRead C hr bit _ _ (cuts 4) (ask k 0 false) (Tap150.calibratedCost _ _ _)
      _ (test.2.2.2.2.2.2.1 false)).2.2
    apply oneQuestion net bin h p q a b r sym d _ _ (propext (back 3)) (propext (back 4))
    intro e
    exact Bool.noConfusion (show false = true from no.mp (e ▸ yes))
  · intro hit
    obtain ⟨d,all⟩ := (allQuestions C hr bit k w _ test.1 cuts net bin h p q a b r sym).mpr hit
    exact ⟨fun v => d v ⟨gTwo,ask k 0 false⟩,fun t => all t ⟨gTwo,ask k 0 false⟩⟩

end Seeker.Profile186
