/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_the_four_corners_need_no_mark_assignment_to_decide_whether_a_window_fits
title: The four free sign pairs enumerate all fields at the native amplitude scale
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: The four free sign pairs enumerate all fields at the native amplitude scale. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FourIndependentIncomingAmplitudesAndTheFieldConditions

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

theorem ampSize (x : D) : axisNorm (amp x).1 (amp x).2 ∧ amp x ≠ (0,0) := by
  obtain ⟨a,b⟩ := x
  unfold axisNorm
  cases a <;> cases b <;> decide

theorem liveAxis (a b c d : D) : alive (plate a b c d) ∧ sized (plate a b c d) :=
  ⟨(ampSize b).2,(ampSize a).1,(ampSize b).1,(ampSize c).1,(ampSize d).1⟩

theorem units (a b : ℤ) (e : axisNorm a b) : ∃ d, (a,b) = amp d := by
  unfold axisNorm at e
  have ha : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -2 ≤ b ∧ b ≤ 2 := by constructor <;> nlinarith [sq_nonneg a]
  have h : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = -2 ∧ b = 0) ∨ (a = 0 ∧ b = -2) := by
    obtain ⟨_,_⟩ := ha
    obtain ⟨_,_⟩ := hb
    interval_cases a <;> interval_cases b <;> norm_num at *
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(false,false),by decide⟩
  · exact ⟨(false,true),by decide⟩
  · exact ⟨(true,true),by decide⟩
  · exact ⟨(true,false),by decide⟩

theorem axes (p : Joint2) : axial p ↔ sized p := by
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    exact (liveAxis a b c d).2
  rintro ⟨i,j,k,l⟩
  obtain ⟨a,r⟩ := units _ _ i
  obtain ⟨b,s⟩ := units _ _ j
  obtain ⟨c,t⟩ := units _ _ k
  obtain ⟨d,u⟩ := units _ _ l
  refine ⟨a,b,c,d,?_⟩
  unfold plate
  rw [← r,← s,← t,← u]

end Seeker.Past245
