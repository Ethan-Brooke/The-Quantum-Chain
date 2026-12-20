/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_the_opposite_sign_preserves_the_upper_match_and_all_admissions_but_breaks_the_lower_match
title: Two original serving trials in one continuation class disagree on the common match
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: Two original serving trials in one continuation class disagree on the common match. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_comparison_fixes_a_unique_gain_and_the_second_decides_the_timing
import Theorems.Thm_APFSeeker_the_service_after_both_presentations_keeps_the_entire_three_address_bill

set_option autoImplicit false

namespace Seeker.Contact249

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

theorem sameClass (C : NNReal) (g : ℤ × ℤ) (nz : g ≠ (0,0)) (m : Memory) (i : Bool) :
    Return.cls C (startAtGain g m i) = Return.cls C (startAtGain g m (!i)) := by
  have key (b : Bool) : Return.cls C (entrance m b) = Return.cls C (startAtGain g m b) :=
    atCut (entrance m b) (factors b b) (packetAt g b) g rfl rfl nz C
  have e := Source242.invariant C (0-3) (entrance m i)
  rw [Origin248.otherEntrance] at e
  exact (key i).symm.trans (e.symm.trans (key (!i)))

theorem facing (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) (g : ℤ × ℤ)
    (h : Agree (0,0) site topCorner (endRow (startAtGain g m i))) :
    let x := startAtGain g m i
    let y := startAtGain g m (!i)
    x.2 = y.2 ∧ x.1.1 = y.1.1 ∧
    (∀ K, Return.cls K x = Return.cls K y) ∧
    full C hr x (packetAt g i) ∧ full C hr y (packetAt g (!i)) ∧
    Agree (0,0) site topCorner (endRow y) ∧
    (bothRows x ↔ ¬ bothRows y) ∧ (fitsInput (table x) i ↔ ¬ fitsInput (table y) (!i)) := by
  intro x y
  obtain ⟨r,t⟩ := readSame (s := x) (t := y) rfl
  have p : g = output (rev (aim (headRead x) (tag x))) := (contacts g m i).2.mp h
  have nz : g ≠ (0,0) := fun bad => nonzero _ (p.symm.trans bad)
  have q : Agree (0,0) site topCorner (endRow y) := by
    apply (contacts g m (!i)).2.mpr
    rw [r,t] at p
    exact p
  have k : fitsInput (table x) i ↔ ¬ fitsInput (table y) (!i) := by
    rw [timing,timing,t]
    exact (show ∀ a b : Bool, a = b ↔ ¬ a = (!b) by decide) _ _
  have e : bothRows x ↔ fitsInput (table x) i :=
    (matchRule g m i).2.trans (and_iff_right h)
  have f : bothRows y ↔ fitsInput (table y) (!i) :=
    (matchRule g m (!i)).2.trans (and_iff_right q)
  exact ⟨rfl,rfl,fun K => sameClass K g nz m i,fullTrial C hc hr g nz m i,
    fullTrial C hc hr g nz m (!i),q,e.trans (k.trans (not_congr f.symm)),k⟩

end Seeker.Contact249
