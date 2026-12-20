/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_no_native_word_detects_the_second_match_even_when_the_first_is_literally_identical
title: The two trials have the same first contact and all the same admissions but opposite second comparisons
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: The two trials have the same first contact and all the same admissions but opposite second comparisons. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_opposite_sign_preserves_the_upper_match_and_all_admissions_but_breaks_the_lower_match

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

theorem indistinguishable (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) :
    ∃ g h : ℤ × ℤ,
      let x := startAtGain g m i
      let y := startAtGain h m (!i)
      full C hr x (packetAt g i) ∧ full C hr y (packetAt h (!i)) ∧
      Agree (0,0) site bottom (startRow x) ∧ Agree (0,0) site bottom (startRow y) ∧
      ((startRow x).1.2 site bottom).1 = ((startRow y).1.2 site bottom).1 ∧
      (startRow x).2 = (startRow y).2 ∧ table x = table y ∧ (endRow x).2 = (endRow y).2 ∧
      (∀ K, InClass K gTwo x = InClass K gTwo y) ∧
      (Agree (0,0) site topCorner (endRow x) ↔ ¬ Agree (0,0) site topCorner (endRow y)) := by
  obtain ⟨g,a,_⟩ := (oneGain m i).1
  obtain ⟨h,b,_⟩ := (oneGain m (!i)).1
  let x := startAtGain g m i
  let y := startAtGain h m (!i)
  have ng : g ≠ (0,0) := fun z => nonzero _ (((calibrated g m i).1.mp a).symm.trans z)
  have nh : h ≠ (0,0) := fun z => nonzero _ (((calibrated h m (!i)).1.mp b).symm.trans z)
  have p : (startRow x).2 = (startRow y).2 :=
    (First224.separate lower (east x).1.1 (east y).1.1).1 rfl
  have e : ((startRow x).1.2 site bottom).1 = ((startRow y).1.2 site bottom).1 :=
    Eq.trans a ((congrArg native p).trans (Eq.symm b))
  obtain ⟨u,v⟩ := readSame (s := x) (t := y) rfl
  have t : table x = table y := by rw [(samples x).2.2,(samples y).2.2,u,v]
  have z : (endRow x).2 = (endRow y).2 :=
    (First224.separate route (path x).1 (path y).1).1 rfl
  refine ⟨g,h,fullTrial C hc hr g ng m i,fullTrial C hc hr h nh m (!i),a,b,e,p,t,z,?_,?_⟩
  · intro K
    have p₁ : Return.cls K (entrance m (!i)) = Return.cls K (startAtGain g m (!i)) :=
      atCut (entrance m (!i)) (factors (!i) (!i)) (packetAt g (!i)) g rfl rfl ng K
    have p₂ : Return.cls K (entrance m (!i)) = Return.cls K y :=
      atCut (entrance m (!i)) (factors (!i) (!i)) (packetAt h (!i)) h rfl rfl nh K
    have f : Return.cls K x = Return.cls K y :=
      (sameClass K g ng m i).trans (p₁.symm.trans p₂)
    exact congrArg (Quot.lift (InClass K gTwo) (fun _ _ h => h)) f
  · have l : Agree (0,0) site topCorner (endRow x) ↔ tag x = i :=
      (show bothRows x ↔ Agree (0,0) site topCorner (endRow x) from and_iff_right a).symm.trans
        (((matchRule g m i).1.trans (and_iff_right a)).trans (timing x i))
    have r : Agree (0,0) site topCorner (endRow y) ↔ tag y = (!i) :=
      (show bothRows y ↔ Agree (0,0) site topCorner (endRow y) from and_iff_right b).symm.trans
        (((matchRule h m (!i)).1.trans (and_iff_right b)).trans (timing y (!i)))
    have flip : tag x = i ↔ ¬ tag y = (!i) := by
      rw [v]
      exact (show ∀ j k : Bool, j = k ↔ ¬ j = (!k) by decide) _ _
    exact l.trans (flip.trans (not_congr r.symm))

theorem noGuard (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {d : Ctx} (w : Word Fr gTwo d) :
    ¬ ∀ (g : ℤ × ℤ) (i : Bool),
      let s := startAtGain g m i
      full C hr s (packetAt g i) → Agree (0,0) site bottom (startRow s) →
      (InClass C gTwo s ⟨d,w⟩ ↔ Agree (0,0) site topCorner (endRow s)) := by
  intro all
  obtain ⟨g,h,p,q,a,b,_,_,_,_,same,opp⟩ := indistinguishable C hc hr m false
  have u := all g false p a
  have v := all h (!false) q b
  rw [same C] at u
  exact iff_not_self ((u.trans opp).trans (not_congr v.symm))

end Seeker.Contact249
