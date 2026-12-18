/-
APF Foundation Ledger — private research, Seeker 252
name: APFSeeker_no_decision_from_the_internal_reference_and_the_first_row_determines_the_incoming_sign
title: The two calibrated trials share complete mark information but require opposite answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 Injective106, Contact249, Ancestry250 and Side251.
statement: The two calibrated trials share complete mark information but require opposite answers. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_lower_contact_leaves_exactly_one_unknown_field_bit

set_option autoImplicit false

namespace Seeker.Reference252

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

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)

theorem localClass (K : NNReal) (m : Memory) (i : Bool) :
    let p := cutAt m i
    Return.cls K (startRow p) = Return.cls K (entrance (startRow p).2 i) := by
  intro p
  let z := entrance (startRow p).2 i
  have nz : gainFor m i ≠ (0,0) := nonzero _
  have h := atCut z (factors i i) (packetAt (gainFor m i) i) (gainFor m i) rfl rfl nz K
  have e : (startRow p) =
      ((z.1.1,inlet (packetAt (gainFor m i) i)),(startRow p).2) :=
    Prod.ext (east p).1.2.2 rfl
  exact (congrArg (Return.cls K) e).trans h.symm

theorem sameRaw (m : Memory) (i : Bool) :
    let x := cutAt m i
    let y := cutAt m (!i)
    localRing x = localRing y ∧ (startRow x).2 = (startRow y).2 ∧
    nextBit (startRow x) ≠ nextBit (startRow y) ∧ startRow x ≠ startRow y ∧
    ∀ K, InClass K gTwo (startRow x) = InClass K gTwo (startRow y) := by
  intro x y
  have r : (startRow x).2 = (startRow y).2 :=
    (First224.separate lower (east x).1.1 (east y).1.1).1 rfl
  have f : localRing x = localRing y := (enoughForBoth x y).mpr r
  have b : nextBit (startRow x) ≠ nextBit (startRow y) := by
    intro v
    have e : i = !i := (decode (low m i)).1.symm.trans
      ((congrArg₂ signedBy f v).trans (decode (low m (!i))).1)
    exact (show ∀ j : Bool, j ≠ !j by decide) _ e
  refine ⟨f,r,b,fun e => b (congrArg nextBit e),?_⟩
  intro K
  have a : Return.cls K (entrance (startRow x).2 i) =
      Return.cls K (entrance (startRow y).2 (!i)) := by
    have e := Source242.invariant K (0-3) (entrance (startRow x).2 i)
    rw [Origin248.otherEntrance] at e
    exact e.symm.trans (congrArg (fun u => Return.cls K (entrance u (!i))) r)
  have e := (localClass K m i).trans (a.trans (localClass K m (!i)).symm)
  exact congrArg (Quot.lift (InClass K gTwo) (fun _ _ h => h)) e

/-- All calibrated lower contacts with this first modulator are accounted for. -/
theorem exactlyTwo (m : Memory) {g : ℤ × ℤ} {n : Memory} {i : Bool}
    (a : Agree (0,0) site bottom (startRow (startAtGain g n i))) :
    let s := startAtGain g n i
    let u := cutAt m true
    let v := cutAt m false
    (localRing s = localRing u ↔ startRow s = startRow u ∨ startRow s = startRow v) ∧
    startRow u ≠ startRow v := by
  intro s u v
  obtain ⟨r,_,b,d,_⟩ := sameRaw m true
  have pair : localRing u = localRing v := r
  have ne : nextBit (startRow u) ≠ nextBit (startRow v) := b
  refine ⟨⟨fun f => ?_,?_⟩,d⟩
  · have bits : ∀ a b c : Bool, b ≠ c → a = b ∨ a = c := by decide
    rcases bits (nextBit (startRow s)) _ _ ne with l | l
    · exact Or.inl ((sameCut a (low m true)).mpr ⟨f,l⟩)
    · exact Or.inr ((sameCut a (low m false)).mpr ⟨f.trans pair,l⟩)
  · rintro (e | e)
    · exact (enoughForBoth s u).mpr (congrArg Prod.snd e)
    · exact ((enoughForBoth s v).mpr (congrArg Prod.snd e)).trans pair.symm

end Seeker.Reference252
