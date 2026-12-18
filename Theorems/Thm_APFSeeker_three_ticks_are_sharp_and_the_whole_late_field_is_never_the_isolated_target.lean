/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_three_ticks_are_sharp_and_the_whole_late_field_is_never_the_isolated_target
title: Three ticks suffice at the receiving slice while the full calibrated packet stays unreachable
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: Three ticks suffice at the receiving slice while the full calibrated packet stays unreachable. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_early_and_late_trials_share_the_lower_comparison_and_disagree_at_the_upper_one
import Theorems.Thm_APFSeeker_the_first_possible_sign_change_at_the_same_clock_takes_three_grid_ticks

set_option autoImplicit false

namespace Seeker.Arrival255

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
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)
open Seeker.Origins253
open APFOne.FieldContinuation (answer terminal)
open APFSib.Counting
open APFPaper6.TwoWaysGrid (zeroJ tickFirst tickSecond swapJ)
open Seeker.FieldLap130 (afterLap)
open Seeker.Source241 (written)
open Seeker.Raw243 (resetRun)
open Seeker.Match128 (six)
open Seeker.Run128 (sixRun)
open APFOne.TurnWriter (writer)

theorem sharp (m : Memory) :
    Executes step delay (src m) (later (src m)) ∧ charge delay = ∅ ∧
    (counts delay).2 = 3 ∧
    ∀ w : W, ∀ t : Room, Executes step w (src m) t → (∀ j, t.1.1 j = false) →
      earlierSign t.1.2 = false → 3 ≤ (counts w).2 := by
  refine ⟨FieldLap130.run true _,FieldLap130.cost true,rfl,?_⟩
  intro w t a b q
  apply minimum a b
  rw [q,(twoSigns m).2.2.1]
  decide

theorem notExact (m n : Memory) (i : Bool) :
    later (src m) ≠ cutAt n i := by
  intro p
  have e : Executes step delay (src m) (cutAt n i) :=
    Eq.mp (congrArg (Executes step delay (src m)) p) (FieldLap130.run true _)
  have bad := (earlier e).2.1
  exact (by decide : (counts delay).2 ≠ 0) bad

theorem named255 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let x := src m
    let y := later x
    x.2 = y.2 ∧ earlierSign x.1.2 = true ∧ earlierSign y.1.2 = false ∧
    Agree (0,0) site bottom (startRow x) ∧ Agree (0,0) site bottom (startRow y) ∧
    ((startRow x).1.2 site bottom).1 = ((startRow y).1.2 site bottom).1 ∧
    Contact249.table x = Contact249.table y ∧ (endRow x).2 = (endRow y).2 ∧
    (high x ↔ ¬ high y) ∧ (high x ↔ tag (entrance m true) = true) ∧
    (high y ↔ tag (entrance m true) = false) ∧
    delivered C hr x (.nil _) x (cutAt m true) ∧ delivered C hr x delay y (cutAt m false) := by
  intro x y
  obtain ⟨a,b,p,q,r,s⟩ := twoSigns m
  have z : x.2 = y.2 := a.trans b.symm
  obtain ⟨_,k,l⟩ := fixedSamples z
  obtain ⟨e,f,g⟩ := matchTimes C hc hr m
  exact ⟨z,p,q,r,s,lowerIdentity r s z,k,l,g,e,f,twoTimes C hc hr m⟩

end Seeker.Arrival255
