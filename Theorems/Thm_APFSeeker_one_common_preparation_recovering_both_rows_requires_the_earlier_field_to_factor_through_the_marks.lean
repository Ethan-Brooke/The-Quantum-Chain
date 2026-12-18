/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_one_common_preparation_recovering_both_rows_requires_the_earlier_field_to_factor_through_the_marks
title: One preparation giving both agreements fixes the whole earlier field on equal mark values
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: One preparation giving both agreements fixes the whole earlier field on equal mark values. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_fixed_original_process_cannot_distinguish_equal_mark_values_in_its_later_marks
import Theorems.Thm_APFSeeker_the_calibrated_blank_inlet_has_exactly_eight_possible_earlier_fields

set_option autoImplicit false

namespace Seeker.Origins253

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

theorem markedBearing {x y : Room} (h : reflects x y) (i : Bool) :
    gainFor x.2 i = gainFor y.2 i := by
  rw [inputGain x,inputGain y,(sameHeadTag h).1]

theorem equalPast {x y : Room} {w : W} {m n : Memory} {i j : Bool}
    (a : Executes step w x (cutAt m i)) (b : Executes step w y (cutAt n j))
    (u : bits x.2 = bits y.2) (v : earlierSign x.1.2 = earlierSign y.1.2) :
    x.1.2 = y.1.2 := by
  have e := earlier a
  have f := earlier b
  have ij := e.2.2.2.symm.trans (v.trans f.2.2.2)
  subst j
  have z : gainFor m i = gainFor n i := markedBearing (reflectWord w a b (bitPair u)) i
  apply turnsInjective.iterate (counts w).1
  rw [e.2.2.1,f.2.2.1,z]

theorem markNecessity {C : NNReal} {hr : Respects C} {P : Room → Prop} {w : W}
    (t : fitsAll C hr P w) : signDetermined P := by
  intro x y hx hy u
  obtain ⟨_,_,a,r,_⟩ := t x hx
  obtain ⟨_,_,b,s,_⟩ := t y hy
  have p := reflectWord w a.1 b.1 (bitPair u)
  have k := (twoReads (reflectWord lower (east _).1.1 (east _).1.1 p)).2
  exact r.symm.trans (k.trans s)

theorem necessary {C : NNReal} {hr : Respects C} {P : Room → Prop} {w : W}
    (t : fitsAll C hr P w) : (∀ x, P x → possible x) ∧ singleValued P := by
  refine ⟨fun x hx => ?_,?_⟩
  · obtain ⟨_,_,h,_⟩ := t x hx
    exact origin h.1
  · intro x y hx hy u
    obtain ⟨_,_,a,_⟩ := t x hx
    obtain ⟨_,_,b,_⟩ := t y hy
    exact equalPast a.1 b.1 u (markNecessity t x y hx hy u)

end Seeker.Origins253
