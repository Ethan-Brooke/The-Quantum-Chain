/-
APF Foundation Ledger — private research, Seeker 255
name: APFSeeker_the_two_remaining_inverse_axes_preserve_the_fixed_spatial_sign_pattern
title: Both transverse inverse axes preserve the one-row specification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Reference252, Origins253 and Source254.
statement: Both transverse inverse axes preserve the one-row specification. Original world supplied. Full home slice with remainder. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_spatial_sign_pattern_gives_the_other_row_after_the_first_backward_axis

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

open Source242 (backRow back)
open APFPaper6.TwoWaysGrid (onlyAtJ)
open APFOne.CornerScalar (num)

theorem across (k : Fin 3)
    (u : ∀ q, (MarkGrid.ahead k q).x = q.x) (d : ∀ q, (MarkGrid.behind k q).x = q.x)
    {F G : JField} (p : ∀ q, (F site q).2 = (F site q).1 ∧
      (G site q).1 = num (-q.x,0) (F site q).1 ∧ (G site q).2 = num (q.x,0) (F site q).1) (q : V3) :
    (backRow k F site q).2 = (backRow k F site q).1 ∧
    (backRow k G site q).1 = num (-q.x,0) (backRow k F site q).1 ∧
    (backRow k G site q).2 = num (q.x,0) (backRow k F site q).1 := by
  simp only [backRow,back,(p _).1,(p _).2.1,(p _).2.2,u,d,num,TwoWays.cmul,Num4.ext_iff]
  simp [mul_add,mul_sub]

theorem pattern (m : Memory) (q : V3) :
    let a := (cutAt m true).1.2 site q
    let b := (cutAt m false).1.2 site q
    a.2 = a.1 ∧ b.1 = num (-q.x,0) a.1 ∧ b.2 = num (q.x,0) a.1 := by
  change (inlet (packetAt (gainFor m true) true) site q).2 = _ ∧ _
  let F := packetAt (gainFor m true) true
  let G := packetAt (gainFor m false) false
  change (inlet F site q).2 = (inlet F site q).1 ∧
    (inlet G site q).1 = num (-q.x,0) (inlet F site q).1 ∧
    (inlet G site q).2 = num (q.x,0) (inlet F site q).1
  unfold F G inlet Source242.packet
  rw [(coefficients m).1,(coefficients m).2]
  exact across 1 (fun _ => rfl) (fun _ => rfl)
    (across 2 (fun _ => rfl) (fun _ => rfl)
      (firstAxis (output (headRead (entrance m true))))) q

end Seeker.Arrival255
