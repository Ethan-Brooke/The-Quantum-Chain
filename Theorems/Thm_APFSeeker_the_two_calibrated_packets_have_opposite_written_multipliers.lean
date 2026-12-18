/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_the_two_calibrated_packets_have_opposite_written_multipliers
title: The calibrated packets give opposite nonzero multiples of one common written room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: The calibrated packets give opposite nonzero multiples of one common written room. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_FirstRecord259

set_option autoImplicit false

namespace Seeker.Write259

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Source241 (initial written)
open Seeker.Raw243 (reset resetRun)
open Seeker.Pair083 (named83)
open Seeker.Ancestry250 (gainFor)
open Seeker.Derivation (flatWrite)
open APFPaper6.TwoWays (Joint2)
open Seeker.RingTest (J)

open APFOne.CornerScalar (joint num state)
open APFPaper6.TurnRule3 (Num4)

theorem launchEq (j : Joint2) :
    launch j = initial (joint (8,0) j) :=
  Prod.ext (Prod.ext rfl (CornerScalar.localized _ _ _ _).symm) rfl

theorem scaledOpposed (j : Joint2) (p : Source241.opposed j) :
    Source241.opposed (joint (8,0) j) := by
  simp [Source241.opposed,joint,num,TwoWays.cmul,p.1,p.2]

theorem literal (j : Joint2) (p : Source241.opposed j) :
    written (launch j) = state (8*j.1.y,8*j.1.z) (flatWrite named83) := by
  rw [launchEq,Source241.rescale _ (scaledOpposed j p)]
  simp [joint,num,TwoWays.cmul]

theorem fromPacket (m : Memory) (i : Bool) :
    written (launch (packetAt (gainFor m i) i)) =
      state (multiplier m i) (flatWrite named83) := by
  have nz : gainFor m i ≠ (0,0) := by
    unfold gainFor
    exact Contact249.nonzero _
  rw [literal _ (good _ _ nz).1]
  obtain ⟨a,b⟩ := coefficients m
  cases i
  · rw [b]
    rfl
  · rw [a]
    simp [multiplier,heading]

theorem nonzeroMultiplier (m : Memory) (i : Bool) : multiplier m i ≠ (0,0) := by
  unfold multiplier heading
  generalize headRead (entrance m true) = d
  rcases d with ⟨x,y⟩
  cases i <;> cases x <;> cases y <;> decide

end Seeker.Write259
