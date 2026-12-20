/-
APF Foundation Ledger — private research, Seeker 259
name: APFSeeker_one_timing_reverses_the_entire_written_field_but_keeps_both_raw_memories
title: The whole written field changes sign and the book and all raw marks agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, Source241, Arrival255, Start256 and Gate258.
statement: The whole written field changes sign and the book and all raw marks agree. Original supplied world. Comparison through the original writer, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_focused_room_serves_and_writes_the_calculated_field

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

open APFPaper6.TwoWaysGrid (JField)
open Seeker.Fork240 (seed raw live served)

theorem base (n : ℤ × ℤ) :
    (CornerScalar.state n (flatWrite named83)).1.2 =
      seed (4*n.2) (-4*n.1) (-4*n.2) (4*n.1) := by
  change CornerScalar.field n (flatWrite named83).1.2 = _
  have h : (flatWrite named83).1.2 = live := served named83
  rw [h]
  unfold live seed
  rw [← CornerScalar.localized]
  apply congrArg (APFPaper6.TwoWaysGrid.onlyAtJ site site)
  apply Prod.ext <;> apply TurnRule3.Num4.ext <;>
    simp [raw,CornerScalar.joint,CornerScalar.num,TwoWays.cmul] <;> ring

theorem amplitude (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e : D) (i : Bool) :
    let z := output d
    let r : ℤ := if i then -32 else 32
    (record (canonical97 d e) i).1.2 = seed (r*z.1) (r*z.2) (-r*z.1) (-r*z.2) := by
  intro z r
  rw [(reached C hc hr _ i).2,base]
  have hh : heading (canonical97 d e) = output (J d) := congrArg output (shown (Fork240.factors true true) d e)
  simp only [multiplier,hh]
  rcases d with ⟨a,b⟩
  cases i <;> cases a <;> cases b <;> rfl

theorem opposite (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    record m false = CornerScalar.state (-1,0) (record m true) ∧
    (record m false).1.1 = (record m true).1.1 ∧ (record m false).2 = (record m true).2 := by
  rw [(reached C hc hr m false).2,(reached C hc hr m true).2]
  refine ⟨?_,rfl,rfl⟩
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change CornerScalar.field _ _ = CornerScalar.field _ (CornerScalar.field _ _)
      funext p q
      apply Prod.ext <;> apply TurnRule3.Num4.ext <;>
        simp [CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,multiplier] <;> ring
  · rfl

end Seeker.Write259
