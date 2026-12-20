/-
APF Foundation Ledger — private research, Seeker 246
name: APFSeeker_no_native_offer_or_common_mark_decoder_supplies_the_missing_row_sum_bit
title: Both entrance states agree on every paid offer and every shared successful word leaves identical literal mark memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33 Q4C, K4 row 2272, Seeker 231 and 245, records 196, 198 and 214.
statement: Both entrance states agree on every paid offer and every shared successful word leaves identical literal mark memory. Original world supplied. Comparisons on the declared cuts only.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_way_row_sum_does_not_descend_even_after_the_scale_is_forgotten

set_option autoImplicit false

namespace Seeker.Read246

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFMark.Inside (signZ)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord)
open APFSib.JointSheets
open Seeker.Sheet222 (joint)
open Seeker.Test231 (twice testWord checked finish nextCut lastCut)
open Seeker.Homes223 (toJ toN)

theorem sameOffers (C : NNReal) (m : Memory) :
    InClass C gTwo (source m (factors false false)) =
    InClass C gTwo (source m (factors true true)) := by
  have e := Source242.liftBack 0 (Fork240.cross true true)
  rw [Source242.reverseBoth] at e
  have fst := congrArg (fun s : Room => s.1) e
  have grid : Source242.partner (0-3) (source m (factors true true)) =
      source m (factors false false) := Prod.ext fst rfl
  rw [← grid]
  funext w
  exact propext (and_congr_left fun _ => Source242.everyWord _ w.2 _)

theorem noOffer (C : NNReal) (m : Memory) :
    ¬ ∃ P : Pr gTwo → Prop, ∀ i : Bool,
      (∃ v, P v ∧ InClass C gTwo (source m (factors i i)) v) ↔ answer (factors i i) := by
  rintro ⟨P,h⟩
  have k := (h true).mpr ((answerIff true).mpr rfl)
  rw [← sameOffers C m] at k
  exact Bool.false_ne_true ((answerIff false).mp ((h false).mp k))

theorem noShared (m : Memory) (w : W) (x y : Room)
    (l : Executes step w (source m (factors false false)) x)
    (r : Executes step w (source m (factors true true)) y) :
    x.2 = y.2 ∧ ¬ ∃ read : Memory → Prop,
      (read x.2 ↔ answer (factors false false)) ∧
      (read y.2 ↔ answer (factors true true)) := by
  have k := (First224.separate w l r).1 rfl
  refine ⟨k,?_⟩
  rintro ⟨read,a,b⟩
  rw [k] at a
  exact Bool.false_ne_true ((answerIff false).mp (a.mp (b.mpr ((answerIff true).mpr rfl))))

end Seeker.Read246
