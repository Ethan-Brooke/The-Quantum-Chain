/-
name: APFAuditor_on_the_original_service_the_test_of_four_uses_is_met_by_paid_futures_exactly_when_the_receivers_table_meets_it
title: On the original service the test of four uses is met by paid futures exactly when the receiver's table meets it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. move, actual: every series of uses runs from the paid cut, over one grid, and ends at the settings the table gives.
 2. profiles: two series have the same paid futures exactly when they end at the same settings.
 3. testIff, paidClasses: so the test can be put wholly in paid futures, and passing it gives the classes of the product.
note: The original keys and the whole price are kept. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_ASeriesOfPaidUsesOfAReceiverOnTheOriginalServiceAndTheTestInPaidFutures
import Theorems.Thm_APFAuditor_a_receiver_that_comes_back_after_four_uses_with_any_knock_first_and_not_after_two_tells_two_pairs_apart_exactly_when_their_products_differ
import Definitions.Def_APFAuditor_AReceiverOfTwoRingsUsedAgainWithAKnockBeforeEachUseAndTheTestOfFourUses

set_option autoImplicit false

namespace Seeker.Audit236

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)

open APFOne.OccupiedFlight (charge charge_append)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Price086 (bill86)

variable {y : Room}

open Whole335 Cycle326 Contact326

open Actual335

theorem move (p : paid C hr x w s) (F : Receiver) (m : Signs) :
    paid C hr x (advance F w m) (reached F s m) ∧ (reached F s m).1 = s.1 ∧
    patternOf (reached F s m) = nextAt F m (patternOf s) := by
  obtain ⟨d,g,e⟩ := Feed335.turns p (Six335.count m)
  obtain ⟨a,j,h⟩ := Run326.alone d (Six335.extra m)
  have one : signAt (moved (Six335.count m) s) 0 =
      spin^[Six335.count m] (signAt s 0) := congrArg Prod.fst e
  have two : signAt (moved (Six335.count m) s) 1 = signAt s 1 := congrArg Prod.snd e
  rw [one,two] at h
  obtain ⟨r,t,k⟩ := Wire336.run a F
  exact ⟨r,t.trans (j.trans g),k.trans (congrArg F h)⟩

theorem actual (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (F : Receiver) (a : Pattern) (ms : List Signs) :
    paid C hr x (series F w a ms) (endRoom F s a ms) ∧
    (endRoom F s a ms).1 = s.1 ∧ patternOf (endRoom F s a ms) = traceAt F a ms := by
  obtain ⟨e,h,r⟩ := Actual335.load p f b a
  obtain ⟨d,g,j⟩ := Wire336.run e F
  rw [r] at j
  have run (v : Offer) (t : Room) (z : Pattern) (k : paid C hr x v t)
      (l : t.1 = s.1) (u : patternOf t = z) :
      paid C hr x (ms.foldl (advance F) v) (ms.foldl (reached F) t) ∧
      (ms.foldl (reached F) t).1 = s.1 ∧
      patternOf (ms.foldl (reached F) t) = ms.foldl (fun q m => nextAt F m q) z := by
    induction ms generalizing v t z with
    | nil => exact ⟨k,l,u⟩
    | cons m ms ih =>
      obtain ⟨r₁,r₂,r₃⟩ := move k F m
      exact ih _ _ _ r₁ (r₂.trans l) (r₃.trans (congrArg (nextAt F m) u))
  exact run _ _ _ d (g.trans h) j

theorem profiles (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (F : Receiver) (a d : Pattern) (ms ns : List Signs) :
    remaining C x (series F w a ms) = remaining C x (series F w d ns) ↔
      traceAt F a ms = traceAt F d ns := by
  obtain ⟨m,h,r⟩ := actual p f b F a ms
  obtain ⟨j,g,t⟩ := actual p f b F d ns
  refine ⟨fun e => r.symm.trans ((Held320.recoverPattern m j e).trans t),fun e => ?_⟩
  exact (Held320.samePattern m j (h.trans g.symm) (r.trans (e.trans t.symm))).2.1

theorem testIff (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (F : Receiver) : test C x w F ↔ passes F := by
  constructor
  · rintro ⟨u,a,e⟩
    exact ⟨fun r m => (profiles p f b F r r [m,base,base,base] []).mp (u r m),
      a,fun i => e ((profiles p f b F a a [base,base] []).mpr i)⟩
  · rintro ⟨u,a,e⟩
    exact ⟨fun r m => (profiles p f b F r r [m,base,base,base] []).mpr (u r m),
      a,fun i => e ((profiles p f b F a a [base,base] []).mp i)⟩

theorem paidClasses (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (F : Receiver) (h : test C x w F) (a d : Pattern) :
    remaining C x (delivery F w a) = remaining C x (delivery F w d) ↔
      productReading (array a) = productReading (array d) :=
  (profiles p f b F a d [] []).trans (classes ((testIff p f b F).mp h) a d)

end Seeker.Audit236
