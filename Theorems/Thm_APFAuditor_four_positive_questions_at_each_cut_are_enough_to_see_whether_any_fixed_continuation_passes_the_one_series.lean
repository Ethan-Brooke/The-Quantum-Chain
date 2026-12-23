/-
name: APFAuditor_four_positive_questions_at_each_cut_are_enough_to_see_whether_any_fixed_continuation_passes_the_one_series
title: Four positive questions at each cut are enough to see whether any fixed continuation passes the one series
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. enough: over one grid, four questions that are allowed or not fix all paid futures.
 2. finiteIff, supplied, finiteTransfer: so the series can be judged by those four at each cut, and what follows is the same.
 3. bothCases, onOriginal: two receivers pass and the mirrored one fails, on both named launches.
note: A question that is refused leaves no record. No watcher and no transcript is supposed. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_FourPositiveQuestionsAtACutAndTheOneSeriesJudgedByThem
import Theorems.Thm_APFAuditor_the_same_holds_for_any_fixed_native_continuation_that_passes_the_one_series_with_no_table_given_for_what_it_does
import Definitions.Def_APFAuditor_AnyFixedNativeContinuationUsedAgainAndAgainAndTheTableReadOffIt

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

open Seeker.Void318

theorem enough (p : paid C hr x w s) (q : paid C hr x v t) (g : s.1 = t.1) :
    fourBits C x w v ↔ remaining C x w = remaining C x v := by
  constructor
  · rintro ⟨a,b,c,d⟩
    have h (j : Fin 18) (e : lit C x w j ↔ lit C x v j) :
        value (s.2.2 j) = value (t.2.2 j) := by
      exact Bool.eq_iff_iff.mpr ((atCut p.1 p.2.1 (by rw [p.2.2.2.1]) j).1.symm.trans
        (e.trans (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) j).1))
    have r : patternOf s = patternOf t :=
      Prod.ext (Prod.ext (h 4 a) (h 8 b)) (Prod.ext (h 13 c) (h 17 d))
    exact (Held320.samePattern p q g r).2.1
  · intro e
    simp only [fourBits,lit,e,iff_self,and_self]

theorem finiteIff (C : NNReal) (hr : Respects C) (x : Room) (w : Offer)
    (s : Room) (u : Offer) :
    fourProbeTest C hr x w s u ↔ accepts C hr x w s u := by
  have pair (d : ∀ n : ℕ, n ≤ 16 → ∃ t, paid C hr x (path u w n) t ∧ t.1 = s.1)
      (i j : ℕ) (a : i ≤ 16) (b : j ≤ 16) :
      fourBits C x (path u w i) (path u w j) ↔
      remaining C x (path u w i) = remaining C x (path u w j) := by
    obtain ⟨_,t,g⟩ := d i a
    obtain ⟨_,y,k⟩ := d j b
    exact enough t y (g.trans k.symm)
  constructor
  · rintro ⟨d,k,t⟩
    exact ⟨d,fun n hn => (pair d _ _ (by omega) (by omega)).mp (k n hn),
      fun e => t ((pair d 2 0 (by decide) (by decide)).mpr e)⟩
  · rintro ⟨d,k,t⟩
    exact ⟨d,fun n hn => (pair d _ _ (by omega) (by omega)).mpr (k n hn),
      fun e => t ((pair d 2 0 (by decide) (by decide)).mp e)⟩

theorem supplied (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (F : Receiver) :
    fourProbeTest C hr x w s (physical F) ↔ oneRun C x w F := by
  rw [finiteIff]
  constructor
  · exact fun e => e.2
  · intro k
    refine ⟨fun n _ => ?_,k⟩
    obtain ⟨e,g,_⟩ := actual p f b F rest (tape.take n)
    exact ⟨_,e,g⟩

theorem finiteTransfer (p : paid C hr x w s) (r : patternOf s = rest)
    {u : Offer} (k : fourProbeTest C hr x w s u) :
    (∃ F : Receiver, (∀ a, seenHere C hr x s w u a (F a)) ∧
      (∀ a d, partialGraph C hr x s u a d → F a = d) ∧
      (∃ r, anchored F r ∧
        ∃! R : JointM →+ GaussianInt, ∀ a, R (array a) = decode (r (F a))) ∧
      Loss318.exactOn Numbers328.numeric true ∧
      ∀ X, Numbers328.numeric (knockFirst X) = Numbers328.numeric (knockSecond X) ∧
        Numbers328.numeric (knockFirst (knockSecond X)) = -Numbers328.numeric X) ∧
    ∀ {v₁ v₂ : Offer} {t₁ t₂ : Room}, paid C hr x v₁ t₁ → paid C hr x v₂ t₂ →
      t₁.1 = s.1 → t₂.1 = s.1 →
      (remaining C x (v₁.append u) = remaining C x (v₂.append u) ↔
        productReading (array (patternOf t₁)) = productReading (array (patternOf t₂))) := by
  have h := (finiteIff C hr x w s u).mp k
  obtain ⟨F,g,a,d⟩ := arbitraryWord p r h
  obtain ⟨z,j⟩ := anchorExists g
  obtain ⟨m,l,t⟩ := allHeld g j
  exact ⟨⟨F,a,d,⟨z,j,m⟩,l,t⟩,fun a b i t => allPresentations p r h a b i t⟩

theorem bothCases (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base) :
    fourProbeTest C hr x w s (physical direct) ∧
    fourProbeTest C hr x w s (physical splitWire) ∧
    ¬ fourProbeTest C hr x w s (physical opposite) ∧
    paid C hr x (path (physical opposite) w 16) (endRoom opposite s rest tape) := by
  obtain ⟨a,d,e,_⟩ := contrast p f b
  exact ⟨(supplied p f b _).mpr a,(supplied p f b _).mpr d,
    fun h => e ((supplied p f b _).mp h),(actual p f b opposite rest tape).1⟩

theorem onOriginal (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      finding C hr x w s ∧
      fourProbeTest C hr x w s (physical direct) ∧
      fourProbeTest C hr x w s (physical splitWire) ∧
      ¬ fourProbeTest C hr x w s (physical opposite) ∧
      paid C hr x (path (physical opposite) w 16) (endRoom opposite s rest tape) := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,k⟩ := Audit236.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,k,bothCases p l r⟩

end Seeker.Audit236
