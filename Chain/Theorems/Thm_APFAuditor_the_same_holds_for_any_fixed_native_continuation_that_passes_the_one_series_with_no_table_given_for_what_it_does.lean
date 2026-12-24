/-
name: APFAuditor_the_same_holds_for_any_fixed_native_continuation_that_passes_the_one_series_with_no_table_given_for_what_it_does
title: The same holds for any fixed native continuation that passes the one series, with no table given for what it does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. recoverMap, track: a word used again and again on one grid acts by some table on the settings, read off its paid futures.
 2. arbitraryWord: if it passes the series, that table passes the test, and all of it is seen on the one run.
 3. allPresentations: two paid histories followed by it have the same paid futures exactly when their products agree.
note: The word is any, and the grid is as it was at each cut. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AnyFixedNativeContinuationUsedAgainAndAgainAndTheTableReadOffIt
import Theorems.Thm_APFAuditor_on_both_original_launches_a_receiver_that_passes_the_one_series_has_the_classes_of_the_product_one_shared_turn_and_one_reading_of_sums
import Definitions.Def_APFAuditor_WhatPassingTheOneSeriesGivesForTheJoint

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

open Inside335

theorem recoverMap (C : NNReal) (hr : Respects C) (x s : Room) (u : Offer) :
    ∃ F : Receiver, ∀ a d, partialGraph C hr x s u a d → F a = d := by
  classical
  have e (a : Pattern) : ∃ z, ∀ d, partialGraph C hr x s u a d → z = d := by
    by_cases q : ∃ z, partialGraph C hr x s u a z
    · obtain ⟨z,v,t,y,p,g,r,d,_,i⟩ := q
      refine ⟨z,?_⟩
      rintro l ⟨v',t',y',p',g',r',d',_,i'⟩
      have h := (Held320.samePattern p p' (g.trans g'.symm) (r.trans r'.symm)).2.1
      exact i.symm.trans ((Held320.recoverPattern d d' (common_suffix h u)).trans i')
    · exact ⟨rest,fun d h => (q ⟨d,h⟩).elim⟩
  exact ⟨fun a => (e a).choose,fun a => (e a).choose_spec⟩

theorem everyPrefix (u w : Offer) (n : ℕ) : starts (path u w n) (path u w 16) := by
  let step := fun (v : Offer) (m : Signs) => (Feed335.setup false m v).append u
  have tail (ms : List Signs) (v : Offer) : starts v (ms.foldl step v) := by
    induction ms generalizing v with
    | nil => exact Inside335.refl _
    | cons m ms ih =>
      exact Inside335.trans (Inside335.trans (beginSetup false m v) (more _ _)) (ih _)
  have e := tail (tape.drop n) (path u w n)
  unfold path at e
  rw [← List.foldl_append,List.take_append_drop] at e
  exact e

variable {F : Receiver} {u : Offer}

theorem track (p : paid C hr x w s) (r : patternOf s = rest)
    (h : accepts C hr x w s u)
    (g : ∀ a d, partialGraph C hr x s u a d → F a = d)
    (n : ℕ) (hn : n ≤ 16) :
    ∃ t, paid C hr x (path u w n) t ∧ t.1 = s.1 ∧ patternOf t = cut F n := by
  induction n with
  | zero =>
    obtain ⟨t,j,i⟩ := h.1 0 hn
    exact ⟨t,j,i,(g _ _ ⟨w,s,t,p,rfl,r,j,i,rfl⟩).symm⟩
  | succ n ih =>
    obtain ⟨y,d,i,e⟩ := ih (by omega)
    obtain ⟨t,j,l⟩ := h.1 (n+1) hn
    have split : ∃ m, tape.take (n+1) = tape.take n ++ [m] := by
      have kn : n < tape.length := by change n < 16; omega
      exact ⟨tape[n],List.take_succ_eq_append_getElem kn⟩
    obtain ⟨m,o⟩ := split
    obtain ⟨a,b,c⟩ := prepareAgain d m
    refine ⟨t,j,l,?_⟩
    unfold path at j
    rw [o,List.foldl_append,List.foldl_cons,List.foldl_nil] at j
    rw [cut,traceAt,o,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (g _ _ ⟨_,_,t,a,b.trans i,c.trans (congrArg (offerAt m) e),j,l,rfl⟩).symm

theorem arbitraryWord (p : paid C hr x w s) (r : patternOf s = rest)
    (h : accepts C hr x w s u) :
    ∃ F : Receiver, passes F ∧
      (∀ a, seenHere C hr x s w u a (F a)) ∧
      (∀ a d, partialGraph C hr x s u a d → F a = d) := by
  obtain ⟨F,g⟩ := recoverMap C hr x s u
  have pass : clocked F := by
    constructor
    · intro n hn
      obtain ⟨_,a,_,i⟩ := track p r h g (n+4) (by omega)
      obtain ⟨_,d,_,j⟩ := track p r h g n (by omega)
      exact i.symm.trans ((Held320.recoverPattern a d (h.2.1 n hn)).trans j)
    · obtain ⟨_,a,l,i⟩ := track p r h g 2 (by decide)
      obtain ⟨_,d,k,j⟩ := track p r h g 0 (by decide)
      exact fun e => h.2.2 (Held320.samePattern a d (l.trans k.symm) (i.trans (e.trans j.symm))).2.1
  refine ⟨F,(sixteen pass).1,?_,g⟩
  intro a
  obtain ⟨n,m,e,j⟩ := location pass a
  have hn : n < 16 := by
    by_contra! v
    have t : tape.length ≤ n := v
    rw [List.take_of_length_le (show tape.length ≤ n+1 by omega),List.take_of_length_le t] at e
    have ne := congrArg List.length e
    simp at ne
  obtain ⟨z,d,k,i⟩ := track p r h g n (by omega)
  obtain ⟨y,b,o⟩ := h.1 (n+1) hn
  have pref := everyPrefix u w (n+1)
  unfold path at pref b
  rw [e,List.foldl_append,List.foldl_cons,List.foldl_nil] at pref b
  obtain ⟨l,t,q⟩ := prepareAgain d m
  have hj := q.trans ((congrArg (offerAt m) i).trans j)
  exact ⟨_,_,y,pref,l,t.trans k,hj,b,o,(g _ _ ⟨_,_,y,l,t.trans k,hj,b,o,rfl⟩).symm⟩

/-- No grid condition or output-table hypothesis is imposed on the two
    separately presented repetitions beyond the common input grid. -/
theorem allPresentations (p : paid C hr x w s) (r : patternOf s = rest)
    (h : accepts C hr x w s u) {v₁ v₂ : Offer} {t₁ t₂ : Room}
    (a : paid C hr x v₁ t₁) (b : paid C hr x v₂ t₂)
    (i : t₁.1 = s.1) (j : t₂.1 = s.1) :
    remaining C x (v₁.append u) = remaining C x (v₂.append u) ↔
      productReading (array (patternOf t₁)) = productReading (array (patternOf t₂)) := by
  obtain ⟨F,k,hit,_⟩ := arbitraryWord p r h
  obtain ⟨_,_,_,_,d,l,o,g,t,q⟩ := hit (patternOf t₁)
  obtain ⟨_,_,_,_,d',l',o',g',t',q'⟩ := hit (patternOf t₂)
  have e := common_suffix (Held320.samePattern a d (i.trans l.symm) o.symm).2.1 u
  have e' := common_suffix (Held320.samePattern b d' (j.trans l'.symm) o'.symm).2.1 u
  rw [e,e',← classes k]
  exact ⟨fun z => q.symm.trans ((Held320.recoverPattern g g' z).trans q'),fun z =>
    (Held320.samePattern g g' (t.trans t'.symm) (q.trans (z.trans q'.symm))).2.1⟩

end Seeker.Audit236
