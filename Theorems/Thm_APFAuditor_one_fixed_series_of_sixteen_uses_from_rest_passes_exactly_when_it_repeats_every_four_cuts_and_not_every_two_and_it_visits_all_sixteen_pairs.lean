/-
name: APFAuditor_one_fixed_series_of_sixteen_uses_from_rest_passes_exactly_when_it_repeats_every_four_cuts_and_not_every_two_and_it_visits_all_sixteen_pairs
title: One fixed series of sixteen uses from rest passes exactly when it repeats every four cuts and not every two, and it visits all sixteen pairs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fromCycle: it is enough to know the receiver on four states in a row.
 2. positions, sixteen: a series that repeats so is a receiver that passes, and all sixteen pairs are visited on the way.
 3. observed, prefixBound: in paid futures, on cuts of one word.
 4. recurs, loops: and back, for a receiver that passes and is not back after two from rest.
note: So one finite series is the whole test. That any joint must pass it is a premise. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_OneFixedSeriesOfSixteenUsesFromRestAndWhatIsAskedAtItsCuts
import Theorems.Thm_APFAuditor_the_whole_answer_can_be_split_over_two_rings_and_a_receiver_that_shows_the_right_ring_but_keeps_more_is_caught_by_its_next_use
import Definitions.Def_APFAuditor_TheRestingPairASeriesOfFourUnevenUsesAndAReceiverSplitOverTwoRings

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

variable {F : Receiver}

/-- Only the transitions on four successive states are needed.
    Truncation outside the observed cycle is just a proof device. -/
theorem fromCycle (z : Fin 4 → Pattern) (d : z 2 ≠ z 0)
    (u : ∀ i m, nextAt F m (z i) = z (i+1)) :
    passes F ∧ ∀ a, ∃ i m, offerAt m (z i) = a := by
  classical
  let G := fun a => if F a ∈ Set.range z then F a else z 0
  have hits (a : Pattern) : G a ∈ Set.range z := by
    dsimp [G]
    split
    · assumption
    · exact ⟨0,rfl⟩
  have ug (i : Fin 4) (m : Signs) : nextAt G m (z i) = z (i+1) := by
    have e : F (offerAt m (z i)) = z (i+1) := u i m
    change G _ = _
    exact (if_pos (show F (offerAt m (z i)) ∈ Set.range z from ⟨i+1,e.symm⟩)).trans e
  have passG : passes G := by
    constructor
    · intro a m
      obtain ⟨i,e⟩ := hits a
      rw [← e,tail3,ug,ug,ug,ug,show i+1+1+1+1 = i by fin_cases i <;> decide]
    · refine ⟨offerAt base (z 3),?_⟩
      change nextAt G base (nextAt G base (nextAt G base (z 3))) ≠ nextAt G base (z 3)
      rw [ug,ug,ug]
      exact d
  have visits (a : Pattern) : ∃ i m, offerAt m (z i) = a := by
    obtain ⟨b,hb⟩ := allPhases passG (spin (spin (spin (phase a))))
    obtain ⟨i,hi⟩ := hits b
    refine ⟨i,offerRange _ _ ?_⟩
    rw [hi,hb]
    generalize phase a = v
    rcases v with ⟨k,l⟩
    cases k <;> cases l <;> rfl
  have same : F = G := by
    funext a
    obtain ⟨i,m,rfl⟩ := visits a
    exact (u i m).trans (ug i m).symm
  exact ⟨same.symm ▸ passG,visits⟩

local notation "B" => Cycle326.one

local notation "T" => Cycle326.two

local notation "D" => Cycle326.three

theorem positions (h : clocked F) (i : Fin 4) (m : Signs) :
    nextAt F m (cut F i.val) = cut F (i+1 : Fin 4).val := by
  let d := 4 * Six335.count m
  have pos : tape.take (i.val+d+1) = tape.take (i.val+d) ++ [m] := by
    dsimp [d]
    rcases m with ⟨a,b⟩
    fin_cases i <;> cases a <;> cases b <;> decide
  have step : nextAt F m (cut F (i.val+d)) = cut F (i.val+d+1) := by
    simp only [cut,traceAt,pos,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have back (n : ℕ) (hn : n ≤ 4) : cut F (n+d) = cut F n := by
    have e1 := h.1 n (by omega)
    have e2 := h.1 (n+4) (by omega)
    have e3 := h.1 (n+8) (by omega)
    dsimp [d]
    rcases m with ⟨a,b⟩
    cases a <;> cases b
    · rfl
    · exact e3.trans (e2.trans e1)
    · exact e1
    · exact e2.trans e1
  rw [back _ (by omega),show i.val+d+1 = i.val+1+d by omega,back _ (by omega)] at step
  refine step.trans ?_
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact h.1 0 (by decide)

theorem sixteen (h : clocked F) :
    passes F ∧ ∀ a, ∃ i : Fin 4, ∃ m, offerAt m (cut F i.val) = a :=
  fromCycle (fun i => cut F i.val) h.2 (positions h)

theorem observed (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (F : Receiver) : oneRun C x w F ↔ clocked F := by
  unfold oneRun clocked
  dsimp only
  simp only [Ne,profiles p f b,cut]

open Inside335

theorem prefixBound (F : Receiver) (w : Offer) (n : ℕ) :
    starts (series F w rest (tape.take n)) (series F w rest tape) := by
  have extnd (ms : List Signs) (v : Offer) :
      starts v (ms.foldl (advance F) v) := by
    induction ms generalizing v with
    | nil => exact Inside335.refl _
    | cons m ms ih =>
      have e : starts v (advance F v m) :=
        Inside335.trans (beginSetup false m v) (more _ _)
      exact Inside335.trans e (ih _)
  have h := extnd (tape.drop n) (series F w rest (tape.take n))
  unfold series at *
  rw [← List.foldl_append,List.take_append_drop] at h
  exact h

theorem recurs (h : passes F) (a : Pattern) (m : Signs) :
    nextAt F m (F a) = nextAt F base (F a) := by
  have e := h.1 (offerAt m (F a)) base
  change nextAt F base (tail3 F (nextAt F m (F a))) = nextAt F m (F a) at e
  rw [h.1 a m] at e
  exact e.symm

theorem loops (h : passes F)
    (d : nextAt F base (nextAt F base (F rest)) ≠ F rest) : clocked F := by
  have walk (ms : List Signs) (a : Pattern) :
      traceAt F a ms = (nextAt F base)^[ms.length] (F a) := by
    induction ms generalizing a with
    | nil => rfl
    | cons m ms ih =>
      change traceAt F (offerAt m (F a)) ms = (nextAt F base)^[ms.length+1] (F a)
      rw [ih,Function.iterate_succ_apply]
      exact congrArg ((nextAt F base)^[ms.length]) (recurs h a m)
  refine ⟨fun n hn => ?_,d⟩
  rw [cut,cut,walk,walk,List.length_take,List.length_take,show tape.length = 16 from rfl,
      min_eq_left (by omega),min_eq_left (by omega),Function.iterate_add_apply]
  exact congrArg ((nextAt F base)^[n]) (h.1 rest base)

end Seeker.Audit236
