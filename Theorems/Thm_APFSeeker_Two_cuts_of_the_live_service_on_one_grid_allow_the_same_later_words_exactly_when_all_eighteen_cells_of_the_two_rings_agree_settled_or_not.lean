/-
name: APFSeeker_Two_cuts_of_the_live_service_on_one_grid_allow_the_same_later_words_exactly_when_all_eighteen_cells_of_the_two_rings_agree_settled_or_not
title: Two cuts of the live service on one grid allow the same later words exactly when all eighteen cells of the two rings agree, settled or not
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. probe, drawn: each cell can be asked at the whole bill of three.
 2. all_marks, whole, profile_iff: the cells and the later words.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AllTheLaterWordsOfTwoHistoriesAndThePairOfRingsAtACut
import Theorems.Thm_APFSeeker_For_a_ring_with_a_history_of_safe_crossings_and_a_waiting_input_gate_one_question_after_two_orders_tells_whether_two_opposite_starts_stay_apart_for_all_delays
import Definitions.Def_APFSeeker_OneCrossingAndOneRound

set_option autoImplicit false

namespace Balance365

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

variable {y : Room}

/-- At an active cut, settlement of either bank is unnecessary for this read. -/
theorem probe (p : Active C hr x w s) (j : Fin 18) :
    (InClass C gTwo x ⟨gTwo,w.append (cellTest90 j)⟩ ↔ value (s.2.2 j) = true) ∧
    charge (w.append (cellTest90 j)) = keys ∧
    ∀ ε, bill86 ε (w.append (cellTest90 j)) = 3 * ε := by
  have cert : charge (cellTest90 j) ⊆ keys := cellTestKeys90 j
  have combined := Finset.union_eq_left.mpr cert
  have price : charge w = keys := p.1.2.2.2.1
  have cap0 : calibration gTwo (charge w) ≤ cap C gTwo := p.1.2.1.2
  rw [price] at cap0
  have total : charge (w.append (cellTest90 j)) = keys := by rw [charge_append,price,combined]
  have small : calibration gTwo (charge (cellTest90 j)) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card cert)) cap0
  have enough : calibration gTwo (keys ∪ charge (cellTest90 j)) ≤ cap C gTwo := by
    rw [combined]
    exact cap0
  have tail := p.1.2.2.2.2.2 (cellTest90 j)
  exact ⟨tail.trans ((and_congr_right (fun _ => iff_of_true enough small)).trans
    (cellTestRuns90 C s j)),total,Seeker.Service097.priced97 _ total⟩

theorem drawn (p : Active C hr x w s) (i : Fin 2) : value (s.2.1 i) = true := by
  have e := Bool.and_eq_true _ _ |>.mp p.2
  fin_cases i
  · exact e.1
  · exact e.2

theorem all_marks (p : Active C hr x w s) (q : Active C hr y v t)
    (g : s.1 = t.1) (e : pair s = pair t) : ReturnTest.agrees s t := by
  have a : bank s.2 0 = bank t.2 0 := congrArg Prod.fst e
  have b : bank s.2 1 = bank t.2 1 := congrArg Prod.snd e
  refine ⟨g,fun i => (drawn p i).trans (drawn q i).symm,?_⟩
  intro j
  fin_cases j
  · exact congrArg Prod.fst a
  · exact congrFun (congrArg Prod.snd a) 0
  · exact congrFun (congrArg Prod.snd a) 1
  · exact congrFun (congrArg Prod.snd a) 2
  · exact congrFun (congrArg Prod.snd a) 3
  · exact congrFun (congrArg Prod.snd a) 4
  · exact congrFun (congrArg Prod.snd a) 5
  · exact congrFun (congrArg Prod.snd a) 6
  · exact congrFun (congrArg Prod.snd a) 7
  · exact congrArg Prod.fst b
  · exact congrFun (congrArg Prod.snd b) 0
  · exact congrFun (congrArg Prod.snd b) 1
  · exact congrFun (congrArg Prod.snd b) 2
  · exact congrFun (congrArg Prod.snd b) 3
  · exact congrFun (congrArg Prod.snd b) 4
  · exact congrFun (congrArg Prod.snd b) 5
  · exact congrFun (congrArg Prod.snd b) 6
  · exact congrFun (congrArg Prod.snd b) 7

theorem whole (p : Active C hr x w s) (q : Active C hr y v t)
    (e : ReturnTest.agrees s t) : Future C x w y v := by
  intro i u
  rw [p.1.2.2.2.2.2 u,q.1.2.2.2.2.2 u]
  have a := ReturnTest.agree_gives_same_profile C s t e
  have small (h : calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) :
      calibration gTwo (charge u) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)) h
  constructor
  · rintro ⟨b,f⟩
    have j : InClass C gTwo s ⟨i,u⟩ := ⟨b,small f⟩
    rw [a] at j
    exact ⟨j.1,f⟩
  · rintro ⟨b,f⟩
    have j : InClass C gTwo t ⟨i,u⟩ := ⟨b,small f⟩
    rw [← a] at j
    exact ⟨j.1,f⟩

theorem profile_iff (p : Active C hr x w s) (q : Active C hr y v t)
    (g : s.1 = t.1) : Future C x w y v ↔ pair s = pair t := by
  refine ⟨?_,fun e => whole p q (all_marks p q g e)⟩
  intro h
  have f (i : Fin 18) : value (s.2.2 i) = value (t.2.2 i) := by
    have e := (probe p i).1.symm.trans ((h _).trans (probe q i).1)
    exact Bool.eq_iff_iff.mpr e
  refine Prod.ext (Prod.ext (f 0) ?_) (Prod.ext (f 9) ?_)
  · funext j
    fin_cases j
    · exact f 1
    · exact f 2
    · exact f 3
    · exact f 4
    · exact f 5
    · exact f 6
    · exact f 7
    · exact f 8
  · funext j
    fin_cases j
    · exact f 10
    · exact f 11
    · exact f 12
    · exact f 13
    · exact f 14
    · exact f 15
    · exact f 16
    · exact f 17

end Balance365
