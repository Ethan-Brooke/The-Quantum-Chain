/-
name: APFVoid_The_farthest_answer_that_is_paid_for_on_each_way_gives_the_number_of_rows_and_the_signed_total_which_adds_turns_over_with_its_signs_and_takes_every_whole_number
title: The farthest answer that is paid for on each way gives the number of rows and the signed total, which adds, turns over with its signs, and takes every whole number
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. last, decoded, complete: read off the allowed questions alone.
 2. adds, opposite, everyInteger: the reading.
 3. slots: an opposite pair may be put for two empty seats, and its row may not be struck out.
note: By Void 038 the reading of two such families is the two totals added, which is no joint reading of them. It is of one prepared family. It gives neither of the two family laws that P10 asks. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheQuestionsAllowedAtTheEndAndWhatIsReadOfThem
import Theorems.Thm_APFVoid_A_reference_flown_on_the_first_way_beside_the_signal_keeps_the_number_of_rows_and_lists_agree_in_every_paid_future_exactly_when_both_their_width_and_their_total_agree
import Definitions.Def_APFVoid_TheReferenceAndTheSignalOnTheTwoWays

set_option autoImplicit false

noncomputable section

namespace Astra.RailReading096

open APFPaper1.Continuation APFOne

open FamilyFlight096 (Plan)

open FamilyRule096 (total)

open RailReference096 (withReference signal reference)

open EmissionMultiplicity (source)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

theorem last (C : NNReal) (ok : 4≤cap C gTwo) (l : Plan) (way : Bool) :
    IsGreatest (answers C l way) (if way then reference l else signal l) := by
  have ask (n : ℕ) : n ∈ answers C l way ↔
      ∃ s, runs (probe way (diagonal (if way then (n:ℤ) else -(n:ℤ))) s)
      (TwoRouteCounts096.room (reference l) (signal l)) := by
    simp only [answers,Set.mem_ofPred_eq]
    apply exists_congr
    intro s
    rw [RailReference096.tests,TwoRouteCounts096.probePaid,
        (RailReference096.counts l).1,(RailReference096.counts l).2,and_iff_left ok]
  constructor
  · rw [ask]
    exact TwoRouteCounts096.visible way (reference l) (signal l)
  · intro n h
    obtain ⟨s,runs⟩ := (ask n).mp h
    by_contra! more
    exact TwoRouteCounts096.past way (reference l) (signal l) n more s runs

theorem decoded (C : NNReal) (ok : 4≤cap C gTwo) (l : Plan) :
    read (answers C l)=total l ∧ rows (answers C l)=l.length := by
  have a := (last C ok l true).csSup_eq
  have b := (last C ok l false).csSup_eq
  change sSup (answers C l true)=reference l at a
  change sSup (answers C l false)=signal l at b
  rw [read,rows,a,b]
  change ((signal l:ℤ)-(reference l:ℤ))/2=total l ∧ (reference l-2)/4=l.length
  rw [RailReference096.readout,reference]
  constructor <;> omega

theorem complete (C : NNReal) (ok : 4≤cap C gTwo) (l r : Plan) :
    answers C l=answers C r ↔ RailReference096.same C l r := by
  constructor
  · intro eq
    rw [RailReference096.classified C ok]
    have h := decoded C ok l
    rw [eq] at h
    exact ⟨h.2.symm.trans (decoded C ok r).2,h.1.symm.trans (decoded C ok r).1⟩
  · intro same
    funext way
    ext n
    simp only [answers,Set.mem_ofPred_eq]
    exact exists_congr fun s => same _

theorem adds (C : NNReal) (ok : 4≤cap C gTwo) (l r : Plan) :
    read (answers C (l++r))=read (answers C l)+read (answers C r) := by
  rw [(decoded C ok _).1,(decoded C ok _).1,(decoded C ok _).1]
  simp [total]

theorem opposite (C : NNReal) (ok : 4≤cap C gTwo) (l : Plan) :
    read (answers C (FamilyRule096.turned l)) = -read (answers C l) := by
  rw [(decoded C ok _).1,(decoded C ok _).1,FamilyRule096.turns]

theorem everyInteger (C : NNReal) (ok : 4≤cap C gTwo) (z : ℤ) :
    ∃ l : Plan, read (answers C l)=z := by
  refine ⟨List.replicate z.toNat (2,1) ++ List.replicate (-z).toNat (0,1),?_⟩
  rw [(decoded C ok _).1]
  simp [total,UnitSeats096.val]
  omega

theorem slots (C : NNReal) (ok : 4≤cap C gTwo) (l r : Plan) :
    RailReference096.same C (l++[(0,2)]++r) (l++[(1,1)]++r) ∧
    read (answers C (l++[(0,2)]++r))=read (answers C (l++r)) ∧
    ¬RailReference096.same C (l++[(0,2)]++r) (l++r) := by
  rw [RailReference096.classified C ok,RailReference096.classified C ok,
      (decoded C ok _).1,(decoded C ok _).1]
  simp [total,UnitSeats096.val]

end Astra.RailReading096
