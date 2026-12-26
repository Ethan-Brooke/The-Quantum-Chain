/-
name: APFBuilder_Without_the_mark_on_the_ring_that_no_hop_touches_a_run_of_hops_and_its_way_back_are_one_form_and_with_it_one_hop_forward_and_one_hop_back_are_two_places
title: Without the mark on the ring that no hop touches a run of hops and its way back are one form and with it one hop forward and one hop back are two places
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Chapter 10 of the book, on any number of axes, for every run of hops. One form is what row 5672 calls OneFormed. The way back is the same run with each hop the other way, in the same order. With the mark, what is said is of one hop forward and one hop back on one axis.
 Proved here: opposite_numbers_are_one_form, number_of_forms_at_rest, one_rings_mark, famNum_append, opposite_ways_opposite_numbers, steps_back, without_the_ring_no_hop_touches_a_run_and_its_way_back_are_one_form, without_the_ring_no_hop_touches_a_hop_and_its_way_back_are_one_form, with_the_ring_they_are_two_places, the_ring_no_hop_touches_reads_two.
note: Passed by Auditor 348 (25 December 2026) as research, by comparison with draft 0.41 of the book, before this landing. Her limits: one form is the comparison of row 5672, for the questions it allows. The count of the run the other way is the count turned over. With the mark back the ring reads 2 for every run, but the two places are said to differ for one hop forward and one hop back only: a run whose count is nought could not be told so. The wider statement on counts is row 5673's. The reading that gives eight times the count, and the links that turn by quarters, are not here. Research under record 196: a case that fails, for the book. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheMarksARunOfHopsLeavesWithNoneOnTheRingThatNoHopTouchesAndTheRunTheOtherWay

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

variable {d : ℕ}

/-- two families whose numbers are opposite are one form -/
theorem opposite_numbers_are_one_form (hT : MarksAll T) (P P' : Fam n) (h : number P = -number P') : OneFormed T P P' := by
  have ht := they_test hT
  rw [oneFormed_iff, one_form_by_crossings hT, APFBuilder.AddedUp.one_form_exactly_when_every_question_is_paid_alike 1 one_ne_zero]
  intro x
  have h' : famNum (P.map data) = -famNum (P'.map data) := h
  have two : ∀ (v : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ), twoEnded (-v) (-v) M = twoEnded v v M := fun v M => by simp [twoEnded, mulVec_neg, dotProduct_neg]
  rw [APFBuilder.AddedUp.paidAt_eq 1 _ ht, APFBuilder.AddedUp.paidAt_eq 1 _ ht, endsAfter_num, endsAfter_num, h', mulVec_neg, two, two]

theorem number_of_forms_at_rest (l : List (Outs n)) : number (l.map restOf) = famNum l := by
  rw [number, List.map_map]; congr 1; exact (List.map_congr_left fun o _ => data_restOf o).trans (List.map_id _)

/-- what one ring's mark comes to: 2 at that ring, or -2 turned over -/
theorem one_rings_mark (k : Fin n) (s : Bool) : famNum (onOneRing k s) = Pi.single k (if s then -2 else 2) := by
  funext q
  simp only [famNum, onOneRing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, phases]
  by_cases h : q = k
  · subst h; cases s <;> simp [ph] <;> norm_num
  · simp [ph, h]

theorem famNum_append (l l' : List (Outs n)) : famNum (l ++ l') = famNum l + famNum l' := by simp [famNum]

/-- without the ring that no hop touches, a run of hops and the same run each hop the other way have opposite numbers -/
theorem opposite_ways_opposite_numbers (w : List (Fin d × Bool)) : famNum (marksOfBare w) = -famNum (marksOfBare (back w)) := by
  induction w with
  | nil => simp [marksOfBare, back, famNum]
  | cons h w ih =>
    have a : marksOfBare (h :: w) = markOf h ++ marksOfBare w := rfl
    have b : marksOfBare (back (h :: w)) = markOf (h.1, !h.2) ++ marksOfBare (back w) := rfl
    rw [a, b, famNum_append, famNum_append, ih, neg_add, markOf, markOf, one_rings_mark, one_rings_mark, ← Pi.single_neg]
    congr 2
    cases h.2 <;> simp

theorem steps_back (w : List (Fin d × Bool)) : steps (back w) = -steps w := by
  induction w with
  | nil => simp [back, steps]
  | cons h w ih =>
    show (if (!h.2) = true then Pi.single h.1 1 else -Pi.single h.1 1) + steps (back w) = -((if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + steps w)
    rw [ih, neg_add]; congr 1; cases h.2 <;> simp

/-- **without the ring that no hop touches, a run of hops and the same run the other way are one form,** though they go opposite ways -/
theorem without_the_ring_no_hop_touches_a_run_and_its_way_back_are_one_form (T : Outs (d + 1) → DataRun (d + 1)) (hT : MarksAll T) (w : List (Fin d × Bool)) :
    OneFormed T ((marksOfBare w).map restOf) ((marksOfBare (back w)).map restOf) ∧ steps (back w) = -steps w :=
  ⟨opposite_numbers_are_one_form hT _ _ (by rw [number_of_forms_at_rest, number_of_forms_at_rest, opposite_ways_opposite_numbers]), steps_back w⟩

/-- so for one hop: forward and back are one form, and their counts differ -/
theorem without_the_ring_no_hop_touches_a_hop_and_its_way_back_are_one_form (T : Outs (d + 1) → DataRun (d + 1)) (hT : MarksAll T) (k : Fin d) :
    OneFormed T ((marksOfBare [(k, true)]).map restOf) ((marksOfBare [(k, false)]).map restOf) ∧ steps [(k, true)] ≠ steps [(k, false)] := by
  obtain ⟨a, b⟩ := without_the_ring_no_hop_touches_a_run_and_its_way_back_are_one_form T hT [(k, true)]
  refine ⟨a, fun h => ?_⟩
  have := congrFun h k
  simp [steps] at this

/-- with it, they are two forms: a hop forward and a hop back reach two places -/
theorem with_the_ring_they_are_two_places (T : Outs (d + 1) → DataRun (d + 1)) (hT : MarksAll T) (k : Fin d) : place T [(k, true)] ≠ place T [(k, false)] := by
  obtain ⟨_, E, _, _, e, _⟩ := r04_the_places_are_the_grid T hT (fun _ => True) trivial (fun _ _ _ => trivial)
  intro h
  have s : steps [(k, true)] = steps [(k, false)] := by rw [← e _ trivial, ← e _ trivial]; congr 1; exact Subtype.ext h
  exact (without_the_ring_no_hop_touches_a_hop_and_its_way_back_are_one_form T hT k).2 s

/-- with it, the ring that no hop touches reads 2, whatever the run of hops -/
theorem the_ring_no_hop_touches_reads_two (w : List (Fin d × Bool)) : famNum (APFBuilder.Derived661.marksOf w) 0 = 2 := by
  have z : famNum (w.flatMap markOf) 0 = 0 := by
    induction w with
    | nil => simp [famNum]
    | cons h w ih => rw [List.flatMap_cons, famNum_append, Pi.add_apply, ih, markOf, one_rings_mark, Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm, add_zero]
  rw [APFBuilder.Derived661.marksOf, famNum_append, Pi.add_apply, z, one_rings_mark]; simp

end APFSib.Lines
