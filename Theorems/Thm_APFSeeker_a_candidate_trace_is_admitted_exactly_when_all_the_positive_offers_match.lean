/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_a_candidate_trace_is_admitted_exactly_when_all_the_positive_offers_match
title: A candidate trace is admitted exactly when all the positive offers match
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: A candidate trace is admitted exactly when all the positive offers match. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_positive_read_of_the_drawn_output_restores_the_entire_served_profile
import Theorems.Thm_APFSeeker_the_original_word_pays_for_each_choice_and_the_common_flight
import Theorems.Thm_APFSeeker_the_relative_bits_determine_exactly_the_sequence_of_single_knocks_from_a_known_start

set_option autoImplicit false

namespace Seeker.Track294

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem earlier (u : LocalWord) (h : ready C b (w.append u)) : ready C b w := by
  obtain ⟨⟨z,e⟩,fit⟩ := h
  obtain ⟨t,l,_⟩ := (executes_append step w u _ z).mp e
  refine ⟨⟨t,l⟩,?_⟩
  change calibration gTwo (charge w) ≤ cap C gTwo
  change calibration gTwo (charge (w.append u)) ≤ cap C gTwo at fit
  rw [charge_append] at fit
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_union_left))) fit

theorem prefixPaid (m : ℕ) (ps : List (Bool × Bool))
    (h : ready C b (play m w ps)) : ready C b w := by
  induction ps generalizing w with
  | nil => exact h
  | cons p ps ih =>
    rw [play] at h
    have d := ih h
    unfold checked ask move at d
    exact earlier _ (earlier _ (earlier _ (earlier _ (earlier _ d))))

theorem completeTrace (h : served C hr b w s a) (m : ℕ) (ps : List (Bool × Bool)) :
    (ready C b (play m w ps) ↔ ps.map Prod.snd = report a (ps.map Prod.fst)) ∧
    (ps.map Prod.snd = report a (ps.map Prod.fst) →
      served C hr b (play m w ps) (endAt m s (ps.map Prod.fst)) (advanceBy a (ps.map Prod.fst))) := by
  induction ps generalizing w s a with
  | nil => exact ⟨iff_of_true h.1.2.1 rfl,fun _ => h⟩
  | cons p ps ih =>
    have d := movePaid h m p.1
    have e := probe d p.2
    simp only [play,List.map_cons,report,advanceBy,endAt,List.cons.injEq]
    have give (g : p.2 = bit (turn a p.1)) := ih (e.2 g).1
    refine ⟨⟨fun ok => ?_,fun f => (give f.1).1.mpr f.2⟩,fun f => (give f.1).2 f.2⟩
    have g := e.1.mp (prefixPaid m ps ok)
    exact ⟨g,(give g).1.mp ok⟩

end Seeker.Track294
