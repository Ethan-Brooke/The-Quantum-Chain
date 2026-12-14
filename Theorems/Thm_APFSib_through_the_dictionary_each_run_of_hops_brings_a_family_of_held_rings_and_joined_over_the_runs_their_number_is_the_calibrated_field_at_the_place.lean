/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_through_the_dictionary_each_run_of_hops_brings_a_family_of_held_rings_and_joined_over_the_runs_their_number_is_the_calibrated_field_at_the_place
title: Through the dictionary, each run of hops brings a family of held rings, and joined over the runs their number
 is the calibrated field at the place
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 19:52: "C", to this seat's tee-up of 19:50 on record 156's exit (ii) (rule
 nothing yet; this seat types the link from the field's run families to held families through packet 19's
 dictionary). Used: record 197 (packet 19's dictionary taken as the reading: a raw unit of the grid's field is one
 held ring); this packet's nineteenth file (calib, scaleNum, every place of a calibrated field holds a family of
 held rings, calibration loses nothing), eighteenth file (ringsTally, heldWay; a family's tally over joined
 families), sixteenth file (placeNum), twenty-seventh file (a map that adds acts on a sum member by member) and
 twenty-eighth files (the field after ticks from one place as a sum over runs; reach; carried); the master's
 numN_add (APFOccupant.AnyRings). Basis line: built against master 76b2c9b, BASIS 58; bears on record 156's exits,
 call 7 at the grid and A18 (the dictionary's standing); no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words.
 1. (at_a_place_the_field_after_ticks_is_the_sum_of_what_each_run_carries_there) The field after ticks from one
    place, read at a place, is the sum of what each run carries there.
 2. (scaling_adds, the_calibrated_field_at_a_place_is_the_sum_of_each_runs_calibrated_number) Scaling adds, so the
    calibrated field there is the sum of each run's calibrated number.
 3. (the_number_of_families_joined_is_the_sum_of_their_numbers) The number of families of held rings joined is the
    sum of their numbers.
 4. (through_the_dictionary_the_runs_give_a_held_family_whose_number_is_the_calibrated_field) Through the
    dictionary, each run brings a family of held rings on headings whose number is its calibrated number at the
    place; joined over the runs, they are a family of held rings whose number is the calibrated field there.
 5. (fields_of_one_calibrated_number_everywhere_run_every_fragment_alike) Two fields whose calibrated numbers agree
    at every place are one field, so with one record every fragment runs from them alike and leaves them alike.
 6. (the_cancelling_runs_bring_a_held_ring_and_one_of_the_reverse_way) Packet 28's cancelling pair, through the
    dictionary: one run brings a held ring on the second heading in one way, the other a held ring there in the
    reverse way, both marks turned over; together they are a family of two held rings whose number is nothing.
note: What it shows. The link asked by the tee-up of 19:50, item 1, as far as families of held rings on headings:
 the field's run family at a place is, through the dictionary, a family of held rings built run by run, whose
 number is the calibrated field there (4); a field's calibrated numbers fix it, so fragments see only them (5); and
 runs that cancel bring a ring and its reverse, a mark beside its reverse, which the number does not see (6). Not
 by this file: the held ends' own objects. Rows 538 and 540 speak of families of contexts (FamilyN through tallyN);
 these are families of rings, each on a heading (packet 18's object). A family of rings is a family of contexts of
 two rings only when its two headings hold rings in pairs; read per heading, each heading's rings are a family of
 contexts of one ring, where the master's ends for contexts of any number of held rings would speak. Which of the
 two the ends are to be read on is open. The choice of family per run is not unique (the number fixes a family only
 up to oriented multiplicity). Record 197's dictionary now bears on this link, so if a counted end came to rest on
 it, A18 (reading or new sentence) would reopen. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_field_after_ticks_is_the_sum_over_runs_of_hops_each_run_carries_a_number_to_the_place_its_oriented_multiplicity_reaches_and_two_runs_can_cancel
import Theorems.Thm_APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step
import Theorems.Thm_APFSib_G_prime_the_occupants_in_step_pair_holds_its_context_and_every_grid_fragment_keeps_every_place_the_number_of_a_family_of_held_rings_exactly_the_parity_of_each_heading
import Theorems.Thm_APFSib_rings_as_fields_a_held_ring_is_a_Gaussian_number_two_are_a_grid_place_a_family_is_the_field_there_by_its_oriented_multiplicity_holds_move_rings_and_the_turn_mixes_them

set_option autoImplicit false

namespace APFSib.MobiusOccupant.RunFamilies

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOccupant.AnyRings
open APFSib.MobiusOccupant.SumOverRuns APFSib.MobiusOccupant.TheFieldKeepsTheSum
open APFSib.MobiusOccupant.Calibration APFSib.MobiusOccupant.RingsAsFields APFSib.MobiusOccupant.Bridge

/-- 1. Reading a field at one place adds. So the field after ticks from one place, read at a place, is the sum of
what each run carries there. -/
theorem at_a_place_the_field_after_ticks_is_the_sum_of_what_each_run_carries_there (ks : List (Fin 3)) (c : V3)
    (q : Num4) (p : V3) :
    ticks ks (onlyAt c q) p = ((runsAlong ks).map (fun r => onlyAt (reach r c) (carried r q) p)).sum := by
  rw [from_one_place_the_field_after_ticks_is_the_sum_over_runs_of_what_each_carries_where_it_reaches]
  have h := a_map_that_adds_acts_on_a_familys_sum_as_on_each_member (fun ψ : V3 → Num4 => ψ p) (fun _ _ => rfl)
    ((runsAlong ks).map (fun r => onlyAt (reach r c) (carried r q)))
  simpa [List.map_map, Function.comp_def] using h

/-- 2. Scaling a place's number adds. -/
theorem scaling_adds (g : GaussianInt) (q q' : Num4) : scaleNum g (q + q') = scaleNum g q + scaleNum g q' := by
  rw [scaleNum_eq, scaleNum_eq, scaleNum_eq]
  apply Num4.ext <;> simp only [sum_r, sum_x, sum_y, sum_z] <;> ring

/-- 2. So the calibrated field after ticks from one place, read at a place, is the sum of each run's calibrated
number there. -/
theorem the_calibrated_field_at_a_place_is_the_sum_of_each_runs_calibrated_number (ks : List (Fin 3)) (c : V3)
    (q : Num4) (p : V3) :
    calib (ticks ks (onlyAt c q)) p =
      ((runsAlong ks).map (fun r => scaleNum onePlusI (onlyAt (reach r c) (carried r q) p))).sum := by
  show scaleNum onePlusI (ticks ks (onlyAt c q) p) = _
  rw [at_a_place_the_field_after_ticks_is_the_sum_of_what_each_run_carries_there]
  have h := a_map_that_adds_acts_on_a_familys_sum_as_on_each_member (scaleNum onePlusI) (scaling_adds onePlusI)
    ((runsAlong ks).map (fun r => onlyAt (reach r c) (carried r q) p))
  simpa [List.map_map, Function.comp_def] using h

/-- 3. The number of a family of held rings on headings adds over a list of families. -/
theorem the_number_of_families_joined_is_the_sum_of_their_numbers {α : Type} (l : List α)
    (G : α → List (Fin 2 × APFPaper5.K1.SideAndRing.St)) :
    placeNum (numN (ringsTally (l.flatMap G))) = (l.map fun a => placeNum (numN (ringsTally (G a)))).sum := by
  rw [ringsTally_flatMap]
  have h := a_map_that_adds_acts_on_a_familys_sum_as_on_each_member (fun t : WayN 2 → ℤ => placeNum (numN t))
    (fun t t' => by rw [APFOccupant.AnyRings.numN_add, placeNum_add]) (l.map fun a => ringsTally (G a))
  simpa [List.map_map, Function.comp_def] using h

/-- 4. **The link, run by run.** Through the dictionary (a raw unit of the grid's field is one held ring), each run
of hops brings a family of held rings on headings whose number is its calibrated number at the place; joined over
the runs, they are a family of held rings whose number is the calibrated field there. -/
theorem through_the_dictionary_the_runs_give_a_held_family_whose_number_is_the_calibrated_field
    (ks : List (Fin 3)) (c : V3) (q : Num4) (p : V3) :
    ∃ G : List (Fin 3 × Bool) → List (Fin 2 × APFPaper5.K1.SideAndRing.St),
      (∀ r, (∀ m ∈ G r, APFPaper5.K1.SideAndRing.held m.2) ∧
        placeNum (numN (ringsTally (G r))) = scaleNum onePlusI (onlyAt (reach r c) (carried r q) p)) ∧
      (∀ m ∈ (runsAlong ks).flatMap G, APFPaper5.K1.SideAndRing.held m.2) ∧
      placeNum (numN (ringsTally ((runsAlong ks).flatMap G))) = calib (ticks ks (onlyAt c q)) p := by
  have hex : ∀ r : List (Fin 3 × Bool), ∃ fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St),
      (∀ m ∈ fam, APFPaper5.K1.SideAndRing.held m.2) ∧
        placeNum (numN (ringsTally fam)) = scaleNum onePlusI (onlyAt (reach r c) (carried r q) p) :=
    fun r => every_place_of_a_calibrated_field_holds_a_family_of_held_rings (onlyAt (reach r c) (carried r q)) p
  choose G hG using hex
  refine ⟨G, hG, ?_, ?_⟩
  · intro m hm
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hm
    exact (hG r).1 m hr
  · rw [the_number_of_families_joined_is_the_sum_of_their_numbers,
      the_calibrated_field_at_a_place_is_the_sum_of_each_runs_calibrated_number]
    congr 1
    apply List.map_congr_left
    intro r _
    exact (hG r).2

/-- 5. Two fields whose calibrated numbers agree at every place are one field. So, with one record, every fragment
of the grid world runs from them alike and leaves them alike. -/
theorem fields_of_one_calibrated_number_everywhere_run_every_fragment_alike (ψ ψ' : V3 → Num4)
    (h : ∀ p, calib ψ p = calib ψ' p) {g g' : Fin 3} (f : APFPaper6.MarkGrid.Fr g g') (rec : APFPaper6.MarkGrid.Rc → Bool) :
    ψ = ψ' ∧ (APFPaper6.MarkGrid.runs f (rec, ψ) ↔ APFPaper6.MarkGrid.runs f (rec, ψ')) ∧
      APFPaper6.MarkGrid.act f (rec, ψ) = APFPaper6.MarkGrid.act f (rec, ψ') := by
  have e : ψ = ψ' := funext fun p => scaleNum_onePlusI_injective _ _ (h p)
  subst e
  exact ⟨rfl, Iff.rfl, rfl⟩

/-- 6. Packet 28's cancelling pair, through the dictionary: the run with-against-against brings one held ring on the
second heading in one way, the run against-with-against one held ring there in the reverse way, both marks turned
over. Together they are a family of two held rings whose number is nothing. -/
theorem the_cancelling_runs_bring_a_held_ring_and_one_of_the_reverse_way :
    placeNum (numN (ringsTally [((1 : Fin 2), heldWay false true)])) =
        scaleNum onePlusI (carried [((0 : Fin 3), true), (0, false), (0, false)] ⟨1, 0, 0, 0⟩) ∧
      placeNum (numN (ringsTally [((1 : Fin 2), heldWay true false)])) =
        scaleNum onePlusI (carried [((0 : Fin 3), false), (0, true), (0, false)] ⟨1, 0, 0, 0⟩) ∧
      (∀ m ∈ [((1 : Fin 2), heldWay false true), ((1 : Fin 2), heldWay true false)], APFPaper5.K1.SideAndRing.held m.2) ∧
      placeNum (numN (ringsTally [((1 : Fin 2), heldWay false true), ((1 : Fin 2), heldWay true false)])) = 0 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact heldWay_held _ _

end APFSib.MobiusOccupant.RunFamilies
