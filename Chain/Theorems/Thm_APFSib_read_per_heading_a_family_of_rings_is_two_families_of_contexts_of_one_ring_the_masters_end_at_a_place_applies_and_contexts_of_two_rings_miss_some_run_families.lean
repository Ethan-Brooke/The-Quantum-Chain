/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_read_per_heading_a_family_of_rings_is_two_families_of_contexts_of_one_ring_the_masters_end_at_a_place_applies_and_contexts_of_two_rings_miss_some_run_families
title: Read per heading, a family of rings is two families of contexts of one ring; the master's end at a place
 applies; and contexts of two rings miss some run families
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 20:01: "Yes", to this seat's question of 19:58 (type the per-heading reading
 and check whether the master's ends for contexts of any number of rings apply to it). Used: the master's ends for
 contexts of any number of held rings (APFOccupant.AnyRings: numN_parts, numN_add, numN_zero, tallyN_cons,
 one_number_exactly_when_one_oriented_multiplicity, k3s_end_at_a_place_where_records_read_only_oriented_multiplicity);
 this packet's nineteenth file (a context's ring number is 1 + i times the raw unit of its way), eighteenth files
 (ringsTally, memberWays, heldWay), sixteenth file (placeNum, ringsOf), twenty-eighth files (ticks, onlyAt),
 thirtieth file (the link) and thirty-first definition file (onHeading). Basis line: built against master 76b2c9b,
 BASIS 58; bears on record 156's exits, call 7 at the grid and rows 538 and 540's objects; no counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words.
 1. (each_headings_rings_hold_that_headings_part_of_the_tally, each_headings_rings_have_that_headings_number) Each
    heading's rings, read as contexts of one ring, hold that heading's part of the family's tally, and have that
    heading's number.
 2. (a_places_number_is_its_two_headings_families_numbers) A place's number is its two headings' numbers, each read
    off that heading's family of contexts of one ring.
 3. (one_number_at_a_place_exactly_when_each_headings_family_has_one_oriented_multiplicity) Two families of rings
    put one number at a place exactly when, on each heading, their families of contexts of one ring have one
    oriented multiplicity.
 4. (k3s_end_at_a_place_read_per_heading, the_masters_end_at_a_place_applies_to_each_headings_family) K3's end at a
    place, read per heading; and the master's end at a place for contexts of one ring applies to each heading's
    family as it stands.
 5. (in_a_context_of_two_rings_the_headings_differ_by_an_even_number,
    in_a_family_of_contexts_of_two_rings_the_headings_differ_by_an_even_number) In every family of contexts of two
    rings, the two headings' numbers differ by a Gaussian number with both parts even.
 6. (one_ring_on_one_heading_is_no_family_of_contexts_of_two_rings) So one held ring on the first heading puts a
    number at a place that no family of contexts of two rings has.
 7. (three_ticks_from_one_place_reach_a_number_no_family_of_contexts_of_two_rings_has) The world makes such a
    number: three ticks along the first axis from 1 at the origin put, at the place three ahead, the calibrated
    number of one held ring on the first heading.
note: What it shows. The per-heading reading is the one that always applies: each heading's rings are a family of
 contexts of one ring, the place's number and oriented multiplicity split heading by heading (2, 3), and the master's
 end at a place, proved for contexts of any number of rings, applies at n = 1 as it stands (4). Reading the run
 families as contexts of two rings fails in general (5 to 7): their headings need not pair up, and the world's own
 ticks reach numbers no such family has. Rows 538 and 540 are typed for any n; the instances on file at the
 original occupant read families of contexts of two rings (Seeker 097's sector, builder pass 515). An instance per
 heading at n = 1 with the grid's run families is not built here, nor is it shown that every record of the grid
 world reads only each heading's oriented multiplicity (the end's premise, here supplied). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_TheRingsOfAFamilyOfRingsOnHeadingsThatLieOnOneHeadingEachReadAsAContextOfOneRing
import Theorems.Thm_APFSib_through_the_dictionary_each_run_of_hops_brings_a_family_of_held_rings_and_joined_over_the_runs_their_number_is_the_calibrated_field_at_the_place
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace APFSib.MobiusOccupant.PerHeading

open APFPaper6.TurnRule3 APFOccupant.AnyRings APFOriented APFPaper6.MarkGrid APFSib.MobiusOccupant.SumOverRuns
open APFSib.MobiusOccupant.Calibration APFSib.MobiusOccupant.RingsAsFields APFSib.MobiusOccupant.Bridge

/-- 1. Each heading's rings, read as contexts of one ring, hold that heading's part of the family's tally. -/
theorem each_headings_rings_hold_that_headings_part_of_the_tally (k : Fin 2)
    (fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St)) (a b : Bool) :
    tallyN (onHeading k fam) (0, a, b) = ringsTally fam (k, a, b) := by
  induction fam with
  | nil => simp [onHeading, tallyN, ringsTally]
  | cons m fam ih =>
    by_cases hm : m.1 = k
    · have e : onHeading k (m :: fam) = (fun _ => m.2) :: onHeading k fam := by
        simp [onHeading, hm]
      rw [e, tallyN_cons]
      simp only [ringsTally, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
      rw [ih]
      congr 1
      simp only [waysN, memberWays, Prod.mk.injEq, ← hm]
      cases m.2.2 3 <;> cases m.2.2 7 <;> cases a <;> cases b <;> simp
    · have e : onHeading k (m :: fam) = onHeading k fam := by
        simp [onHeading, hm]
      rw [e, ih]
      simp only [ringsTally, List.map_cons, List.sum_cons, Pi.add_apply, memberWays, Prod.mk.injEq]
      have : ¬ (k = m.1) := fun h => hm h.symm
      simp [this]

/-- 2. So each heading's rings, read as contexts of one ring, have that heading's number. -/
theorem each_headings_rings_have_that_headings_number (k : Fin 2) (fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St)) :
    numN (tallyN (onHeading k fam)) 0 = numN (ringsTally fam) k := by
  obtain ⟨p1, p2⟩ := numN_parts (tallyN (onHeading k fam)) 0
  obtain ⟨q1, q2⟩ := numN_parts (ringsTally fam) k
  apply Zsqrtd.ext
  · rw [p1, q1]; simp only [each_headings_rings_hold_that_headings_part_of_the_tally]
  · rw [p2, q2]; simp only [each_headings_rings_hold_that_headings_part_of_the_tally]

/-- 3. A place's number is its two headings' numbers, each read off that heading's family of contexts of one ring. -/
theorem a_places_number_is_its_two_headings_families_numbers (fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St)) :
    placeNum (numN (ringsTally fam)) =
      placeNum ![numN (tallyN (onHeading 0 fam)) 0, numN (tallyN (onHeading 1 fam)) 0] := by
  congr 1
  funext k
  fin_cases k <;> simp [each_headings_rings_have_that_headings_number]

/-- 4. Two families of rings put one number at a place exactly when, on each heading, their families of contexts of
one ring have one oriented multiplicity. -/
theorem one_number_at_a_place_exactly_when_each_headings_family_has_one_oriented_multiplicity
    (fam fam' : List (Fin 2 × APFPaper5.K1.SideAndRing.St)) :
    placeNum (numN (ringsTally fam)) = placeNum (numN (ringsTally fam')) ↔
      ∀ k, omult oppN (tallyN (onHeading k fam)) = omult oppN (tallyN (onHeading k fam')) := by
  have inj : ∀ w w' : Fin 2 → GaussianInt, placeNum w = placeNum w' ↔ w = w' := fun w w' =>
    ⟨fun h => by rw [← ringsOf_placeNum w, h, ringsOf_placeNum], fun h => by rw [h]⟩
  rw [inj]
  constructor
  · intro h k
    apply (one_number_exactly_when_one_oriented_multiplicity _ _).1
    funext j
    fin_cases j
    simp only [Fin.zero_eta, each_headings_rings_have_that_headings_number, h]
  · intro h
    funext k
    rw [← each_headings_rings_have_that_headings_number, ← each_headings_rings_have_that_headings_number,
      (one_number_exactly_when_one_oriented_multiplicity _ _).2 (h k)]

/-- 5. K3's end at a place, read per heading: where every record reads a family of rings only through each heading's
oriented multiplicity, two families of rings of one number at the place are one object, by B01. -/
theorem k3s_end_at_a_place_read_per_heading {O ι : Type*}
    (obj : List (Fin 2 × APFPaper5.K1.SideAndRing.St) → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ j, ρ j o = ρ j o') → o = o')
    (hrec : ∀ j fam fam', (∀ k, omult oppN (tallyN (onHeading k fam)) = omult oppN (tallyN (onHeading k fam'))) →
      ρ j (obj fam) = ρ j (obj fam'))
    (fam fam' : List (Fin 2 × APFPaper5.K1.SideAndRing.St))
    (h : placeNum (numN (ringsTally fam)) = placeNum (numN (ringsTally fam'))) : obj fam = obj fam' :=
  hB01 _ _ fun j => hrec j _ _
    ((one_number_at_a_place_exactly_when_each_headings_family_has_one_oriented_multiplicity _ _).1 h)

/-- 5. The master's end at a place, for contexts of one ring, applies to each heading's family as it stands. -/
theorem the_masters_end_at_a_place_applies_to_each_headings_family {O ι : Type*} (k : Fin 2)
    (obj : FamilyN 1 → O) (ρ : ι → O → Bool) (hB01 : ∀ o o', (∀ j, ρ j o = ρ j o') → o = o')
    (hrec : ∀ j (fam fam' : FamilyN 1), omult oppN (tallyN fam) = omult oppN (tallyN fam') →
      ρ j (obj fam) = ρ j (obj fam'))
    (fam fam' : List (Fin 2 × APFPaper5.K1.SideAndRing.St)) (h : numN (ringsTally fam) k = numN (ringsTally fam') k) :
    obj (onHeading k fam) = obj (onHeading k fam') := by
  apply k3s_end_at_a_place_where_records_read_only_oriented_multiplicity obj ρ hB01 hrec
  funext j
  fin_cases j
  simp only [Fin.zero_eta, each_headings_rings_have_that_headings_number, h]

/-- 6. In a context of two held-ring ways, the two headings' numbers differ by a Gaussian number with both parts
even. -/
theorem in_a_context_of_two_rings_the_headings_differ_by_an_even_number (c : CtxN 2) :
    Even ((numN (waysN c) 0 - numN (waysN c) 1).re) ∧ Even ((numN (waysN c) 0 - numN (waysN c) 1).im) := by
  rw [a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way,
    a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way]
  cases (c 0).2 3 <;> cases (c 0).2 7 <;> cases (c 1).2 3 <;> cases (c 1).2 7 <;> decide

/-- 6. So in every family of contexts of two rings, the two headings' numbers differ by a Gaussian number with both
parts even. -/
theorem in_a_family_of_contexts_of_two_rings_the_headings_differ_by_an_even_number (fam : FamilyN 2) :
    Even ((numN (tallyN fam) 0 - numN (tallyN fam) 1).re) ∧ Even ((numN (tallyN fam) 0 - numN (tallyN fam) 1).im) := by
  induction fam with
  | nil =>
    have z : tallyN ([] : FamilyN 2) = 0 := by funext v; simp [tallyN]
    rw [z, APFOccupant.AnyRings.numN_zero]
    exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | cons c fam ih =>
    rw [tallyN_cons, APFOccupant.AnyRings.numN_add]
    obtain ⟨e1, e2⟩ := in_a_context_of_two_rings_the_headings_differ_by_an_even_number c
    obtain ⟨f1, f2⟩ := ih
    have d : (numN (waysN c) + numN (tallyN fam)) 0 - (numN (waysN c) + numN (tallyN fam)) 1 =
        (numN (waysN c) 0 - numN (waysN c) 1) + (numN (tallyN fam) 0 - numN (tallyN fam) 1) := by
      simp only [Pi.add_apply]; ring
    rw [d, Zsqrtd.re_add, Zsqrtd.im_add]
    exact ⟨e1.add f1, e2.add f2⟩

/-- 7. One held ring on the first heading puts a number at a place that no family of contexts of two rings has. -/
theorem one_ring_on_one_heading_is_no_family_of_contexts_of_two_rings (fam : FamilyN 2) :
    placeNum (numN (ringsTally [((0 : Fin 2), heldWay false false)])) ≠ placeNum (numN (tallyN fam)) := by
  intro h
  have e : numN (ringsTally [((0 : Fin 2), heldWay false false)]) = numN (tallyN fam) := by
    rw [← ringsOf_placeNum (numN (ringsTally _)), h, ringsOf_placeNum]
  obtain ⟨o1, -⟩ := in_a_family_of_contexts_of_two_rings_the_headings_differ_by_an_even_number fam
  rw [← e] at o1
  have v : (numN (ringsTally [((0 : Fin 2), heldWay false false)]) 0 -
      numN (ringsTally [((0 : Fin 2), heldWay false false)]) 1).re = 1 := by decide
  rw [v] at o1
  exact absurd o1 (by decide)

/-- 8. A run family the world makes: three ticks along the first axis from the number 1 at the origin. At the place
three ahead the calibrated field is the number of one held ring on the first heading; so, read through the
dictionary, it is the number of no family of contexts of two rings. -/
theorem three_ticks_from_one_place_reach_a_number_no_family_of_contexts_of_two_rings_has :
    calib (ticks [0, 0, 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)) ⟨3, 0, 0⟩ =
        placeNum (numN (ringsTally [((0 : Fin 2), heldWay false false)])) ∧
      ∀ fam : FamilyN 2, calib (ticks [0, 0, 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)) ⟨3, 0, 0⟩ ≠ placeNum (numN (tallyN fam)) := by
  have e : calib (ticks [0, 0, 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)) ⟨3, 0, 0⟩ =
      placeNum (numN (ringsTally [((0 : Fin 2), heldWay false false)])) := by decide
  refine ⟨e, fun fam => ?_⟩
  rw [e]
  exact one_ring_on_one_heading_is_no_family_of_contexts_of_two_rings fam

end APFSib.MobiusOccupant.PerHeading
