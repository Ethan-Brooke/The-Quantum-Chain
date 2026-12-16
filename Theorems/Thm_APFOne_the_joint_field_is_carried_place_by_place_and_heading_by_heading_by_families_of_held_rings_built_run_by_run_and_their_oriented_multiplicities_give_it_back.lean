/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 768; research, record 196)
name: APFOne_the_joint_field_is_carried_place_by_place_and_heading_by_heading_by_families_of_held_rings_built_run_by_run_and_their_oriented_multiplicities_give_it_back
title: The joint field is carried place by place and heading by heading by families of held rings, built run by
 run, and their oriented multiplicities give it back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 21:34 Pacific: "proeed" (read as "proceed"), on this seat's next
 step: the per-place, per-heading family map for the tied grid's joint field, built run by run as row 1548 does for
 one way (MSG 456). Used: Sib's B.8 (families of held rings on headings); row 1547 (the joint field after ticks is
 the sum over runs of both ways, each carrying a joint to the pair of places it reaches); row 1548 (joined
 families add their numbers; scaling adds); the calibration's injectivity; the master's one number exactly when one
 oriented multiplicity; row 1615 (on the launch book one field is one state).
status: PROVED; research row under record 196.
statement: (1) A calibrated place number has each heading's parts of one parity, so it is a family of held rings'
 number. (2) Two joint fields carried, at every pair of places and component, by families whose numbers are the
 calibrated components, and whose families have one oriented multiplicity everywhere, are one field. (3) Every joint
 field is so carried by families of held rings. (4) A calibrated component adds. (5) After ticks of both ways from a
 joint at one pair of places, each run brings a held family carrying the calibrated component of what it carries
 there, and joined over the runs they carry the calibrated component of the joint field. (6) So on the launch book,
 two states whose carrying families have one oriented multiplicity everywhere are one state.
note: What it means. This is the recovery MSG 454's options (a) and (b) need, in the shape row 1672 leaves: place by
 place and heading by heading, through families of rings on headings, built from the field's own runs as row 1548
 does for one way. With it, row 1615's hypothesis that the family map gives back the field is met by a family map
 indexed by places and components. WHAT IT DOES NOT SHOW. That the family ends, as counted (rows 538 and 540, on a
 single family of contexts), may be read so: they take one family, not a family at every pair of places and
 heading; that is for the Auditor (MSG 456, question 2). Coverage of every eligible pair (MSG 454). That the
 dictionary (record 197) is more than a reading (A18). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Theorems.Thm_APFSib_the_joint_field_after_ticks_of_both_ways_is_the_sum_over_runs_of_both_ways_each_carries_a_joint_to_a_pair_of_places_each_moved_by_its_own_hops
import Theorems.Thm_APFSib_through_the_dictionary_each_run_of_hops_brings_a_family_of_held_rings_and_joined_over_the_runs_their_number_is_the_calibrated_field_at_the_place
import Theorems.Thm_APFSib_G_prime_the_tied_grids_field_holds_a_family_of_fields_only_by_its_sum_every_fragment_acts_on_each_member_alike_and_a_makings_guard_reads_the_sum
import Theorems.Thm_APFOne_a_hops_making_keeps_its_ways_record_so_neither_run_is_in_the_sentences_scope_and_on_the_occupants_launch_book_one_field_is_one_state_so_D_OM_holds_there
set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFOccupant.AnyRings APFOriented APFSib.MobiusOccupant.Calibration
open APFSib.MobiusOccupant.Bridge APFSib.MobiusOccupant.RingsAsFields APFSib.MobiusOccupant.JointRuns
namespace APFOne.JointRecovery

/-- 1. **A calibrated place number always has each heading's parts of one parity**, so it is the number of a
family of held rings (Sib's B.8). -/
theorem calibrated_parts_paired (q : Num4) : PartsPaired (scaleNum onePlusI q) := by
  rw [scaleNum_eq]
  simp only [PartsPaired, onePlusI]
  constructor <;> omega

/-- 2. **Recovery.** Two joint fields, each carried, place by place and component by component, by families of rings
on headings whose numbers are the calibrated components: if at every pair of places and component the two
families have one oriented multiplicity, the fields are one. -/
theorem the_families_oriented_multiplicities_give_the_joint_field_back (Ψ Ψ' : TwoWaysGrid.JField) (φ φ' : V3 → V3 → Bool → List (Fin 2 × APFPaper5.K1.SideAndRing.St))
    (hφ : ∀ p q j, placeNum (numN (ringsTally (φ p q j))) =
      scaleNum onePlusI (if j then (Ψ p q).1 else (Ψ p q).2))
    (hφ' : ∀ p q j, placeNum (numN (ringsTally (φ' p q j))) =
      scaleNum onePlusI (if j then (Ψ' p q).1 else (Ψ' p q).2))
    (h : ∀ p q j, omult oppN (ringsTally (φ p q j)) = omult oppN (ringsTally (φ' p q j))) :
    Ψ = Ψ' := by
  funext p q
  have hj : ∀ j : Bool, (if j then (Ψ p q).1 else (Ψ p q).2) = (if j then (Ψ' p q).1 else (Ψ' p q).2) := by
    intro j
    apply scaleNum_onePlusI_injective
    rw [← hφ, ← hφ', (one_number_exactly_when_one_oriented_multiplicity _ _).mpr (h p q j)]
  exact Prod.ext (by simpa using hj true) (by simpa using hj false)

/-- 3. **Every joint field is so carried by families of held rings.** -/
theorem every_joint_field_is_carried_by_families_of_held_rings (Ψ : TwoWaysGrid.JField) : ∃ φ : V3 → V3 → Bool → List (Fin 2 × APFPaper5.K1.SideAndRing.St),
    (∀ p q j, ∀ m ∈ φ p q j, APFPaper5.K1.SideAndRing.held m.2) ∧
    ∀ p q j, placeNum (numN (ringsTally (φ p q j))) =
      scaleNum onePlusI (if j then (Ψ p q).1 else (Ψ p q).2) := by
  have hx := fun p q (j : Bool) =>
    (a_place_holds_a_family_of_held_rings_exactly_when_each_headings_parts_are_of_one_parity
      (scaleNum onePlusI (if j then (Ψ p q).1 else (Ψ p q).2))).mpr (calibrated_parts_paired _)
  choose φ hφ using hx
  exact ⟨φ, fun p q j => (hφ p q j).1, fun p q j => (hφ p q j).2⟩



/-- 4. A calibrated component adds. -/
theorem calibrated_component_adds (p q : V3) (j : Bool) (Ψ Φ : TwoWaysGrid.JField) :
    scaleNum onePlusI (if j then ((Ψ + Φ) p q).1 else ((Ψ + Φ) p q).2) =
      scaleNum onePlusI (if j then (Ψ p q).1 else (Ψ p q).2) +
        scaleNum onePlusI (if j then (Φ p q).1 else (Φ p q).2) := by
  cases j <;> simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, if_true, Bool.false_eq_true, if_false] <;>
    exact APFSib.MobiusOccupant.RunFamilies.scaling_adds _ _ _

/-- 5. **Run by run.** After ticks of both ways from a joint at one pair of places, each run of hops brings a family
of held rings whose number is the calibrated component of what it carries there; joined over the runs, they are a
family of held rings whose number is the calibrated component of the joint field there. -/
theorem run_by_run_the_runs_give_held_families_whose_joined_number_is_the_calibrated_joint_field (ts : List (Bool × Fin 3)) (p0 q0 : V3) (J : TwoWays.Joint2) (p q : V3) (j : Bool) :
    ∃ G : List (Bool × Fin 3 × Bool) → List (Fin 2 × APFPaper5.K1.SideAndRing.St),
      (∀ r, (∀ m ∈ G r, APFPaper5.K1.SideAndRing.held m.2) ∧
        placeNum (numN (ringsTally (G r))) = scaleNum onePlusI
          (if j then (TwoWaysGrid.onlyAtJ (jointReach r (p0, q0)).1 (jointReach r (p0, q0)).2 (jointCarried r J) p q).1
           else (TwoWaysGrid.onlyAtJ (jointReach r (p0, q0)).1 (jointReach r (p0, q0)).2 (jointCarried r J) p q).2)) ∧
      (∀ m ∈ (jointRunsAlong ts).flatMap G, APFPaper5.K1.SideAndRing.held m.2) ∧
      placeNum (numN (ringsTally ((jointRunsAlong ts).flatMap G))) = scaleNum onePlusI
        (if j then (jointTicks ts (TwoWaysGrid.onlyAtJ p0 q0 J) p q).1
         else (jointTicks ts (TwoWaysGrid.onlyAtJ p0 q0 J) p q).2) := by
  have hex := fun r : List (Bool × Fin 3 × Bool) =>
    (a_place_holds_a_family_of_held_rings_exactly_when_each_headings_parts_are_of_one_parity
      (scaleNum onePlusI
        (if j then (TwoWaysGrid.onlyAtJ (jointReach r (p0, q0)).1 (jointReach r (p0, q0)).2 (jointCarried r J) p q).1
         else (TwoWaysGrid.onlyAtJ (jointReach r (p0, q0)).1 (jointReach r (p0, q0)).2 (jointCarried r J) p q).2))).mpr
      (calibrated_parts_paired _)
  choose G hG using hex
  refine ⟨G, hG, ?_, ?_⟩
  · intro m hm
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hm
    exact (hG r).1 m hr
  · rw [APFSib.MobiusOccupant.RunFamilies.the_number_of_families_joined_is_the_sum_of_their_numbers,
      the_joint_field_after_ticks_is_the_sum_over_runs_of_both_ways]
    have hsum := APFSib.MobiusOccupant.TheFieldKeepsTheSum.a_map_that_adds_acts_on_a_familys_sum_as_on_each_member
      (fun Ψ : TwoWaysGrid.JField => scaleNum onePlusI (if j then (Ψ p q).1 else (Ψ p q).2))
      (calibrated_component_adds p q j) ((jointRunsAlong ts).map (fun r => jointRunField r (TwoWaysGrid.onlyAtJ p0 q0 J)))
    rw [hsum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [(hG r).2]
    simp only [Function.comp_apply, a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches]


/-- 6. **On the launch book, two states whose carrying families have one oriented multiplicity at every pair of places
and component are one state** (with row 1615, statement 7). -/
theorem on_the_launch_book_states_whose_carrying_families_have_one_oriented_multiplicity_everywhere_are_one
    (p0 : V3) (g : TiedGrid.Ctx) (y y' : TiedGrid.St)
    (hy : APFOne.TickSector.OnLaunchBook p0 g y) (hy' : APFOne.TickSector.OnLaunchBook p0 g y')
    (φ φ' : V3 → V3 → Bool → List (Fin 2 × APFPaper5.K1.SideAndRing.St))
    (hφ : ∀ p q j, placeNum (numN (ringsTally (φ p q j))) =
      scaleNum onePlusI (if j then (y.2 p q).1 else (y.2 p q).2))
    (hφ' : ∀ p q j, placeNum (numN (ringsTally (φ' p q j))) =
      scaleNum onePlusI (if j then (y'.2 p q).1 else (y'.2 p q).2))
    (h : ∀ p q j, omult oppN (ringsTally (φ p q j)) = omult oppN (ringsTally (φ' p q j))) :
    y = y' :=
  APFOne.TickSector.on_the_launch_book_one_field_is_one_state p0 g y y' hy hy'
    (the_families_oriented_multiplicities_give_the_joint_field_back _ _ φ φ' hφ hφ' h)

end APFOne.JointRecovery
