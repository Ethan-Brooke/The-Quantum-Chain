/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step
title: The grid world is the grid of families of held rings, by 1 + i. Each raw unit is one held ring, and the
 calibration keeps every record, guard and step
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 09:52: "Proceed", after G′ (MSG sib 451). Seeker 159's parity point: a bare
 quarter-turn response has parts of opposite parity, a tally's number parts of one parity. Used: the master's grid
 world (APFPaper6.MarkGrid: act, runs, tickField, onlyAt; MarkWorld: relay, partOn, SideOpen) and signZ; this
 packet's sixteenth file (numN_ways) and eighteenth (PartsPaired, ringsTally, the parity theorem), and its
 calibration definitions. Basis line: built against master c526a19, BASIS 58; bears on record 107 and call 8; no
 counted end imports it.
status: THEOREMS. Not a ruling.
statement: in words.
 A. The dictionary.
  1. (one_held_ring_is_its_raw_unit_times_one_plus_i) The number of one held ring in a way is 1 + i times the way's
     raw unit: 1, i, −1 or −i.
  2. (a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way) So each ring of a context reads 1 + i
     times the raw unit of its way.
 B. Scaling commutes with the grid.
  3. (scaleNum_eq, relay_scaleNum, partOn_scaleNum, onlyAt_scaleNum, tickField_scaled) Multiplying every heading's
     number by one Gaussian number c commutes with the turn onto the next axis, with keeping one heading's part,
     with keeping one place, and with a tick of the whole field.
  4. (every_fragment_commutes_with_scaling) So every fragment of the grid world, on a field so scaled, leaves the
     records it leaves on the field itself and the field it leaves, so scaled.
  5. (sideOpen_calib, runs_calib) With c = 1 + i, every fragment runs on the scaled field exactly where it runs on
     the field itself.
 C. The calibrated field is a field of families, and every field of families is one.
  6. (calib_paired, every_place_of_a_calibrated_field_holds_a_family_of_held_rings) Every place of a field scaled by
     1 + i holds the number of a family of held rings.
  7. (scaleNum_onePlusI_injective, paired_is_calibrated, every_field_of_families_is_one_calibrated_field) Scaling by
     1 + i loses nothing, and every field whose places all hold families of held rings is the calibration of exactly
     one field.
  8. (the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i) Together: for every fragment and every
     state, the calibrated state runs exactly where the state runs; the fragment's records are the same; its field
     is the calibration of the field it leaves; and every place of the calibrated field holds a family of held rings.
note: What it shows. The grid world's raw numbers and the numbers of families of held rings are one grid, read
 through one fixed Gaussian factor 1 + i. A raw unit is one held ring in one way; a raw Gaussian number is a family.
 The factor is the parity Seeker 159 found, and it is the same at every place and under every fragment. Not by this
 file: the tied grid's joint field over pairs of places (a joint of two ways would take the factor once on each way);
 which family a place holds beyond its oriented multiplicity; that a physical step is the occupant's moves done to
 that family (F1, F2); any bill, native step or whole trial. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_OnePlusIAPlacesNumberScaledRingByRingTheGridFieldCalibratedAndTheRawUnitOfEachWayOfAHeldRing
import Theorems.Thm_APFSib_G_prime_the_occupants_in_step_pair_holds_its_context_and_every_grid_fragment_keeps_every_place_the_number_of_a_family_of_held_rings_exactly_the_parity_of_each_heading

set_option autoImplicit false

namespace APFSib.MobiusOccupant.Calibration

open APFPaper6 APFPaper6.TurnRule3 APFOccupant.AnyRings APFSib.MobiusOccupant.RingsAsFields
  APFSib.MobiusOccupant.Bridge

/-- A.1 The number of one held ring in a way is 1 + i times the way's raw unit. -/
theorem one_held_ring_is_its_raw_unit_times_one_plus_i (a b : Bool) :
    (⟨APFMark.Inside.signZ a, APFMark.Inside.signZ b⟩ : GaussianInt) = onePlusI * unitOfWay a b := by
  cases a <;> cases b <;> decide

/-- A.2 Each ring of a context reads 1 + i times the raw unit of its way. -/
theorem a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way (c : CtxN 2) (k : Fin 2) :
    numN (waysN c) k = onePlusI * unitOfWay ((c k).2 3) ((c k).2 7) := by
  rw [numN_ways, one_held_ring_is_its_raw_unit_times_one_plus_i]

/-- B.3 A scaled number, part by part. -/
theorem scaleNum_eq (c : GaussianInt) (q : Num4) :
    scaleNum c q = ⟨c.re * q.r - c.im * q.x, c.re * q.x + c.im * q.r, c.re * q.y - c.im * q.z,
      c.re * q.z + c.im * q.y⟩ := by
  apply Num4.ext <;> simp [scaleNum, placeNum, ringsOf, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- B.3 Scaling commutes with the turn onto the next axis. -/
theorem relay_scaleNum (c : GaussianInt) (q : Num4) :
    MarkWorld.relay (scaleNum c q) = scaleNum c (MarkWorld.relay q) := by
  rw [scaleNum_eq, scaleNum_eq]
  apply Num4.ext <;> simp only [MarkWorld.relay] <;> ring

/-- B.3 Scaling commutes with keeping one heading's part. -/
theorem partOn_scaleNum (s : Bool) (c : GaussianInt) (q : Num4) :
    MarkWorld.partOn s (scaleNum c q) = scaleNum c (MarkWorld.partOn s q) := by
  rw [scaleNum_eq, scaleNum_eq]
  cases s <;> apply Num4.ext <;> simp [MarkWorld.partOn]

/-- B.3 Scaling commutes with keeping one place. -/
theorem onlyAt_scaleNum (p : V3) (c : GaussianInt) (q : Num4) :
    MarkGrid.onlyAt p (scaleNum c q) = fun p' => scaleNum c (MarkGrid.onlyAt p q p') := by
  funext p'
  unfold MarkGrid.onlyAt
  split_ifs
  · rfl
  · rw [scaleNum_eq]
    apply Num4.ext <;> simp

/-- B.3 Scaling commutes with a tick of the whole field. -/
theorem tickField_scaled (k : Fin 3) (c : GaussianInt) (ψ : V3 → Num4) :
    MarkGrid.tickField k (fun p => scaleNum c (ψ p)) = fun p => scaleNum c (MarkGrid.tickField k ψ p) := by
  funext p
  simp only [MarkGrid.tickField]
  rw [relay_scaleNum, relay_scaleNum, scaleNum_eq c (MarkWorld.relay (ψ (MarkGrid.behind k p))),
    scaleNum_eq c (MarkWorld.relay (ψ (MarkGrid.ahead k p))), scaleNum_eq]

/-- B.4 Every fragment commutes with scaling, records and field. -/
theorem every_fragment_commutes_with_scaling {g h : Fin 3} (f : MarkGrid.Fr g h) (c : GaussianInt)
    (r : MarkGrid.Rc → Bool) (ψ : V3 → Num4) :
    MarkGrid.act f (r, fun p => scaleNum c (ψ p)) =
      ((MarkGrid.act f (r, ψ)).1, fun p => scaleNum c ((MarkGrid.act f (r, ψ)).2 p)) := by
  cases f with
  | rd => rfl
  | mk p _ s => simp only [MarkGrid.act, MarkGrid.made, partOn_scaleNum, onlyAt_scaleNum]
  | tick => exact Prod.ext rfl (tickField_scaled (g + 1) c ψ)

/-- B.5 With 1 + i, a side is open on the scaled number exactly where it is open on the number. -/
theorem sideOpen_calib (s : Bool) (q : Num4) :
    MarkWorld.SideOpen s (scaleNum onePlusI q) ↔ MarkWorld.SideOpen s q := by
  rw [scaleNum_eq]
  cases s <;> simp only [MarkWorld.SideOpen, onePlusI] <;> omega

/-- B.5 Every fragment runs on the calibrated field exactly where it runs on the field. -/
theorem runs_calib {g h : Fin 3} (f : MarkGrid.Fr g h) (r : MarkGrid.Rc → Bool) (ψ : V3 → Num4) :
    MarkGrid.runs f (r, calib ψ) ↔ MarkGrid.runs f (r, ψ) := by
  cases f with
  | rd => rfl
  | mk p _ s => exact sideOpen_calib s (ψ p)
  | tick => rfl

/-- C.6 A number scaled by 1 + i has each heading's parts of one parity. -/
theorem calib_paired (q : Num4) : PartsPaired (scaleNum onePlusI q) := by
  rw [scaleNum_eq]
  simp only [PartsPaired, onePlusI]
  constructor <;> omega

/-- C.6 Every place of a calibrated field holds the number of a family of held rings. -/
theorem every_place_of_a_calibrated_field_holds_a_family_of_held_rings (ψ : V3 → Num4) (p : V3) :
    ∃ fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St), (∀ m ∈ fam, APFPaper5.K1.SideAndRing.held m.2) ∧
      placeNum (numN (ringsTally fam)) = calib ψ p :=
  (a_place_holds_a_family_of_held_rings_exactly_when_each_headings_parts_are_of_one_parity _).2 (calib_paired _)

/-- C.7 Scaling by 1 + i loses nothing. -/
theorem scaleNum_onePlusI_injective (q q' : Num4) (h : scaleNum onePlusI q = scaleNum onePlusI q') : q = q' := by
  rw [scaleNum_eq, scaleNum_eq] at h
  simp only [onePlusI, Num4.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  apply Num4.ext <;> omega

/-- C.7 Every number with each heading's parts of one parity is a scaled number. -/
theorem paired_is_calibrated (q : Num4) (hq : PartsPaired q) : ∃ q' : Num4, scaleNum onePlusI q' = q := by
  obtain ⟨h0, h1⟩ := hq
  refine ⟨⟨(q.r + q.x) / 2, (q.x - q.r) / 2, (q.y + q.z) / 2, (q.z - q.y) / 2⟩, ?_⟩
  rw [scaleNum_eq]
  apply Num4.ext <;> simp only [onePlusI] <;> omega

/-- C.7 Every field whose places all hold families of held rings is the calibration of exactly one field. -/
theorem every_field_of_families_is_one_calibrated_field (φ : V3 → Num4) (hφ : ∀ p, PartsPaired (φ p)) :
    ∃ ψ : V3 → Num4, calib ψ = φ ∧ ∀ ψ' : V3 → Num4, calib ψ' = φ → ψ' = ψ := by
  choose ψ hψ using fun p => paired_is_calibrated (φ p) (hφ p)
  refine ⟨ψ, funext hψ, fun ψ' h => funext fun p => ?_⟩
  exact scaleNum_onePlusI_injective _ _ ((congrFun h p).trans (hψ p).symm)

/-- C.8 The grid world is the grid of families of held rings, by 1 + i. -/
theorem the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i {g h : Fin 3}
    (f : MarkGrid.Fr g h) (r : MarkGrid.Rc → Bool) (ψ : V3 → Num4) :
    (MarkGrid.runs f (r, calib ψ) ↔ MarkGrid.runs f (r, ψ)) ∧
      MarkGrid.act f (r, calib ψ) = ((MarkGrid.act f (r, ψ)).1, calib (MarkGrid.act f (r, ψ)).2) ∧
      ∀ p, ∃ fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St), (∀ m ∈ fam, APFPaper5.K1.SideAndRing.held m.2) ∧
        placeNum (numN (ringsTally fam)) = calib ψ p :=
  ⟨runs_calib f r ψ, every_fragment_commutes_with_scaling f onePlusI r ψ,
    every_place_of_a_calibrated_field_holds_a_family_of_held_rings ψ⟩

end APFSib.MobiusOccupant.Calibration
