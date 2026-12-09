/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFAssembly_from_the_mark_to_the_far_end_as_ruled_the_theorem_of_record_and_at_every_place_items_i_to_vi_KRank_KTensor_and_the_state_clause_with_the_open_conditions_named
title: The assembly. From the mark to the far end as ruled, for the world of record: the theorem of record, and at every place one representation of the bridge with items (i) to (iv) and (vi), one rank, a composite with KTensor and the state clause of saturation; KProcess as typed fails; and given the open conditions, named, the far end as ruled holds
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"
 (Amendment F, item 4); 15:21: "keep motion supplied - we will derive eventually"; 15:49 (filed by Sib): "Mixtures of
 raw states only"; 16:22: "KProcess is read as the unitary closure: every unitary is approached by the action of a
 returning list." Row 85, the theorem of record; rows 112 and 114, the bridge and its processes; Sib's rows 115 (the
 state part) and 116 (item (v) and KTensor); row 117, KProcess as ruled.
status: Every statement is about the SUPPLIED world of record under the tube form, read by the bridge. Nothing is
 derived from the inputs. The world's motion, one way's steps through the tube form's links, is SUPPLIED, as the
 author ruled at 15:21; row 109 shows that the typed forms of the inputs do not settle it. The bridge's mixtures,
 coarse grainings and processes are its choices, inside the ruling of 15:49. The open conditions are hypotheses
 of the last part, not discharged.
statement: in words.
 1. The theorem of record (row 85), as it stands. It is written here as that theorem's own statement, by type_of%,
    so it is that statement exactly and is not restated.
 2. For the world of record there is one representation of the bridge at every place, of one rank (KRank), such
    that at every place:
    - its rank is two;
    - it meets items (i) to (iv), and item (vi) for the bridge's processes;
    - it meets the state clause of the closure reading of saturation (Sib's row 115);
    - two ways at the place have a composite representation whose two parts are this representation, of rank four,
      with KTensor (Sib's row 116);
    - KProcess as row 104 types it fails for it (row 114's argument, for this representation).
 3. The open conditions, named as hypotheses: given the effect clause and the measurement clause of the closure
    reading, and KProcess read as the unitary closure (row 117), at every place the closure reading of saturation
    holds and the far end as ruled holds.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. The effect clause, the measurement
 clause and the unitary closure are open; nothing here says they hold. Nothing here says a weight is a probability.
-/
import Theorems.Thm_APFRecord_the_one_theorem_of_record_clause_by_clause_restated_with_the_full_Choi_corner_at_every_two_places_and_the_gap_lines_worded_as_calls_37_to_43_read_them
import Theorems.Thm_APFBridge_the_bridges_processes_at_a_place_each_act_through_one_kraus_operator_so_item_vi_holds_two_ticks_along_an_axis_move_a_state_and_KProcess_fails
import Theorems.Thm_APFSib_on_the_bridge_every_two_by_two_density_with_gaussian_rational_entries_is_the_matrix_of_a_mixture_of_raw_states_so_the_state_part_of_the_closure_reading_holds
import Theorems.Thm_APFSib_two_ways_at_a_place_through_any_links_with_the_bridge_for_each_make_a_composite_whose_product_effects_and_states_are_kronecker_products_so_item_v_and_KTensor_hold
import Theorems.Thm_APFTarget_KProcess_as_typed_gives_its_unitary_closure_reading_and_the_strong_target_held_to_the_closure_reading_gives_the_far_end_as_ruled

set_option autoImplicit false
open APFPaper6.TurnRule3 APFBridge

namespace APFAssembly

/-- The bridge's representation at a place does not meet KProcess as typed (row 114's argument, for the
representation itself). -/
theorem the_bridges_representation_does_not_meet_KProcess (L : APFOne.Quarter.LinksQ) (p : V3) :
    ¬ APFTarget.KProcess ({ n := 2, ρ := APFBridge.rhoOf, e := APFBridge.effOf L p, effects_pos := APFBridge.effects_pos L p, states_density := APFBridge.states_density, meas_sum := fun m => APFBridge.meas_sum L p m, weight_trace := fun s x => APFBridge.weight_trace L p s x } : APFTarget.SoundRep (bridge L p)) (procs L p) := by
  intro hK
  obtain ⟨l, hl⟩ := hK 2 ![!![1, 0; 0, 0], !![0, 0; 0, 1]] dephasing_sums_to_one
  have hX : weight (⟨1, 0, 1, 0⟩ : Num4) ≠ 0 := by simp [weight]
  have e : ∀ a b : Fin 2, rhoOf (retAct L p l ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩) a b =
      (∑ i, (![!![1, 0; 0, 0], !![0, 0; 0, 1]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i *
        rhoOf ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩ *
        APFTarget.ct ((![!![1, 0; 0, 0], !![0, 0; 0, 1]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)) a b :=
    fun a b => congrFun (congrFun (hl ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩) a) b
  have r00 : rhoOf ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩ 0 0 = 1 / 2 := by
    simp [rhoOf, ket, vec, cpart, weight, Complex.ext_iff]
  have r11 : rhoOf ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩ 1 1 = 1 / 2 := by
    simp [rhoOf, ket, vec, cpart, weight, Complex.ext_iff]
  have h00 := e 0 0
  have h01 := e 0 1
  have h11 := e 1 1
  rw [rho_act_single L p l _ hX] at h00 h01 h11
  generalize rhoOf ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩ = ρ at h00 h01 h11 r00 r11
  generalize ((((1 : ℚ) : ℝ) / (weight (APFOne.Mirror.runThrough L l.1
    (APFPaper6.MarkGrid.onlyAt p ⟨1, 0, 1, 0⟩) p) : ℝ) : ℝ) : ℂ) = A at h00 h01 h11
  generalize vec (APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p ⟨1, 0, 1, 0⟩) p) = u at h00 h01 h11
  simp [APFTarget.msum_apply, Fin.sum_univ_two, Matrix.mul_apply, APFTarget.ct, ket] at h00 h01 h11
  rw [r00] at h00
  rw [r11] at h11
  rcases h01 with h | h | h
  · rw [h] at h00; norm_num at h00
  · rw [h] at h00; norm_num at h00
  · rw [h] at h11; norm_num at h11

/-- The assembly: from the mark to the far end as ruled, for the world of record. -/
theorem from_the_mark_to_the_far_end_as_ruled_for_the_world_of_record :
    (type_of% APFRecord.the_one_world_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_restated_with_the_full_Choi_corner) ∧
    ∃ R : ∀ p : V3, APFTarget.SoundRep (bridge APFOne.TubeForm.tubeFormLinks p),
      APFTarget.KRank R ∧
      ∀ p : V3,
        (R p).n = 2 ∧
        APFTarget.ProcessRep (R p) (procs APFOne.TubeForm.tubeFormLinks p) ∧
        (∀ ρ : Matrix (Fin (R p).n) (Fin (R p).n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
          ∃ s, APFTarget.Near ε ((R p).ρ s) ρ) ∧
        (∃ C : APFTarget.CompositeRep (APFSib.JointBridge.jointComposite APFOne.TubeForm.tubeFormLinks p),
          C.RA = R p ∧ C.RB = R p ∧ C.RAB.n = 4 ∧ APFTarget.KTensor C) ∧
        ¬ APFTarget.KProcess (R p) (procs APFOne.TubeForm.tubeFormLinks p) ∧
        ((∀ E : Matrix (Fin (R p).n) (Fin (R p).n) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
            ∃ x, APFTarget.Near ε ((R p).e x) E) →
          (∀ (k : ℕ) (Es : Fin k → Matrix (Fin (R p).n) (Fin (R p).n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) →
            (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
              ∃ (m : (bridge APFOne.TubeForm.tubeFormLinks p).Ms)
                (σ : (bridge APFOne.TubeForm.tubeFormLinks p).Out m ≃ Fin k),
                ∀ o, APFTarget.Near ε ((R p).e ((bridge APFOne.TubeForm.tubeFormLinks p).effectOf m o)) (Es (σ o))) →
          APFTarget.KProcessUnitary (R p) (procs APFOne.TubeForm.tubeFormLinks p) →
          APFTarget.KSaturationClosure (R p) ∧
            APFTarget.StrongTargetAsRuled (bridge APFOne.TubeForm.tubeFormLinks p)
              (procs APFOne.TubeForm.tubeFormLinks p)) := by
  refine ⟨APFRecord.the_one_world_of_record_under_the_tube_form_clause_by_clause_K1_to_K5_restated_with_the_full_Choi_corner,
    fun p => { n := 2, ρ := APFBridge.rhoOf, e := APFBridge.effOf APFOne.TubeForm.tubeFormLinks p, effects_pos := APFBridge.effects_pos APFOne.TubeForm.tubeFormLinks p, states_density := APFBridge.states_density, meas_sum := fun m => APFBridge.meas_sum APFOne.TubeForm.tubeFormLinks p m, weight_trace := fun s x => APFBridge.weight_trace APFOne.TubeForm.tubeFormLinks p s x }, ⟨2, fun _ => rfl⟩, fun p => ?_⟩
  refine ⟨rfl, fun l => APFBridge.every_process_acts_through_one_kraus_operator _ p l,
    fun ρ hρ ε hε => APFSib.StatePart.every_density_is_approached_by_the_matrix_of_a_mixture ρ hρ ε hε, ?_,
    the_bridges_representation_does_not_meet_KProcess _ p, ?_⟩
  · obtain ⟨C, hA, hB, hAB, hK⟩ := APFSib.Composite.composite_from_reindexed_kronecker
      (APFSib.JointBridge.jointComposite APFOne.TubeForm.tubeFormLinks p)
      ({ n := 2, ρ := APFBridge.rhoOf, e := APFBridge.effOf APFOne.TubeForm.tubeFormLinks p, effects_pos := APFBridge.effects_pos APFOne.TubeForm.tubeFormLinks p, states_density := APFBridge.states_density, meas_sum := fun m => APFBridge.meas_sum APFOne.TubeForm.tubeFormLinks p m, weight_trace := fun s x => APFBridge.weight_trace APFOne.TubeForm.tubeFormLinks p s x } : APFTarget.SoundRep (bridge APFOne.TubeForm.tubeFormLinks p))
      ({ n := 2, ρ := APFBridge.rhoOf, e := APFBridge.effOf APFOne.TubeForm.tubeFormLinks p, effects_pos := APFBridge.effects_pos APFOne.TubeForm.tubeFormLinks p, states_density := APFBridge.states_density, meas_sum := fun m => APFBridge.meas_sum APFOne.TubeForm.tubeFormLinks p m, weight_trace := fun s x => APFBridge.weight_trace APFOne.TubeForm.tubeFormLinks p s x } : APFTarget.SoundRep (bridge APFOne.TubeForm.tubeFormLinks p))
      { n := 4
        ρ := APFSib.JointBridge.rhoJ
        e := APFSib.JointBridge.effJ APFOne.TubeForm.tubeFormLinks p
        effects_pos := APFSib.JointBridge.jeffects_pos APFOne.TubeForm.tubeFormLinks p
        states_density := APFSib.JointBridge.jstates_density
        meas_sum := fun m => APFSib.JointBridge.jmeas_sum APFOne.TubeForm.tubeFormLinks p m
        weight_trace := fun s x => APFSib.JointBridge.jweight_trace APFOne.TubeForm.tubeFormLinks p s x }
      APFSib.JointBridge.corners (fun a b k l => APFSib.JointBridge.effJ_pair APFOne.TubeForm.tubeFormLinks p a b k l)
    exact ⟨C, hA, hB, by rw [hAB], hK⟩
  · intro heff hmeas hQ
    have hsat : APFTarget.KSaturationClosure ({ n := 2, ρ := APFBridge.rhoOf, e := APFBridge.effOf APFOne.TubeForm.tubeFormLinks p, effects_pos := APFBridge.effects_pos APFOne.TubeForm.tubeFormLinks p, states_density := APFBridge.states_density, meas_sum := fun m => APFBridge.meas_sum APFOne.TubeForm.tubeFormLinks p m, weight_trace := fun s x => APFBridge.weight_trace APFOne.TubeForm.tubeFormLinks p s x } : APFTarget.SoundRep (bridge APFOne.TubeForm.tubeFormLinks p)) :=
      ⟨heff, fun ρ hρ ε hε => APFSib.StatePart.every_density_is_approached_by_the_matrix_of_a_mixture ρ hρ ε hε, hmeas⟩
    exact ⟨hsat, _, fun l => APFBridge.every_process_acts_through_one_kraus_operator _ p l, hsat, hQ⟩

end APFAssembly
