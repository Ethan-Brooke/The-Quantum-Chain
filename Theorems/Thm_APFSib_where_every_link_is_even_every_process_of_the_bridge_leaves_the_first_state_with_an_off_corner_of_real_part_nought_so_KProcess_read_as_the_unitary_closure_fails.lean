/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_where_every_link_is_even_every_process_of_the_bridge_leaves_the_first_state_with_an_off_corner_of_real_part_nought_so_KProcess_read_as_the_unitary_closure_fails
title: Through links that are all even, in particular at nought links, any list at all keeps the classes, so every process of the bridge sends the state of the first part alone to a state whose off-corner has real part nought; no process comes nearer than a half to the unitary that turns the first part onto the line of (1, 1), and the bridge's representation fails KProcess read as the unitary closure
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 16:28 Pacific: "Proceed". The author, 16:22: "KProcess is read as
 the unitary closure: every unitary is approached by the action of a returning list" (filed by the builder, row 117:
 KProcessUnitary). The builder's row 114 (Ret, retAct, procs, rho_act_single) and his evidence of 16:34 that at
 nought links every returning list's matrix commutes with X. This seat's file of 16:48 (the classes).
status: Theorems about the bridge and its processes as the builder filed them. The place p is free; the links are
 free but for the hypothesis that every link is nought or a half turn.
statement: in words.
 1. A making keeps the classes of a field, with the same class at each place. So any list at all, ticks, knocks
    and makings, through links that are all even, keeps them.
 2. So every process of the bridge at p sends the state of e1 alone to a state whose off-corner has real part
    nought.
 3. The matrix with rows ((1 + i)/2, -(1 + i)/2) and ((1 + i)/2, (1 + i)/2) is unitary, and it sends the state of
    e1 alone to one whose off-corner is a half.
 4. So, through links that are all even, no process comes nearer than a half to its action on that state, and the
    bridge's representation of row 112 fails KProcessUnitary. In particular at nought links.
note: This types the builder's evidence of 16:34 as a theorem, in a form fit for the classes: it does not type that
 the matrices commute with X. The failure is said of the representation of row 112. Nothing here is said of the tube
 form, which has odd links. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_where_every_link_is_even_every_effect_of_the_bridge_has_an_off_corner_of_real_part_nought_so_the_closure_reading_fails_and_the_tube_form_has_odd_links
import Theorems.Thm_APFTarget_KProcess_as_typed_gives_its_unitary_closure_reading_and_the_strong_target_held_to_the_closure_reading_gives_the_far_end_as_ruled
set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links APFSib.EvenLinks

namespace APFSib.EvenLinksProcesses
open APFBridge

/-- A making keeps the classes, with the same class at each place. -/
theorem make_classes (q0 : V3) (s : Bool) (γ : V3 → ℤ) (ψ : V3 → Num4)
    (hψ : ∀ q, (∃ a : ℝ, cpart true (ψ q) = Complex.I ^ (γ q) * (a : ℂ)) ∧
      (∃ a : ℝ, cpart false (ψ q) = Complex.I ^ (γ q + 1) * (a : ℂ))) :
    ∀ q, (∃ a : ℝ, cpart true (APFOne.AtAPlace.makeAt q0 s ψ q) = Complex.I ^ (γ q) * (a : ℂ)) ∧
      (∃ a : ℝ, cpart false (APFOne.AtAPlace.makeAt q0 s ψ q) = Complex.I ^ (γ q + 1) * (a : ℂ)) := by
  intro q
  by_cases h : q = q0
  · subst h
    simp only [APFOne.AtAPlace.makeAt, APFPaper6.MarkGrid.onlyAt, if_true]
    cases s
    · refine ⟨⟨0, ?_⟩, ?_⟩
      · apply Complex.ext <;> simp [cpart, APFPaper6.MarkWorld.partOn]
      · obtain ⟨a, ha⟩ := (hψ q).2
        exact ⟨a, by rw [← ha]; rfl⟩
    · refine ⟨?_, ⟨0, ?_⟩⟩
      · obtain ⟨a, ha⟩ := (hψ q).1
        exact ⟨a, by rw [← ha]; rfl⟩
      · apply Complex.ext <;> simp [cpart, APFPaper6.MarkWorld.partOn]
  · simp only [APFOne.AtAPlace.makeAt, APFPaper6.MarkGrid.onlyAt, h, if_false, cpart_nought]
    exact ⟨cls_zero _, cls_zero _⟩

/-- Any list at all, makings included, through links that are all even, keeps the classes of one field. -/
theorem run_classes_any (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2)
    (l : List APFOne.Mirror.OneStep) :
    ∀ (γ : V3 → ℤ) (ψ : V3 → Num4),
      (∀ j q, γ (APFPaper6.MarkGrid.ahead j q) = γ (APFPaper6.MarkGrid.behind j q) + 1) →
      (∀ q, (∃ a : ℝ, cpart true (ψ q) = Complex.I ^ (γ q) * (a : ℂ)) ∧
        (∃ a : ℝ, cpart false (ψ q) = Complex.I ^ (γ q + 1) * (a : ℂ))) →
      ∃ γ' : V3 → ℤ,
        ∀ q, (∃ a : ℝ, cpart true (APFOne.Mirror.runThrough L l ψ q) = Complex.I ^ (γ' q) * (a : ℂ)) ∧
          (∃ a : ℝ, cpart false (APFOne.Mirror.runThrough L l ψ q) = Complex.I ^ (γ' q + 1) * (a : ℂ)) := by
  induction l with
  | nil => intro γ ψ _ hψ; exact ⟨γ, hψ⟩
  | cons st l ih =>
    intro γ ψ hγ hψ
    cases st with
    | tick k =>
      simp only [APFOne.Mirror.runThrough]
      exact ih (fun q => γ (APFPaper6.MarkGrid.behind k q)) _ (shift_behind k γ hγ)
        (tick_classes k (L k) (hL k) γ hγ ψ hψ)
    | make q' s =>
      simp only [APFOne.Mirror.runThrough]
      exact ih γ _ hγ (make_classes q' s γ ψ hψ)
    | knock =>
      simp only [APFOne.Mirror.runThrough]
      refine ih (fun q => γ q + 1) _ (fun j q => by simp only [hγ j q]) (fun q => ?_)
      rw [cpart_iTurn, cpart_iTurn]
      exact ⟨cls_I _ _ (hψ q).1, cls_I _ _ (hψ q).2⟩

theorem weight_e1_ne : weight e1 ≠ 0 := by simp [weight, e1]

/-- Through links that are all even, every process of the bridge at `p` sends the state of `e1` alone to a state
whose off-corner has real part nought. -/
theorem process_off_corner (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2) (p : V3) (l : Ret L p) :
    (rhoOf (retAct L p l ⟨1, ⟨fun _ => (1, e1), ⟨fun _ => ⟨by norm_num, weight_e1_ne⟩, by simp⟩⟩⟩) 0 1).re = 0 := by
  rw [rho_act_single L p l e1 weight_e1_ne]
  obtain ⟨hγ, h1, _⟩ := start_classes p
  obtain ⟨γ', g⟩ := run_classes_any L hL l.1 _ _ hγ h1
  set X := APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p e1) p
  have hz := cls_orth (γ' p) _ _ (g p).1 (g p).2
  simp only [ket, vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Complex.re_ofReal_mul]
  have e : (cpart true X * star (cpart false X)).re = (star (cpart true X) * cpart false X).re := by
    simp [Complex.mul_re]
  rw [e, hz, mul_zero]

/-- A unitary sending `e1` to the line of (1, 1). -/
theorem turn_to_the_diagonal_unitary :
    APFTarget.ct (Matrix.of ![![(1 + Complex.I) / 2, -((1 + Complex.I) / 2)],
      ![(1 + Complex.I) / 2, (1 + Complex.I) / 2]]) *
      Matrix.of ![![(1 + Complex.I) / 2, -((1 + Complex.I) / 2)], ![(1 + Complex.I) / 2, (1 + Complex.I) / 2]] = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [APFTarget.ct, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
    first
    | linear_combination (1 / 2 : ℂ) * Complex.I_sq
    | linear_combination (-1 / 2 : ℂ) * Complex.I_sq

/-- It sends the state of `e1` to one whose off-corner is a half. -/
theorem turn_of_the_first_state (M : Matrix (Fin 2) (Fin 2) ℂ) (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
    (h11 : M 1 1 = 0) :
    (Matrix.of ![![(1 + Complex.I) / 2, -((1 + Complex.I) / 2)], ![(1 + Complex.I) / 2, (1 + Complex.I) / 2]] * M *
      APFTarget.ct (Matrix.of ![![(1 + Complex.I) / 2, -((1 + Complex.I) / 2)],
        ![(1 + Complex.I) / 2, (1 + Complex.I) / 2]])) 0 1 = 1 / 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, APFTarget.ct, h00, h01, h10, h11]
  simp
  linear_combination (-1 / 4 : ℂ) * Complex.I_sq

theorem rho_first (h : (∀ i : Fin 1, 0 ≤ ((fun _ => ((1 : ℚ), e1)) i).1 ∧ weight ((fun _ => ((1 : ℚ), e1)) i).2 ≠ 0) ∧
      ∑ i : Fin 1, ((fun _ => ((1 : ℚ), e1)) i).1 = 1) :
    rhoOf ⟨1, ⟨fun _ => (1, e1), h⟩⟩ 0 0 = 1 ∧ rhoOf ⟨1, ⟨fun _ => (1, e1), h⟩⟩ 0 1 = 0 ∧
      rhoOf ⟨1, ⟨fun _ => (1, e1), h⟩⟩ 1 0 = 0 ∧ rhoOf ⟨1, ⟨fun _ => (1, e1), h⟩⟩ 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [rhoOf, ket, vec, cpart, e1, weight, Complex.ext_iff]

/-- So, through links that are all even, the bridge's representation of row 112 does not meet KProcess read as
the unitary closure: no process comes nearer than a half to the unitary that sends `e1` to the line of (1, 1). -/
theorem where_every_link_is_even_the_bridge_does_not_meet_KProcessUnitary
    (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2) (p : V3) :
    ¬ APFTarget.KProcessUnitary ({ n := 2, ρ := rhoOf, e := effOf L p, effects_pos := effects_pos L p, states_density := states_density, meas_sum := fun m => meas_sum L p m, weight_trace := fun s x => weight_trace L p s x } : APFTarget.SoundRep (bridge L p)) (procs L p) := by
  intro hK
  obtain ⟨l, hl⟩ := hK _ turn_to_the_diagonal_unitary (1 / 2) (by norm_num)
  have h := (hl ⟨1, ⟨fun _ => (1, e1), ⟨fun _ => ⟨by norm_num, weight_e1_ne⟩, by simp⟩⟩⟩ 0 1).1
  obtain ⟨r00, r01, r10, r11⟩ := rho_first ⟨fun _ => ⟨by norm_num, weight_e1_ne⟩, by simp⟩
  change |(rhoOf (retAct L p l ⟨1, ⟨fun _ => (1, e1), ⟨fun _ => ⟨by norm_num, weight_e1_ne⟩, by simp⟩⟩⟩) 0 1 -
    (Matrix.of ![![(1 + Complex.I) / 2, -((1 + Complex.I) / 2)], ![(1 + Complex.I) / 2, (1 + Complex.I) / 2]] *
      rhoOf ⟨1, ⟨fun _ => (1, e1), ⟨fun _ => ⟨by norm_num, weight_e1_ne⟩, by simp⟩⟩⟩ *
      APFTarget.ct (Matrix.of ![![(1 + Complex.I) / 2, -((1 + Complex.I) / 2)],
        ![(1 + Complex.I) / 2, (1 + Complex.I) / 2]])) 0 1).re| < 1 / 2 at h
  rw [Complex.sub_re, process_off_corner L hL p l, turn_of_the_first_state _ r00 r01 r10 r11] at h
  norm_num at h

/-- In particular at nought links. -/
theorem at_nought_links_the_bridge_does_not_meet_KProcessUnitary (p : V3) :
    ¬ APFTarget.KProcessUnitary ({ n := 2, ρ := rhoOf, e := effOf (fun _ _ => 0) p, effects_pos := effects_pos (fun _ _ => 0) p, states_density := states_density, meas_sum := fun m => meas_sum (fun _ _ => 0) p m, weight_trace := fun s x => weight_trace (fun _ _ => 0) p s x } : APFTarget.SoundRep (bridge (fun _ _ => 0) p)) (procs (fun _ _ => 0) p) :=
  where_every_link_is_even_the_bridge_does_not_meet_KProcessUnitary _ (fun _ _ => Or.inl rfl) p

end APFSib.EvenLinksProcesses
