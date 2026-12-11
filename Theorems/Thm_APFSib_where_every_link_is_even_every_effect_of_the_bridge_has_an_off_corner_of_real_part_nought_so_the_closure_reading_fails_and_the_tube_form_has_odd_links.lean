/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_where_every_link_is_even_every_effect_of_the_bridge_has_an_off_corner_of_real_part_nought_so_the_closure_reading_fails_and_the_tube_form_has_odd_links
title: Through links that are all even, in particular at nought links, every row a list with no making reads has its two entries a quarter turn apart, so every effect of the bridge has an off-corner of real part nought, no effect comes nearer than a half to the matrix with a half in every entry, and the bridge's representation fails the closure reading; the tube form has odd links, and under it a row read at the origin breaks the pattern
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 16:28 Pacific: "Proceed" (Amendment F, item 3 of Sib's half:
 saturation under the closure reading; the effect clause is the part left open). The author, 15:49: "Mixtures of
 raw states only". The builder's row 112 (the bridge, row, effOf and the representation's four fields) and row 114
 (cpart_tick_true, cpart_tick_false, cpart_nought). Row 107 (Near, KSaturationClosure). Sib's row 108 (four ticks
 at the origin under the tube form).
status: Theorems about the bridge as the builder filed it. The place p is free; the links are free but for the
 hypothesis that every link is nought or a half turn.
statement: in words.
 1. Classes. A complex number is in class n if it is a real multiple of i to the n. A number in class n plus a
    real multiple of i times one in class n + 1 is in class n; i times a number in class n is in class n + 1;
    and the conjugate of a number in class n times one in class n + 1 has real part nought.
 2. Where every link is nought or a half turn, one tick keeps this pattern of a field: at each place the part
    with the axis is in a class fixed by the place, the part against it one class higher, and the class two
    places ahead along any axis one more than two places behind. A knock raises every class by one.
 3. So a list with no making keeps the pattern, for the two fields read from the two parts of a number held at
    p, the second field's classes one above the first's.
 4. So every row such a list reads, at any place and side, has its two entries a quarter turn apart; every effect
    of the bridge has an off-corner of real part nought; no effect comes nearer than a half, entry by entry, to
    the positive contraction with a half in every entry; and the bridge's representation of row 112 fails the
    closure reading. In particular at nought links.
 5. The tube form has a link of a quarter turn, so none of 2 to 4 is said of it; and under it, four ticks along
    the second axis and the first, twice, read at the origin against the axis, give a row whose entries are not a
    quarter turn apart.
note: The failure is typed for the representation of row 112. By hand it holds for any representation obtained from
 it by a unitary or an antiunitary map, since the effects then lie in a hyperplane through nought. Nothing here says
 whether the closure reading holds under the tube form. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFBridge_the_bridges_processes_at_a_place_each_act_through_one_kraus_operator_so_item_vi_holds_two_ticks_along_an_axis_move_a_state_and_KProcess_fails
import Theorems.Thm_APFSib_under_the_tube_form_at_the_origin_four_lines_off_the_right_angles_are_singled_out_by_lists_in_the_plane_of_four_six_and_eight_ticks_one_where_the_two_parts_sum_to_nought
set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links

namespace APFSib.EvenLinks
open APFBridge

theorem I_zpow_succ (n : ℤ) : Complex.I ^ (n + 1) = Complex.I ^ n * Complex.I :=
  zpow_add_one₀ Complex.I_ne_zero n

theorem cls_zero (n : ℤ) : ∃ a : ℝ, (0 : ℂ) = Complex.I ^ n * (a : ℂ) := ⟨0, by simp⟩

theorem cls_real_mul (n : ℤ) (z : ℂ) (c : ℝ) (h : ∃ a : ℝ, z = Complex.I ^ n * (a : ℂ)) :
    ∃ a : ℝ, (c : ℂ) * z = Complex.I ^ n * (a : ℂ) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨c * a, by push_cast; ring⟩

theorem cls_add (n : ℤ) (z w : ℂ) (hz : ∃ a : ℝ, z = Complex.I ^ n * (a : ℂ))
    (hw : ∃ a : ℝ, w = Complex.I ^ (n + 1) * (a : ℂ)) (σ : ℝ) :
    ∃ a : ℝ, z + (σ : ℂ) * (Complex.I * w) = Complex.I ^ n * (a : ℂ) := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hw
  refine ⟨a - σ * b, ?_⟩
  rw [I_zpow_succ]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cls_I (n : ℤ) (z : ℂ) (h : ∃ a : ℝ, z = Complex.I ^ n * (a : ℂ)) :
    ∃ a : ℝ, Complex.I * z = Complex.I ^ (n + 1) * (a : ℂ) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [I_zpow_succ]; ring⟩

theorem star_I_zpow_mul (n : ℤ) : star (Complex.I ^ n) * Complex.I ^ n = 1 := by
  rw [Complex.star_def, map_zpow₀, Complex.conj_I, ← mul_zpow]
  simp

theorem cls_orth (n : ℤ) (z w : ℂ) (hz : ∃ a : ℝ, z = Complex.I ^ n * (a : ℂ))
    (hw : ∃ a : ℝ, w = Complex.I ^ (n + 1) * (a : ℂ)) : (star z * w).re = 0 := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hw
  have e : star (Complex.I ^ n * (a : ℂ)) * (Complex.I ^ (n + 1) * (b : ℂ)) =
      (star (Complex.I ^ n) * Complex.I ^ n) * Complex.I * ((a * b : ℝ) : ℂ) := by
    rw [I_zpow_succ, star_mul']
    have ha : star (a : ℂ) = (a : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    rw [ha]
    push_cast
    ring
  rw [e, star_I_zpow_mul, one_mul, Complex.mul_re]
  simp

theorem cls_two_up (n : ℤ) (z : ℂ) (h : ∃ a : ℝ, z = Complex.I ^ n * (a : ℂ)) :
    ∃ a : ℝ, z = Complex.I ^ (n + 1 + 1) * (a : ℂ) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨-a, ?_⟩
  rw [I_zpow_succ, I_zpow_succ]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem link_real (v : ZMod 4) (h : v = 0 ∨ v = 2) : ∃ c : ℝ, Complex.I ^ v.val = (c : ℂ) := by
  rcases h with rfl | rfl
  · exact ⟨1, by simp⟩
  · refine ⟨-1, ?_⟩
    rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
    push_cast
    ring

theorem link_real_neg (v : ZMod 4) (h : v = 0 ∨ v = 2) : ∃ c : ℝ, Complex.I ^ (-v).val = (c : ℂ) := by
  rcases h with rfl | rfl
  · exact link_real 0 (Or.inl rfl)
  · exact link_real (-2) (Or.inr rfl)

theorem behind_ahead_comm (k j : Fin 3) (q : V3) :
    APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.ahead j q) =
      APFPaper6.MarkGrid.ahead j (APFPaper6.MarkGrid.behind k q) := by
  fin_cases k <;> fin_cases j <;> simp [APFPaper6.MarkGrid.behind, APFPaper6.MarkGrid.ahead]

theorem behind_behind_comm (k j : Fin 3) (q : V3) :
    APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.behind j q) =
      APFPaper6.MarkGrid.behind j (APFPaper6.MarkGrid.behind k q) := by
  fin_cases k <;> fin_cases j <;> simp [APFPaper6.MarkGrid.behind]

/-- One tick through links that are all even keeps the classes: each part of the number at a place is a real
multiple of a power of i fixed by the place, the part against the axis one power higher. -/
theorem tick_classes (k : Fin 3) (lnk : V3 → ZMod 4) (hL : ∀ q, lnk q = 0 ∨ lnk q = 2) (γ : V3 → ℤ)
    (hγ : ∀ j q, γ (APFPaper6.MarkGrid.ahead j q) = γ (APFPaper6.MarkGrid.behind j q) + 1)
    (ψ : V3 → Num4)
    (hψ : ∀ q, (∃ a : ℝ, cpart true (ψ q) = Complex.I ^ (γ q) * (a : ℂ)) ∧
      (∃ a : ℝ, cpart false (ψ q) = Complex.I ^ (γ q + 1) * (a : ℂ))) :
    ∀ q, (∃ a : ℝ, cpart true (tickThrough k lnk ψ q) =
        Complex.I ^ (γ (APFPaper6.MarkGrid.behind k q)) * (a : ℂ)) ∧
      (∃ a : ℝ, cpart false (tickThrough k lnk ψ q) =
        Complex.I ^ (γ (APFPaper6.MarkGrid.behind k q) + 1) * (a : ℂ)) := by
  intro q
  refine ⟨?_, ?_⟩
  · rw [cpart_tick_true]
    obtain ⟨c, hc⟩ := link_real _ (hL (APFPaper6.MarkGrid.behind k q))
    rw [hc]
    apply cls_real_mul
    obtain ⟨h1, h2⟩ := hψ (APFPaper6.MarkGrid.behind k q)
    have := cls_add _ _ _ h1 h2 1
    simpa using this
  · rw [cpart_tick_false]
    obtain ⟨c, hc⟩ := link_real_neg _ (hL q)
    rw [hc, ← hγ k q]
    apply cls_real_mul
    obtain ⟨h1, h2⟩ := hψ (APFPaper6.MarkGrid.ahead k q)
    have := cls_add _ _ _ h1 h2 (-1)
    simpa [sub_eq_add_neg] using this


theorem shift_behind (k : Fin 3) (γ : V3 → ℤ)
    (hγ : ∀ j q, γ (APFPaper6.MarkGrid.ahead j q) = γ (APFPaper6.MarkGrid.behind j q) + 1) :
    ∀ j q, γ (APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.ahead j q)) =
      γ (APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.behind j q)) + 1 := by
  intro j q
  rw [behind_ahead_comm, behind_behind_comm]
  exact hγ j (APFPaper6.MarkGrid.behind k q)

/-- A list with no making, through links that are all even, keeps the classes of the two fields read from the two
parts of a number held at a place, the second one power of i above the first. -/
theorem run_classes (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2)
    (l : List APFOne.Mirror.OneStep) (hl : NoMake l) :
    ∀ (γ : V3 → ℤ) (ψ χ : V3 → Num4),
      (∀ j q, γ (APFPaper6.MarkGrid.ahead j q) = γ (APFPaper6.MarkGrid.behind j q) + 1) →
      (∀ q, (∃ a : ℝ, cpart true (ψ q) = Complex.I ^ (γ q) * (a : ℂ)) ∧
        (∃ a : ℝ, cpart false (ψ q) = Complex.I ^ (γ q + 1) * (a : ℂ))) →
      (∀ q, (∃ a : ℝ, cpart true (χ q) = Complex.I ^ (γ q + 1) * (a : ℂ)) ∧
        (∃ a : ℝ, cpart false (χ q) = Complex.I ^ (γ q + 1 + 1) * (a : ℂ))) →
      ∃ γ' : V3 → ℤ,
        (∀ q, (∃ a : ℝ, cpart true (APFOne.Mirror.runThrough L l ψ q) = Complex.I ^ (γ' q) * (a : ℂ)) ∧
          (∃ a : ℝ, cpart false (APFOne.Mirror.runThrough L l ψ q) = Complex.I ^ (γ' q + 1) * (a : ℂ))) ∧
        (∀ q, (∃ a : ℝ, cpart true (APFOne.Mirror.runThrough L l χ q) = Complex.I ^ (γ' q + 1) * (a : ℂ)) ∧
          (∃ a : ℝ, cpart false (APFOne.Mirror.runThrough L l χ q) =
            Complex.I ^ (γ' q + 1 + 1) * (a : ℂ))) := by
  induction l with
  | nil => intro γ ψ χ _ hψ hχ; exact ⟨γ, hψ, hχ⟩
  | cons st l ih =>
    intro γ ψ χ hγ hψ hχ
    have ih' := ih (noMake_tail hl)
    cases st with
    | tick k =>
      simp only [APFOne.Mirror.runThrough]
      have hγ1 : ∀ j q, (fun q => γ q + 1) (APFPaper6.MarkGrid.ahead j q) =
          (fun q => γ q + 1) (APFPaper6.MarkGrid.behind j q) + 1 := by
        intro j q; simp only [hγ j q]
      exact ih' (fun q => γ (APFPaper6.MarkGrid.behind k q)) _ _ (shift_behind k γ hγ)
        (tick_classes k (L k) (hL k) γ hγ ψ hψ)
        (tick_classes k (L k) (hL k) (fun q => γ q + 1) hγ1 χ hχ)
    | make q' s => exact absurd rfl (hl _ (List.mem_cons_self) q' s)
    | knock =>
      simp only [APFOne.Mirror.runThrough]
      refine ih' (fun q => γ q + 1) _ _ (fun j q => by simp only [hγ j q]) (fun q => ?_) (fun q => ?_)
      · rw [cpart_iTurn, cpart_iTurn]
        exact ⟨cls_I _ _ (hψ q).1, cls_I _ _ (hψ q).2⟩
      · rw [cpart_iTurn, cpart_iTurn]
        exact ⟨cls_I _ _ (hχ q).1, cls_I _ _ (hχ q).2⟩


/-- The two fields read from the two parts of a number held at `p` start in their classes. -/
theorem start_classes (p : V3) :
    (∀ j q, (fun q : V3 => ((q.x + q.y + q.z) - (p.x + p.y + p.z)) / 2) (APFPaper6.MarkGrid.ahead j q) =
      (fun q : V3 => ((q.x + q.y + q.z) - (p.x + p.y + p.z)) / 2) (APFPaper6.MarkGrid.behind j q) + 1) ∧
    (∀ q, (∃ a : ℝ, cpart true (APFPaper6.MarkGrid.onlyAt p e1 q) =
        Complex.I ^ (((q.x + q.y + q.z) - (p.x + p.y + p.z)) / 2) * (a : ℂ)) ∧
      (∃ a : ℝ, cpart false (APFPaper6.MarkGrid.onlyAt p e1 q) =
        Complex.I ^ (((q.x + q.y + q.z) - (p.x + p.y + p.z)) / 2 + 1) * (a : ℂ))) ∧
    (∀ q, (∃ a : ℝ, cpart true (APFPaper6.MarkGrid.onlyAt p e2 q) =
        Complex.I ^ (((q.x + q.y + q.z) - (p.x + p.y + p.z)) / 2 + 1) * (a : ℂ)) ∧
      (∃ a : ℝ, cpart false (APFPaper6.MarkGrid.onlyAt p e2 q) =
        Complex.I ^ (((q.x + q.y + q.z) - (p.x + p.y + p.z)) / 2 + 1 + 1) * (a : ℂ))) := by
  refine ⟨?_, fun q => ?_, fun q => ?_⟩
  · intro j q
    fin_cases j <;> simp only [APFPaper6.MarkGrid.ahead, APFPaper6.MarkGrid.behind] <;> omega
  · by_cases h : q = p
    · subst h
      have e0 : ((q.x + q.y + q.z) - (q.x + q.y + q.z)) / 2 = 0 := by omega
      rw [e0]
      simp only [APFPaper6.MarkGrid.onlyAt, if_true]
      refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
      · apply Complex.ext <;> simp [cpart, e1]
      · apply Complex.ext <;> simp [cpart, e1]
    · simp only [APFPaper6.MarkGrid.onlyAt, h, if_false, cpart_nought]
      exact ⟨cls_zero _, cls_zero _⟩
  · by_cases h : q = p
    · subst h
      have e0 : ((q.x + q.y + q.z) - (q.x + q.y + q.z)) / 2 = 0 := by omega
      rw [e0]
      simp only [APFPaper6.MarkGrid.onlyAt, if_true]
      refine ⟨⟨0, ?_⟩, cls_two_up 0 _ ⟨1, ?_⟩⟩
      · apply Complex.ext <;> simp [cpart, e2]
      · apply Complex.ext <;> simp [cpart, e2]
    · simp only [APFPaper6.MarkGrid.onlyAt, h, if_false, cpart_nought]
      exact ⟨cls_zero _, cls_zero _⟩

/-- So, through links that are all even, the row a list with no making reads at any place and side has its two
entries a quarter turn apart: the real part of the first's conjugate times the second is nought. -/
theorem row_orth (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2)
    (l : List APFOne.Mirror.OneStep) (hl : NoMake l) (p q : V3) (s : Bool) :
    (star (row L l p q s 0) * row L l p q s 1).re = 0 := by
  obtain ⟨hγ, h1, h2⟩ := start_classes p
  obtain ⟨γ', g1, g2⟩ := run_classes L hL l hl _ _ _ hγ h1 h2
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases s
  · exact cls_orth (γ' q + 1) _ _ (g1 q).2 (g2 q).2
  · exact cls_orth (γ' q) _ _ (g1 q).1 (g2 q).1

/-- So every effect of the bridge, through links that are all even, has an off-corner with real part nought. -/
theorem effOf_off_corner (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2) (p : V3) (x : Eff p) :
    (effOf L p x 0 1).re = 0 := by
  simp only [effOf, outer]
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  rw [Finset.sum_eq_zero (fun o _ => row_orth L hL x.1.1 x.1.2 p o.1.1 o.2), mul_zero]



/-- The matrix with a half in every entry: the pure state of (1, 1) over root two. -/
theorem half_everywhere_outer :
    (Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]]) = outer ![(1 + Complex.I) / 2, (1 + Complex.I) / 2] := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [outer] <;> linear_combination (1 / 4 : ℂ) * Complex.I_sq

theorem one_sub_half_everywhere_outer :
    (1 - Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]]) =
      outer ![(1 + Complex.I) / 2, -((1 + Complex.I) / 2)] := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [outer] <;> linear_combination (1 / 4 : ℂ) * Complex.I_sq

/-- It is a positive contraction. -/
theorem half_everywhere_pos_contraction :
    APFTarget.PosContraction (Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]]) := by
  refine ⟨?_, ?_⟩
  · rw [half_everywhere_outer]; exact pos_outer _
  · rw [one_sub_half_everywhere_outer]; exact pos_outer _

/-- Through links that are all even, no effect of the bridge at `p` comes nearer than a half to it, entry by
entry. -/
theorem where_every_link_is_even_no_effect_comes_nearer_than_a_half_to_the_half_everywhere
    (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2) (p : V3) (x : Eff p) :
    ¬ APFTarget.Near (1 / 2) (effOf L p x) (Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]]) := by
  intro h
  have h01 := (h 0 1).1
  rw [Complex.sub_re, effOf_off_corner L hL p x] at h01
  simp at h01

/-- So, through links that are all even, the bridge's representation of row 112 fails the effect clause of the
closure reading, and with it KSaturationClosure. -/
theorem where_every_link_is_even_the_bridge_fails_the_closure_reading
    (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2) (p : V3) :
    ∃ R : APFTarget.SoundRep (bridge L p), R.n = 2 ∧ ¬ APFTarget.KSaturationClosure R :=
  ⟨{ n := 2
     ρ := rhoOf
     e := effOf L p
     effects_pos := effects_pos L p
     states_density := states_density
     meas_sum := fun m => meas_sum L p m
     weight_trace := fun s x => weight_trace L p s x }, rfl,
   fun hK => by
     obtain ⟨x, hx⟩ := hK.1 _ half_everywhere_pos_contraction (1 / 2) (by norm_num)
     exact where_every_link_is_even_no_effect_comes_nearer_than_a_half_to_the_half_everywhere L hL p x hx⟩

/-- In particular at nought links. -/
theorem at_nought_links_the_bridge_fails_the_closure_reading (p : V3) :
    ∃ R : APFTarget.SoundRep (bridge (fun _ _ => 0) p), R.n = 2 ∧ ¬ APFTarget.KSaturationClosure R :=
  where_every_link_is_even_the_bridge_fails_the_closure_reading _ (fun _ _ => Or.inl rfl) p

/-- The tube form has a link that is odd, so none of this is said of it. -/
theorem the_tube_form_has_an_odd_link : APFOne.TubeForm.tubeFormLinks 1 ⟨1, 0, 0⟩ = 1 := by
  decide


/-- Under the tube form the classes do not hold: four ticks along the second axis and the first, twice, read at
the origin against the axis, give a row whose entries are not a quarter turn apart. -/
theorem under_the_tube_form_a_row_read_at_the_origin_has_entries_not_a_quarter_turn_apart :
    (star (row APFOne.TubeForm.tubeFormLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0) *
      row APFOne.TubeForm.tubeFormLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 1).re = -2 := by
  simp only [row, Matrix.cons_val_zero, Matrix.cons_val_one,
    APFSib.TubeFirstTest.four_ticks_alternating_from_the_second_axis_at_the_origin]
  simp [cpart, e1, e2]
  norm_num

end APFSib.EvenLinks
