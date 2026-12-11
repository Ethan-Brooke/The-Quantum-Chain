/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_a_word_cannot_see_a_half_turn_through_every_square_or_a_checkerboard_of_opposite_quarter_turns_and_where_twice_the_links_are_such_a_pattern_every_effect_is_real
title: A word of the bridge cannot see a half turn through every square of a plane, or a checkerboard of opposite quarter turns: added to any links, such a pattern changes no effect at any place. Through the links turned over, every off-corner is the negative of the conjugate. So where twice the links are such a pattern, in particular under a quarter turn through every square of one plane, every effect has an off-corner of real part nought and the bridge fails the closure reading
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 19:00 Pacific: "There is physics between us and the answer - let's
 find it!", and 19:37: "Yes, proceed", on this seat's offer to type that a half turn through every square changes
 no effect and that the effects are real wherever twice the flux is uniform. This seat's evidence outside Lean
 (19:10 to 19:40): identical sharpness tables, in eight directions to 11 ticks, for nought links and a half turn
 through every square, for the tube form with and without it, and for a quarter turn through every square and a
 checkerboard of half turns. The record's mirror theorem (runThrough_mirror, Thm_APFOne_a_word_through_links_reads_a_
 numbers_mirror...) and turn theorem (runThrough_turned, make_turnAtEach, knock_turnAtEach); the bridge, row 112;
 row 119 (half_everywhere_pos_contraction). That file's status line of 11-27: a script found that a quarter turn on
 every square of one plane leaves the mirror unseen, not typed there.
status: Theorems about the bridge as the builder filed it. The links are free; the patterns are named in the
 statements. Nothing is derived from the inputs.
statement: in words. A pattern D is a count at each link that, for each axis k, repeats every two places along
 every axis, and with the next link along k sums to nought.
 1. One tick, and so any list of steps, makings and knocks included, through links with D added is the list through
    the links, turned at each place by a count that repeats every two places along every axis.
 2. So every effect of the bridge, at every place, is the same matrix through the links and through the links with
    D added.
 3. Through the links turned over, the off-corner of every effect is the negative of the conjugate of the
    off-corner through the links.
 4. So where twice the links are such a pattern, every effect has an off-corner of real part nought; no effect
    comes nearer than a half to the matrix with a half in every entry; and the bridge's representation fails the
    closure reading.
 5. A quarter turn through every square of the plane of the first two axes (loop count one there, nought in the
    other planes) meets 4.
 6. A half turn through every square of that plane is such a pattern: added to any links, it changes no effect; in
    particular the tube form with it added gives every effect as the tube form does.
 7. A checkerboard of opposite quarter turns through the squares of that plane (loop counts three and one
    alternately) is such a pattern too, and changes no effect.
note: 4 is a sufficient condition on the links as given; a turn of the links at each place, which leaves every
 effect, is not typed into it here. Twice the tube form's links are not such a pattern, and row 119 shows the tube
 form is not real. Whether every link field whose effects are all real has twice its links such a pattern, up to a
 turn at each place, is not typed; this seat's runs found no exception. Nothing here says whether the closure
 reading holds under the tube form. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_where_every_link_is_even_every_effect_of_the_bridge_has_an_off_corner_of_real_part_nought_so_the_closure_reading_fails_and_the_tube_form_has_odd_links
import Theorems.Thm_APFOne_a_word_through_links_reads_a_numbers_mirror_as_the_word_through_the_links_turned_over_so_where_every_loop_count_is_nought_or_a_half_turn_no_word_sees_the_mirror
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFSib.Invisible
open APFBridge

/-- One tick through links with an invisible pattern added, on a field turned at each place by a count that
repeats every two places along the axis, is the tick through the links, turned at each place. -/
theorem tick_twisted (k : Fin 3) (lnk D θ : V3 → ZMod 4) (hθ : ∀ q, θ (ahead k (ahead k q)) = θ q)
    (hD : ∀ q, D q + D (ahead k q) = 0) (ψ : V3 → Num4) :
    tickThrough k (fun q => lnk q + D q) (turnAtEach θ ψ) =
      turnAtEach (fun q => θ (behind k q) + D (behind k q)) (tickThrough k lnk ψ) := by
  funext p
  rw [APFOne.Mirror.tickThrough_eq]
  simp only [turnAtEach]
  rw [APFOne.Mirror.tickThrough_eq]
  rw [relay_iPow, relay_iPow, ← iPow_add, ← iPow_add, iPow_trueFrom, ← iPow_add, ← iPow_add]
  have h1 : θ (ahead k p) = θ (behind k p) := by
    have := hθ (behind k p)
    rwa [ahead_behind] at this
  have h2 : D (behind k p) = -D p := by
    have := hD (behind k p)
    rw [ahead_behind] at this
    linear_combination this
  rw [h1, h2]
  congr 2 <;> ring

theorem periodic_behind (k : Fin 3) (θ D : V3 → ZMod 4) (hθ : ∀ j q, θ (ahead j (ahead j q)) = θ q)
    (hD : ∀ j q, D (ahead j (ahead j q)) = D q) :
    ∀ j q, (fun q => θ (behind k q) + D (behind k q)) (ahead j (ahead j q)) =
      (fun q => θ (behind k q) + D (behind k q)) q := by
  intro j q
  simp only
  rw [APFSib.EvenLinks.behind_ahead_comm, APFSib.EvenLinks.behind_ahead_comm, hθ, hD]

/-- A list of steps through the links with an invisible pattern added is the list through the links, turned at
each place by a count that depends on the place's parities alone. -/
theorem run_twisted (L D : APFOne.Quarter.LinksQ) (hD1 : ∀ k j q, D k (ahead j (ahead j q)) = D k q)
    (hD2 : ∀ k q, D k q + D k (ahead k q) = 0) (l : List APFOne.Mirror.OneStep) :
    ∀ θ : V3 → ZMod 4, (∀ j q, θ (ahead j (ahead j q)) = θ q) →
      ∃ θ' : V3 → ZMod 4, (∀ j q, θ' (ahead j (ahead j q)) = θ' q) ∧
        ∀ ψ : V3 → Num4, APFOne.Mirror.runThrough (fun k q => L k q + D k q) l (turnAtEach θ ψ) =
          turnAtEach θ' (APFOne.Mirror.runThrough L l ψ) := by
  induction l with
  | nil => intro θ hθ; exact ⟨θ, hθ, fun ψ => rfl⟩
  | cons st l ih =>
    intro θ hθ
    cases st with
    | tick k =>
      obtain ⟨θ', hθ', h⟩ := ih (fun q => θ (behind k q) + D k (behind k q))
        (periodic_behind k θ (D k) hθ (hD1 k))
      refine ⟨θ', hθ', fun ψ => ?_⟩
      simp only [APFOne.Mirror.runThrough]
      rw [tick_twisted k (L k) (D k) θ (fun q => hθ k q) (hD2 k) ψ, h]
    | make q s =>
      obtain ⟨θ', hθ', h⟩ := ih θ hθ
      refine ⟨θ', hθ', fun ψ => ?_⟩
      simp only [APFOne.Mirror.runThrough]
      rw [APFOne.Mirror.make_turnAtEach, h]
    | knock =>
      obtain ⟨θ', hθ', h⟩ := ih θ hθ
      refine ⟨θ', hθ', fun ψ => ?_⟩
      simp only [APFOne.Mirror.runThrough]
      rw [APFOne.Mirror.knock_turnAtEach, h]

theorem cpart_iterate (s : Bool) (m : ℕ) (X : Num4) : cpart s (iTurn^[m] X) = Complex.I ^ m * cpart s X := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', cpart_iTurn, ih, pow_succ]; ring

theorem cpart_iPow (s : Bool) (n : ZMod 4) (X : Num4) : cpart s (iPow n X) = Complex.I ^ n.val * cpart s X :=
  cpart_iterate s n.val X

theorem star_I_pow_mul (m : ℕ) : star (Complex.I ^ m) * Complex.I ^ m = 1 := by
  rw [star_pow, ← mul_pow]
  simp [Complex.conj_I]

/-- So, through the links with an invisible pattern added, every effect of the bridge is the same matrix. -/
theorem effOf_invisible (L D : APFOne.Quarter.LinksQ) (hD1 : ∀ k j q, D k (ahead j (ahead j q)) = D k q)
    (hD2 : ∀ k q, D k q + D k (ahead k q) = 0) (p : V3) (x : Eff p) :
    effOf (fun k q => L k q + D k q) p x = effOf L p x := by
  obtain ⟨θ', -, h⟩ := run_twisted L D hD1 hD2 x.1.1 (fun _ => 0) (fun _ _ => rfl)
  have h0 : ∀ ψ : V3 → Num4, turnAtEach (fun _ => (0 : ZMod 4)) ψ = ψ := fun ψ => rfl
  funext i j
  simp only [effOf]
  congr 1
  refine Finset.sum_congr rfl (fun o _ => ?_)
  have ha : ∀ v : Num4, cpart o.2 (APFOne.Mirror.runThrough (fun k q => L k q + D k q) x.1.1
      (APFPaper6.MarkGrid.onlyAt p v) o.1.1) =
        Complex.I ^ (θ' o.1.1).val * cpart o.2 (APFOne.Mirror.runThrough L x.1.1 (APFPaper6.MarkGrid.onlyAt p v) o.1.1) := by
    intro v
    rw [← h0 (APFPaper6.MarkGrid.onlyAt p v), h, h0]
    simp only [turnAtEach]
    rw [cpart_iPow]
  have hr : ∀ i : Fin 2, row (fun k q => L k q + D k q) x.1.1 p o.1.1 o.2 i =
      Complex.I ^ (θ' o.1.1).val * row L x.1.1 p o.1.1 o.2 i := by
    intro i
    fin_cases i <;> simp [row, ha]
  simp only [outer, hr, star_mul]
  calc star (row L x.1.1 p o.1.1 o.2 i) * star (Complex.I ^ (θ' o.1.1).val) *
        (Complex.I ^ (θ' o.1.1).val * row L x.1.1 p o.1.1 o.2 j)
      = (star (Complex.I ^ (θ' o.1.1).val) * Complex.I ^ (θ' o.1.1).val) *
          (star (row L x.1.1 p o.1.1 o.2 i) * row L x.1.1 p o.1.1 o.2 j) := by ring
    _ = _ := by rw [star_I_pow_mul, one_mul]

/-- The mirror of a number conjugates its part with the axis and turns over the conjugate of the other. -/
theorem cpart_mirrorNum_true (Y : Num4) : cpart true (APFOne.Mirror.mirrorNum Y) = star (cpart true Y) := by
  apply Complex.ext <;> simp [cpart, APFOne.Mirror.mirrorNum]

theorem cpart_mirrorNum_false (Y : Num4) : cpart false (APFOne.Mirror.mirrorNum Y) = -star (cpart false Y) := by
  apply Complex.ext <;> simp [cpart, APFOne.Mirror.mirrorNum]

theorem mirror_onlyAt (n : ZMod 4) (p : V3) (v : Num4) :
    APFOne.Mirror.mirror n (APFPaper6.MarkGrid.onlyAt p v) =
      APFPaper6.MarkGrid.onlyAt p (iPow (n + ((p.x + p.y + p.z : ℤ) : ZMod 4)) (APFOne.Mirror.mirrorNum v)) := by
  funext q
  by_cases h : q = p
  · subst h; simp [APFOne.Mirror.mirror, APFPaper6.MarkGrid.onlyAt]
  · simp [APFOne.Mirror.mirror, APFPaper6.MarkGrid.onlyAt, h, APFOne.Mirror.mirrorNum_zero, iPow_zero_num]

theorem onlyAt_iPow (c : ZMod 4) (p : V3) (v : Num4) :
    APFPaper6.MarkGrid.onlyAt p (iPow c v) = turnAtEach (fun _ => c) (APFPaper6.MarkGrid.onlyAt p v) := by
  funext q
  by_cases h : q = p
  · subst h; simp [turnAtEach, APFPaper6.MarkGrid.onlyAt]
  · simp [turnAtEach, APFPaper6.MarkGrid.onlyAt, h, iPow_zero_num]

theorem run_common_turn (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (c : ZMod 4) (ψ : V3 → Num4) :
    APFOne.Mirror.runThrough L l (turnAtEach (fun _ => c) ψ) = turnAtEach (fun _ => c) (APFOne.Mirror.runThrough L l ψ) := by
  have e : APFOne.Quarter.turnLinksAll (fun _ => c) L = L := by
    funext k
    exact turnLinks_const k c (L k)
  have h := APFOne.Mirror.runThrough_turned (fun _ => c) L l ψ
  rw [e] at h
  exact h

theorem run_e1 (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p : V3) :
    APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p e1) =
      APFOne.Mirror.mirror (-((p.x + p.y + p.z : ℤ) : ZMod 4) + APFOne.Mirror.shiftOf l)
        (APFOne.Mirror.runThrough (APFOne.Mirror.negLinks L) l (APFPaper6.MarkGrid.onlyAt p e1)) := by
  have e : APFOne.Mirror.mirror (-((p.x + p.y + p.z : ℤ) : ZMod 4)) (APFPaper6.MarkGrid.onlyAt p e1) =
      APFPaper6.MarkGrid.onlyAt p e1 := by
    rw [mirror_onlyAt, neg_add_cancel]
    congr 1
  rw [← APFOne.Mirror.runThrough_mirror, e]

theorem run_e2 (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p : V3) :
    turnAtEach (fun _ => 2) (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p e2)) =
      APFOne.Mirror.mirror (-((p.x + p.y + p.z : ℤ) : ZMod 4) + APFOne.Mirror.shiftOf l)
        (APFOne.Mirror.runThrough (APFOne.Mirror.negLinks L) l (APFPaper6.MarkGrid.onlyAt p e2)) := by
  have e : APFOne.Mirror.mirror (-((p.x + p.y + p.z : ℤ) : ZMod 4)) (APFPaper6.MarkGrid.onlyAt p e2) =
      turnAtEach (fun _ => 2) (APFPaper6.MarkGrid.onlyAt p e2) := by
    rw [mirror_onlyAt, neg_add_cancel, ← onlyAt_iPow]
    congr 1
  rw [← APFOne.Mirror.runThrough_mirror, e, run_common_turn]

theorem cpart_mirror (s : Bool) (n : ZMod 4) (X : V3 → Num4) (q : V3) :
    cpart s (APFOne.Mirror.mirror n X q) =
      Complex.I ^ (n + ((q.x + q.y + q.z : ℤ) : ZMod 4)).val * cpart s (APFOne.Mirror.mirrorNum (X q)) := by
  simp only [APFOne.Mirror.mirror]
  rw [cpart_iPow]

/-- A word through the links turned over gives each outcome's off-corner the negative of the conjugate. -/
theorem outer_off_corner_negLinks (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p q : V3) (s : Bool) :
    outer (row L l p q s) 0 1 = -star (outer (row (APFOne.Mirror.negLinks L) l p q s) 0 1) := by
  set m : ZMod 4 := -((p.x + p.y + p.z : ℤ) : ZMod 4) + APFOne.Mirror.shiftOf l
  set c : ℕ := (m + ((q.x + q.y + q.z : ℤ) : ZMod 4)).val
  set Φ1 := APFOne.Mirror.runThrough (APFOne.Mirror.negLinks L) l (APFPaper6.MarkGrid.onlyAt p e1)
  set Φ2 := APFOne.Mirror.runThrough (APFOne.Mirror.negLinks L) l (APFPaper6.MarkGrid.onlyAt p e2)
  have hA : cpart s (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p e1) q) =
      Complex.I ^ c * cpart s (APFOne.Mirror.mirrorNum (Φ1 q)) := by
    rw [run_e1, cpart_mirror]
  have hB2 := congrArg (fun F => cpart s (F q)) (run_e2 L l p)
  simp only [turnAtEach] at hB2
  rw [cpart_iPow, cpart_mirror] at hB2
  have h2 : ((2 : ZMod 4).val) = 2 := rfl
  rw [h2, Complex.I_sq] at hB2
  have hB : cpart s (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p e2) q) =
      -(Complex.I ^ c * cpart s (APFOne.Mirror.mirrorNum (Φ2 q))) := by
    linear_combination -hB2
  have hu := star_I_pow_mul c
  simp only [outer, row, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hA, hB]
  cases s
  · rw [cpart_mirrorNum_false, cpart_mirrorNum_false]
    simp only [star_mul, star_neg, star_star]
    linear_combination (-(cpart false (Φ1 q) * star (cpart false (Φ2 q)))) * hu
  · rw [cpart_mirrorNum_true, cpart_mirrorNum_true]
    simp only [star_mul, star_star]
    linear_combination (-(cpart true (Φ1 q) * star (cpart true (Φ2 q)))) * hu

/-- So every effect's off-corner, through the links turned over, is the negative of the conjugate. -/
theorem effOf_off_corner_negLinks (L : APFOne.Quarter.LinksQ) (p : V3) (x : Eff p) :
    effOf L p x 0 1 = -star (effOf (APFOne.Mirror.negLinks L) p x 0 1) := by
  simp only [effOf]
  rw [Finset.sum_congr rfl (fun o _ => outer_off_corner_negLinks L x.1.1 p o.1.1 o.2), Finset.sum_neg_distrib,
    star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Where twice the links are an invisible pattern, every effect of the bridge has an off-corner of real part
nought. -/
theorem where_twice_the_links_are_invisible_every_off_corner_has_real_part_nought (L : APFOne.Quarter.LinksQ)
    (h1 : ∀ k j q, 2 * L k (ahead j (ahead j q)) = 2 * L k q) (h2 : ∀ k q, 2 * L k q + 2 * L k (ahead k q) = 0)
    (p : V3) (x : Eff p) : (effOf L p x 0 1).re = 0 := by
  have e : APFOne.Mirror.negLinks L = fun k q => L k q + -(2 * L k q) := by
    funext k q; simp only [APFOne.Mirror.negLinks]; ring
  have hinv := effOf_invisible L (fun k q => -(2 * L k q)) (fun k j q => by simp only [h1])
    (fun k q => by linear_combination -(h2 k q)) p x
  have hz := effOf_off_corner_negLinks L p x
  rw [e, hinv] at hz
  have hre := congrArg Complex.re hz
  rw [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
  linarith

/-- So no effect comes nearer than a half to the matrix with a half in every entry. -/
theorem where_twice_the_links_are_invisible_no_effect_comes_nearer_than_a_half_to_the_half_everywhere
    (L : APFOne.Quarter.LinksQ)
    (h1 : ∀ k j q, 2 * L k (ahead j (ahead j q)) = 2 * L k q) (h2 : ∀ k q, 2 * L k q + 2 * L k (ahead k q) = 0)
    (p : V3) (x : Eff p) :
    ¬ APFTarget.Near (1 / 2) (effOf L p x) (Matrix.of ![![(1 / 2 : ℂ), 1 / 2], ![1 / 2, 1 / 2]]) := by
  intro h
  have h01 := (h 0 1).1
  rw [Complex.sub_re, where_twice_the_links_are_invisible_every_off_corner_has_real_part_nought L h1 h2 p x] at h01
  simp at h01

/-- So the bridge's own representation fails the closure reading there. -/
theorem where_twice_the_links_are_invisible_the_bridge_fails_the_closure_reading (L : APFOne.Quarter.LinksQ)
    (h1 : ∀ k j q, 2 * L k (ahead j (ahead j q)) = 2 * L k q) (h2 : ∀ k q, 2 * L k q + 2 * L k (ahead k q) = 0)
    (p : V3) :
    ¬ APFTarget.KSaturationClosure ({ n := 2, ρ := rhoOf, e := effOf L p, effects_pos := effects_pos L p, states_density := states_density, meas_sum := fun m => meas_sum L p m, weight_trace := fun s x => weight_trace L p s x } : APFTarget.SoundRep (bridge L p)) := by
  intro hK
  obtain ⟨x, hx⟩ := hK.1 _ APFSib.EvenLinks.half_everywhere_pos_contraction (1 / 2) (by norm_num)
  exact where_twice_the_links_are_invisible_no_effect_comes_nearer_than_a_half_to_the_half_everywhere L h1 h2 p x hx

theorem four_is_nought : (4 : ZMod 4) = 0 := rfl

/-- A quarter turn through every square of the plane of the first two axes: loop count one there, nought in the
other two planes. -/
theorem a_quarter_turn_through_every_square_of_one_plane (q : V3) :
    APFOne.Quarter.loopCount (fun k q => if k = 1 then ((q.x : ℤ) : ZMod 4) else 0) 0 1 q = 1 ∧
      APFOne.Quarter.loopCount (fun k q => if k = 1 then ((q.x : ℤ) : ZMod 4) else 0) 0 2 q = 0 ∧
        APFOne.Quarter.loopCount (fun k q => if k = 1 then ((q.x : ℤ) : ZMod 4) else 0) 1 2 q = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [APFOne.Quarter.loopCount, APFPaper6.MarkGrid.ahead]

/-- Under it, every effect of the bridge has an off-corner of real part nought, and the bridge fails the closure
reading: twice its links are a half turn through every square of the plane, which is invisible. -/
theorem under_a_quarter_turn_through_every_square_of_one_plane_every_off_corner_has_real_part_nought (p : V3)
    (x : Eff p) : (effOf (fun k q => if k = 1 then ((q.x : ℤ) : ZMod 4) else 0) p x 0 1).re = 0 := by
  apply where_twice_the_links_are_invisible_every_off_corner_has_real_part_nought
  · intro k j q
    by_cases hk : k = 1
    · subst hk
      fin_cases j
      · simp [APFPaper6.MarkGrid.ahead]
        linear_combination four_is_nought
      · simp [APFPaper6.MarkGrid.ahead]
      · simp [APFPaper6.MarkGrid.ahead]
    · simp [hk]
  · intro k q
    by_cases hk : k = 1
    · subst hk
      simp [APFPaper6.MarkGrid.ahead]
      linear_combination (q.x : ZMod 4) * four_is_nought
    · simp [hk]

theorem under_a_quarter_turn_through_every_square_of_one_plane_the_bridge_fails_the_closure_reading (p : V3) :
    ¬ APFTarget.KSaturationClosure ({ n := 2, ρ := rhoOf, e := effOf (fun k q => if k = 1 then ((q.x : ℤ) : ZMod 4) else 0) p, effects_pos := effects_pos _ p, states_density := states_density, meas_sum := fun m => meas_sum _ p m, weight_trace := fun s x => weight_trace _ p s x } : APFTarget.SoundRep (bridge (fun k q => if k = 1 then ((q.x : ℤ) : ZMod 4) else 0) p)) := by
  intro hK
  obtain ⟨x, hx⟩ := hK.1 _ APFSib.EvenLinks.half_everywhere_pos_contraction (1 / 2) (by norm_num)
  have h := under_a_quarter_turn_through_every_square_of_one_plane_every_off_corner_has_real_part_nought p x
  have h01 := (hx 0 1).1
  rw [Complex.sub_re, h] at h01
  simp at h01

/-- A half turn through every square of the plane of the first two axes. -/
theorem a_half_turn_through_every_square_of_one_plane (q : V3) :
    APFOne.Quarter.loopCount (fun k q => if k = 1 then 2 * ((q.x : ℤ) : ZMod 4) else 0) 0 1 q = 2 := by
  simp [APFOne.Quarter.loopCount, APFPaper6.MarkGrid.ahead]
  ring

/-- Added to any links, it changes no effect of the bridge at any place. -/
theorem a_half_turn_through_every_square_of_one_plane_changes_no_effect (L : APFOne.Quarter.LinksQ) (p : V3)
    (x : Eff p) :
    effOf (fun k q => L k q + (if k = 1 then 2 * ((q.x : ℤ) : ZMod 4) else 0)) p x = effOf L p x := by
  apply effOf_invisible
  · intro k j q
    by_cases hk : k = 1
    · subst hk
      fin_cases j
      · simp [APFPaper6.MarkGrid.ahead]
        linear_combination four_is_nought
      · simp [APFPaper6.MarkGrid.ahead]
      · simp [APFPaper6.MarkGrid.ahead]
    · simp [hk]
  · intro k q
    by_cases hk : k = 1
    · subst hk
      simp [APFPaper6.MarkGrid.ahead]
      linear_combination (q.x : ZMod 4) * four_is_nought
    · simp [hk]

/-- In particular the tube form and the tube form with a half turn added through every square of one plane give
every effect alike. -/
theorem the_tube_form_with_a_half_turn_added_through_every_square_of_one_plane_gives_every_effect_alike (p : V3)
    (x : Eff p) :
    effOf (fun k q => APFOne.TubeForm.tubeFormLinks k q + (if k = 1 then 2 * ((q.x : ℤ) : ZMod 4) else 0)) p x =
      effOf APFOne.TubeForm.tubeFormLinks p x :=
  a_half_turn_through_every_square_of_one_plane_changes_no_effect _ p x

/-- A checkerboard of opposite quarter turns through the squares of the plane of the first two axes. -/
theorem a_checkerboard_of_opposite_quarter_turns (q : V3) :
    APFOne.Quarter.loopCount
      (fun k q => if k = 1 ∧ q.x % 2 = 1 then (if q.y % 2 = 0 then 3 else 1) else 0) 0 1 q =
        if (q.x + q.y) % 2 = 0 then 3 else 1 := by
  simp only [APFOne.Quarter.loopCount, APFPaper6.MarkGrid.ahead]
  by_cases hx : q.x % 2 = 1 <;> by_cases hy : q.y % 2 = 0
  · have h1 : ¬ (q.x + 1) % 2 = 1 := by omega
    have h2 : ¬ (q.x + q.y) % 2 = 0 := by omega
    simp [hx, hy, h1, h2]; decide
  · have h1 : ¬ (q.x + 1) % 2 = 1 := by omega
    have h2 : (q.x + q.y) % 2 = 0 := by omega
    simp [hx, hy, h1, h2]; decide
  · have h1 : (q.x + 1) % 2 = 1 := by omega
    have h2 : (q.x + q.y) % 2 = 0 := by omega
    simp [hx, hy, h1, h2]
  · have h1 : (q.x + 1) % 2 = 1 := by omega
    have h2 : ¬ (q.x + q.y) % 2 = 0 := by omega
    simp [hx, hy, h1, h2]

/-- Added to any links, it changes no effect of the bridge at any place. -/
theorem a_checkerboard_of_opposite_quarter_turns_changes_no_effect (L : APFOne.Quarter.LinksQ) (p : V3)
    (x : Eff p) :
    effOf (fun k q => L k q + (if k = 1 ∧ q.x % 2 = 1 then (if q.y % 2 = 0 then 3 else 1) else 0)) p x =
      effOf L p x := by
  apply effOf_invisible
  · intro k j q
    have key : ∀ q' : V3, q'.x % 2 = q.x % 2 → q'.y % 2 = q.y % 2 →
        (if k = 1 ∧ q'.x % 2 = 1 then (if q'.y % 2 = 0 then (3 : ZMod 4) else 1) else 0) =
          (if k = 1 ∧ q.x % 2 = 1 then (if q.y % 2 = 0 then 3 else 1) else 0) := by
      intro q' h1 h2
      simp only [h1, h2]
    apply key <;> fin_cases j <;> simp [APFPaper6.MarkGrid.ahead] <;> omega
  · intro k q
    by_cases hk : k = 1
    · subst hk
      simp only [APFPaper6.MarkGrid.ahead]
      by_cases hx : q.x % 2 = 1 <;> by_cases hy : q.y % 2 = 0
      · have h1 : ¬ (q.y + 1) % 2 = 0 := by omega
        simp [hx, hy, h1]; decide
      · have h1 : (q.y + 1) % 2 = 0 := by omega
        simp [hx, hy, h1]; decide
      · simp [hx]
      · simp [hx]
    · simp [hk]

end APFSib.Invisible
