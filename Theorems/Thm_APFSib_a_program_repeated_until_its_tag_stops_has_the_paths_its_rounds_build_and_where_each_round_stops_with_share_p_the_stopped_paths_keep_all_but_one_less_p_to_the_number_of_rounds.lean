/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_program_repeated_until_its_tag_stops_has_the_paths_its_rounds_build_and_where_each_round_stops_with_share_p_the_stopped_paths_keep_all_but_one_less_p_to_the_number_of_rounds
title: A program repeated until its tag stops has the paths its rounds build; and where each round stops with
 share p, the stopped paths keep all but one less p, to the number of rounds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 08:58 Pacific: "proceed", to this seat's line on the builder's rows 232 and 233 and
 the round repeated. Rows 223, 226 and 227 (mass, mass_bind, mass_single, paths_bind, paths_ret, msum_le,
 mass_nonneg, wt_nonneg); this pass's Def.
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words. R is a program with paths mR at each situation where Inv holds; stop and bad are two kinds of
 tag; Inv is a condition on situations that every path of R keeps.
 1. (paths_bind_on, rep_paths) From a situation where Inv holds, R repeated at most N times has the paths repM.
 2. (mass_true, mass_cons, rep_mass_succ) The weight on the repeated program's paths of a kind, round by round.
 3. (rep_keeps) Every path of the repeated program ends where Inv holds.
    (rep_maps) Where a stopping round's map is of a form C, any other round's of a form Q, and C after Q is C, a
    path that stopped with no bad round has a map of the form C.
 4. (rep_total) If from every situation where Inv holds the paths of R keep the whole of every vector, so do the
    repeated program's.
 5. (rep_stop_share) If also the stopping paths of R keep at least p of every vector, with p from nought to one,
    then the paths of N rounds that stopped keep at least 1 - (1 - p)^N of every vector.
 6. (rep_bad_share) If the bad paths of R keep at most t of every vector, the paths of N rounds with a bad round
    among them keep at most N t of every vector.
 7. (mass_and_not, the_rounds_that_stop_with_no_bad_round_keep_all_but_a_little) So the paths that stopped with no
    bad round keep at least 1 - (1 - p)^N - N t of every vector.
note: Nothing here says what a stopped path's map is; that is for the rows that name R. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AProgramRepeatedUntilItsTagIsOfAStoppingKindEachEndToldTheTagsOfItsRoundsWithItsPaths
import Theorems.Thm_APFSib_every_programs_paths_keep_the_whole_of_every_vector_and_the_round_has_the_bringings_paths_each_followed_by_the_trys_with_the_shares_of_its_kinds_from_theirs

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneTryThm APFSib.TryPaths APFSib.TryPathsThm APFSib.BridgeThm APFSib.FlatHelperThm APFSib.Repeat

namespace APFSib.RepeatThm

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

/-! ## 1. Paths -/

/-- One program then another, asking the second's paths only where the first's paths end. -/
theorem paths_bind_on {T T' : Type} (P : HProg sem meets T) (Q : T → HProg sem meets T') (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hP : HasPaths P s m)
    (mQ : T → (Fin 4 → S) → Multiset (T' × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hQ : ∀ x ∈ m, HasPaths (Q x.1) x.2.1 (mQ x.1 x.2.1)) :
    HasPaths (hbind P Q) s (m.bind fun x => (mQ x.1 x.2.1).map (after x.2.2)) := by
  obtain ⟨ι, inst, tag, endS, K, hW, rfl⟩ := hP
  have hQ' : ∀ p : ι, HasPaths (Q (tag p)) (endS p) (mQ (tag p) (endS p)) := fun p =>
    hQ (tag p, endS p, K p) (Multiset.mem_map.mpr ⟨p, Finset.mem_univ_val p, rfl⟩)
  choose κ instκ tag' endS' K' hW' hm' using hQ'
  refine ⟨Σ p, κ p, inferInstance, fun x => tag' x.1 x.2, fun x => endS' x.1 x.2,
    fun x => K' x.1 x.2 * K x.1, wform_bind P Q s ι tag endS K hW κ tag' endS' K' hW', ?_⟩
  have e1 : (Finset.univ : Finset (Σ p, κ p)).val =
      (Finset.univ : Finset ι).val.bind (fun p => (Finset.univ : Finset (κ p)).val.map (Sigma.mk p)) := rfl
  rw [e1, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr (fun p _ => ?_)
  rw [Multiset.map_map, ← hm' p, Multiset.map_map]
  rfl

theorem rep_paths {T : Type} (stop : T → Bool) (R : HProg sem meets T)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hR : ∀ e, Inv e → HasPaths R e (mR e)) (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → HasPaths (repP stop R N) s (repM stop mR N s) := by
  intro N
  induction N with
  | zero =>
    intro s _
    exact paths_ret [] s
  | succ N ih =>
    intro s hs
    refine paths_bind_on R _ s (mR s) (hR s hs)
      (fun t e => if stop t = true then ({([t], e, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ))
        else (repM stop mR N e).bind fun y =>
          ({(t :: y.1, y.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map (after y.2.2))
      (fun x hx => ?_)
    by_cases ht : stop x.1 = true
    · simp only [if_pos ht]
      exact paths_ret [x.1] x.2.1
    · simp only [if_neg ht]
      exact paths_bind (repP stop R N) _ x.2.1 _ (ih x.2.1 (hkeep s hs x hx))
        (fun l e' => {(x.1 :: l, e', 1)}) (fun l e' => paths_ret (x.1 :: l) e')

/-! ## 2. Weights, round by round -/

theorem mass_true {T : Type} (ψ : W4 → ℂ) (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    mass (fun _ : T => true) ψ m = (m.map fun x => wt (x.2.2 *ᵥ ψ)).sum := by
  simp [mass]

theorem mass_cons {T : Type} (sel : List T → Bool) (φ : W4 → ℂ) (t : T)
    (m : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    mass sel φ (m.bind fun y =>
      ({(t :: y.1, y.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map (after y.2.2)) =
      mass (fun l => sel (t :: l)) φ m := by
  rw [mass_bind sel φ m (fun l e' => {(t :: l, e', 1)})]
  simp only [mass_single]
  rfl

theorem rep_mass_succ {T : Type} (stop : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (sel : List T → Bool) (N : ℕ)
    (s : Fin 4 → S) (ψ : W4 → ℂ) :
    mass sel ψ (repM stop mR (N + 1) s) = ((mR s).map fun x =>
      if stop x.1 = true then (if sel [x.1] = true then wt (x.2.2 *ᵥ ψ) else 0)
      else mass (fun l => sel (x.1 :: l)) (x.2.2 *ᵥ ψ) (repM stop mR N x.2.1)).sum := by
  show mass sel ψ ((mR s).bind fun x =>
    ((fun (t : T) (e : Fin 4 → S) =>
      if stop t = true then ({([t], e, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ))
      else (repM stop mR N e).bind fun y =>
        ({(t :: y.1, y.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map (after y.2.2))
      x.1 x.2.1).map (after x.2.2)) = _
  rw [mass_bind sel ψ (mR s) (fun (t : T) (e : Fin 4 → S) =>
      if stop t = true then ({([t], e, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ))
      else (repM stop mR N e).bind fun y =>
        ({(t :: y.1, y.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map (after y.2.2))]
  refine congrArg Multiset.sum (Multiset.map_congr rfl (fun x _ => ?_))
  by_cases hx : stop x.1 = true
  · simp only [if_pos hx, mass_single]
  · simp only [if_neg hx, mass_cons]

/-! ## 3. What every path keeps -/

theorem rep_keeps {T : Type} (stop : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ y ∈ repM stop mR N s, Inv y.2.1 := by
  intro N
  induction N with
  | zero =>
    intro s hs y hy
    have hy' : y ∈ ({([], s, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)) := hy
    rw [Multiset.mem_singleton] at hy'
    rw [hy']
    exact hs
  | succ N ih =>
    intro s hs y hy
    have hy' : y ∈ (mR s).bind fun x =>
        (if stop x.1 = true then ({([x.1], x.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ))
          else (repM stop mR N x.2.1).bind fun z =>
            ({(x.1 :: z.1, z.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
              (after z.2.2)).map (after x.2.2) := hy
    obtain ⟨x, hx, hyx⟩ := Multiset.mem_bind.mp hy'
    obtain ⟨y1, hy1, rfl⟩ := Multiset.mem_map.mp hyx
    show Inv y1.2.1
    by_cases hst : stop x.1 = true
    · rw [if_pos hst, Multiset.mem_singleton] at hy1
      rw [hy1]
      exact hkeep s hs x hx
    · rw [if_neg hst] at hy1
      obtain ⟨z, hz, hy1z⟩ := Multiset.mem_bind.mp hy1
      obtain ⟨y2, hy2, rfl⟩ := Multiset.mem_map.mp hy1z
      rw [Multiset.mem_singleton] at hy2
      rw [hy2]
      exact ih x.2.1 (hkeep s hs x hx) z hz

/-- **What a stopped path's map is.** Where a stopping round's map is of the form C, any other round's of the form
Q, and C after Q is C, a path that stopped with no bad round has a map of the form C. -/
theorem rep_maps {T : Type} (stop bad : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1) (C Q : Matrix W4 W4 ℂ → Prop)
    (hst : ∀ e, Inv e → ∀ x ∈ mR e, stop x.1 = true → bad x.1 = false → C x.2.2)
    (hgo : ∀ e, Inv e → ∀ x ∈ mR e, stop x.1 = false → bad x.1 = false → Q x.2.2)
    (hCQ : ∀ a b, C a → Q b → C (a * b)) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ y ∈ repM stop mR N s, y.1.any stop = true → y.1.any bad = false →
      C y.2.2 := by
  intro N
  induction N with
  | zero =>
    intro s _ y hy h1 _
    have hy' : y ∈ ({([], s, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)) := hy
    rw [Multiset.mem_singleton] at hy'
    rw [hy'] at h1
    exact absurd h1 (by simp)
  | succ N ih =>
    intro s hs y hy h1 h2
    have hy' : y ∈ (mR s).bind fun x =>
        (if stop x.1 = true then ({([x.1], x.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ))
          else (repM stop mR N x.2.1).bind fun z =>
            ({(x.1 :: z.1, z.2.1, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)).map
              (after z.2.2)).map (after x.2.2) := hy
    obtain ⟨x, hx, hyx⟩ := Multiset.mem_bind.mp hy'
    obtain ⟨y1, hy1, rfl⟩ := Multiset.mem_map.mp hyx
    have h1' : y1.1.any stop = true := h1
    have h2' : y1.1.any bad = false := h2
    show C (y1.2.2 * x.2.2)
    by_cases hst' : stop x.1 = true
    · rw [if_pos hst', Multiset.mem_singleton] at hy1
      rw [hy1] at h2'
      rw [hy1, Matrix.one_mul]
      exact hst s hs x hx hst' (by simpa using h2')
    · rw [if_neg hst'] at hy1
      obtain ⟨z, hz, hy1z⟩ := Multiset.mem_bind.mp hy1
      obtain ⟨y2, hy2, rfl⟩ := Multiset.mem_map.mp hy1z
      rw [Multiset.mem_singleton] at hy2
      have h1'' : (x.1 :: z.1).any stop = true := by rw [hy2] at h1'; exact h1'
      have h2'' : (x.1 :: z.1).any bad = false := by rw [hy2] at h2'; exact h2'
      have hsf : stop x.1 = false := Bool.eq_false_iff.mpr hst'
      rw [List.any_cons, hsf, Bool.false_or] at h1''
      rw [List.any_cons, Bool.or_eq_false_iff] at h2''
      have hC := hCQ _ _ (ih x.2.1 (hkeep s hs x hx) z hz h1'' h2''.2) (hgo s hs x hx hsf h2''.1)
      show C ((after z.2.2 y2).2.2 * x.2.2)
      rw [hy2]
      show C (1 * z.2.2 * x.2.2)
      rw [Matrix.one_mul]
      exact hC

/-- If the paths of R keep the whole of every vector, so do the repeated program's. -/
theorem rep_total {T : Type} (stop : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1)
    (htot : ∀ e, Inv e → ∀ ψ : W4 → ℂ, mass (fun _ : T => true) ψ (mR e) = wt ψ) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ ψ : W4 → ℂ,
      mass (fun _ : List T => true) ψ (repM stop mR N s) = wt ψ := by
  intro N
  induction N with
  | zero =>
    intro s _ ψ
    show mass (fun _ : List T => true) ψ
      ({([], s, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)) = wt ψ
    rw [mass_single, if_pos rfl]
  | succ N ih =>
    intro s hs ψ
    rw [rep_mass_succ, ← htot s hs ψ, mass_true]
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun x hx => ?_))
    by_cases hst : stop x.1 = true
    · rw [if_pos hst, if_pos rfl]
    · rw [if_neg hst]
      exact ih x.2.1 (hkeep s hs x hx) _

/-! ## 4. The shares -/

/-- **The paths that stopped.** -/
theorem rep_stop_share {T : Type} (stop : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1)
    (htot : ∀ e, Inv e → ∀ ψ : W4 → ℂ, mass (fun _ : T => true) ψ (mR e) = wt ψ) (p : ℝ) (hp1 : p ≤ 1)
    (hp : ∀ e, Inv e → ∀ ψ : W4 → ℂ, p * wt ψ ≤ mass stop ψ (mR e)) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ ψ : W4 → ℂ,
      (1 - (1 - p) ^ N) * wt ψ ≤ mass (fun l : List T => l.any stop) ψ (repM stop mR N s) := by
  intro N
  induction N with
  | zero =>
    intro s _ ψ
    rw [pow_zero, sub_self, zero_mul]
    exact mass_nonneg _ _ _
  | succ N ih =>
    intro s hs ψ
    have hq : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith) N
    rw [rep_mass_succ]
    have key : ∀ x ∈ mR s, (1 - (1 - p) ^ N) * wt (x.2.2 *ᵥ ψ) +
        (1 - p) ^ N * (if stop x.1 = true then wt (x.2.2 *ᵥ ψ) else 0) ≤
        (if stop x.1 = true then (if ([x.1] : List T).any stop = true then wt (x.2.2 *ᵥ ψ) else 0)
          else mass (fun l : List T => (x.1 :: l).any stop) (x.2.2 *ᵥ ψ) (repM stop mR N x.2.1)) := by
      intro x hx
      by_cases hst : stop x.1 = true
      · have h1 : ([x.1] : List T).any stop = true := by simp [hst]
        rw [if_pos hst, if_pos hst, if_pos h1]
        exact le_of_eq (by ring)
      · have hsel : (fun l : List T => (x.1 :: l).any stop) = fun l => l.any stop := by
          funext l
          simp [hst]
        rw [if_neg hst, if_neg hst, mul_zero, add_zero, hsel]
        exact ih x.2.1 (hkeep s hs x hx) _
    refine le_trans ?_ (msum_le (mR s) _ _ key)
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, ← mass_true, htot s hs ψ]
    have h2 : p * wt ψ ≤ ((mR s).map fun x => if stop x.1 = true then wt (x.2.2 *ᵥ ψ) else 0).sum :=
      hp s hs ψ
    have e : (1 - (1 - p) ^ (N + 1)) * wt ψ = (1 - (1 - p) ^ N) * wt ψ + (1 - p) ^ N * (p * wt ψ) := by
      rw [pow_succ]
      ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hq
    linarith

/-- **The paths with a bad round among them.** -/
theorem rep_bad_share {T : Type} (stop bad : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1)
    (htot : ∀ e, Inv e → ∀ ψ : W4 → ℂ, mass (fun _ : T => true) ψ (mR e) = wt ψ) (t : ℝ) (ht : 0 ≤ t)
    (hb : ∀ e, Inv e → ∀ ψ : W4 → ℂ, mass bad ψ (mR e) ≤ t * wt ψ) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ ψ : W4 → ℂ,
      mass (fun l : List T => l.any bad) ψ (repM stop mR N s) ≤ N * t * wt ψ := by
  intro N
  induction N with
  | zero =>
    intro s _ ψ
    show mass (fun l : List T => l.any bad) ψ
      ({([], s, 1)} : Multiset (List T × (Fin 4 → S) × Matrix W4 W4 ℂ)) ≤ _
    rw [mass_single]
    simp
  | succ N ih =>
    intro s hs ψ
    have hNt : ∀ φ : W4 → ℂ, 0 ≤ (N : ℝ) * t * wt φ :=
      fun φ => mul_nonneg (mul_nonneg (Nat.cast_nonneg N) ht) (wt_nonneg φ)
    rw [rep_mass_succ]
    have key : ∀ x ∈ mR s,
        (if stop x.1 = true then (if ([x.1] : List T).any bad = true then wt (x.2.2 *ᵥ ψ) else 0)
          else mass (fun l : List T => (x.1 :: l).any bad) (x.2.2 *ᵥ ψ) (repM stop mR N x.2.1)) ≤
        (if bad x.1 = true then wt (x.2.2 *ᵥ ψ) else 0) + (N : ℝ) * t * wt (x.2.2 *ᵥ ψ) := by
      intro x hx
      by_cases hst : stop x.1 = true
      · rw [if_pos hst]
        by_cases hb1 : bad x.1 = true
        · have h1 : ([x.1] : List T).any bad = true := by simp [hb1]
          rw [if_pos h1, if_pos hb1]
          linarith [hNt (x.2.2 *ᵥ ψ)]
        · have h1 : ¬ ([x.1] : List T).any bad = true := by simp [hb1]
          rw [if_neg h1, if_neg hb1]
          linarith [hNt (x.2.2 *ᵥ ψ)]
      · rw [if_neg hst]
        by_cases hb1 : bad x.1 = true
        · have hsel : (fun l : List T => (x.1 :: l).any bad) = fun _ => true := by
            funext l
            simp [hb1]
          rw [hsel, rep_total stop mR Inv hkeep htot N x.2.1 (hkeep s hs x hx), if_pos hb1]
          linarith [hNt (x.2.2 *ᵥ ψ)]
        · have hsel : (fun l : List T => (x.1 :: l).any bad) = fun l => l.any bad := by
            funext l
            simp [hb1]
          rw [hsel, if_neg hb1, zero_add]
          exact ih x.2.1 (hkeep s hs x hx) _
    refine le_trans (msum_le (mR s) _ _ key) ?_
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, ← mass_true, htot s hs ψ]
    have h2 : ((mR s).map fun x => if bad x.1 = true then wt (x.2.2 *ᵥ ψ) else 0).sum ≤ t * wt ψ :=
      hb s hs ψ
    push_cast
    linarith

/-- The weight on the paths of one kind and not of another is at least the difference of the two weights. -/
theorem mass_and_not {T : Type} (a b : T → Bool) (ψ : W4 → ℂ)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    mass a ψ m - mass b ψ m ≤ mass (fun x => a x && !b x) ψ m := by
  unfold mass
  rw [← Multiset.sum_map_sub]
  refine msum_le m _ _ (fun x _ => ?_)
  have hw := wt_nonneg (x.2.2 *ᵥ ψ)
  by_cases ha : a x.1 = true
  · by_cases hb : b x.1 = true
    · simp [ha, hb]
    · simp [ha, hb]
  · by_cases hb : b x.1 = true
    · simp [ha, hb]
      linarith
    · simp [ha, hb]

/-- **The paths that stopped with no bad round keep all but a little.** -/
theorem the_rounds_that_stop_with_no_bad_round_keep_all_but_a_little {T : Type} (stop bad : T → Bool)
    (mR : (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (Inv : (Fin 4 → S) → Prop)
    (hkeep : ∀ e, Inv e → ∀ x ∈ mR e, Inv x.2.1)
    (htot : ∀ e, Inv e → ∀ ψ : W4 → ℂ, mass (fun _ : T => true) ψ (mR e) = wt ψ) (p t : ℝ) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) (hp : ∀ e, Inv e → ∀ ψ : W4 → ℂ, p * wt ψ ≤ mass stop ψ (mR e))
    (hb : ∀ e, Inv e → ∀ ψ : W4 → ℂ, mass bad ψ (mR e) ≤ t * wt ψ) (N : ℕ) (s : Fin 4 → S) (hs : Inv s)
    (ψ : W4 → ℂ) :
    (1 - (1 - p) ^ N - N * t) * wt ψ ≤
      mass (fun l : List T => l.any stop && !l.any bad) ψ (repM stop mR N s) := by
  have h1 := rep_stop_share stop mR Inv hkeep htot p hp1 hp N s hs ψ
  have h2 := rep_bad_share stop bad mR Inv hkeep htot t ht hb N s hs ψ
  have h3 := mass_and_not (fun l : List T => l.any stop) (fun l : List T => l.any bad) ψ (repM stop mR N s)
  linarith

end APFSib.RepeatThm
