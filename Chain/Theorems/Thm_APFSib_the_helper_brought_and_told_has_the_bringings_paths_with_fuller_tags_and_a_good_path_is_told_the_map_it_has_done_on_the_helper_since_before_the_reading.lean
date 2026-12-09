/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_helper_brought_and_told_has_the_bringings_paths_with_fuller_tags_and_a_good_path_is_told_the_map_it_has_done_on_the_helper_since_before_the_reading
title: The helper brought and told has the bringing's paths with fuller tags, and a good path is told the map it
 has done on the helper since before the reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:01 Pacific: "proceed", to this seat's line on the builder's row 236 and the
 bringing that tells the helper's map. This pass's Def. Rows 223 and 227 (paths_act, paths_congr, follow_paths,
 read_paths, paths_ret, all_step, follow_all, flat2M, flatM, bringM); row 226 (paths_bind).
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words.
 1. (retag_after, map_retag_after, retag_sum, mass_retag) A path's tag changed, beside a map done first, a sum of
    paths and the weight on the paths of a kind.
 2. (follow_retag, follow_blind, read_retag) The paths of a run followed and of a reading with their tags
    changed; and a run's paths do not turn on the map it is handed where its ends are told nothing of it.
 3. (flat2T_paths, flatT_paths, bringT_paths) The three programs of this pass's Def have the paths the Def gives.
 4. (flat2T_forget, flatT_forget, bringT_forget) Their paths, each tag changed to whether it was told a map, are
    the paths of row 227's flat2M, flatM and bringM.
 5. (bringT_mass) So the weight on the told paths is the weight on the good paths of row 227.
 6. (follow_told, flat2T_told, mem_flatTM, flatT_told) A path of flatT that is told a map has done that map on
    helper 3, and nothing else.
 7. (mem_bringTM, bringT_told) A path of bringT that is told a map is a good path of the walk followed by that
    map on helper 3.
 8. (onWay4_three_inj) Two maps on helper 3 that are equal on the four numbers are equal.
note: Nothing here says the told map is a column beside a row, or that its column has entries of one size; that is
 for the row that names the world. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHelperBroughtWithAGoodEndToldTheHelpersMapSinceBeforeTheReadingWithItsPathsAndAPathWithItsTagChanged
import Theorems.Thm_APFSib_the_helper_brought_has_the_paths_its_steps_build_a_good_path_is_the_runs_map_after_the_success_and_the_reading_on_the_helper_alone_and_the_good_paths_keep_a_share_of_every_vector

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg APFSib.OneTry
  APFSib.OneTryThm APFSib.TryPaths APFSib.TryPathsThm APFSib.BridgeThm APFSib.FlatHelper APFSib.FlatHelperThm
  APFSib.TellBring

namespace APFSib.TellBringThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type} {A : S → Type}

/-! ## 1. A path's tag changed -/

theorem retag_after {T T' : Type} (g : T → T') (X : Matrix W4 W4 ℂ) (x : T × (Fin 4 → S) × Matrix W4 W4 ℂ) :
    retag g (after X x) = after X (retag g x) := rfl

theorem map_retag_after {T T' : Type} (g : T → T') (X : Matrix W4 W4 ℂ)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    (m.map (after X)).map (retag g) = (m.map (retag g)).map (after X) := by
  rw [Multiset.map_map, Multiset.map_map]
  rfl

theorem retag_sum {T T' : Type} {n : ℕ} (g : T → T') (m : Fin n → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    (∑ j, m j).map (retag g) = ∑ j, (m j).map (retag g) :=
  map_sum (Multiset.mapAddMonoidHom (retag g)) m Finset.univ

theorem mass_retag {T T' : Type} (g : T → T') (sel : T' → Bool) (ψ : W4 → ℂ)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    mass sel ψ (m.map (retag g)) = mass (fun t => sel (g t)) ψ m := by
  simp only [mass, Multiset.map_map]
  rfl

/-! ## 2. The run and the reading with tags changed -/

theorem follow_retag {T T' : Type} (g : T → T') (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x)
    (finM offM : M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    ∀ (js : List ℕ) (G : M2') (s : Fin 4 → S),
      (followM sem q finM offM js G s).map (retag g) =
        followM sem q (fun G s => (finM G s).map (retag g)) (fun G s => (offM G s).map (retag g)) js G s := by
  intro js
  induction js with
  | nil =>
    intro G s
    rfl
  | cons j js ih =>
    intro G s
    show (∑ j' : Fin (sem (s 3) (q (s 3))).n,
        (if j'.val = j then
            followM sem q finM offM js ((sem (s 3) (q (s 3))).K j' * G)
              (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))
          else offM ((sem (s 3) (q (s 3))).K j' * G)
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))).map
          (after (onWay4 3 ((sem (s 3) (q (s 3))).K j')))).map (retag g) =
      ∑ j' : Fin (sem (s 3) (q (s 3))).n,
        (if j'.val = j then
            followM sem q (fun G s => (finM G s).map (retag g)) (fun G s => (offM G s).map (retag g)) js
              ((sem (s 3) (q (s 3))).K j' * G) (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))
          else (offM ((sem (s 3) (q (s 3))).K j' * G)
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))).map (retag g)).map
          (after (onWay4 3 ((sem (s 3) (q (s 3))).K j')))
    rw [retag_sum]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    rw [map_retag_after]
    by_cases hj : j'.val = j
    · rw [if_pos hj, if_pos hj, ih]
    · rw [if_neg hj, if_neg hj]

theorem follow_blind {T : Type} (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x)
    (finM offM : M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hf : ∀ G G' s, finM G s = finM G' s) (ho : ∀ G G' s, offM G s = offM G' s) :
    ∀ (js : List ℕ) (G G' : M2') (s : Fin 4 → S),
      followM sem q finM offM js G s = followM sem q finM offM js G' s := by
  intro js
  induction js with
  | nil =>
    intro G G' s
    exact hf G G' s
  | cons j js ih =>
    intro G G' s
    show (∑ j' : Fin (sem (s 3) (q (s 3))).n,
        (if j'.val = j then
            followM sem q finM offM js ((sem (s 3) (q (s 3))).K j' * G)
              (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))
          else offM ((sem (s 3) (q (s 3))).K j' * G)
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))).map
          (after (onWay4 3 ((sem (s 3) (q (s 3))).K j')))) =
      ∑ j' : Fin (sem (s 3) (q (s 3))).n,
        (if j'.val = j then
            followM sem q finM offM js ((sem (s 3) (q (s 3))).K j' * G')
              (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))
          else offM ((sem (s 3) (q (s 3))).K j' * G')
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))).map
          (after (onWay4 3 ((sem (s 3) (q (s 3))).K j')))
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    by_cases hj : j'.val = j
    · rw [if_pos hj, if_pos hj,
        ih ((sem (s 3) (q (s 3))).K j' * G) ((sem (s 3) (q (s 3))).K j' * G')]
    · rw [if_neg hj, if_neg hj,
        ho ((sem (s 3) (q (s 3))).K j' * G) ((sem (s 3) (q (s 3))).K j' * G')]

theorem read_retag {T T' : Type} (g : T → T') (sem : ∀ s, A s → Inst S) (r : ∀ x : S, A x)
    (doneM : M2' → M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (G : M2')
    (s : Fin 4 → S) :
    (readM sem r doneM G s).map (retag g) = readM sem r (fun G R s => (doneM G R s).map (retag g)) G s := by
  show (∑ k : Fin (sem (s 3) (r (s 3))).n,
      (doneM G ((sem (s 3) (r (s 3))).K k) (Function.update s 3 ((sem (s 3) (r (s 3))).next k))).map
        (after (onWay4 3 ((sem (s 3) (r (s 3))).K k)))).map (retag g) =
    ∑ k : Fin (sem (s 3) (r (s 3))).n,
      ((doneM G ((sem (s 3) (r (s 3))).K k) (Function.update s 3 ((sem (s 3) (r (s 3))).next k))).map
        (retag g)).map (after (onWay4 3 ((sem (s 3) (r (s 3))).K k)))
  rw [retag_sum]
  exact Finset.sum_congr rfl (fun k _ => map_retag_after g _ _)

/-! ## 3. Paths -/

theorem flat2T_paths (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (R0 : M2') (s : Fin 4 → S) :
    HasPaths (flat2T sem meets q isSucc js1 R0) s (flat2TM sem q isSucc js1 R0 s) := by
  refine paths_act 3 (fun s => q (s 3)) _ s
    (fun j => if isSucc (s 3) j = true then
        followM sem q (fun G s'' => {(some G, s'', 1)}) (fun _ s'' => {(none, s'', 1)})
          (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j))) ((sem (s 3) (q (s 3))).K j * R0)
          (Function.update s 3 ((sem (s 3) (q (s 3))).next j))
      else {(none, Function.update s 3 ((sem (s 3) (q (s 3))).next j), 1)}) (fun j => ?_)
  by_cases hs : isSucc (s 3) j = true
  · simp only [if_pos hs]
    exact paths_congr _ (followP q (fun G => hret (some G)) (fun _ => hret none)
      (js1 (Function.update s 3 ((sem (s 3) (q (s 3))).next j))) ((sem (s 3) (q (s 3))).K j * R0)) _ _
      (fun _ => rfl)
      (follow_paths q _ _ _ _ (fun G s => paths_ret (some G) s) (fun _ s => paths_ret none s) _ _ _)
  · simp only [if_neg hs]
    exact paths_ret none _

theorem flatT_paths (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    HasPaths (flatT sem meets q r isSucc js1) s (flatTM sem q r isSucc js1 s) :=
  read_paths r _ _ (fun _ R0 s => flat2T_paths sem meets q isSucc js1 R0 s) 1 s

theorem bringT_paths (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (W : (Fin 4 → S) → HProg sem meets Bool)
    (q r : ∀ x : S, A x) (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (s : Fin 4 → S) (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hW : HasPaths (W s) s mW) :
    HasPaths (bringT sem meets W q r isSucc js1) s (bringTM sem q r isSucc js1 mW) := by
  refine paths_congr _ (hbind (W s) (fun ok => if ok = true then flatT sem meets q r isSucc js1 else hret none))
    s _ (fun _ => rfl) ?_
  refine paths_bind (W s) _ s mW hW
    (fun t e => if t = true then flatTM sem q r isSucc js1 e else {(none, e, 1)}) (fun t e => ?_)
  cases t
  · exact paths_ret none e
  · exact flatT_paths sem meets q r isSucc js1 e

/-! ## 4. The bringing's paths with fuller tags -/

theorem flat2T_forget (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (R0 : M2') (s : Fin 4 → S) :
    (flat2TM sem q isSucc js1 R0 s).map (retag Option.isSome) = flat2M sem q isSucc js1 s := by
  unfold flat2TM flat2M
  rw [retag_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_retag_after]
  by_cases hs : isSucc (s 3) j = true
  · rw [if_pos hs, if_pos hs, follow_retag]
    exact congrArg _ (follow_blind sem q (fun _ s'' => {(true, s'', 1)}) (fun _ s'' => {(false, s'', 1)})
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ 1 _)
  · rw [if_neg hs, if_neg hs]
    rfl

theorem flatT_forget (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    (flatTM sem q r isSucc js1 s).map (retag Option.isSome) = flatM sem q r isSucc js1 s := by
  unfold flatTM flatM
  rw [read_retag]
  simp only [flat2T_forget]

theorem bringT_forget (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    (bringTM sem q r isSucc js1 mW).map (retag Option.isSome) = bringM sem q r isSucc js1 mW := by
  unfold bringTM bringM
  rw [Multiset.map_bind]
  refine Multiset.bind_congr (fun x _ => ?_)
  rw [map_retag_after]
  by_cases hx : x.1 = true
  · rw [if_pos hx, if_pos hx, flatT_forget]
  · rw [if_neg hx, if_neg hx]
    rfl

/-- The weight on the told paths is the weight on the good paths of row 227's bringing. -/
theorem bringT_mass (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ)) (ψ : W4 → ℂ) :
    mass (fun t : Option M2' => t.isSome) ψ (bringTM sem q r isSucc js1 mW) =
      mass (fun t : Bool => t) ψ (bringM sem q r isSucc js1 mW) := by
  rw [← bringT_forget, mass_retag]

/-! ## 5. What a told path has done -/

theorem follow_told (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x) (js : List ℕ) (G : M2') (s : Fin 4 → S) :
    ∀ y ∈ followM sem q
        (fun G s'' => ({(some G, s'', 1)} : Multiset (Option M2' × (Fin 4 → S) × Matrix W4 W4 ℂ)))
        (fun _ s'' => {(none, s'', 1)}) js G s,
      ∃ Z : M2', y.2.2 = onWay4 3 Z ∧ ∀ Xt : M2', y.1 = some Xt → Xt = Z * G :=
  follow_all (sem := sem) (T := Option M2') q _ _
    (fun G y => ∃ Z : M2', y.2.2 = onWay4 3 Z ∧ ∀ Xt : M2', y.1 = some Xt → Xt = Z * G)
    (fun G X y hy => by
      obtain ⟨Z, hZ, h⟩ := hy
      refine ⟨Z * X, ?_, fun Xt ht => ?_⟩
      · show y.2.2 * onWay4 3 X = onWay4 3 (Z * X)
        rw [hZ, APFSib.LabelTreeThm.onWay4_mul]
      · rw [Matrix.mul_assoc]
        exact h Xt ht)
    (fun _ => True) (fun _ _ _ => trivial)
    (fun G s' _ y hy => by
      rw [Multiset.mem_singleton] at hy
      subst hy
      exact ⟨1, (APFSib.OneTryThm.onWay4_one 3).symm, fun Xt h => (Option.some_ne_none Xt h.symm).elim⟩)
    js G s trivial
    (fun G' s' _ _ _ y hy => by
      rw [Multiset.mem_singleton] at hy
      subst hy
      exact ⟨1, (APFSib.OneTryThm.onWay4_one 3).symm, fun Xt h => by
        rw [Matrix.one_mul]
        exact (Option.some.inj h).symm⟩)

theorem flat2T_told (sem : ∀ s, A s → Inst S) (q : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (R0 : M2') (s : Fin 4 → S) :
    ∀ y ∈ flat2TM sem q isSucc js1 R0 s,
      ∃ Z : M2', y.2.2 = onWay4 3 Z ∧ ∀ Xt : M2', y.1 = some Xt → Xt = Z * R0 := by
  unfold flat2TM
  refine all_step _ _ _ (fun j y hy => ?_)
  by_cases hs : isSucc (s 3) j = true
  · rw [if_pos hs] at hy
    obtain ⟨Z, hZ, h⟩ := follow_told sem q _ _ _ y hy
    refine ⟨Z * (sem (s 3) (q (s 3))).K j, ?_, fun Xt ht => ?_⟩
    · show y.2.2 * onWay4 3 ((sem (s 3) (q (s 3))).K j) = _
      rw [hZ, APFSib.LabelTreeThm.onWay4_mul]
    · rw [Matrix.mul_assoc]
      exact h Xt ht
  · rw [if_neg hs, Multiset.mem_singleton] at hy
    subst hy
    refine ⟨(sem (s 3) (q (s 3))).K j, ?_, fun Xt h => (Option.some_ne_none Xt h.symm).elim⟩
    show (1 : Matrix W4 W4 ℂ) * onWay4 3 ((sem (s 3) (q (s 3))).K j) = _
    rw [Matrix.one_mul]

/-- Every path of `flatTM` is a path of `flat2TM` after a branch of the reading. -/
theorem mem_flatTM (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S)
    (x : Option M2' × (Fin 4 → S) × Matrix W4 W4 ℂ) (hx : x ∈ flatTM sem q r isSucc js1 s) :
    ∃ (k : Fin (sem (s 3) (r (s 3))).n),
      ∃ y ∈ flat2TM sem q isSucc js1 ((sem (s 3) (r (s 3))).K k)
          (Function.update s 3 ((sem (s 3) (r (s 3))).next k)),
        x = after (onWay4 3 ((sem (s 3) (r (s 3))).K k)) y := by
  unfold flatTM readM at hx
  obtain ⟨k, -, hk⟩ := Multiset.mem_sum.mp hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hk
  exact ⟨k, y, hy, rfl⟩

/-- **A path of `flatT` that is told a map has done that map on helper 3.** -/
theorem flatT_told (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ) (s : Fin 4 → S) :
    ∀ x ∈ flatTM sem q r isSucc js1 s, ∀ Xt : M2', x.1 = some Xt → x.2.2 = onWay4 3 Xt := by
  intro x hx Xt ht
  obtain ⟨k, y, hy, rfl⟩ := mem_flatTM sem q r isSucc js1 s x hx
  obtain ⟨Z, hZ, h⟩ := flat2T_told sem q isSucc js1 _ _ y hy
  show y.2.2 * onWay4 3 ((sem (s 3) (r (s 3))).K k) = onWay4 3 Xt
  rw [hZ, APFSib.LabelTreeThm.onWay4_mul, h Xt ht]

/-- Every told path of `bringTM` is a path of `flatTM` after a good path of the walk. -/
theorem mem_bringTM (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (x : Option M2' × (Fin 4 → S) × Matrix W4 W4 ℂ) (hx : x ∈ bringTM sem q r isSucc js1 mW) (Xt : M2')
    (ht : x.1 = some Xt) :
    ∃ w ∈ mW, w.1 = true ∧ ∃ y ∈ flatTM sem q r isSucc js1 w.2.1, x = after w.2.2 y := by
  unfold bringTM at hx
  obtain ⟨w, hw, hxw⟩ := Multiset.mem_bind.mp hx
  by_cases htp : w.1 = true
  · rw [if_pos htp] at hxw
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hxw
    exact ⟨w, hw, htp, y, hy, rfl⟩
  · rw [if_neg htp, Multiset.map_singleton, Multiset.mem_singleton] at hxw
    rw [hxw] at ht
    exact (Option.some_ne_none Xt ht.symm).elim

/-- **A path of `bringT` that is told a map is a good path of the walk followed by that map on helper 3.** -/
theorem bringT_told (sem : ∀ s, A s → Inst S) (q r : ∀ x : S, A x)
    (isSucc : ∀ x : S, Fin (sem x (q x)).n → Bool) (js1 : (Fin 4 → S) → List ℕ)
    (mW : Multiset (Bool × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (x : Option M2' × (Fin 4 → S) × Matrix W4 W4 ℂ) (hx : x ∈ bringTM sem q r isSucc js1 mW) (Xt : M2')
    (ht : x.1 = some Xt) :
    ∃ w ∈ mW, w.1 = true ∧ x.2.2 = onWay4 3 Xt * w.2.2 := by
  obtain ⟨w, hw, htp, y, hy, rfl⟩ := mem_bringTM sem q r isSucc js1 mW x hx Xt ht
  refine ⟨w, hw, htp, ?_⟩
  show y.2.2 * w.2.2 = onWay4 3 Xt * w.2.2
  rw [flatT_told sem q r isSucc js1 w.2.1 y hy Xt ht]

/-! ## 6. A map on helper 3 is told by what it does on the four numbers -/

theorem onWay4_three_inj (X Y : M2') (h : onWay4 3 X = onWay4 3 Y) : X = Y := by
  ext a b
  have e := congrFun (congrFun h ((0, 0), (0, a))) ((0, 0), (0, b))
  simpa [onWay4, side4, Fin.forall_fin_succ] using e

end APFSib.TellBringThm
