/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_trys_paths_are_the_list_its_own_steps_build_each_is_told_its_map_and_the_weight_on_the_paths_with_both_meetings_is_the_weight_after_the_runs_map
title: The try's paths are the list its own steps build; each is told its map; and the weight on the paths with
 both meetings is the weight after the run's map
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:01 Pacific: "Proceed". This seat's NOTE of 07:15, section 4. Row 221 (wform_ret,
 wform_congr, wform_step, the try's Def); row 220 (onWay4_diagonal); row 218 (onWay4_mul, onWay4_ct, onWay4_sum).
status: PROVED, for all instruments, every rule of meeting and every run. It asks nothing of any world.
statement: in words. Number 3 is the helper; u and v are numbers other than 3.
 1. (paths_ret, paths_congr, paths_step, paths_act, paths_meet, paths_meet_not) The paths of nothing done, of a
    step, of an act and of a meeting, counted with repeats.
 2. (read_paths, follow_paths, undo_paths, the_trys_paths) From every s the try has a form whose paths, counted
    with repeats, are tryM: the list built by the try's own steps.
 3. (all_step, follow_all, undo_all, every_path_of_the_try_is_told_its_map) Every path in that list has for its
    map pathMap of its tag; every number but the helper ends where it began; the tag holds TagOf; and where u
    meets the helper the tag is not "nothing done".
 4. (mass_after, mass_sum, mass_single, wt_eq, wt_mulVec, wt_sum_one, wt_scal, inst_sum, meet_sum) The weight on
    paths of one kind passes through a map done first and through sums; maps whose squares sum to one keep a
    vector's weight; an act's branch maps on the helper and a meeting's two marks are such.
 5. (undo_no_gate, read_gate_mass, follow_mass) The undo has no path with both meetings; the reading told both
    meetings keeps the weight; and a run followed, where each of its numbers is a branch and nothing off it is of
    the kind picked out, carries the weight after the run's map to what the run ends with.
 6. (the_weight_on_the_paths_with_both_meetings) Where u meets the helper, the run can be followed and v meets
    the helper at its end, the weight a vector has on the try's paths with both meetings is the sum, over the
    first meeting's two records, of the weight of the vector after that record's mark and the run's map on the
    helper.
 7. (the_weight_on_the_paths_with_both_meetings_where_the_runs_map_is_a_multiple_of_a_unitary) If the run's map G
    has Gᴴ G = g · 1, that weight is g times the vector's weight, whatever the vector.
note: Item 7 is the try's chance of doing the gate: the run's own weight. It says nothing of the weight on the
 paths read where the reading is not quiet; that needs the one world's tables. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTrysPathsAsAListWithRepeatsBuiltByTheProgramsOwnStepsAndTheWeightAVectorHasOnThePathsOfOneKind
import Theorems.Thm_APFSib_the_try_through_one_helper_has_a_form_whose_paths_are_told_their_maps_a_path_with_both_meetings_is_CZ_up_to_turns_and_a_path_with_one_meeting_read_where_it_is_quiet_is_a_turn

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg
  APFSib.OneTry APFSib.OneTryThm APFSib.OneHelper APFSib.OneHelperThm APFSib.TryPaths

namespace APFSib.TryPathsThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

/-! ## 1. Paths counted with repeats -/

theorem paths_ret {T : Type} (t : T) (s : Fin 4 → S) :
    HasPaths (hret (sem := sem) (meets := meets) t) s {(t, s, 1)} :=
  ⟨Unit, inferInstance, fun _ => t, fun _ => s, fun _ => 1, wform_ret t s, rfl⟩

theorem paths_congr {T : Type} (P Q : HProg sem meets T) (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (h : ∀ k, P k s = Q k s) (hQ : HasPaths Q s m) :
    HasPaths P s m := by
  obtain ⟨ι, inst, tag, endS, K, hW, hm⟩ := hQ
  exact ⟨ι, inst, tag, endS, K, wform_congr P Q s h ι tag endS K hW, hm⟩

/-- A step, then for each branch a program: the paths are each branch's paths after that branch's map. -/
theorem paths_step {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (b : JAct4 A meets s)
    (cont : Fin (jsem4 sem meets s b).n → HProg sem meets T)
    (hP : ∀ k, P k s = TreeM.step s b (fun j => cont j k ((jsem4 sem meets s b).next j)))
    (m : Fin (jsem4 sem meets s b).n → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hc : ∀ j, HasPaths (cont j) ((jsem4 sem meets s b).next j) (m j)) :
    HasPaths P s (∑ j, (m j).map (after ((jsem4 sem meets s b).K j))) := by
  choose ι inst tag endS K hW hm using hc
  refine ⟨Σ j, ι j, inferInstance, fun x => tag x.1 x.2, fun x => endS x.1 x.2,
    fun x => K x.1 x.2 * (jsem4 sem meets s b).K x.1, wform_step P s b cont hP ι tag endS K hW, ?_⟩
  have e1 : (Finset.univ : Finset (Σ j, ι j)).val =
      (Finset.univ : Finset (Fin (jsem4 sem meets s b).n)).val.bind
        (fun j => (Finset.univ : Finset (ι j)).val.map (Sigma.mk j)) := rfl
  rw [e1, Multiset.map_bind, Finset.sum_eq_multiset_sum, Multiset.bind, Multiset.join]
  congr 1
  refine Multiset.map_congr rfl (fun j _ => ?_)
  rw [Multiset.map_map, ← hm j, Multiset.map_map]
  rfl

theorem paths_act {T : Type} (i : Fin 4) (a : ∀ s : Fin 4 → S, A (s i))
    (cont : ∀ (s : Fin 4 → S), Fin (sem (s i) (a s)).n → HProg sem meets T) (s : Fin 4 → S)
    (m : Fin (sem (s i) (a s)).n → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hc : ∀ j, HasPaths (cont s j) (Function.update s i ((sem (s i) (a s)).next j)) (m j)) :
    HasPaths (hact i a cont) s (∑ j, (m j).map (after (onWay4 i ((sem (s i) (a s)).K j)))) :=
  paths_step (hact i a cont) s (.inl ⟨i, a s⟩) (fun j => cont s j) (fun _ => rfl) m hc

theorem paths_meet {T : Type} (i j : Fin 4) (hij : i ≠ j) (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T)
    (els : HProg sem meets T) (s : Fin 4 → S) (h : meets (s i) (s j) = true)
    (m : Fin 2 → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hc : ∀ r : Fin 2, HasPaths (cont s r) s (m r)) :
    HasPaths (hmeetAt i j hij cont els) s (∑ r : Fin 2, (m r).map (after (meetK4 i j (decide (r = 0))))) :=
  paths_step (hmeetAt i j hij cont els) s (.inr ⟨(i, j), hij, h⟩) (fun r => cont s r)
    (fun k => by unfold hmeetAt; rw [dif_pos h]) m hc

theorem paths_meet_not {T : Type} (i j : Fin 4) (hij : i ≠ j) (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T)
    (els : HProg sem meets T) (s : Fin 4 → S) (h : ¬ meets (s i) (s j) = true)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (he : HasPaths els s m) :
    HasPaths (hmeetAt i j hij cont els) s m :=
  paths_congr _ els s m (fun k => by unfold hmeetAt; rw [dif_neg h]) he

/-! ## 2. The try's paths -/

theorem read_paths {T : Type} (r : ∀ x : S, A x) (done : M2' → M2' → HProg sem meets T)
    (doneM : M2' → M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hdone : ∀ G R s, HasPaths (done G R) s (doneM G R s)) (G : M2') (s : Fin 4 → S) :
    HasPaths (readP r done G) s (readM sem r doneM G s) :=
  paths_act 3 (fun s => r (s 3)) _ s
    (fun k => doneM G ((sem (s 3) (r (s 3))).K k) (Function.update s 3 ((sem (s 3) (r (s 3))).next k)))
    (fun _ => hdone _ _ _)

theorem follow_paths {T : Type} (q : ∀ x : S, A x) (fin off : M2' → HProg sem meets T)
    (finM offM : M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hfin : ∀ G s, HasPaths (fin G) s (finM G s)) (hoff : ∀ G s, HasPaths (off G) s (offM G s)) :
    ∀ (js : List ℕ) (G : M2') (s : Fin 4 → S),
      HasPaths (followP q fin off js G) s (followM sem q finM offM js G s) := by
  intro js
  induction js with
  | nil =>
    intro G s
    exact hfin G s
  | cons j js ih =>
    intro G s
    refine paths_act 3 (fun s => q (s 3))
      (fun s j' => if j'.val = j then followP q fin off js ((sem (s 3) (q (s 3))).K j' * G)
        else off ((sem (s 3) (q (s 3))).K j' * G)) s
      (fun j' => if j'.val = j then
          followM sem q finM offM js ((sem (s 3) (q (s 3))).K j' * G)
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))
        else offM ((sem (s 3) (q (s 3))).K j' * G) (Function.update s 3 ((sem (s 3) (q (s 3))).next j')))
      (fun j' => ?_)
    by_cases hj : j'.val = j
    · simp only [if_pos hj]
      exact ih _ _
    · simp only [if_neg hj]
      exact hoff _ _

theorem undo_paths {T : Type} (q r : ∀ x : S, A x) (done : M2' → M2' → HProg sem meets T)
    (doneM : M2' → M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hdone : ∀ G R s, HasPaths (done G R) s (doneM G R s)) :
    ∀ (n : ℕ) (G : M2') (s : Fin 4 → S), HasPaths (undoP q r done n G) s (undoM sem q r doneM n G s) := by
  intro n
  induction n with
  | zero =>
    intro G s
    exact read_paths r done doneM hdone G s
  | succ n ih =>
    intro G s
    by_cases hQ : Quiet sem r (s 3) G
    · have e : undoM sem q r doneM (n + 1) G s = readM sem r doneM G s := by simp only [undoM, if_pos hQ]
      rw [e]
      exact paths_congr _ (readP r done G) s _ (fun k => by simp only [undoP, if_pos hQ])
        (read_paths r done doneM hdone G s)
    · have e : undoM sem q r doneM (n + 1) G s = ∑ j : Fin (sem (s 3) (q (s 3))).n,
          (undoM sem q r doneM n ((sem (s 3) (q (s 3))).K j * G)
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j))).map
            (after (onWay4 3 ((sem (s 3) (q (s 3))).K j))) := by simp only [undoM, if_neg hQ]
      rw [e]
      refine paths_congr _ (hact 3 (fun s => q (s 3))
        (fun s j => undoP q r done n ((sem (s 3) (q (s 3))).K j * G))) s _
        (fun k => by simp only [undoP, if_neg hQ]) ?_
      exact paths_act 3 (fun s => q (s 3)) _ s _ (fun j => ih _ _)

/-- **The try's paths.** From every `s` the try has a form whose paths, counted with repeats, are `tryM`. -/
theorem the_trys_paths (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3)
    (q r : ∀ x : S, A x) (js : (Fin 4 → S) → List ℕ) (n : ℕ) (s : Fin 4 → S) :
    HasPaths (tryP sem meets u v hu hv q r js n) s (tryM sem meets u v q r js n s) := by
  have hund : ∀ (b1 : Bool) (G : M2') (s' : Fin 4 → S),
      HasPaths (undoP (sem := sem) (meets := meets) q r (fun G' R => hret (TryTag.undo b1 G' R)) n G) s'
        (undoM sem q r (fun G' R s'' => {(TryTag.undo b1 G' R, s'', 1)}) n G s') :=
    fun b1 => undo_paths q r _ _ (fun _ _ s => paths_ret _ s) n
  unfold APFSib.TryPaths.tryM
  by_cases h : meets (s u) (s 3) = true
  · rw [if_pos h]
    refine paths_meet u 3 hu _ _ s h _ (fun r1 => ?_)
    refine follow_paths q _ _ _ _ (fun G s' => ?_) (fun G s' => hund _ G s') (js s) 1 s
    by_cases hm : meets (s' v) (s' 3) = true
    · simp only [if_pos hm]
      exact paths_meet v 3 hv _ _ s' hm _ (fun r2 => read_paths r _ _ (fun _ _ s => paths_ret _ s) G s')
    · simp only [if_neg hm]
      exact paths_meet_not v 3 hv _ _ s' hm _ (hund _ G s')
  · rw [if_neg h]
    exact paths_meet_not u 3 hu _ _ s h _ (paths_ret _ s)

/-! ## 3. Every path is told its map -/

theorem all_step {T : Type} {n : ℕ} (m : Fin n → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (X : Fin n → Matrix W4 W4 ℂ) (good : T × (Fin 4 → S) × Matrix W4 W4 ℂ → Prop)
    (h : ∀ j, ∀ y ∈ m j, good (after (X j) y)) : ∀ x ∈ ∑ j, (m j).map (after (X j)), good x := by
  intro x hx
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hj
  exact h j y hy

theorem follow_all {T : Type} (q : ∀ x : S, A x)
    (finM offM : M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (acc : M2' → T × (Fin 4 → S) × Matrix W4 W4 ℂ → Prop)
    (hacc : ∀ (G X : M2') (y : T × (Fin 4 → S) × Matrix W4 W4 ℂ), acc (X * G) y → acc G (after (onWay4 3 X) y))
    (I : (Fin 4 → S) → Prop) (hI : ∀ (s : Fin 4 → S) (x : S), I s → I (Function.update s 3 x))
    (hoff : ∀ (G : M2') (s : Fin 4 → S), I s → ∀ y ∈ offM G s, acc G y) :
    ∀ (js : List ℕ) (G : M2') (s : Fin 4 → S), I s →
      (∀ (G' : M2') (s' : Fin 4 → S), I s' → G' = runMap sem q (s 3) js * G → s' 3 = runEnd sem q (s 3) js →
        ∀ y ∈ finM G' s', acc G' y) →
      ∀ y ∈ followM sem q finM offM js G s, acc G y := by
  intro js
  induction js with
  | nil =>
    intro G s hs hfin
    exact hfin G s hs (by simp [runMap]) (by simp [runEnd])
  | cons j js ih =>
    intro G s hs hfin
    refine all_step (fun j' : Fin (sem (s 3) (q (s 3))).n => if j'.val = j then
          followM sem q finM offM js ((sem (s 3) (q (s 3))).K j' * G)
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))
        else offM ((sem (s 3) (q (s 3))).K j' * G) (Function.update s 3 ((sem (s 3) (q (s 3))).next j')))
      (fun j' => onWay4 3 ((sem (s 3) (q (s 3))).K j')) (acc G) (fun j' y hy => ?_)
    by_cases hj : j'.val = j
    · rw [if_pos hj] at hy
      subst hj
      refine hacc G _ y (ih _ _ (hI s _ hs) (fun G' s' hs' hG' he' => hfin G' s' hs' ?_ ?_) y hy)
      · rw [hG', Function.update_self]
        simp only [runMap, dif_pos j'.isLt, Fin.eta, Matrix.mul_assoc]
      · rw [he', Function.update_self]
        simp only [runEnd, dif_pos j'.isLt, Fin.eta]
    · rw [if_neg hj] at hy
      exact hacc G _ y (hoff _ _ (hI s _ hs) y hy)

theorem undo_all {T : Type} (q r : ∀ x : S, A x)
    (doneM : M2' → M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (acc : M2' → T × (Fin 4 → S) × Matrix W4 W4 ℂ → Prop)
    (hacc : ∀ (G X : M2') (y : T × (Fin 4 → S) × Matrix W4 W4 ℂ), acc (X * G) y → acc G (after (onWay4 3 X) y))
    (I : (Fin 4 → S) → Prop) (hI : ∀ (s : Fin 4 → S) (x : S), I s → I (Function.update s 3 x))
    (hdone : ∀ (G : M2') (s : Fin 4 → S) (k : Fin (sem (s 3) (r (s 3))).n), I s →
      ∀ y ∈ doneM G ((sem (s 3) (r (s 3))).K k) (Function.update s 3 ((sem (s 3) (r (s 3))).next k)),
        acc G (after (onWay4 3 ((sem (s 3) (r (s 3))).K k)) y)) :
    ∀ (n : ℕ) (G : M2') (s : Fin 4 → S), I s → ∀ y ∈ undoM sem q r doneM n G s, acc G y := by
  have hread : ∀ (G : M2') (s : Fin 4 → S), I s → ∀ y ∈ readM sem r doneM G s, acc G y := fun G s hs =>
    all_step _ _ (acc G) (fun k y hy => hdone G s k hs y hy)
  intro n
  induction n with
  | zero =>
    intro G s hs
    exact hread G s hs
  | succ n ih =>
    intro G s hs y hy
    by_cases hQ : Quiet sem r (s 3) G
    · simp only [undoM, if_pos hQ] at hy
      exact hread G s hs y hy
    · simp only [undoM, if_neg hQ] at hy
      exact all_step _ _ (acc G) (fun j y hy => hacc G _ y (ih _ _ (hI s _ hs) y hy)) y hy

/-- **Every path of the try is told its map.** -/
theorem every_path_of_the_try_is_told_its_map (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (u v : Fin 4)
    (q r : ∀ x : S, A x) (js : (Fin 4 → S) → List ℕ) (n : ℕ) (s : Fin 4 → S) :
    ∀ x ∈ tryM sem meets u v q r js n s, x.2.2 = pathMap u v x.1 ∧ (∀ i, i ≠ 3 → x.2.1 i = s i) ∧
      TagOf sem q r (s 3) (js s) x.1 ∧ (meets (s u) (s 3) = true → x.1 ≠ TryTag.none) := by
  unfold APFSib.TryPaths.tryM
  by_cases h : meets (s u) (s 3) = true
  · rw [if_pos h]
    refine all_step _ _ _ (fun r1 y hy => ?_)
    have hacc : ∀ (G X : M2') (y : TryTag × (Fin 4 → S) × Matrix W4 W4 ℂ),
        (y.2.2 * (onWay4 3 (X * G) * meetK4 u 3 (decide (r1 = 0))) = pathMap u v y.1 ∧
          (∀ i, i ≠ 3 → y.2.1 i = s i) ∧ TagOf sem q r (s 3) (js s) y.1 ∧
          (meets (s u) (s 3) = true → y.1 ≠ TryTag.none)) →
        ((after (onWay4 3 X) y).2.2 * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) =
            pathMap u v (after (onWay4 3 X) y).1 ∧
          (∀ i, i ≠ 3 → (after (onWay4 3 X) y).2.1 i = s i) ∧
          TagOf sem q r (s 3) (js s) (after (onWay4 3 X) y).1 ∧
          (meets (s u) (s 3) = true → (after (onWay4 3 X) y).1 ≠ TryTag.none)) := by
      intro G X y hk
      have e1 : y.2.2 * onWay4 3 X * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) =
          y.2.2 * (onWay4 3 (X * G) * meetK4 u 3 (decide (r1 = 0))) := by
        rw [← APFSib.LabelTreeThm.onWay4_mul]
        simp only [Matrix.mul_assoc]
      show y.2.2 * onWay4 3 X * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) = pathMap u v y.1 ∧ _
      rw [e1]
      exact hk
    have hI : ∀ (s' : Fin 4 → S) (x : S), (∀ i, i ≠ 3 → s' i = s i) →
        ∀ i, i ≠ 3 → Function.update s' 3 x i = s i := fun s' x hs' i hi => by
      rw [Function.update_of_ne hi]
      exact hs' i hi
    have hoff : ∀ (G : M2') (s' : Fin 4 → S), (∀ i, i ≠ 3 → s' i = s i) →
        ∀ y ∈ undoM sem q r (fun G' R s'' => {(TryTag.undo (decide (r1 = 0)) G' R, s'', 1)}) n G s',
          y.2.2 * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) = pathMap u v y.1 ∧
            (∀ i, i ≠ 3 → y.2.1 i = s i) ∧ TagOf sem q r (s 3) (js s) y.1 ∧
            (meets (s u) (s 3) = true → y.1 ≠ TryTag.none) := by
      intro G s' hs'
      refine undo_all q r _ (fun G y => y.2.2 * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) = pathMap u v y.1 ∧
        (∀ i, i ≠ 3 → y.2.1 i = s i) ∧ TagOf sem q r (s 3) (js s) y.1 ∧
        (meets (s u) (s 3) = true → y.1 ≠ TryTag.none)) hacc (fun s' => ∀ i, i ≠ 3 → s' i = s i) hI
        (fun G s' k hs' y hy => ?_) n G s' hs'
      rw [Multiset.mem_singleton] at hy
      subst hy
      refine ⟨?_, hI s' _ hs', ⟨s' 3, k, rfl⟩, fun _ hn => by cases hn⟩
      simp only [after, pathMap, Matrix.one_mul, Matrix.mul_assoc]
    have key := follow_all (sem := sem) q
      (fun G s' => if meets (s' v) (s' 3) = true then
          ∑ r2 : Fin 2, (readM sem r
            (fun G' R s'' => {(TryTag.gate (decide (r1 = 0)) (decide (r2 = 0)) G' R, s'', 1)}) G s').map
            (after (meetK4 v 3 (decide (r2 = 0))))
        else undoM sem q r (fun G' R s'' => {(TryTag.undo (decide (r1 = 0)) G' R, s'', 1)}) n G s')
      (fun G s' => undoM sem q r (fun G' R s'' => {(TryTag.undo (decide (r1 = 0)) G' R, s'', 1)}) n G s')
      (fun G y => y.2.2 * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) = pathMap u v y.1 ∧
        (∀ i, i ≠ 3 → y.2.1 i = s i) ∧ TagOf sem q r (s 3) (js s) y.1 ∧
        (meets (s u) (s 3) = true → y.1 ≠ TryTag.none)) hacc (fun s' => ∀ i, i ≠ 3 → s' i = s i) hI hoff
      (js s) 1 s (fun _ _ => rfl) (fun G' s' hs' hG' he' y hy => by
        by_cases hm : meets (s' v) (s' 3) = true
        · simp only [if_pos hm] at hy
          revert y
          refine all_step _ _ _ (fun r2 y hy => ?_)
          revert y
          refine all_step _ _ _ (fun k y hy => ?_)
          rw [Multiset.mem_singleton] at hy
          subst hy
          refine ⟨?_, hI s' _ hs', ⟨by rw [hG', Matrix.mul_one], s' 3, k, he', rfl⟩, fun _ hn => by cases hn⟩
          simp only [after, pathMap, Matrix.one_mul, Matrix.mul_assoc]
        · simp only [if_neg hm] at hy
          exact hoff G' s' hs' y hy) y hy
    rw [APFSib.OneTryThm.onWay4_one, Matrix.one_mul] at key
    exact key
  · rw [if_neg h]
    intro x hx
    rw [Multiset.mem_singleton] at hx
    subst hx
    exact ⟨rfl, fun _ _ => rfl, trivial, fun h' => absurd h' h⟩

/-! ## 4. Weights -/

theorem mass_after {T : Type} (sel : T → Bool) (ψ : W4 → ℂ) (X : Matrix W4 W4 ℂ)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    mass sel ψ (m.map (after X)) = mass sel (X *ᵥ ψ) m := by
  simp only [mass, Multiset.map_map, Function.comp_def, after, Matrix.mulVec_mulVec]
  rfl

theorem mass_sum {T : Type} {n : ℕ} (sel : T → Bool) (ψ : W4 → ℂ)
    (m : Fin n → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) :
    mass sel ψ (∑ j, m j) = ∑ j, mass sel ψ (m j) :=
  map_sum ((Multiset.sumAddMonoidHom (M := ℝ)).comp
    (Multiset.mapAddMonoidHom fun x : T × (Fin 4 → S) × Matrix W4 W4 ℂ =>
      if sel x.1 = true then wt (x.2.2 *ᵥ ψ) else 0)) m Finset.univ

theorem mass_single {T : Type} (sel : T → Bool) (ψ : W4 → ℂ) (t : T) (e : Fin 4 → S) :
    mass sel ψ ({(t, e, 1)} : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) =
      if sel t = true then wt ψ else 0 := by
  simp only [mass, Multiset.map_singleton, Multiset.sum_singleton, Matrix.one_mulVec]

theorem wt_eq (ψ : W4 → ℂ) : ((wt ψ : ℝ) : ℂ) = star ψ ⬝ᵥ ψ := by
  simp only [wt, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

theorem wt_mulVec (X : Matrix W4 W4 ℂ) (ψ : W4 → ℂ) :
    ((wt (X *ᵥ ψ) : ℝ) : ℂ) = star ψ ⬝ᵥ ((Xᴴ * X) *ᵥ ψ) := by
  rw [wt_eq, Matrix.star_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.dotProduct_mulVec]

/-- Maps whose squares sum to one keep a vector's weight. -/
theorem wt_sum_one {ι : Type} [Fintype ι] (X : ι → Matrix W4 W4 ℂ) (h : ∑ k, (X k)ᴴ * X k = 1) (ψ : W4 → ℂ) :
    ∑ k, wt (X k *ᵥ ψ) = wt ψ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [wt_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, h, Matrix.one_mulVec, wt_eq]

/-- A map whose square is `g` times one multiplies a vector's weight by `g`. -/
theorem wt_scal (X : Matrix W4 W4 ℂ) (g : ℝ) (h : Xᴴ * X = ((g : ℝ) : ℂ) • (1 : Matrix W4 W4 ℂ)) (ψ : W4 → ℂ) :
    wt (X *ᵥ ψ) = g * wt ψ := by
  apply Complex.ofReal_injective
  rw [wt_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, ← wt_eq]
  push_cast
  rfl

/-- An act's branch maps on the helper have squares summing to one. -/
theorem inst_sum (x : S) (a : A x) :
    ∑ k, (onWay4 3 ((sem x a).K k))ᴴ * onWay4 3 ((sem x a).K k) = 1 := by
  simp only [APFSib.LabelTreeThm.onWay4_ct, APFSib.LabelTreeThm.onWay4_mul]
  rw [← APFSib.LabelTreeThm.onWay4_sum, (sem x a).sum_one, APFSib.OneTryThm.onWay4_one]

/-- A meeting's two marks have squares summing to one. -/
theorem meet_sum (i j : Fin 4) :
    ∑ r : Fin 2, (meetK4 i j (decide (r = 0)))ᴴ * meetK4 i j (decide (r = 0)) = 1 := by
  simp only [Fin.sum_univ_two, meetK4, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add]
  rw [← Matrix.diagonal_one]
  congr 1
  funext w
  by_cases h : side4 i w = side4 j w <;> simp [h]

/-! ## 5. The weight on the paths with both meetings -/

theorem read_undo_no_gate (r : ∀ x : S, A x) (b1 : Bool) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ) :
    mass isGate ψ (readM sem r (fun G' R s'' => {(TryTag.undo b1 G' R, s'', 1)}) G s) = 0 := by
  simp only [readM, mass_sum, mass_after, mass_single, isGate]
  simp

/-- The undo has no path with both meetings. -/
theorem undo_no_gate (q r : ∀ x : S, A x) (b1 : Bool) :
    ∀ (n : ℕ) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ),
      mass isGate ψ (undoM sem q r (fun G' R s'' => {(TryTag.undo b1 G' R, s'', 1)}) n G s) = 0 := by
  intro n
  induction n with
  | zero =>
    intro G s ψ
    exact read_undo_no_gate r b1 G s ψ
  | succ n ih =>
    intro G s ψ
    by_cases hQ : Quiet sem r (s 3) G
    · simp only [undoM, if_pos hQ]
      exact read_undo_no_gate r b1 G s ψ
    · simp only [undoM, if_neg hQ, mass_sum, mass_after, ih, Finset.sum_const_zero]

/-- The reading told both meetings keeps the weight. -/
theorem read_gate_mass (r : ∀ x : S, A x) (b1 b2 : Bool) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ) :
    mass isGate ψ (readM sem r (fun G' R s'' => {(TryTag.gate b1 b2 G' R, s'', 1)}) G s) = wt ψ := by
  simp only [readM, mass_sum, mass_after, mass_single, isGate, if_true]
  exact wt_sum_one _ (inst_sum _ _) ψ

/-- A run followed, where each of its numbers is a branch and nothing off it is of the kind picked out, carries
the weight after the run's map to what the run ends with. -/
theorem follow_mass {T : Type} (sel : T → Bool) (q : ∀ x : S, A x)
    (finM offM : M2' → (Fin 4 → S) → Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ))
    (hoff : ∀ (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ), mass sel ψ (offM G s) = 0) :
    ∀ (js : List ℕ) (G : M2') (s : Fin 4 → S) (ψ : W4 → ℂ), RunOK sem q (s 3) js →
      mass sel ψ (followM sem q finM offM js G s) =
        mass sel (onWay4 3 (runMap sem q (s 3) js) *ᵥ ψ)
          (finM (runMap sem q (s 3) js * G) (Function.update s 3 (runEnd sem q (s 3) js))) := by
  intro js
  induction js with
  | nil =>
    intro G s ψ _
    simp only [followM, runMap, runEnd, APFSib.OneTryThm.onWay4_one, Matrix.one_mulVec, Matrix.one_mul,
      Function.update_eq_self]
  | cons j js ih =>
    intro G s ψ hrun
    obtain ⟨h, hok⟩ := hrun
    show mass sel ψ (∑ j' : Fin (sem (s 3) (q (s 3))).n,
      (if j'.val = j then
          followM sem q finM offM js ((sem (s 3) (q (s 3))).K j' * G)
            (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))
        else offM ((sem (s 3) (q (s 3))).K j' * G)
          (Function.update s 3 ((sem (s 3) (q (s 3))).next j'))).map
        (after (onWay4 3 ((sem (s 3) (q (s 3))).K j')))) = _
    rw [mass_sum]
    simp only [mass_after]
    rw [Finset.sum_eq_single (⟨j, h⟩ : Fin (sem (s 3) (q (s 3))).n)]
    · rw [if_pos rfl, ih _ _ _ (by rw [Function.update_self]; exact hok)]
      simp only [Function.update_self, Function.update_idem, Matrix.mulVec_mulVec,
        APFSib.LabelTreeThm.onWay4_mul, runMap, runEnd, dif_pos h, Matrix.mul_assoc]
    · intro j' _ hj'
      have hne : ¬ j'.val = j := fun e => hj' (Fin.ext e)
      rw [if_neg hne]
      exact hoff _ _ _
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

/-- **The weight on the paths with both meetings.** -/
theorem the_weight_on_the_paths_with_both_meetings (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (u v : Fin 4) (hv : v ≠ 3) (q r : ∀ x : S, A x) (js : (Fin 4 → S) → List ℕ) (n : ℕ) (s : Fin 4 → S)
    (ψ : W4 → ℂ) (h : meets (s u) (s 3) = true) (hrun : RunOK sem q (s 3) (js s))
    (hend : meets (s v) (runEnd sem q (s 3) (js s)) = true) :
    mass isGate ψ (tryM sem meets u v q r js n s) =
      ∑ r1 : Fin 2, wt (onWay4 3 (runMap sem q (s 3) (js s)) *ᵥ (meetK4 u 3 (decide (r1 = 0)) *ᵥ ψ)) := by
  unfold APFSib.TryPaths.tryM
  rw [if_pos h, mass_sum]
  refine Finset.sum_congr rfl (fun r1 _ => ?_)
  rw [mass_after, follow_mass isGate q _ _ (fun G s ψ => undo_no_gate q r _ n G s ψ) (js s) 1 s _ hrun]
  simp only [Function.update_of_ne hv, Function.update_self, hend, if_true, mass_sum, mass_after,
    read_gate_mass]
  exact wt_sum_one _ (meet_sum v 3) _

/-- **Where the run's map is a multiple of a unitary,** the weight on the paths with both meetings is that
multiple's square times the vector's weight. -/
theorem the_weight_on_the_paths_with_both_meetings_where_the_runs_map_is_a_multiple_of_a_unitary
    (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (u v : Fin 4) (hv : v ≠ 3) (q r : ∀ x : S, A x)
    (js : (Fin 4 → S) → List ℕ) (n : ℕ) (s : Fin 4 → S) (ψ : W4 → ℂ) (h : meets (s u) (s 3) = true)
    (hrun : RunOK sem q (s 3) (js s)) (hend : meets (s v) (runEnd sem q (s 3) (js s)) = true) (g : ℝ)
    (hG : (runMap sem q (s 3) (js s))ᴴ * runMap sem q (s 3) (js s) = ((g : ℝ) : ℂ) • (1 : M2')) :
    mass isGate ψ (tryM sem meets u v q r js n s) = g * wt ψ := by
  rw [the_weight_on_the_paths_with_both_meetings sem meets u v hv q r js n s ψ h hrun hend]
  have hW : (onWay4 3 (runMap sem q (s 3) (js s)))ᴴ * onWay4 3 (runMap sem q (s 3) (js s)) =
      ((g : ℝ) : ℂ) • (1 : Matrix W4 W4 ℂ) := by
    rw [APFSib.LabelTreeThm.onWay4_ct, APFSib.LabelTreeThm.onWay4_mul, hG, onWay4_smul,
      APFSib.OneTryThm.onWay4_one]
  simp only [wt_scal _ g hW]
  rw [← Finset.mul_sum, wt_sum_one _ (meet_sum u 3) ψ]

end APFSib.TryPathsThm
