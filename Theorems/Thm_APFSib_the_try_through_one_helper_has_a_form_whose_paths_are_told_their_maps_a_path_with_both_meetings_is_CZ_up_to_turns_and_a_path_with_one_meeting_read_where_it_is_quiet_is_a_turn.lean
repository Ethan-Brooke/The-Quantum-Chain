/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_try_through_one_helper_has_a_form_whose_paths_are_told_their_maps_a_path_with_both_meetings_is_CZ_up_to_turns_and_a_path_with_one_meeting_read_where_it_is_quiet_is_a_turn
title: The try through one helper has a form whose paths are told their maps; a path with both meetings is CZ up
 to turns; and a path with one meeting, read where it is quiet, is a turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 07:01 Pacific: "Proceed". Row 203's form calculus (form_ret, form_step,
 form_congr), carried to maps on the four numbers' corners; row 220's algebra (through_one_helper,
 through_one_flat_helper_is_CZ, one_meeting_then_a_map_read_out, one_meeting_read_out_is_a_turn, row_after).
status: PROVED, for all instruments, every rule of meeting and every run. It asks nothing of any world.
statement: in words. Number 3 is the helper; u and v are numbers other than 3.
 1. (wform_ret, wform_congr, wform_step) Forms on the corners: of nothing done; of a program whose tree is
    another's; of a step followed by a program for each branch.
 2. (has_ret, has_mono, has_congr, has_step, has_act, has_meet, has_meet_not) The same for HasForm: a program
    has a form with every path good if, after each first step, what follows has one whose paths are good after
    that step's map.
 3. (follow_has, undo_has) A run followed on the helper, and the undo, have forms, given forms of what they end
    with.
 4. (the_try_has_a_form) From every s the try has a form on which every path's map is pathMap of its tag, every
    number but the helper ends where it began, the tag holds TagOf, and where u meets the helper the tag is not
    "nothing done".
 5. (a_path_with_both_meetings_is_CZ_up_to_turns) If the helper came in holding a column f with entries of one
    size, the reading's branch map is a multiple κ of a column beside a row with entries of one size, and the map
    between the meetings is flat with orthogonal columns, then the path's map after the helper's coming in is κ c
    times a turn of u, a turn of v, CZ on u and v, and the helper's new column beside its old row; c has the size
    of the three sizes' product.
 6. (quiet_row, a_path_with_one_meeting_read_quietly_is_a_turn) If the reading's branch map is such a multiple and
    its row through the helper's map has entries of one size with f, the path's map after the helper's coming in
    is κ c times a turn of u and the helper's new column beside its old row. Where the reading is quiet in the
    Def's sense and the branch's column is not nought, its row through the map has entries of one size.
note: Item 4 is structure only: it does not say which tags occur, with what weight, or that the run's map is
 flat. Those are the one world's, and are not typed here. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_FormsOnTheFourNumbersCornersAMeetingOfTwoNumbersAsAProgramARunFollowedWithTheHelpersMapKeptTheUndoAndTheTryThroughOneHelperWithItsTagsAndTheirMaps
import Theorems.Thm_APFSib_through_one_flat_helper_two_read_meetings_with_a_quarter_word_success_between_are_CZ_on_the_two_numbers_met_up_to_a_turn_of_each_and_one_meeting_read_out_is_a_turn_of_one
import Theorems.Thm_APFSib_helper_programs_have_a_form_at_each_situation_through_their_acts_meetings_and_binds_and_forms_at_every_situation_give_prep_its_decomposition

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.HelperProg
  APFSib.OneTry APFSib.OneHelper APFSib.OneHelperThm APFSib.LabelTreeThm

namespace APFSib.OneTryThm

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

/-! ## 1. Forms on the corners -/

/-- Nothing done: one path, ending where it began, told its tag, with the map one. -/
theorem wform_ret {T : Type} (t : T) (s : Fin 4 → S) :
    WFormAt (hret (sem := sem) (meets := meets) t) s Unit (fun _ => t) (fun _ => s) (fun _ => 1) := by
  refine ⟨fun k M _ Φ => ?_, fun k l => ⟨(), l, ?_, rfl⟩⟩
  · simp only [hret, Fintype.univ_punit, Finset.sum_singleton, Matrix.mul_one]
    rfl
  · simp only [hret, Matrix.mul_one]

/-- A program whose tree from `s` is another's has its form there. -/
theorem wform_congr {T : Type} (P Q : HProg sem meets T) (s : Fin 4 → S) (h : ∀ k, P k s = Q k s)
    (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ)
    (hQ : WFormAt Q s ι tag endS K) : WFormAt P s ι tag endS K := by
  refine ⟨fun k M _ Φ => ?_, fun k => ?_⟩
  · rw [h k]; exact hQ.1 k M Φ
  · rw [h k]; exact hQ.2 k

/-- A program whose tree from `s` is a step, then a program for each branch from where it ends: the paths are a
branch followed by a path of that branch's program. -/
theorem wform_step {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (b : JAct4 A meets s)
    (cont : Fin (jsem4 sem meets s b).n → HProg sem meets T)
    (hP : ∀ k, P k s = TreeM.step s b (fun j => cont j k ((jsem4 sem meets s b).next j)))
    (ι : Fin (jsem4 sem meets s b).n → Type) [∀ j, Fintype (ι j)] (tag : ∀ j, ι j → T)
    (endS : ∀ j, ι j → Fin 4 → S) (K : ∀ j, ι j → Matrix W4 W4 ℂ)
    (hc : ∀ j, WFormAt (cont j) ((jsem4 sem meets s b).next j) (ι j) (tag j) (endS j) (K j)) :
    WFormAt P s (Σ j, ι j) (fun x => tag x.1 x.2) (fun x => endS x.1 x.2)
      (fun x => K x.1 x.2 * (jsem4 sem meets s b).K x.1) := by
  refine ⟨fun k M _ Φ => ?_, fun k => ?_⟩
  · rw [hP k]
    show ∑ l : Fin (∑ j, leafNM (cont j k ((jsem4 sem meets s b).next j))),
      Φ (leafKM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s b
        (fun j => cont j k ((jsem4 sem meets s b).next j))) l) = _
    rw [APFSib.ResRetryThm.sum_fin_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 : ∀ l', leafKM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s b
        (fun j => cont j k ((jsem4 sem meets s b).next j))) (finSigmaFinEquiv ⟨j, l'⟩) =
        leafKM (cont j k ((jsem4 sem meets s b).next j)) l' * (jsem4 sem meets s b).K j := by
      intro l'
      simp only [leafKM]
      rw [Equiv.symm_apply_apply]
    refine (Finset.sum_congr rfl (fun l' _ => congrArg Φ (e1 l'))).trans ?_
    refine ((hc j).1 k M (fun L => Φ (L * (jsem4 sem meets s b).K j))).trans ?_
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l' _ => ?_))
    rw [Matrix.mul_assoc]
  · rw [hP k]
    intro l
    obtain ⟨⟨j, l1⟩, rfl⟩ : ∃ x, finSigmaFinEquiv x = l := ⟨_, Equiv.apply_symm_apply _ l⟩
    obtain ⟨p, l2, e2, f2⟩ := (hc j).2 k l1
    refine ⟨⟨j, p⟩, l2, ?_, ?_⟩
    · show leafKM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s b
        (fun j => cont j k ((jsem4 sem meets s b).next j))) (finSigmaFinEquiv ⟨j, l1⟩) = _
      simp only [leafKM]
      rw [Equiv.symm_apply_apply]
      show _ * (jsem4 sem meets s b).K j = _
      refine (congrArg (· * (jsem4 sem meets s b).K j) e2).trans ?_
      rw [Matrix.mul_assoc]
    · show leafEndM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s b
        (fun j => cont j k ((jsem4 sem meets s b).next j))) (finSigmaFinEquiv ⟨j, l1⟩) = _
      simp only [leafEndM]
      rw [Equiv.symm_apply_apply]
      exact f2

/-! ## 2. Programs with a form whose paths are good -/

theorem has_ret {T : Type} (t : T) (s : Fin 4 → S) (good : T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop)
    (h : good t s 1) : HasForm (hret (sem := sem) (meets := meets) t) s good :=
  ⟨Unit, inferInstance, fun _ => t, fun _ => s, fun _ => 1, wform_ret t s, fun _ => h⟩

theorem has_mono {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (good good' : T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop) (h : HasForm P s good)
    (hg : ∀ t e K, good t e K → good' t e K) : HasForm P s good' := by
  obtain ⟨ι, inst, tag, endS, K, hW, hG⟩ := h
  exact ⟨ι, inst, tag, endS, K, hW, fun p => hg _ _ _ (hG p)⟩

theorem has_congr {T : Type} (P Q : HProg sem meets T) (s : Fin 4 → S)
    (good : T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop) (h : ∀ k, P k s = Q k s) (hQ : HasForm Q s good) :
    HasForm P s good := by
  obtain ⟨ι, inst, tag, endS, K, hW, hG⟩ := hQ
  exact ⟨ι, inst, tag, endS, K, wform_congr P Q s h ι tag endS K hW, hG⟩

/-- A step, then for each branch a program whose paths are good after that branch's map. -/
theorem has_step {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (b : JAct4 A meets s)
    (cont : Fin (jsem4 sem meets s b).n → HProg sem meets T)
    (hP : ∀ k, P k s = TreeM.step s b (fun j => cont j k ((jsem4 sem meets s b).next j)))
    (good : T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop)
    (hc : ∀ j, HasForm (cont j) ((jsem4 sem meets s b).next j)
      (fun t e K => good t e (K * (jsem4 sem meets s b).K j))) :
    HasForm P s good := by
  choose ι inst tag endS K hW hG using hc
  exact ⟨Σ j, ι j, inferInstance, fun x => tag x.1 x.2, fun x => endS x.1 x.2,
    fun x => K x.1 x.2 * (jsem4 sem meets s b).K x.1,
    wform_step P s b cont hP ι tag endS K hW, fun x => hG x.1 x.2⟩

/-- An act on number `i`, then for each branch a program whose paths are good after that branch's map. -/
theorem has_act {T : Type} (i : Fin 4) (a : ∀ s : Fin 4 → S, A (s i))
    (cont : ∀ (s : Fin 4 → S), Fin (sem (s i) (a s)).n → HProg sem meets T) (s : Fin 4 → S)
    (good : T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop)
    (hc : ∀ j, HasForm (cont s j) (Function.update s i ((sem (s i) (a s)).next j))
      (fun t e K => good t e (K * onWay4 i ((sem (s i) (a s)).K j)))) :
    HasForm (hact i a cont) s good :=
  has_step (hact i a cont) s (.inl ⟨i, a s⟩) (fun j => cont s j) (fun _ => rfl) good hc

/-- Where `i` and `j` meet: their meeting, then for each record a program whose paths are good after its mark. -/
theorem has_meet {T : Type} (i j : Fin 4) (hij : i ≠ j) (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T)
    (els : HProg sem meets T) (s : Fin 4 → S) (h : meets (s i) (s j) = true)
    (good : T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop)
    (hc : ∀ r : Fin 2, HasForm (cont s r) s (fun t e K => good t e (K * meetK4 i j (decide (r = 0))))) :
    HasForm (hmeetAt i j hij cont els) s good :=
  has_step (hmeetAt i j hij cont els) s (.inr ⟨(i, j), hij, h⟩) (fun r => cont s r)
    (fun k => by unfold hmeetAt; rw [dif_pos h]) good hc

/-- Where `i` and `j` do not meet: the other program. -/
theorem has_meet_not {T : Type} (i j : Fin 4) (hij : i ≠ j) (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T)
    (els : HProg sem meets T) (s : Fin 4 → S) (h : ¬ meets (s i) (s j) = true)
    (good : T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop) (he : HasForm els s good) :
    HasForm (hmeetAt i j hij cont els) s good :=
  has_congr _ els s good (fun k => by unfold hmeetAt; rw [dif_neg h]) he

/-! ## 3. The run followed, and the undo -/

/-- A run followed on the helper has a form, given forms of what it ends with: at the run's end, told the run's
map after `G`, where the run ends; and off the run. -/
theorem follow_has {T : Type} (q : ∀ x : S, A x) (fin off : M2' → HProg sem meets T)
    (acc : M2' → T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop)
    (hacc : ∀ (G X : M2') (t : T) (e : Fin 4 → S) (K : Matrix W4 W4 ℂ),
      acc (X * G) t e K → acc G t e (K * onWay4 3 X))
    (I : (Fin 4 → S) → Prop) (hI : ∀ (s : Fin 4 → S) (x : S), I s → I (Function.update s 3 x))
    (hoff : ∀ (G : M2') (s : Fin 4 → S), I s → HasForm (off G) s (acc G)) :
    ∀ (js : List ℕ) (G : M2') (s : Fin 4 → S), I s →
      (∀ (G' : M2') (s' : Fin 4 → S), I s' → G' = runMap sem q (s 3) js * G → s' 3 = runEnd sem q (s 3) js →
        HasForm (fin G') s' (acc G')) →
      HasForm (followP q fin off js G) s (acc G) := by
  intro js
  induction js with
  | nil =>
    intro G s hs hfin
    exact hfin G s hs (by simp [runMap]) (by simp [runEnd])
  | cons j js ih =>
    intro G s hs hfin
    show HasForm (hact 3 (fun s => q (s 3))
      (fun s j' => if j'.val = j then followP q fin off js ((sem (s 3) (q (s 3))).K j' * G)
        else off ((sem (s 3) (q (s 3))).K j' * G))) s (acc G)
    refine has_act 3 (fun s => q (s 3)) _ s (acc G) (fun j' => ?_)
    by_cases hj : j'.val = j
    · rw [if_pos hj]
      subst hj
      refine has_mono _ _ _ _ (ih ((sem (s 3) (q (s 3))).K j' * G) _ (hI s _ hs)
        (fun G' s' hs' hG' he' => hfin G' s' hs' ?_ ?_)) (fun t e K h => hacc G _ t e K h)
      · rw [hG', Function.update_self]
        simp only [runMap, dif_pos j'.isLt, Fin.eta, Matrix.mul_assoc]
      · rw [he', Function.update_self]
        simp only [runEnd, dif_pos j'.isLt, Fin.eta]
    · rw [if_neg hj]
      exact has_mono _ _ _ _ (hoff _ _ (hI s _ hs)) (fun t e K h => hacc G _ t e K h)

/-- The undo has a form, given forms of what follows each branch of the reading. -/
theorem undo_has {T : Type} (q r : ∀ x : S, A x) (done : M2' → M2' → HProg sem meets T)
    (acc : M2' → T → (Fin 4 → S) → Matrix W4 W4 ℂ → Prop)
    (hacc : ∀ (G X : M2') (t : T) (e : Fin 4 → S) (K : Matrix W4 W4 ℂ),
      acc (X * G) t e K → acc G t e (K * onWay4 3 X))
    (I : (Fin 4 → S) → Prop) (hI : ∀ (s : Fin 4 → S) (x : S), I s → I (Function.update s 3 x))
    (hdone : ∀ (G : M2') (s : Fin 4 → S) (k : Fin (sem (s 3) (r (s 3))).n), I s →
      HasForm (done G ((sem (s 3) (r (s 3))).K k)) (Function.update s 3 ((sem (s 3) (r (s 3))).next k))
        (fun t e K => acc G t e (K * onWay4 3 ((sem (s 3) (r (s 3))).K k)))) :
    ∀ (n : ℕ) (G : M2') (s : Fin 4 → S), I s → HasForm (undoP q r done n G) s (acc G) := by
  have hread : ∀ (G : M2') (s : Fin 4 → S), I s → HasForm (readP r done G) s (acc G) := fun G s hs =>
    has_act 3 (fun s => r (s 3)) _ s (acc G) (fun k => hdone G s k hs)
  intro n
  induction n with
  | zero =>
    intro G s hs
    exact hread G s hs
  | succ n ih =>
    intro G s hs
    by_cases hQ : Quiet sem r (s 3) G
    · exact has_congr _ (readP r done G) s (acc G) (fun k => by simp only [undoP, if_pos hQ]) (hread G s hs)
    · refine has_congr _ (hact 3 (fun s => q (s 3))
        (fun s j => undoP q r done n ((sem (s 3) (q (s 3))).K j * G))) s (acc G)
        (fun k => by simp only [undoP, if_neg hQ]) ?_
      exact has_act 3 (fun s => q (s 3)) _ s (acc G)
        (fun j => has_mono _ _ _ _ (ih _ _ (hI s _ hs)) (fun t e K h => hacc G _ t e K h))

/-! ## 4. The try -/

theorem onWay4_one (i : Fin 4) : onWay4 i (1 : M2') = 1 := by
  have h := onWay4_diagonal i (fun _ => (1 : ℂ))
  simp only [Matrix.diagonal_one] at h
  exact h

/-- **The try has a form.** From every `s`: every path's map is `pathMap` of its tag; every number but the helper
ends where it began; the tag holds `TagOf`; and where `u` meets the helper the tag is not "nothing done". -/
theorem the_try_has_a_form (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (u v : Fin 4) (hu : u ≠ 3)
    (hv : v ≠ 3) (q r : ∀ x : S, A x) (js : (Fin 4 → S) → List ℕ) (n : ℕ) (s : Fin 4 → S) :
    HasForm (tryP sem meets u v hu hv q r js n) s
      (fun t e K => K = pathMap u v t ∧ (∀ i, i ≠ 3 → e i = s i) ∧ TagOf sem q r (s 3) (js s) t ∧
        (meets (s u) (s 3) = true → t ≠ TryTag.none)) := by
  by_cases h : meets (s u) (s 3) = true
  · refine has_meet u 3 hu _ _ s h _ (fun r1 => ?_)
    have hacc : ∀ (G X : M2') (t : TryTag) (e : Fin 4 → S) (K : Matrix W4 W4 ℂ),
        (K * (onWay4 3 (X * G) * meetK4 u 3 (decide (r1 = 0))) = pathMap u v t ∧ (∀ i, i ≠ 3 → e i = s i) ∧
          TagOf sem q r (s 3) (js s) t ∧ (meets (s u) (s 3) = true → t ≠ TryTag.none)) →
        (K * onWay4 3 X * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) = pathMap u v t ∧
          (∀ i, i ≠ 3 → e i = s i) ∧ TagOf sem q r (s 3) (js s) t ∧
          (meets (s u) (s 3) = true → t ≠ TryTag.none)) := by
      intro G X t e K hk
      have e1 : K * onWay4 3 X * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) =
          K * (onWay4 3 (X * G) * meetK4 u 3 (decide (r1 = 0))) := by
        rw [← onWay4_mul]
        simp only [Matrix.mul_assoc]
      rw [e1]
      exact hk
    have hI : ∀ (s' : Fin 4 → S) (x : S), (∀ i, i ≠ 3 → s' i = s i) →
        ∀ i, i ≠ 3 → Function.update s' 3 x i = s i := fun s' x hs' i hi => by
      rw [Function.update_of_ne hi]
      exact hs' i hi
    have hoff : ∀ (G : M2') (s' : Fin 4 → S), (∀ i, i ≠ 3 → s' i = s i) →
        HasForm (undoP (sem := sem) (meets := meets) q r
          (fun G' R => hret (TryTag.undo (decide (r1 = 0)) G' R)) n G) s'
          (fun t e K => K * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) = pathMap u v t ∧
            (∀ i, i ≠ 3 → e i = s i) ∧ TagOf sem q r (s 3) (js s) t ∧
            (meets (s u) (s 3) = true → t ≠ TryTag.none)) := by
      intro G s' hs'
      refine undo_has q r _ (fun G t e K => K * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) = pathMap u v t ∧
        (∀ i, i ≠ 3 → e i = s i) ∧ TagOf sem q r (s 3) (js s) t ∧
        (meets (s u) (s 3) = true → t ≠ TryTag.none)) hacc (fun s' => ∀ i, i ≠ 3 → s' i = s i) hI
        (fun G s' k hs' => has_ret _ _ _ ⟨?_, hI s' _ hs', ⟨s' 3, k, rfl⟩, fun _ hn => by cases hn⟩) n G s' hs'
      simp only [pathMap, Matrix.one_mul, Matrix.mul_assoc]
    have key := follow_has (sem := sem) (meets := meets) q
      (fun G => hmeetAt v 3 hv
        (fun _ r2 => readP r (fun G' R => hret (TryTag.gate (decide (r1 = 0)) (decide (r2 = 0)) G' R)) G)
        (undoP q r (fun G' R => hret (TryTag.undo (decide (r1 = 0)) G' R)) n G))
      (fun G => undoP q r (fun G' R => hret (TryTag.undo (decide (r1 = 0)) G' R)) n G)
      (fun G t e K => K * (onWay4 3 G * meetK4 u 3 (decide (r1 = 0))) = pathMap u v t ∧
        (∀ i, i ≠ 3 → e i = s i) ∧ TagOf sem q r (s 3) (js s) t ∧
        (meets (s u) (s 3) = true → t ≠ TryTag.none)) hacc (fun s' => ∀ i, i ≠ 3 → s' i = s i) hI hoff
      (js s) 1 s (fun _ _ => rfl) (fun G' s' hs' hG' he' => by
        by_cases hm : meets (s' v) (s' 3) = true
        · refine has_meet v 3 hv _ _ s' hm _ (fun r2 => ?_)
          refine has_act 3 (fun s => r (s 3)) _ s' _ (fun k => has_ret _ _ _
            ⟨?_, hI s' _ hs', ⟨by rw [hG', Matrix.mul_one], s' 3, k, he', rfl⟩, fun _ hn => by cases hn⟩)
          simp only [pathMap, Matrix.one_mul, Matrix.mul_assoc]
        · exact has_meet_not v 3 hv _ _ s' hm _ (hoff G' s' hs'))
    refine has_mono _ _ _ _ key (fun t e K hk => ?_)
    rw [onWay4_one, Matrix.one_mul] at hk
    exact hk
  · exact has_meet_not u 3 hu _ _ s h _ (has_ret _ s _ ⟨rfl, fun _ _ => rfl, trivial, fun h' => absurd h' h⟩)

/-! ## 5. What the paths' maps are -/

/-- **A path with both meetings is CZ up to turns.** -/
theorem a_path_with_both_meetings_is_CZ_up_to_turns (u v : Fin 4) (hu : u ≠ 3) (hv : v ≠ 3) (r1 r2 : Bool)
    (G R : M2') (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (hR : R = κ • Matrix.vecMulVec y ρ)
    (hf : ‖f 1‖ = ‖f 0‖) (hf0 : f 0 ≠ 0) (hρ : ‖ρ 1‖ = ‖ρ 0‖) (hρ0 : ρ 0 ≠ 0)
    (hm : ∀ i j, ‖G i j‖ = ‖G 0 0‖) (h0 : G 0 0 ≠ 0)
    (ho : star (G 0 0) * G 0 1 + star (G 1 0) * G 1 1 = 0) :
    ∃ (c : ℂ) (g1 g2 : Fin 2 → ℂ), c ≠ 0 ∧ ‖c‖ = ‖ρ 0‖ * ‖G 0 0‖ * ‖f 0‖ ∧ (∀ x, ‖g1 x‖ = 1) ∧
      (∀ x, ‖g2 x‖ = 1) ∧
      pathMap u v (TryTag.gate r1 r2 G R) * onWay4 3 (Matrix.vecMulVec f e) =
        (κ * c) • (onWay4 u (Matrix.diagonal g1) * onWay4 v (Matrix.diagonal g2) * czOn u v *
          onWay4 3 (Matrix.vecMulVec y e)) := by
  obtain ⟨c, g1, g2, hc, hcn, hg1, hg2, hD⟩ :=
    through_one_flat_helper_is_CZ u v r1 r2 ρ f G hf hf0 hρ hρ0 hm h0 ho
  refine ⟨c, g1, g2, hc, hcn, hg1, hg2, ?_⟩
  have h1 := through_one_helper u v hu hv r1 r2 y ρ f e G
  rw [hD] at h1
  simp only [pathMap, hR, onWay4_smul, Matrix.smul_mul]
  rw [h1]
  simp only [Matrix.smul_mul, smul_smul]

/-- Where a reading's branch map, a multiple of a column beside a row, has after `G` a row of one size at a place
where its column is not nought, its row through `G` has entries of one size. -/
theorem quiet_row (κ : ℂ) (y ρ : Fin 2 → ℂ) (G : M2') (a : Fin 2) (hκ : κ ≠ 0) (hy : y a ≠ 0)
    (h : ‖((κ • Matrix.vecMulVec y ρ) * G) a 1‖ = ‖((κ • Matrix.vecMulVec y ρ) * G) a 0‖) :
    ‖(ρ ᵥ* G) 1‖ = ‖(ρ ᵥ* G) 0‖ := by
  rw [Matrix.smul_mul, row_after] at h
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, norm_mul] at h
  have hn : ‖κ‖ * ‖y a‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hκ) (norm_ne_zero_iff.mpr hy)
  exact mul_left_cancel₀ hn (by rw [mul_assoc, mul_assoc]; exact h)

/-- **A path with one meeting, read quietly, is a turn.** -/
theorem a_path_with_one_meeting_read_quietly_is_a_turn (u v : Fin 4) (hu : u ≠ 3) (r1 : Bool) (G R : M2')
    (κ : ℂ) (y ρ f e : Fin 2 → ℂ) (hR : R = κ • Matrix.vecMulVec y ρ)
    (hs : ‖(ρ ᵥ* G) 1 * f 1‖ = ‖(ρ ᵥ* G) 0 * f 0‖) (h0 : (ρ ᵥ* G) 0 * f 0 ≠ 0) :
    ∃ (c : ℂ) (g : Fin 2 → ℂ), c ≠ 0 ∧ ‖c‖ = ‖(ρ ᵥ* G) 0 * f 0‖ ∧ (∀ x, ‖g x‖ = 1) ∧
      pathMap u v (TryTag.undo r1 G R) * onWay4 3 (Matrix.vecMulVec f e) =
        (κ * c) • (onWay4 u (Matrix.diagonal g) * onWay4 3 (Matrix.vecMulVec y e)) := by
  obtain ⟨c, g, hc, hcn, hg, hD⟩ := one_meeting_read_out_is_a_turn u r1 (ρ ᵥ* G) f hs h0
  refine ⟨c, g, hc, hcn, hg, ?_⟩
  have h1 := one_meeting_then_a_map_read_out u hu r1 y ρ f e G
  rw [hD] at h1
  simp only [pathMap, hR, onWay4_smul, Matrix.smul_mul]
  rw [h1]
  simp only [Matrix.smul_mul, smul_smul]

end APFSib.OneTryThm
