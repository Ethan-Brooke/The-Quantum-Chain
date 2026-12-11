/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_helper_programs_have_a_form_at_each_situation_through_their_acts_meetings_and_binds_and_forms_at_every_situation_give_prep_its_decomposition
title: Helper programs have a form at each situation through their acts, meetings and binds; and forms at every
 situation give prep its decomposition
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 15:05 Pacific: "Proceed". This seat's helper programs (Def of this pass), row 198's
 decomposition (hsum, hleaf), and the sums over a tree's leaves (sum_fin_sigma, row 187).
status: THEOREMS, on any world of two carriers and two helpers and any rule of meeting.
statement:
 1. kron_one_one_W4: 1 ⊗ 1 is the identity on the four numbers.
 2. form_ret, form_bind: nothing done has one path with the map one; P then Q has P's paths each followed by a path
    of Q from its end, the maps multiplied.
 3. form_congr, form_reindex: a form passes to a program with the same tree there, and to a relabelling of its paths.
 4. form_act, form_step: a step whose branch maps are 1 ⊗ H j, then a program for each branch, has as paths a branch
    followed by a path of that branch's program, the map K times H j.
 5. meetK4_23, hmeet_yes, form_meet_yes, form_meet_no: the helpers' meeting on its record is 1 ⊗ their parity
    projection; where they meet, the meeting then a program for each record; where they do not, nothing done.
 6. form_fin: a program with a form at every situation, its paths numbered, has row 198's and row 200's hsum and
    hleaf.
note: Version of 15:56: the second tag type of form_bind is named T' (it was named by a bare capital letter the
 gate forbids), and the name line carries no prefix; nothing else changed. So a prep built as a helper program gets its decomposition from its pieces' forms. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_HelperProgramsTreesOnTheHelpersWithAContinuationAtEachEndToldATagTheirActsMeetingsAndBindsAndTheirFormAtASituation
import Theorems.Thm_APFSib_tried_again_where_the_helpers_do_not_come_home_N_tries_of_the_CZ_resource_tree_give_the_carriers_CZ_with_a_weight_at_least_one_less_the_Nth_power_of_one_less_q

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.HelperProg

namespace APFSib.HelperProgThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool}

theorem kron_one_one_W4 : APFTarget.kron (1 : M4) (1 : M4) = (1 : Matrix W4 W4 ℂ) := by
  ext p q
  simp only [APFTarget.kron, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- Nothing done: one path, ending where it began, told its tag, with the map one. -/
theorem form_ret {T : Type} (t : T) (s : Fin 4 → S) :
    PFormAt (hret (sem := sem) (meets := meets) t) s Unit (fun _ => t) (fun _ => s) (fun _ => 1) := by
  refine ⟨fun k Φ => ?_, fun k l => ⟨(), l, ?_, rfl⟩⟩
  · simp only [hret, Fintype.univ_punit, Finset.sum_singleton, kron_one_one_W4, Matrix.mul_one]
    rfl
  · simp only [hret, kron_one_one_W4, Matrix.mul_one]

/-- P, then Q at each of its ends: the paths are those of P, each followed by a path of Q from its end. -/
theorem form_bind {T T' : Type} (P : HProg sem meets T) (Q : T → HProg sem meets T') (s : Fin 4 → S)
    (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → M4)
    (hP : PFormAt P s ι tag endS K)
    (κ : ι → Type) [∀ p, Fintype (κ p)] (tag' : ∀ p, κ p → T') (endS' : ∀ p, κ p → Fin 4 → S) (K' : ∀ p, κ p → M4)
    (hQ : ∀ p, PFormAt (Q (tag p)) (endS p) (κ p) (tag' p) (endS' p) (K' p)) :
    PFormAt (hbind P Q) s (Σ p, κ p) (fun x => tag' x.1 x.2) (fun x => endS' x.1 x.2) (fun x => K' x.1 x.2 * K x.1) := by
  refine ⟨fun k Φ => ?_, fun k l => ?_⟩
  · show ∑ l, Φ (leafKM (P (fun t s' => Q t k s') s) l) = _
    rw [hP.1 (fun t s' => Q t k s') Φ, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [(hQ p).1 k (fun L => Φ (L * APFTarget.kron (1 : M4) (K p)))]
    refine Finset.sum_congr rfl (fun p' _ => Finset.sum_congr rfl (fun l' _ => ?_))
    rw [Matrix.mul_assoc, kron_mulG, Matrix.one_mul]
  · obtain ⟨p, l1, e1, f1⟩ := hP.2 (fun t s' => Q t k s') l
    obtain ⟨p', l2, e2, f2⟩ := (hQ p).2 k l1
    refine ⟨⟨p, p'⟩, l2, ?_, f1.trans f2⟩
    show leafKM (P (fun t s' => Q t k s') s) l = _
    rw [e1, e2, Matrix.mul_assoc, kron_mulG, Matrix.one_mul]

/-- The act `a s` on number `i`, whose branch maps are 1 ⊗ H j on the four numbers, then `cont` for its branch: the
paths are a branch followed by a path of `cont` from where the branch ends. -/
theorem form_act {T : Type} (i : Fin 4) (a : ∀ s : Fin 4 → S, A (s i))
    (cont : ∀ (s : Fin 4 → S), Fin (sem (s i) (a s)).n → HProg sem meets T) (s : Fin 4 → S)
    (H : Fin (sem (s i) (a s)).n → M4)
    (hH : ∀ j, onWay4 i ((sem (s i) (a s)).K j) = APFTarget.kron (1 : M4) (H j))
    (ι : Fin (sem (s i) (a s)).n → Type) [∀ j, Fintype (ι j)] (tag : ∀ j, ι j → T) (endS : ∀ j, ι j → Fin 4 → S)
    (K : ∀ j, ι j → M4)
    (hc : ∀ j, PFormAt (cont s j) (Function.update s i ((sem (s i) (a s)).next j)) (ι j) (tag j) (endS j) (K j)) :
    PFormAt (hact i a cont) s (Σ j, ι j) (fun x => tag x.1 x.2) (fun x => endS x.1 x.2)
      (fun x => K x.1 x.2 * H x.1) := by
  refine ⟨fun k Φ => ?_, fun k l => ?_⟩
  · show ∑ l : Fin (∑ j, leafNM (cont s j k (Function.update s i ((sem (s i) (a s)).next j)))),
      Φ (leafKM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s (.inl ⟨i, a s⟩)
        (fun j => cont s j k (Function.update s i ((sem (s i) (a s)).next j)))) l) = _
    rw [APFSib.ResRetryThm.sum_fin_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 : ∀ l', leafKM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s (.inl ⟨i, a s⟩)
        (fun j => cont s j k (Function.update s i ((sem (s i) (a s)).next j)))) (finSigmaFinEquiv ⟨j, l'⟩) =
        leafKM (cont s j k (Function.update s i ((sem (s i) (a s)).next j))) l' *
          APFTarget.kron (1 : M4) (H j) := by
      intro l'
      simp only [leafKM]
      rw [Equiv.symm_apply_apply]
      exact congrArg _ (hH j)
    refine (Finset.sum_congr rfl (fun l' _ => congrArg Φ (e1 l'))).trans ?_
    refine ((hc j).1 k (fun L => Φ (L * APFTarget.kron (1 : M4) (H j)))).trans ?_
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l' _ => ?_))
    rw [Matrix.mul_assoc, kron_mulG, Matrix.one_mul]
  · obtain ⟨⟨j, l1⟩, rfl⟩ : ∃ x, finSigmaFinEquiv x = l := ⟨_, Equiv.apply_symm_apply _ l⟩
    obtain ⟨p, l2, e2, f2⟩ := (hc j).2 k l1
    refine ⟨⟨j, p⟩, l2, ?_, ?_⟩
    · show leafKM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s (.inl ⟨i, a s⟩)
        (fun j => cont s j k (Function.update s i ((sem (s i) (a s)).next j)))) (finSigmaFinEquiv ⟨j, l1⟩) = _
      simp only [leafKM]
      rw [Equiv.symm_apply_apply]
      show _ * onWay4 i ((sem (s i) (a s)).K j) = _
      rw [hH j]
      refine (congrArg (· * APFTarget.kron (1 : M4) (H j)) e2).trans ?_
      rw [Matrix.mul_assoc, kron_mulG, Matrix.one_mul]
    · show leafEndM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s (.inl ⟨i, a s⟩)
        (fun j => cont s j k (Function.update s i ((sem (s i) (a s)).next j)))) (finSigmaFinEquiv ⟨j, l1⟩) = _
      simp only [leafEndM]
      rw [Equiv.symm_apply_apply]
      exact f2

/-- A program whose tree from `s` is another's has its form there. -/
theorem form_congr {T : Type} (P Q : HProg sem meets T) (s : Fin 4 → S) (h : ∀ k, P k s = Q k s)
    (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → M4) (hQ : PFormAt Q s ι tag endS K) :
    PFormAt P s ι tag endS K := by
  refine ⟨fun k Φ => ?_, fun k => ?_⟩
  · rw [h k]; exact hQ.1 k Φ
  · rw [h k]; exact hQ.2 k

/-- A program whose tree from `s` is a step by an act whose branch maps are 1 ⊗ H j, then a program for each branch
from where it ends: the paths are a branch followed by a path of that branch's program. -/
theorem form_step {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (b : JAct4 A meets s)
    (cont : Fin (jsem4 sem meets s b).n → HProg sem meets T)
    (hP : ∀ k, P k s = TreeM.step s b (fun j => cont j k ((jsem4 sem meets s b).next j)))
    (H : Fin (jsem4 sem meets s b).n → M4) (hH : ∀ j, (jsem4 sem meets s b).K j = APFTarget.kron (1 : M4) (H j))
    (ι : Fin (jsem4 sem meets s b).n → Type) [∀ j, Fintype (ι j)] (tag : ∀ j, ι j → T)
    (endS : ∀ j, ι j → Fin 4 → S) (K : ∀ j, ι j → M4)
    (hc : ∀ j, PFormAt (cont j) ((jsem4 sem meets s b).next j) (ι j) (tag j) (endS j) (K j)) :
    PFormAt P s (Σ j, ι j) (fun x => tag x.1 x.2) (fun x => endS x.1 x.2) (fun x => K x.1 x.2 * H x.1) := by
  refine ⟨fun k Φ => ?_, fun k => ?_⟩
  · rw [hP k]
    show ∑ l : Fin (∑ j, leafNM (cont j k ((jsem4 sem meets s b).next j))),
      Φ (leafKM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s b
        (fun j => cont j k ((jsem4 sem meets s b).next j))) l) = _
    rw [APFSib.ResRetryThm.sum_fin_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 : ∀ l', leafKM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s b
        (fun j => cont j k ((jsem4 sem meets s b).next j))) (finSigmaFinEquiv ⟨j, l'⟩) =
        leafKM (cont j k ((jsem4 sem meets s b).next j)) l' * APFTarget.kron (1 : M4) (H j) := by
      intro l'
      simp only [leafKM]
      rw [Equiv.symm_apply_apply]
      exact congrArg _ (hH j)
    refine (Finset.sum_congr rfl (fun l' _ => congrArg Φ (e1 l'))).trans ?_
    refine ((hc j).1 k (fun L => Φ (L * APFTarget.kron (1 : M4) (H j)))).trans ?_
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun l' _ => ?_))
    rw [Matrix.mul_assoc, kron_mulG, Matrix.one_mul]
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
      rw [hH j]
      refine (congrArg (· * APFTarget.kron (1 : M4) (H j)) e2).trans ?_
      rw [Matrix.mul_assoc, kron_mulG, Matrix.one_mul]
    · show leafEndM (TreeM.step (B := JAct4 A meets) (isem := jsem4 sem meets) s b
        (fun j => cont j k ((jsem4 sem meets s b).next j))) (finSigmaFinEquiv ⟨j, l1⟩) = _
      simp only [leafEndM]
      rw [Equiv.symm_apply_apply]
      exact f2

/-- The helpers' meeting on its record, as a map on the four numbers: 1 ⊗ the helpers' parity projection. -/
theorem meetK4_23 (b : Bool) : meetK4 2 3 b =
    APFTarget.kron (1 : M4) (Matrix.diagonal fun ab : Fin 2 × Fin 2 => if decide (ab.1 = ab.2) = b then 1 else 0) := by
  ext x y
  simp only [meetK4, side4, APFTarget.kron, Matrix.diagonal_apply, Matrix.one_apply, Prod.ext_iff]
  simp only [Matrix.cons_val, Fin.isValue]
  split_ifs <;> simp_all

/-- A form survives a relabelling of its paths. -/
theorem form_reindex {T : Type} (P : HProg sem meets T) (s : Fin 4 → S) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → M4) (hP : PFormAt P s ι tag endS K) (e : ι ≃ ι') :
    PFormAt P s ι' (fun p => tag (e.symm p)) (fun p => endS (e.symm p)) (fun p => K (e.symm p)) := by
  refine ⟨fun k Φ => ?_, fun k l => ?_⟩
  · rw [hP.1 k Φ]
    exact (Equiv.sum_comp e.symm (fun p => ∑ l' : Fin (leafNM (k (tag p) (endS p))),
      Φ (leafKM (k (tag p) (endS p)) l' * APFTarget.kron (1 : M4) (K p)))).symm
  · obtain ⟨p, l', h1, h2⟩ := hP.2 k l
    obtain ⟨p', rfl⟩ : ∃ p', e.symm p' = p := ⟨e p, e.symm_apply_apply p⟩
    exact ⟨p', l', h1, h2⟩

/-- Where the helpers meet: their meeting, then a program for each record. -/
theorem form_meet_yes {T : Type} (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T) (fail : T) (s : Fin 4 → S)
    (h : meets (s 2) (s 3) = true)
    (ι : Fin 2 → Type) [∀ r, Fintype (ι r)] (tag : ∀ r, ι r → T) (endS : ∀ r, ι r → Fin 4 → S) (K : ∀ r, ι r → M4)
    (hc : ∀ r, PFormAt (cont s r) s (ι r) (tag r) (endS r) (K r)) :
    PFormAt (hmeet cont fail) s (Σ r, ι r) (fun x => tag x.1 x.2) (fun x => endS x.1 x.2)
      (fun x => K x.1 x.2 * Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
        if decide (ab.1 = ab.2) = decide (x.1 = 0) then 1 else 0) := by
  have hn : (jsem4 sem meets s (.inr ⟨(2, 3), by decide, h⟩)).n = 2 := rfl
  have H := form_step (hmeet cont fail) s (.inr ⟨(2, 3), by decide, h⟩) (fun j => cont s (Fin.cast hn j))
    (fun k => by simp only [hmeet, dif_pos h]; rfl)
    (fun j => Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
      if decide (ab.1 = ab.2) = decide (Fin.cast hn j = 0) then 1 else 0)
    (fun j => meetK4_23 _) (fun j => ι (Fin.cast hn j)) (fun j => tag (Fin.cast hn j))
    (fun j => endS (Fin.cast hn j)) (fun j => K (Fin.cast hn j)) (fun j => hc (Fin.cast hn j))
  exact form_reindex _ _ _ _ _ _ _ H (Equiv.sigmaCongrLeft (finCongr hn))

/-- Where the helpers do not meet: nothing done, the end told `fail`. -/
theorem form_meet_no {T : Type} (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T) (fail : T) (s : Fin 4 → S)
    (h : ¬ meets (s 2) (s 3) = true) :
    PFormAt (hmeet cont fail) s Unit (fun _ => fail) (fun _ => s) (fun _ => 1) :=
  form_congr _ (hret fail) s (fun k => by simp only [hmeet, dif_neg h, hret]) _ _ _ _ (form_ret fail s)

/-- **Forms at every situation give the row-200 decomposition.** With paths numbered through `Fintype.equivFin`, a
program with a form at every situation has row 200's `hsum` and `hleaf`. -/
theorem form_fin {T : Type} (P : HProg sem meets T) (ι : (Fin 4 → S) → Type) [∀ s, Fintype (ι s)]
    (tag : ∀ s, ι s → T) (endS : ∀ s, ι s → Fin 4 → S) (K : ∀ s, ι s → M4)
    (hF : ∀ s, PFormAt P s (ι s) (tag s) (endS s) (K s)) :
    (∀ (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (s : Fin 4 → S) (Φ : Matrix W4 W4 ℂ → M4),
      ∑ l, Φ (leafKM (P k s) l) =
        ∑ p : Fin (Fintype.card (ι s)),
          ∑ l' : Fin (leafNM (k (tag s ((Fintype.equivFin (ι s)).symm p)) (endS s ((Fintype.equivFin (ι s)).symm p)))),
            Φ (leafKM (k (tag s ((Fintype.equivFin (ι s)).symm p)) (endS s ((Fintype.equivFin (ι s)).symm p))) l' *
              APFTarget.kron (1 : M4) (K s ((Fintype.equivFin (ι s)).symm p)))) ∧
    (∀ (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (s : Fin 4 → S) (l : Fin (leafNM (P k s))),
      ∃ (p : Fin (Fintype.card (ι s)))
        (l' : Fin (leafNM (k (tag s ((Fintype.equivFin (ι s)).symm p)) (endS s ((Fintype.equivFin (ι s)).symm p))))),
        leafKM (P k s) l = leafKM (k (tag s ((Fintype.equivFin (ι s)).symm p))
          (endS s ((Fintype.equivFin (ι s)).symm p))) l' *
            APFTarget.kron (1 : M4) (K s ((Fintype.equivFin (ι s)).symm p)) ∧
        leafEndM (P k s) l = leafEndM (k (tag s ((Fintype.equivFin (ι s)).symm p))
          (endS s ((Fintype.equivFin (ι s)).symm p))) l') :=
  ⟨fun k s Φ => (form_reindex P s _ _ _ _ _ (hF s) (Fintype.equivFin (ι s))).1 k Φ,
    fun k s l => (form_reindex P s _ _ _ _ _ (hF s) (Fintype.equivFin (ι s))).2 k l⟩

end APFSib.HelperProgThm
