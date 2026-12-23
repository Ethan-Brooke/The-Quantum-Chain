/-
name: APFAuditor_after_any_asking_there_is_a_later_one_on_the_same_rings_that_leaves_nothing_or_one_fixed_fraction_of_what_was_prepared
title: After any asking there is a later one on the same rings that leaves nothing, or one fixed fraction of what was prepared
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 splitHere: for a preparation and an asking there are a later asking on the same rings and a number D, so that each answer of the two is left with nothing or with one part in D of what was prepared, and each
 first answer has as many of the second kind as its share of D squared.
note: The Auditor's own proof of what row 4434's `evened_in_place` says, with the scale shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFAuditor_one_vector_goes_by_one_asking_on_the_same_rings_to_any_list_of_vectors_whose_sizes_add_to_its_own

set_option autoImplicit false

namespace APFAuditor.Fixed296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- Same preparation, same width, rational later asking. Integer bookkeeping
and the vector formula use Sib's EveryRecordKept.evened_out calculation. -/
theorem splitHere (P : Prep n) (M : Full eps (T n) k) :
    ∃ (j : ℕ) (R : Later eps (T n) k j) (live : Fin k → Finset (Fin j)) (D : ℕ),
      1 ≤ D ∧ (∀ o, M.of eps (T n) P o = ((live o).card : ℝ) / D^2) ∧
      ∀ o x, does R.L (R.S o x) *ᵥ (does M.L (M.S o) *ᵥ famNum P.1) =
        if x ∈ live o then (D : ℂ)⁻¹ • famNum P.1 else 0 := by
  classical
  -- the sizes are whole numbers
  choose g hg using a_familys_number_is_whole P.1
  have whole : ∀ (l : ℕ) (f : Fin l → GaussianInt), star (fun i => (f i).toComplex) ⬝ᵥ (fun i => (f i).toComplex) = ((∑ i, (f i).norm.toNat : ℕ) : ℂ) := fun l f => by
    rw [dotProduct]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, ← GaussianInt.intCast_real_norm]
    have := Int.toNat_of_nonneg (GaussianInt.norm_nonneg (f i))
    push_cast; rw [← Int.cast_natCast (R := ℂ), this]
  have fam : famNum P.1 = fun i => (g i).toComplex := funext hg
  choose f hf using fun o => a_familys_number_is_whole (endsAfter (M.S o) P.1)
  have ends : ∀ o, runNum (M.S o) *ᵥ famNum P.1 = fun i => (f o i).toComplex := fun o => by rw [← endsAfter_num]; exact funext (hf o)
  let s : ℕ := ∑ i, (g i).norm.toNat
  let h : Fin k → ℕ := fun o => ∑ i, (f o i).norm.toNat
  have hs : star (famNum P.1) ⬝ᵥ famNum P.1 = (s : ℂ) := by rw [fam]; exact whole _ _
  have s1 : 1 ≤ s := by
    have : (s : ℂ) ≠ 0 := by rw [← hs]; exact fun z => P.2 (dotProduct_star_self_eq_zero.1 z)
    exact Nat.one_le_iff_ne_zero.2 fun z => this (by rw [z, Nat.cast_zero])
  have hh : ∀ o, star (runNum (M.S o) *ᵥ famNum P.1) ⬝ᵥ (runNum (M.S o) *ᵥ famNum P.1) = (h o : ℂ) := fun o => by rw [ends]; exact whole _ _
  have L0 : (M.L : ℂ) ≠ 0 := by have := M.hL; exact_mod_cast (show M.L ≠ 0 by omega)
  have size : ∀ o, star (does M.L (M.S o) *ᵥ famNum P.1) ⬝ᵥ (does M.L (M.S o) *ᵥ famNum P.1) = ((M.L : ℂ)⁻¹) ^ 2 * h o := fun o => by
    rw [does, smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, hh, star_inv₀, Complex.star_def, Complex.conj_natCast, smul_eq_mul, smul_eq_mul]; ring

  let D := M.L * s
  have d1 : 1 ≤ D := Nat.mul_pos M.hL s1
  have s0 : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  let c := fun o => s * h o
  let j := 1 + ∑ o, c o
  have hj : 0 < j := by dsimp [j]; omega
  let live := fun o => Finset.univ.filter fun x : Fin j => (x : ℕ) < c o
  have card : ∀ o, (live o).card = c o := by
    intro o
    have bound : c o ≤ j := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
    dsimp only [live]
    rw [Fin.card_filter_val_lt,min_eq_right bound]
  let u := (D : ℂ)⁻¹ • famNum P.1
  let B := fun o x => if x ∈ live o then u else 0
  have ratInv (l : ℕ) : (l : ℂ)⁻¹ ∈ ratParts :=
    ⟨(l : ℚ)⁻¹, 0, by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]; push_cast; rfl,
      by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]; simp⟩
  have ra : ∀ o i, (does M.L (M.S o) *ᵥ famNum P.1) i ∈ ratParts := by
    intro o i
    rw [does,smul_mulVec,ends,Pi.smul_apply,smul_eq_mul]
    exact ratParts.mul_mem (ratInv _) ⟨((f o i).re : ℚ), ((f o i).im : ℚ), by simp, by simp⟩
  have rb : ∀ o x i, B o x i ∈ ratParts := by
    intro o x i
    dsimp only [B]
    split_ifs
    · dsimp only [u]
      rw [fam,Pi.smul_apply,smul_eq_mul]
      exact ratParts.mul_mem (ratInv _) ⟨((g i).re : ℚ), ((g i).im : ℚ), by simp, by simp⟩
    · exact ratParts.zero_mem
  have len (o : Fin k) : star (does M.L (M.S o) *ᵥ famNum P.1) ⬝ᵥ (does M.L (M.S o) *ᵥ famNum P.1) =
      ∑ x, star (B o x) ⬝ᵥ B o x := by
    have atx (x : Fin j) : star (B o x) ⬝ᵥ B o x = if x ∈ live o then star u ⬝ᵥ u else 0 := by
      dsimp only [B]; split_ifs <;> simp
    simp only [atx]
    rw [size,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,card,nsmul_eq_mul]
    dsimp only [u,c,D]
    rw [star_smul,smul_dotProduct,dotProduct_smul,hs,star_inv₀,Complex.star_def,Complex.conj_natCast,smul_eq_mul,smul_eq_mul]
    push_cast
    field_simp
  choose K hr hk hv using fun o => slice ⟨0,hj⟩ _ _ (len o) (ra o) (rb o)
  obtain ⟨L,hL,S,hS⟩ := branches_that_do (fun p : Fin k × Fin j => K p.1 p.2) fun p => hr _ _
  have all (o : Fin k) : ∑ x, (does L (S (o,x)))ᴴ * does L (S (o,x)) = 1 := by
    simp only [hS]
    exact hk o
  refine ⟨j,⟨L,fun o x => S (o,x),hL,fun o => (all_iff eps heps (T n) (hT n) _ hL _).2 (all o)⟩,
    live,D,d1,fun o => ?_,fun o x => ?_⟩
  · rw [of_vec eps heps (T n) (hT n), size, hs, card]
    have : ((M.L : ℂ)⁻¹) ^ 2 * (h o : ℂ) = ((((M.L : ℝ)⁻¹) ^ 2 * h o : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re, Complex.natCast_re]
    have a : (M.L : ℝ) ≠ 0 := by have := M.hL; exact_mod_cast (show M.L ≠ 0 by omega)
    have b : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    dsimp only [c,D]
    push_cast
    field_simp
  · change does L (S (o,x)) *ᵥ _ = B o x
    rw [hS]
    exact hv o x

end APFAuditor.Fixed296
