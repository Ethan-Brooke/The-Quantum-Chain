/-
name: APFAuditor_by_the_four_lines_of_one_trial_alone_one_later_asking_fixed_beforehand_gives_every_first_answer_its_share_when_its_later_answers_are_summed
title: By the four lines of one trial alone, one later asking, fixed beforehand, gives every first answer its share when its later answers are summed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. refineHere: for each preparation and asking there is one later asking on the same rings, the same for every rule, so that by `net`, `names`, `noRun` and `one` the sum over the later answers is the first answer's share.
 2. noExtraRoom, besideIsDerived: so with `stays` every answer comes by its share, and a member held beside is idle.
note: The second is the Auditor's own proof of row 4434. That a number says how often an answer comes is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFAuditor_after_any_asking_there_is_a_later_one_on_the_same_rings_that_leaves_nothing_or_one_fixed_fraction_of_what_was_prepared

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

variable {H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ}

include heps hT in
/-- The later asking is specified without using H. At this same width
its first marginal is the share for every law satisfying just 1–4. -/
theorem refineHere (P : Prep n) (M : Full eps (T n) k) :
    ∃ (j : ℕ) (R : Later eps (T n) k j), ∀ H, ReadInTheTrial eps T H →
      ∀ o, ∑ x, H (k*j) n P (M.andThen eps heps (T n) (hT n) R) (finProdFinEquiv (o,x)) =
        M.of eps (T n) P o := by
  classical
  obtain ⟨j,R,live,D,d1,sh,left⟩ := splitHere eps heps T hT P M
  have d0 : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have c0 := pow_ne_zero 2 d0
  have total : ∑ o, (live o).card = D^2 := by
    have one : ∑ o, M.of eps (T n) P o = 1 := M.all (alone P)
    rw [Finset.sum_congr rfl fun o _ => sh o, ← Finset.sum_div, div_eq_one_iff_eq c0] at one
    exact_mod_cast one
  let L : Finset (Fin (k*j)) := Finset.univ.filter fun z => (finProdFinEquiv.symm z).2 ∈ live (finProdFinEquiv.symm z).1
  have mem : ∀ o x, finProdFinEquiv (o,x) ∈ L ↔ x ∈ live o := fun o x => by
    rw [Finset.mem_filter, Equiv.symm_apply_apply]
    exact ⟨fun a => a.2, fun a => ⟨Finset.mem_univ _, a⟩⟩
  have card : L.card = D^2 := by
    have e : ∑ z : Fin (k*j), (if z ∈ L then 1 else 0 : ℕ) = L.card := by
      rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const]; simp
    rw [← e, ← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
    simp only [mem,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul,mul_one,total]
  let S : Fin (k*j) → Branch n := fun z => if z ∈ L then [[]] else []
  have I (z : Fin (k*j)) : does D (S z) = if z ∈ L then (D : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) else 0 := by
    dsimp only [S]
    split_ifs <;> simp [does,runNum,ract]
  have norm (z : Fin (k*j)) : (does D (S z))ᴴ * does D (S z) =
      if z ∈ L then ((D : ℂ)⁻¹ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) else 0 := by
    rw [I]
    split_ifs
    · rw [conjTranspose_smul,conjTranspose_one,star_inv₀,Complex.star_def,Complex.conj_natCast,
        smul_mul_assoc,one_mul,smul_smul,pow_two]
    · simp
  have good : ∑ z, (does D (S z))ᴴ * does D (S z) = 1 := by
    simp only [norm]
    rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,card,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    have dc : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    rw [Nat.cast_pow,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ dc),one_smul]
  let N : Full eps (T n) (k*j) := ⟨D,S,d1,(all_iff eps heps (T n) (hT n) _ d1 S).2 good⟩
  let B := M.andThen eps heps (T n) (hT n) R
  have same (z) : does B.L (B.S z) *ᵥ famNum P.1 = does N.L (N.S z) *ᵥ famNum P.1 := by
    obtain ⟨⟨o,x⟩,rfl⟩ := finProdFinEquiv.surjective z
    dsimp only [B,N]
    rw [left_by_both, left, I]
    simp only [mem]
    split_ifs <;> simp [smul_mulVec]
  refine ⟨j,R,fun H h o => ?_⟩
  have HB : H (k*j) n P B = H (k*j) n P N := h.net _ _ _ _ _ same
  have dead (z) (hz : z ∉ L) : H (k*j) n P N z = 0 :=
    h.noRun _ _ _ _ _ (if_neg hz)
  have all : ∀ z ∈ L, ∀ z' ∈ L, H (k*j) n P N z = H (k*j) n P N z' := by
    intro z hz z' hz'
    apply h.alike eps T
    dsimp only [N]
    rw [I,I,if_pos hz,if_pos hz']
  have ne : ∑ o, (live o).card ≠ 0 := by rw [total]; positivity
  obtain ⟨o₁, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h₁)
  let γ := H (k * j) _ P N (finProdFinEquiv (o₁, x₁))
  have each : ∀ o, ∑ x, H (k * j) _ P B (finProdFinEquiv (o, x)) = (live o).card * γ := fun o => by
    rw [HB, ← Finset.sum_subset (Finset.subset_univ (live o)) fun x _ hx => dead _ fun q => hx ((mem o x).1 q),
      Finset.sum_congr rfl fun x hx => all _ ((mem o x).2 hx) _ ((mem o₁ x₁).2 hx₁), Finset.sum_const, nsmul_eq_mul]
  have whole := h.one (k * j) _ P B
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at whole
  simp only [each] at whole
  rw [← Finset.sum_mul, ← Nat.cast_sum, total, Nat.cast_pow] at whole
  have g1 : γ = 1 / (D : ℝ)^2 := by rw [eq_div_iff c0]; linarith

  exact (each o).trans (by rw [sh,g1,mul_one_div])

include heps hT in
theorem noExtraRoom (h : AsTheInputsSay eps heps T hT H) (P : Prep n)
    (M : Full eps (T n) k) (o : Fin k) : H k n P M o = M.of eps (T n) P o := by
  obtain ⟨_,R,t⟩ := refineHere eps heps T hT P M
  exact (h.stays _ _ _ _ _ R o).trans (t H h.toReadInTheTrial o)

include heps hT in
theorem besideIsDerived (h : AsTheInputsSay eps heps T hT H) : BesideIsIdle eps heps T hT H :=
  ((one_and_only_one eps heps T hT H).2 (fun _ _ P M => noExtraRoom eps heps T hT h P M)).2

end APFAuditor.Fixed296
