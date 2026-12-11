-- LOCAL STUB for type-checking only: statement copied from the platform node; proof replaced by sorry here.
import Definitions.Def_APFPaper1_FamilyCost
import Definitions.Def_APF_B05_DeclaredInput_r2
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
open Classical
open APFPaper1.Source

theorem APFB05.support_novel_chain_capacity_bound
 {Context : Type*} {D P R Record : Context → Type*}
 [∀ g, DecidableEq (D g)]
 (wholeResource : (g : Context) → P g → R g)
 (calibration : (g : Context) → R g → NNReal)
 (maintained : (g : Context) → P g → Set (Record g))
 (sufficient : (g : Context) → P g → Set (Record g) → D g → Prop)
 (usesToRealize : (g : Context) → P g → D g → Set (Record g) → Prop)
 (tested : (g : Context) → D g → Prop)
 (C epsilon : Context → ℝ)
 (hB05 : MarginalFloor wholeResource calibration maintained sufficient usesToRealize tested C epsilon)
 (g : Context) (n : ℕ) (S : ℕ → Finset (D g)) (d : ℕ → D g)
 (hstep : ∀ i < n, S (i + 1) = insert (d i) (S i))
 (htested : ∀ i < n, tested g (d i))
 (hnovel : ∀ i < n, supportNovel (wholeResource g) (calibration g) (maintained g)
 (sufficient g) (usesToRealize g) (S i) (d i))
 (hadm : familyAdmissible (wholeResource g) (calibration g) (maintained g)
 (sufficient g) (usesToRealize g) (C g) (S n)) :
 (n : ℝ) * epsilon g ≤
 familyCost (wholeResource g) (calibration g) (maintained g)
 (sufficient g) (usesToRealize g) (S n) ∧
 (n : ℝ) ≤ C g / epsilon g := by sorry
