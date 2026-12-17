/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_no_common_executed_word_reads_the_two_held_settings_as_one_Dirac_rule_through_the_grid_and_book
title: No decoder of the grid and book after a common successful word implements a fixed unitary on both nonparallel settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: No decoder of the grid and book after a common successful word implements a fixed unitary on both nonparallel settings. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fixed_momentum_and_the_executed_knock_supply_the_two_directions_of_the_same_return
import Theorems.Thm_APFSeeker_the_word_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem distinctRays (s : Room) (g f : ℂ) (ng : g ≠ 0) :
    g • hands (prepared (1,2) s) ≠ f • hands (prepared (2,2) s) := by
  have p : vector (1,2) = ⟨-1,-1,1,-1⟩ := by decide +kernel
  have q : vector (2,2) = ⟨1,-1,1,-1⟩ := by decide +kernel
  rw [actualHands,actualHands,p,q]
  intro e
  have h := congrFun e (.inl 0)
  have i := congrFun e (.inl 1)
  simp [outputA,split] at h i
  apply ng
  linear_combination (i-h)/2

theorem injectiveUnit (M : M4) (hm : Fits M) (v w : Column) (g f : ℂ)
    (h : g • (M *ᵥ v) = f • (M *ᵥ w)) : g • v = f • w := by
  have z := congrArg (fun x : Column => Mᴴ *ᵥ x) h
  unfold Fits at hm
  simpa only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,hm,Matrix.one_mulVec] using z

theorem commonWord {k : Ctx} (w : Word Fr gTwo k) (x : Room) {z v : St k}
    (e : Executes step w (prepared (1,2) x) z) (h : Executes step w (prepared (2,2) x) v)
    (D : St k → Column) (blind : ∀ p q : St k, p.1 = q.1 → D p = D q)
    (M : M4) (hm : Fits M) (g f : ℂ) (ng : g ≠ 0) :
    ¬ (D z = g • (M *ᵥ hands (prepared (1,2) x)) ∧
       D v = f • (M *ᵥ hands (prepared (2,2) x))) := by
  have r := blind z v (WordGrid138.sameGrid w (x := prepared (1,2) x) (y := prepared (2,2) x) rfl e h)
  rintro ⟨j,l⟩
  exact distinctRays x g f ng (injectiveUnit M hm _ _ g f (j.symm.trans (r.trans l)))

theorem noGridDirac {k : Ctx} (w : Word Fr gTwo k) (x : Room) {z v : St k}
    (e : Executes step w (prepared (1,2) x) z) (h : Executes step w (prepared (2,2) x) v)
    (D : St k → Column) (blind : ∀ p q : St k, p.1 = q.1 → D p = D q)
    (t : ℝ) (p : Mom) (g f : ℂ) (ng : g ≠ 0) :
    ¬ (D z = g • (diracRound t p 1 *ᵥ hands (prepared (1,2) x)) ∧
       D v = f • (diracRound t p 1 *ᵥ hands (prepared (2,2) x))) := by
  have u := at_every_real_momentum_and_mass_angle_the_Dirac_round_is_unitary t p 1
  rw [Complex.ofReal_one] at u
  exact commonWord w x e h D blind _ u.1 g f ng

end Seeker.Mass207
