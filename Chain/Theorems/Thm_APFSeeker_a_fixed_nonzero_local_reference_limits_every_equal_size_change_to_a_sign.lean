/-
APF Foundation Ledger — private research, Seeker 225
name: APFSeeker_a_fixed_nonzero_local_reference_limits_every_equal_size_change_to_a_sign
title: A fixed nonzero native reference restricts a component of unchanged size to its two signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, First224, Return215.
statement: A fixed nonzero native reference restricts a component of unchanged size to its two signs. The compared entries retain their positions and headings.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoReturnsAndTheTwoPortsOfTheSharedFlight
import Theorems.Thm_APFSeeker_every_original_word_after_service_preserves_one_position_phase_across_the_whole_joint_field
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt

set_option autoImplicit false

namespace Seeker.Relative225

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst madeFirstF)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (flight)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.First224 (cut early five)
open Seeker.Homes223 (full)

open APFOne.WeylStep Seeker.Return215
open scoped ComplexConjugate

theorem signOnly {v w c : ℂ} (hv : conj v = c * v) (hw : conj w = c * w)
    (size : v * conj v = w * conj w) : v = w ∨ v = -w := by
  by_cases nc : c = 0
  · rw [nc,zero_mul] at hv hw
    rw [show v = 0 by simpa using hv,show w = 0 by simpa using hw]
    exact .inl rfl
  have sq : v ^ 2 = w ^ 2 := by
    apply mul_left_cancel₀ nc
    calc
      c * v ^ 2 = v * (c * v) := by ring
      _ = w * (c * w) := by rwa [← hv,← hw]
      _ = c * w ^ 2 := by ring
  exact sq_eq_sq_iff_eq_or_eq_neg.mp sq

theorem commonPhase {c d u : ℂ} (hu : u ≠ 0)
    (h : conj u = c*u) (k : conj u = d*u) : c = d :=
  mul_right_cancel₀ hu (h.symm.trans k)

theorem anchored {g h : Ctx} (w : Word Fr gTwo g) (v : Word Fr gTwo h)
    {y : St g} {z : St h} (ey : Executes step w Mirror209.served y)
    (ez : Executes step v Mirror209.served z) (p q : V3)
    (same : (toC (y.1.2 p q).1).1 = (toC (z.1.2 p q).1).1)
    (live : (toC (y.1.2 p q).1).1 ≠ 0) :
    ∃ c, fieldLaw c y.1.2 ∧ fieldLaw c z.1.2 := by
  obtain ⟨_,c,_,fy⟩ := afterService w ey
  obtain ⟨_,d,_,fz⟩ := afterService v ez
  have hy := (fy p q).1.1
  have hz := (fz p q).1.1
  rw [← same] at hz
  have eq := commonPhase live hy hz
  have nz : c * tag p * tag q ≠ 0 := by
    intro bad
    rw [bad,zero_mul] at hy
    exact live (by simpa using hy)
  have eq' : c = d := mul_right_cancel₀ (right_ne_zero_of_mul (left_ne_zero_of_mul nz))
    (mul_right_cancel₀ (right_ne_zero_of_mul nz) eq)
  exact ⟨c,fy,eq'.symm ▸ fz⟩

theorem direction {g h : Ctx} (w : Word Fr gTwo g) (v : Word Fr gTwo h)
    {y : St g} {z : St h} (ey : Executes step w Mirror209.served y)
    (ez : Executes step v Mirror209.served z) (p q r s : V3)
    (same : (toC (y.1.2 p q).1).1 = (toC (z.1.2 p q).1).1)
    (live : (toC (y.1.2 p q).1).1 ≠ 0) :
    let a := (toC (y.1.2 r s).2).1
    let b := (toC (z.1.2 r s).2).1
    a * conj a = b * conj b → a = b ∨ a = -b := by
  obtain ⟨_,fy,fz⟩ := anchored w v ey ez p q same live
  exact signOnly (fy r s).2.1 (fz r s).2.1

open APFSib.Place (Ix cpart)

private theorem bothParts (x : Num4) :
    cpart x 0 = (toC x).1 ∧ cpart x 1 = (toC x).2 := by
  simp [cpart,toC,Complex.ext_iff]

theorem atHeading (p q : V3) (k : Ix) :
    ∃ t : ℂ, ∀ (c : ℂ) (F : JField), fieldLaw c F →
      conj (APFSib.Place.toC (F p q) k) = c * t * APFSib.Place.toC (F p q) k := by
  obtain ⟨i,jj⟩ := k
  fin_cases i <;> fin_cases jj
  · refine ⟨tag p * tag q, ?_⟩
    intro c F h
    change conj (cpart (F p q).1 0) = c * (tag p * tag q) * cpart (F p q).1 0
    rw [(bothParts _).1,← mul_assoc c]
    exact (h p q).1.1
  · refine ⟨-(tag p * tag q), ?_⟩
    intro c F h
    change conj (cpart (F p q).1 1) = c * -(tag p * tag q) * cpart (F p q).1 1
    rw [(bothParts _).2,mul_neg,← mul_assoc c]
    exact (h p q).1.2
  · refine ⟨-(tag p * tag q), ?_⟩
    intro c F h
    change conj (cpart (F p q).2 0) = c * -(tag p * tag q) * cpart (F p q).2 0
    rw [(bothParts _).1,mul_neg,← mul_assoc c]
    exact (h p q).2.1
  · refine ⟨tag p * tag q, ?_⟩
    intro c F h
    change conj (cpart (F p q).2 1) = c * (tag p * tag q) * cpart (F p q).2 1
    rw [(bothParts _).2,← mul_assoc c]
    simpa only [neg_neg] using (h p q).2.2

theorem allDirections {g h : Ctx} (w : Word Fr gTwo g) (v : Word Fr gTwo h)
    {y : St g} {z : St h} (ey : Executes step w Mirror209.served y)
    (ez : Executes step v Mirror209.served z) (p q r s : V3) (i k : Ix)
    (same : APFSib.Place.toC (y.1.2 p q) i = APFSib.Place.toC (z.1.2 p q) i)
    (live : APFSib.Place.toC (y.1.2 p q) i ≠ 0) :
    let a := APFSib.Place.toC (y.1.2 r s) k
    let b := APFSib.Place.toC (z.1.2 r s) k
    a * conj a = b * conj b → a = b ∨ a = -b := by
  obtain ⟨_,c,_,fy⟩ := afterService w ey
  obtain ⟨_,d,_,fz⟩ := afterService v ez
  obtain ⟨t,e⟩ := atHeading p q i
  have hy := e _ _ fy
  have hz := e _ _ fz
  rw [← same] at hz
  have nt : t ≠ 0 := by
    intro bad
    rw [bad,mul_zero,zero_mul] at hy
    exact live (by simpa using hy)
  have eq : c = d := mul_right_cancel₀ nt (commonPhase live hy hz)
  subst d
  obtain ⟨_,u⟩ := atHeading r s k
  exact signOnly (u _ _ fy) (u _ _ fz)

private theorem quarterImpossible {a b : ℂ} (ha : a ≠ 0)
    (hs : a * conj a = b * conj b → a = b ∨ a = -b) : b ≠ Complex.I * a := by
  rintro rfl
  have size : a * conj a = Complex.I * a * conj (Complex.I * a) := by
    rw [map_mul,Complex.conj_I]
    calc
      _ = -(Complex.I * Complex.I) * (a * conj a) := by rw [Complex.I_mul_I,neg_neg,one_mul]
      _ = _ := by ring
  rcases hs size with e | e
  · have bad := mul_right_cancel₀ ha (show (1:ℂ) * a = Complex.I * a by rw [one_mul]; exact e)
    simpa using congrArg Complex.im bad
  · have bad := mul_right_cancel₀ ha (show (1:ℂ) * a = -Complex.I * a by rw [one_mul,neg_mul]; exact e)
    simpa using congrArg Complex.im bad

theorem noLocalQuarter {g h : Ctx} (w : Word Fr gTwo g) (v : Word Fr gTwo h)
    {y : St g} {z : St h} (ey : Executes step w Mirror209.served y)
    (ez : Executes step v Mirror209.served z) (p q r s : V3) (i k : Ix)
    (same : APFSib.Place.toC (y.1.2 p q) i = APFSib.Place.toC (z.1.2 p q) i)
    (live : APFSib.Place.toC (y.1.2 p q) i ≠ 0)
    (target : APFSib.Place.toC (y.1.2 r s) k ≠ 0) :
    APFSib.Place.toC (z.1.2 r s) k ≠ Complex.I * APFSib.Place.toC (y.1.2 r s) k :=
  quarterImpossible target (allDirections w v ey ez p q r s i k same live)

end Seeker.Relative225
