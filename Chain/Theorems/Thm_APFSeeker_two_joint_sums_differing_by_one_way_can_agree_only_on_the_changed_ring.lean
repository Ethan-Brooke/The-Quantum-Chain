/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_two_joint_sums_differing_by_one_way_can_agree_only_on_the_changed_ring
title: A single replacement preserving the joint reading stays on one ring and forces silence on the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: A single replacement preserving the joint reading stays on one ring and forces silence on the other. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThreeJointReadingsOfPermutedWaysOnTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

private theorem oddSign (x : D) : ¬ Even (signs94 x) := by
  rintro ⟨u,hu⟩
  have e := congrArg (fun t : GaussianInt => t.re) hu
  change APFMark.Inside.signZ x.1 = u.re + u.re at e
  rcases x with ⟨_ | _, v⟩ <;> simp [APFMark.Inside.signZ] at e <;> omega

private theorem pairEven (x y : D) : Even (signs94 x + signs94 y) := by
  refine ⟨⟨((signs94 x).re + (signs94 y).re) / 2,
    ((signs94 x).im + (signs94 y).im) / 2⟩, ?_⟩
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl

private theorem advance {z : GaussianInt}
    (h : Even z ∨ ∀ d, Even (z + signs94 d)) (w : W) (i : Fin 2) :
    Even (z + atom w i) ∨ ∀ d, Even (z + atom w i + signs94 d) := by
  unfold atom
  split
  · rcases h with e | e
    · exact .inr fun d => by rw [add_assoc]; exact e.add (pairEven _ _)
    · exact .inl (e _)
  · simpa using h

private theorem unitEven {z : GaussianInt} (u : GaussianIntˣ) :
    Even ((u : GaussianInt) * z) ↔ Even z := by
  have one (a : GaussianIntˣ) (t : GaussianInt) : Even t → Even ((a : GaussianInt) * t) := by
    rintro ⟨b,rfl⟩
    exact ⟨a * b,mul_add _ _ _⟩
  exact ⟨fun e => by simpa [← mul_assoc] using one u⁻¹ _ e, one _ _⟩

private theorem signInj : Function.Injective signs94 := by
  intro x y h
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
    first | rfl | exact False.elim ((by decide : ¬ _) h)

theorem changeRing (a b c x y : W) (ne : x ≠ y) (u : GaussianIntˣ)
    (eq : u • (atom a + atom b + atom c + atom y) =
       atom a + atom b + atom c + atom x) :
    x.1 = y.1 ∧ ∀ i, x.1 ≠ i → (atom a + atom b + atom c + atom x) i = 0 := by
  let r := atom a + atom b + atom c
  have loc (i : Fin 2) : (u : GaussianInt) * (r i + atom y i) = r i + atom x i := congrFun eq i
  have place : x.1 = y.1 := by
    by_contra h
    have f := loc x.1
    rw [atom,atom,if_neg (Ne.symm h),if_pos rfl,add_zero] at f
    have parity : Even (r x.1 + signs94 x.2) ↔ Even (r x.1) := by
      rw [← f, unitEven]
    have base : Even (0 : GaussianInt) ∨ ∀ d, Even (0 + signs94 d) := .inl ⟨0, rfl⟩
    have both : Even (r x.1) ∨ ∀ d, Even (r x.1 + signs94 d) := by
      simpa [r] using advance (advance (advance base a x.1) b x.1) c x.1
    have e : Even (r x.1) := both.elim id (fun g => parity.mp (g _))
    obtain ⟨v,hv⟩ := parity.mpr e
    obtain ⟨w,hw⟩ := e
    apply oddSign x.2
    refine ⟨v-w,?_⟩
    rw [hw] at hv
    linear_combination hv
  have nontriv : (u : GaussianInt) ≠ 1 := by
    intro hu
    have f := loc x.1
    rw [hu, one_mul, atom,atom,if_pos place.symm,if_pos rfl] at f
    exact ne (Prod.ext place (signInj (add_left_cancel f).symm))
  refine ⟨place,fun i hi => ?_⟩
  have f := loc i
  rw [atom,atom,if_neg (place ▸ hi : y.1 ≠ i),if_neg hi,add_zero] at f
  have hz : r i = 0 := by
    by_contra nz
    exact nontriv (mul_right_cancel₀ nz (f.trans (one_mul _).symm))
  change r i + atom x i = 0
  rw [hz,atom,if_neg hi,zero_add]

end Seeker.Joint306
