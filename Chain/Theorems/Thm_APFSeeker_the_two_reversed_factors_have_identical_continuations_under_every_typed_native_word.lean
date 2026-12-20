/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_the_two_reversed_factors_have_identical_continuations_under_every_typed_native_word
title: Alternating conjugation preserves every continuation and both simultaneous label reversals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Alternating conjugation preserves every continuation and both simultaneous label reversals. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_native_ticks_and_the_common_knock_transport_the_alternating_conjugation
import Theorems.Thm_APFSeeker_both_individual_and_joint_tests_have_the_same_guards_and_keep_the_conjugation

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

theorem fragment (d : ℤ) {g h : Ctx} (f : Fr g h) (x : St g) :
    (runs f (partner d x) ↔ runs f x) ∧
    ∃ e, act f (partner d x) = partner e (act f x) := by
  cases f with
  | marks a f => cases f <;> exact ⟨Iff.rfl,d,rfl⟩
  | knockBoth => exact ⟨Iff.rfl,d+2,Prod.ext (Prod.ext rfl (conjugateTurn d _)) rfl⟩
  | grid _ f =>
    cases f with
    | rd | rdPair => exact ⟨Iff.rfl,d,rfl⟩
    | tick1 => exact ⟨Iff.rfl,d+1,Prod.ext (Prod.ext rfl (conjugateFirst d _ _)) rfl⟩
    | tick2 => exact ⟨Iff.rfl,d+1,Prod.ext (Prod.ext rfl (conjugateSecond d _ _)) rfl⟩
    | mk w p s =>
      exact ⟨allowed d _ w s p,d,Prod.ext (Prod.ext rfl (wayGain d _ w s p)) rfl⟩
    | mkPair p s =>
      exact ⟨(pointPair (stripe d p p) s (x.1.2 p p)).2,d,
        Prod.ext (Prod.ext rfl (pairGain d _ s p)) rfl⟩

theorem everyWord (d : ℤ) {g h : Ctx} (w : Word Fr g h) (x : St g) :
    (∃ z, Executes step w (partner d x) z) ↔ ∃ y, Executes step w x y := by
  induction w generalizing d with
  | nil => exact ⟨fun _ => ⟨x,rfl⟩,fun _ => ⟨partner d x,rfl⟩⟩
  | cons f u ih =>
    obtain ⟨same,e,a⟩ := fragment d f x
    constructor
    · rintro ⟨z,m,⟨hg,rfl⟩,tail⟩
      rw [a] at tail
      obtain ⟨y,hy⟩ := (ih e (act f x)).mp ⟨z,tail⟩
      exact ⟨y,act f x,⟨same.mp hg,rfl⟩,hy⟩
    · rintro ⟨y,m,⟨hg,rfl⟩,tail⟩
      obtain ⟨z,hz⟩ := (ih e (act f x)).mpr ⟨y,tail⟩
      rw [← a] at hz
      exact ⟨z,act f (partner d x),⟨same.mpr hg,rfl⟩,hz⟩

theorem invariant (C : NNReal) (d : ℤ) (x : Room) :
    Return.cls C (partner d x) = Return.cls C x := by
  have eq : InClass C gTwo (partner d x) = InClass C gTwo x := by
    funext w
    exact propext (and_congr_left fun _ => everyWord d w.2 x)
  exact Quot.sound eq

theorem reverseBoth (i j : Bool) :
    partner 0 (cross i j) = cross (!i) (!j) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change conjugate 0 (onlyAtJ site site (factors i j)) = onlyAtJ site site (factors (!i) (!j))
  funext p q
  by_cases h : p = site ∧ q = site
  · obtain ⟨hp,hq⟩ := h
    subst p q
    cases i <;> cases j <;> simp [conjugate,stripe,height,site,bar,onlyAtJ,factors,pairOf,TwoWays.cmul]
  · simp [conjugate,onlyAtJ,h,bar,zeroJ]

end Seeker.Source242
