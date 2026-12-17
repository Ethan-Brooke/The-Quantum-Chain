/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_two_sign_reversals_and_one_quarter_response_test_both_turn_laws
title: Two reversals test sharing and one extra quarter response tests both global orientation laws
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: Two reversals test sharing and one extra quarter response tests both global orientation laws.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFSeeker_four_reached_sign_arrays_determine_every_additive_Gaussian_reading

set_option autoImplicit false

namespace Seeker.Test231

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222

/-- No first-hand covariance hypothesis. These two sign comparisons are exact. -/
theorem share (m : Memory) (R : JointM →+ GaussianInt) :
    let A := joint m
    let B := twice A
    let third := knockSecond B
    let V := twice third
    (∀ D, R (knockFirst D) = R (knockSecond D)) ↔
      R B = -R A ∧ R V = -R third := by
  intro A B third V
  constructor
  · intro agree
    have h := (Sign230.diagonalIff R (map_neg R)).mpr agree
    exact ⟨h A,h third⟩
  rintro ⟨a,u⟩
  have fa (X Y : JointM) : knockFirst (X + Y) = knockFirst X + knockFirst Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [knockFirst,add_comm]
  have sa (X Y : JointM) : knockSecond (X + Y) = knockSecond X + knockSecond Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [knockSecond,add_comm]
  obtain ⟨fa₁,fb,fu,fv,sa₁,sb,su,sv⟩ := orbit A
  apply determine m (R.comp (AddMonoidHom.mk' knockFirst fa))
    (R.comp (AddMonoidHom.mk' knockSecond sa))
  · change R (knockFirst A) = R (knockSecond A)
    rw [fa₁,sa₁,map_neg,u]
  · change R (knockFirst B) = R (knockSecond B)
    rw [fb,sb,map_neg,u,neg_neg]
  · change R (knockFirst third) = R (knockSecond third)
    rw [fu,su,map_neg,a,neg_neg]
  · change R (knockFirst V) = R (knockSecond V)
    rw [fv,sv,map_neg,a]

theorem bothTurns (m : Memory) (R : JointM →+ GaussianInt) :
    let A := joint m
    let B := twice A
    let third := knockSecond B
    let V := twice third
    ((∀ D, R (knockFirst D) = ⟨0,1⟩ * R D) ∧
     (∀ D, R (knockSecond D) = ⟨0,1⟩ * R D)) ↔
      R B = -R A ∧ R V = -R third ∧ R V = ⟨0,1⟩ * R A := by
  intro A B third V
  obtain ⟨_,_,_,_,sa,sb,su,sv⟩ := orbit A
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨e,f⟩ := (share m R).mp (fun D => (l D).trans (r D).symm)
    exact ⟨e,f,(congrArg R sa.symm).trans (r A)⟩
  rintro ⟨a,u,v⟩
  have agree := (share m R).mpr ⟨a,u⟩
  suffices right : ∀ D, R (knockSecond D) = ⟨0,1⟩ * R D from
    ⟨fun D => (agree D).trans (right D),right⟩
  have add (X Y : JointM) : knockSecond (X + Y) = knockSecond X + knockSecond Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [knockSecond,add_comm]
  let t : GaussianInt := ⟨0,1⟩
  have sq : t * t = -1 := by decide
  have c : R third = -(t * R A) := by rw [← show R V = t * R A from v,u,neg_neg]
  apply determine m (R.comp (AddMonoidHom.mk' knockSecond add))
    (AddMonoidHom.mk' (fun D => t * R D) (by intros; rw [map_add,mul_add]))
  · change R (knockSecond A) = t * R A
    rw [sa]
    exact v
  · change R (knockSecond B) = t * R B
    rw [sb,a,mul_neg,c]
  · change R (knockSecond third) = t * R third
    rw [su,map_neg,a,c,mul_neg,← mul_assoc,sq,neg_one_mul]
  · change R (knockSecond V) = t * R V
    rw [sv,map_neg,show R V = t * R A from v,← mul_assoc,sq,neg_one_mul]

end Seeker.Test231
