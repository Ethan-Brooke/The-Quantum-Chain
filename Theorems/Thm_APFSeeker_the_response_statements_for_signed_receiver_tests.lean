/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_response_statements_for_signed_receiver_tests
title: Response in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Response161.lean and its original source and build records.
statement: A calibrated impulse side is visible for every joint input with a live captured lower port. All second-way coordinates and both columns are retained.
-/
import Definitions.Def_APFSeeker_TheResponseForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Response161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open Seeker.Impulse161 Seeker.Receiver142

private theorem nonzeroProduct (u v a b : ℤ) :
    (u*a-v*b ≠ 0 ∨ v*a+u*b ≠ 0) ↔ (u≠0 ∨ v≠0) ∧ (a≠0 ∨ b≠0) := by
  constructor
  · intro h
    constructor
    · by_contra! z
      obtain ⟨rfl,rfl⟩ := z
      simp at h
    · by_contra! z
      obtain ⟨rfl,rfl⟩ := z
      simp at h
  · rintro ⟨uv,ab⟩
    by_contra! zero
    have mul : (u^2+v^2)*(a^2+b^2) = 0 := by
      calc
        _ = (u*a-v*b)^2+(v*a+u*b)^2 := by ring
        _ = 0 := by rw [zero.1,zero.2]; norm_num
    rcases mul_eq_zero.mp mul with h | h
    · have hu : u=0 := by nlinarith [sq_nonneg v, sq_nonneg (u-1), sq_nonneg (u+1),sq_nonneg u]
      have hv : v=0 := by rw [hu] at h; simpa using h
      simp [hu,hv] at uv
    · have ha : a=0 := by nlinarith [sq_nonneg b, sq_nonneg (a-1), sq_nonneg (a+1),sq_nonneg a]
      have hb : b=0 := by rw [ha] at h; simpa using h
      simp [ha,hb] at ab

private theorem scaledLit (side : Bool) (u v : ℤ) (a : Num4) :
    lit side (scale u v a) ↔ (u≠0 ∨ v≠0) ∧ lit side a := by
  cases side <;> exact nonzeroProduct .. 

private theorem columnOpen (side : Bool) (p q : V3) (F : JField) :
    firstOpen side (F p q) ↔ lit side (column true q F p) ∨ lit side (column false q F p) := by
  cases h : F p q with | mk a b =>
    rcases a with ⟨r,x,y,z⟩
    rcases b with ⟨R,X,Y,Z⟩
    cases side <;> simp [column,h,swapJ,lit,firstOpen,Num4.mk.injEq] <;> tauto

/-- A calibrated impulse side is visible for every joint input with a live
captured lower port. All second-way coordinates and both columns are retained. -/
theorem openIff (p dst : V3) (L : LinksQ) (ks : List (Fin 3)) (side : Bool) (f : JField) :
    openFirstAt dst side (runField L ks (madeFirstF p false f)) ↔
      openFirstAt p false f ∧ lit side (response p L ks dst) := by
  have each (q : V3) : firstOpen side ((runField L ks (madeFirstF p false f)) dst q) ↔
      firstOpen false (f p q) ∧ lit side (response p L ks dst) := by
    rw [columnOpen, captured,captured,scaledLit,scaledLit,liveAt]
    tauto
  change (∃ q, firstOpen side ((runField L ks (madeFirstF p false f)) dst q)) ↔ _
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨⟨q,((each q).mp hq).1⟩,((each q).mp hq).2⟩
  · rintro ⟨⟨q,hq⟩,h⟩
    exact ⟨q,(each q).mpr ⟨hq,h⟩⟩

end Seeker.Response161
