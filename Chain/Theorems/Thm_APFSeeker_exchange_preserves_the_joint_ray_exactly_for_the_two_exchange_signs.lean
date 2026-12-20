/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_exchange_preserves_the_joint_ray_exactly_for_the_two_exchange_signs
title: The existing joint reading lies on the same complex ray after exchange exactly on the two signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The existing joint reading lies on the same complex ray after exchange exactly on the two signs. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoExchangeSignsBeforeTheOriginalWrite
import Theorems.Thm_APFOne_R4_under_the_tube_form_at_every_two_places_the_joints_sixteen_record_weights_are_the_single_links_clause_7a_holds_and_K4_and_K5_hold

set_option autoImplicit false

namespace Seeker.Raw267

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open APFSib.Place (toC cpart)
open APFOne.WithTheLink (toC_swapJ)

theorem inject : Function.Injective toC := by
  intro x y h
  have same {a b c d : ℤ} (e : (⟨a,b⟩ : ℂ) = ⟨c,d⟩) : a = c ∧ b = d :=
    ⟨Int.cast_injective (α := ℝ) (congrArg Complex.re e),
      Int.cast_injective (α := ℝ) (congrArg Complex.im e)⟩
  have p : x.1.r = y.1.r ∧ x.1.x = y.1.x := same (congrFun h (0,0))
  have q : x.1.y = y.1.y ∧ x.1.z = y.1.z := same (congrFun h (0,1))
  have u : x.2.r = y.2.r ∧ x.2.x = y.2.x := same (congrFun h (1,0))
  have v : x.2.y = y.2.y ∧ x.2.z = y.2.z := same (congrFun h (1,1))
  exact Prod.ext (Num4.ext p.1 p.2 q.1 q.2) (Num4.ext u.1 u.2 v.1 v.2)

theorem minus (j : Joint2) : toC (joint (-1,0) j) = -toC j := by
  funext ⟨i,k⟩
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp [toC,cpart,joint,num,cmul]

theorem ray (j : Joint2) :
    (∃ z : ℂ, toC (swapJ j) = z • toC j) ↔ definite j := by
  constructor
  · rintro ⟨z,h⟩
    by_cases k : toC j = 0
    · left
      apply inject
      rw [h,k,smul_zero]
    obtain ⟨⟨i,l⟩,nz⟩ := Function.ne_iff.mp k
    change toC j (i,l) ≠ 0 at nz
    have t (a b : Fin 2) : toC j (b,a) = z * toC j (a,b) :=
      (toC_swapJ j a b).symm.trans (congrFun h (a,b))
    have square : z ^ 2 = 1 := by
      apply mul_right_cancel₀ nz
      rw [pow_two,mul_assoc,← t i l,← t l i,one_mul]
    rcases sq_eq_one_iff.mp square with e | e
    · left
      apply inject
      rw [h,e,one_smul]
    · right
      apply inject
      rw [h,e,neg_one_smul,minus]
  · rintro (k|k)
    · exact ⟨1,by rw [k,one_smul]⟩
    · exact ⟨-1,by rw [k,minus,neg_one_smul]⟩

end Seeker.Raw267
