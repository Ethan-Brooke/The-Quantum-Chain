/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_the_count_sign_puts_the_exchange_in_the_hidden_part_of_the_served_field
title: The count sign puts the mirror contribution in the reflection invariant part before and after the actual flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: The count sign puts the mirror contribution in the reflection invariant part before and after the actual flight. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_original_ticks_and_common_turn_transport_the_simultaneous_reflection

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFOne.LoadedInlet (fly)
open Seeker.Coupling (height)

theorem skewStart : reflect (0,0) impulse = field (-1,0) impulse := by
  have at0 (p : V3) : mirror p = site ↔ p = site := by simp [mirror,site,V3.ext_iff]
  funext p q
  by_cases e : p = site ∧ q = site <;>
    simp [reflect,leftR,rightR,Mirror209.flip,reflectAt,Before117.spin,swapJ,impulse,
      onlyAtJ,at0,e,origin,field,joint,num,cmul,zeroJ]

theorem skewFlight (F : JField) (s : reflect (0,0) F = field (-1,0) F) :
    reflect (0,0) (fly F) = field (-1,0) (fly F) := by
  have t (b : Fin 3) (G : JField) (h : reflect (0,b) G = field (-1,0) G) :
      reflect (0,b+1) (tickSecond (b+1) G) = field (-1,0) (tickSecond (b+1) G) := by
    rw [secondR,h,(CornerScalar.tick _ _ _).2]
  exact t 2 _ (t 1 _ (t 0 _ s))

theorem support (p q : V3) (e : (q.y + q.z) % 2 ≠ 0) :
    fly impulse p q = zeroJ := by
  have miss (r : V3) (n : r.y + r.z ≠ 0) : impulse p r = zeroJ := by
    have u : r ≠ site := by intro h; subst r; exact n rfl
    simp [impulse,onlyAtJ,u]
  have none (r : V3) (n : (r.y + r.z) % 2 ≠ 0) :
      tickSecond 2 (tickSecond 1 impulse) p r = zeroJ := by
    have a := miss (behind 1 (behind 2 r)) (by simp [behind]; omega)
    have b := miss (ahead 1 (behind 2 r)) (by simp [ahead,behind]; omega)
    have c := miss (behind 1 (ahead 2 r)) (by simp [ahead,behind]; omega)
    have d := miss (ahead 1 (ahead 2 r)) (by simp [ahead]; omega)
    simp [tickSecond,tickField,relay,a,b,c,d,zeroJ]
  have a := none (behind 0 q) e
  have b := none (ahead 0 q) e
  have last (G : JField) (u : G p (behind 0 q) = zeroJ) (v : G p (ahead 0 q) = zeroJ) :
      tickSecond 0 G p q = zeroJ := by simp [tickSecond,tickField,relay,u,v,zeroJ]
  exact last _ a b

theorem evenPiece (F : JField) (d : ℤ) (s : reflect (0,0) F = field (-1,0) F)
    (supp : ∀ p q, (q.y + q.z) % 2 ≠ 0 → F p q = zeroJ) :
    hidden (0,0) (extra d F) := by
  funext p q
  have a : coef d (mirror q) = coef d q ∨ (F p q = zeroJ ∧ F (mirror p) (mirror q) = zeroJ) := by
    by_cases e : (q.y + q.z) % 2 = 0
    · left
      have h : height (mirror q) % 4 = height q % 4 := by simp [mirror,height]; omega
      simp only [coef,h]
    exact Or.inr ⟨supp p q e,supp _ _ (by simp [mirror]; omega)⟩
  have u := congrFun (congrFun s p) q
  simp [reflect,leftR,rightR,Mirror209.flip,reflectAt,Before117.spin,swapJ,field,joint,num,cmul,
      Prod.ext_iff,Num4.ext_iff] at u
  rcases a with a | ⟨a,b⟩
  · ext <;> simp [reflect,leftR,rightR,Mirror209.flip,reflectAt,Before117.spin,swapJ,extra,cross,a,u]
  · simp [reflect,leftR,rightR,Mirror209.flip,reflectAt,Before117.spin,swapJ,extra,cross,a,b,zeroJ]
end

end Seeker.Profile210
