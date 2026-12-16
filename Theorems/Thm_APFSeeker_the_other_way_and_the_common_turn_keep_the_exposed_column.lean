/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_the_other_way_and_the_common_turn_keep_the_exposed_column
title: The other tick and the common turn preserve the outer column and commute with free flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: The other tick and the common turn preserve the outer column and commute with free flight. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_native_tick_retains_a_live_outer_column_and_the_other_way_cannot_hide_it

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

theorem passThin {F : JField} (s : thin F) (k : Fin 3) : thin (tickFirst k F) := by
  obtain ⟨q,b,z,h⟩ := s
  refine ⟨q,b,?_,?_⟩
  · intro p v n
    simp [tickFirst,tickField,swapJ,z _ _ n,zeroJ,relay]
  · intro p
    have u := h (behind k p)
    have v := h (ahead k p)
    cases b <;> simp [column,tickFirst,tickField,swapJ,relay] at * <;> omega

theorem passRim {F : JField} (s : rim F) (k : Fin 3) : rim (tickFirst k F) := by
  rcases s with off|⟨p,q,live,h,z⟩
  · exact Or.inl fun r v => by simp [tickFirst,swapJ,tickField,off,zeroJ,relay]
  have w : ∃ r, tickFirst k F r q ≠ zeroJ := by
    by_contra! bad
    have f := bad (ahead k p)
    have g := bad (behind k p)
    simp only [tickFirst,swapJ,tickField,back,forth,relay,zeroJ,Prod.mk.injEq,Num4.mk.injEq] at f g
    apply live
    ext <;> simp only [zeroJ] <;> omega
  obtain ⟨r,w⟩ := w
  refine Or.inr ⟨r,q,w,?_,?_⟩
  · intro t
    have a := h (behind k t)
    have b := h (ahead k t)
    simp [column,tickFirst,tickField,swapJ,relay] at a b ⊢
    omega
  · intro t v lt
    simp [tickFirst,tickField,swapJ,z _ _ lt,zeroJ,relay]

theorem ticks (k j : Fin 3) (F : JField) :
    tickFirst k (tickSecond j F) = tickSecond j (tickFirst k F) := by
  funext p q
  ext <;> simp only [tickFirst,tickSecond,swapJ,tickField,relay] <;> ring

theorem turnFlip (F : JField) : flip (turnField F) = turnField (flip F) := by
  funext p q
  simp only [turnField,turnJ,turn_eq,flip,swapJ]

theorem turnTick (k : Fin 3) (F : JField) :
    turnField (tickSecond k F) = tickSecond k (turnField F) := by
  funext p q
  ext <;> simp only [turnField,turnJ,turn_eq,tickSecond,tickField,relay] <;> ring

theorem turnThin {F : JField} (s : thin F) : thin (turnField F) := by
  obtain ⟨q,b,z,h⟩ := s
  refine ⟨q,b,?_,?_⟩
  · intro p v n
    simp [turnField,z _ _ n,turnJ,turn_eq,zeroJ]
  · intro p
    have a := h p
    cases b <;> simp [column,turnField,turnJ,turn_eq] at a ⊢ <;> tauto

theorem turnRim {F : JField} (s : rim F) : rim (turnField F) := by
  rcases s with off|⟨p,q,live,h,z⟩
  · exact Or.inl fun r v => by simp [turnField,off,turnJ,turn_eq,zeroJ]
  refine Or.inr ⟨p,q,?_,?_,?_⟩
  · intro e
    apply live
    simp only [turnField,turnJ,turn_eq,zeroJ,Prod.mk.injEq,Num4.mk.injEq] at e
    ext <;> simp only [zeroJ] <;> omega
  · intro r
    have a := h r
    simp [column,turnField,turnJ,turn_eq] at a ⊢
    tauto
  · intro r v lt
    simp [turnField,z _ _ lt,turnJ,turn_eq,zeroJ]

theorem turnPair (p q : V3) (b : Bool) (J : Joint2) :
    turnField (onlyAtJ p q (gainPair b J)) = onlyAtJ p q (gainPair b (turnJ J)) := by
  funext r v
  by_cases e : r = p ∧ v = q <;> cases b <;> simp [onlyAtJ,e,gainPair,turnField,turnJ,turn_eq,zeroJ]

theorem flipPair (p q : V3) (b : Bool) (J : Joint2) :
    flip (onlyAtJ p q (gainPair b J)) = onlyAtJ q p (gainPair b (swapJ J)) := by
  funext r v
  simp only [flip,onlyAtJ,and_comm (a := v = p)]
  split <;> cases b <;> rfl

end Seeker.Mirror209
