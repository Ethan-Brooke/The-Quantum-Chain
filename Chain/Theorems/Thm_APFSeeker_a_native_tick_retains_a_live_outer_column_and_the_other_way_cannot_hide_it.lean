/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_a_native_tick_retains_a_live_outer_column_and_the_other_way_cannot_hide_it
title: A tick advances the live outer column after a one-place making and loses no free signal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: A tick advances the live outer column after a one-place making and loses no free signal. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheOutsideColumnsAndFreeSecondTicksFromAOnePlaceMaking

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

theorem rev (F : JField) : flip (flip F) = F := rfl
theorem swap1 (k : Fin 3) (F : JField) :
    flip (tickFirst k F) = tickSecond k (flip F) := rfl
theorem swap2 (k : Fin 3) (F : JField) :
    flip (tickSecond k F) = tickFirst k (flip F) := rfl

theorem back (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  obtain ⟨x,y,z⟩ := p
  fin_cases k <;> simp [ahead,behind]

theorem forth (k : Fin 3) (p : V3) : ahead k (behind k p) = p := by
  obtain ⟨x,y,z⟩ := p
  fin_cases k <;> simp [ahead,behind]

theorem faithful (k : Fin 3) (x y : V3 → Num4) (h : tickField k x = tickField k y) : x = y := by
  funext p
  have f := congrFun h (ahead k p)
  have g := congrFun h (behind k p)
  simp only [tickField,back,forth,relay,Num4.mk.injEq] at f g
  ext <;> omega

theorem inj2 (k : Fin 3) : Function.Injective (tickSecond k) := by
  intro F G eq
  funext p q
  apply Prod.ext
  · exact congrFun (faithful k (fun v => (F p v).1) (fun v => (G p v).1)
      (funext fun v => congrArg Prod.fst (congrFun (congrFun eq p) v))) q
  · exact congrFun (faithful k (fun v => (F p v).2) (fun v => (G p v).2)
      (funext fun v => congrArg Prod.snd (congrFun (congrFun eq p) v))) q

theorem farZero {F : JField} {q : V3} (k : Fin 3)
    (z : ∀ r v, height q < height v → F r v = zeroJ) :
    ∀ r v, height (ahead k q) < height v → tickSecond k F r v = zeroJ := by
  intro r v h
  rw [(neighbors q k).2] at h
  have a := z r (behind k v) (by rw [(neighbors v k).1]; omega)
  have b := z r (ahead k v) (by rw [(neighbors v k).2]; omega)
  simp [tickSecond,tickField,a,b,zeroJ,relay]

theorem fromCol {b J} (h : column b J) : clean J := by
  cases b <;> simp [column,clean] at * <;> tauto

theorem advance {F : JField} {p q : V3} (k : Fin 3) (w : F p q ≠ zeroJ)
    (a : clean (F p q)) (z : ∀ r v, height q < height v → F r v = zeroJ) :
    rim (tickSecond k F) := by
  have bottom (r : V3) : F r (ahead k (ahead k q)) = zeroJ := by
    apply z
    rw [(neighbors _ k).2,(neighbors _ k).2]; omega
  refine Or.inr ⟨p,ahead k q,?_,?_,farZero k z⟩
  · intro e
    simp only [tickSecond,tickField,back,relay,zeroJ,Prod.mk.injEq,Num4.mk.injEq] at e
    apply w
    unfold clean at a
    ext <;> simp only [zeroJ] <;> omega
  · intro r
    simp [column,tickSecond,tickField,bottom,zeroJ,relay]

theorem jump {F : JField} {q : V3} (k : Fin 3) (z : ∀ p v, v ≠ q → F p v = zeroJ)
    (a : ∀ p, clean (F p q)) : rim (tickSecond k F) := by
  by_cases w : ∀ p, F p q = zeroJ
  · have off (p v) : F p v = zeroJ := by
      by_cases e : v = q
      · rw [e,w]
      exact z p v e
    exact Or.inl fun p v => by simp [tickSecond,tickField,off,relay,zeroJ]
  push Not at w
  obtain ⟨p,live⟩ := w
  exact advance k live (a p) fun r v lt => z r v (by rintro rfl; exact lt_irrefl _ lt)

theorem sideStep {F : JField} (h : thin F) (k : Fin 3) : rim (tickSecond k F) := by
  obtain ⟨q,_,z,u⟩ := h
  exact jump k z (fun p => fromCol (u p))

theorem pairStep (k : Fin 3) (p q : V3) (b : Bool) (J : Joint2) :
    rim (tickSecond k (onlyAtJ p q (gainPair b J))) := by
  apply jump (q := q)
  · intro r v ne; simp [onlyAtJ,ne]
  · intro r; by_cases e : r = p <;> cases b <;> simp [clean,onlyAtJ,e,gainPair,zeroJ]

theorem nextRim {F : JField} (h : rim F) (k : Fin 3) : rim (tickSecond k F) := by
  rcases h with off|⟨p,q,w,a,z⟩
  · exact Or.inl fun p v => by simp [tickSecond,tickField,off,zeroJ,relay]
  exact advance k w (fromCol (a p)) z

end Seeker.Mirror209
