/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_the_two_travelling_edges_determine_the_free_complex_predecessor
title: Free ticks have unique predecessors and carry the two extreme waves by the actual relay
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: Free ticks have unique predecessors and carry the two extreme waves by the actual relay. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheMirrorSiteMapOnBothRowsOfTheOriginalField

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.TicksBeforePair (site)
open Complex (I)
noncomputable section

theorem axes (k : Fin 3) {f g : V3 → C2} (eq : cTick k f = cTick k g) : f = g := by
  funext q
  have a := congrArg Prod.fst (congrFun eq (ahead k q))
  have b := congrArg Prod.snd (congrFun eq (behind k q))
  simp only [cTick,cRelay,back,forth] at a b
  apply Prod.ext
  · linear_combination (a + b) / 2
  · have e : I * (f q).2 = I * (g q).2 := by linear_combination (a - b) / 2
    exact mul_left_cancel₀ Complex.I_ne_zero e

theorem injMove (k : Fin 3) : Function.Injective (move k) := by
  intro X Y h
  funext p q
  apply Prod.ext
  · exact congrFun (axes k (f := fun v => (X p v).1) (g := fun v => (Y p v).1)
      (funext fun v => congrArg Prod.fst (congrFun (congrFun h p) v))) q
  · exact congrFun (axes k (f := fun v => (X p v).2) (g := fun v => (Y p v).2)
      (funext fun v => congrArg Prod.snd (congrFun (congrFun h p) v))) q

theorem staysMove {X : Wave} (a : stays X) (k : Fin 3) : stays (move k X) := by
  intro p q ne
  simp [move,cTick,cRelay,a p _ ne]

theorem bothMove {X : Wave} (a : both X) (k : Fin 3) : both (move k X) := by
  obtain ⟨⟨q,l⟩,⟨r,d⟩⟩ := a
  constructor
  · by_contra! e
    have z := axes k (f := fun v => (X site v).1) (g := fun _ => 0)
      (funext fun v => (e v).trans (by simp [cTick,cRelay]; rfl))
    exact l (congrFun z q)
  · by_contra! e
    have z := axes k (f := fun v => (X site v).2) (g := fun _ => 0)
      (funext fun v => (e v).trans (by simp [cTick,cRelay]; rfl))
    exact d (congrFun z r)

theorem rise {X : Wave} {q : V3} (a : high X q) (k : Fin 3) :
    high (move k X) (ahead k q) ∧
    move k X site (ahead k q) = (((upper (X site q)).1,0),((upper (X site q)).2,0)) := by
  have x (v : V3) (t : height (ahead k q) ≤ height v) : X site (ahead k v) = 0 := by
    have lt : height q < height (ahead k v) := by
      rw [(neighbors q k).2] at t; rw [(neighbors v k).2]; omega
    exact a _ lt.le (fun h => (ne_of_lt lt) (congrArg height h.symm))
  constructor
  · intro v t ne
    have z : X site (behind k v) = 0 := by
      apply a
      · rw [(neighbors q k).2] at t; rw [(neighbors v k).1]; omega
      · intro e; exact ne ((forth k v).symm.trans (congrArg (ahead k) e))
    simp [move,cTick,cRelay,z,x v t]
  · simp [move,cTick,cRelay,back,x _ le_rfl,upper]

theorem fall {X : Wave} {q : V3} (a : low X q) (k : Fin 3) :
    low (move k X) (behind k q) ∧
    move k X site (behind k q) = ((0,(lower (X site q)).1),(0,(lower (X site q)).2)) := by
  have x (v : V3) (t : height v ≤ height (behind k q)) : X site (behind k v) = 0 := by
    have lt : height (behind k v) < height q := by
      rw [(neighbors q k).1] at t; rw [(neighbors v k).1]; omega
    exact a _ lt.le (fun h => (ne_of_lt lt) (congrArg height h))
  constructor
  · intro v t ne
    have z : X site (ahead k v) = 0 := by
      apply a
      · rw [(neighbors q k).1] at t; rw [(neighbors v k).2]; omega
      · intro e; exact ne ((back k v).symm.trans (congrArg (behind k) e))
    simp [move,cTick,cRelay,z,x v t]
  · simp [move,cTick,cRelay,forth,x _ le_rfl,lower]

end

end Seeker.Mirror209
