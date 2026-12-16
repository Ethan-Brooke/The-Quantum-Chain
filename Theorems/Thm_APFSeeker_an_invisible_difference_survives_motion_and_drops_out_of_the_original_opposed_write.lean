/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_an_invisible_difference_survives_motion_and_drops_out_of_the_original_opposed_write
title: The invariant difference survives both clocks and turns and is lost on the opposed home write
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: The invariant difference survives both clocks and turns and is lost on the opposed home write. Scope is the original spent union on the indicated rooms and the separately priced tests.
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

theorem plus1 (i : Fin 3) (F E : JField) :
    tickFirst i (together F E) = together (tickFirst i F) (tickFirst i E) := by
  funext p q
  ext <;> simp only [tickFirst,together,tickField,swapJ,relay,nadd] <;> ring

theorem plus2 (i : Fin 3) (F E : JField) :
    tickSecond i (together F E) = together (tickSecond i F) (tickSecond i E) := by
  funext p q
  ext <;> simp only [tickSecond,together,tickField,relay,nadd] <;> ring

theorem plusTurn (F E : JField) :
    turnField (together F E) = together (turnField F) (turnField E) := by
  funext p q
  ext <;> simp only [turnField,together,turnJ,turn_eq,nadd] <;> ring

theorem first {v a b F G} (h : related v (a,b) F G) :
    related v (a+1,b) (tickFirst (a+1) F) (tickFirst (a+1) G) := by
  obtain ⟨E,e,rfl⟩ := h
  exact ⟨_,(firstR a b E).trans (congrArg _ e),by rw [plus1,(CornerScalar.tick _ _ _).1]⟩

theorem second {v a b F G} (h : related v (a,b) F G) :
    related v (a,b+1) (tickSecond (b+1) F) (tickSecond (b+1) G) := by
  obtain ⟨E,e,rfl⟩ := h
  exact ⟨_,(secondR a b E).trans (congrArg _ e),by rw [plus2,(CornerScalar.tick _ _ _).2]⟩

theorem bothTurn {v g F G} (h : related v g F G) :
    related v g (turnField F) (turnField G) := by
  obtain ⟨E,e,rfl⟩ := h
  exact ⟨_,(turnR g E).trans (congrArg _ e),by rw [plusTurn,CornerScalar.turn]⟩

theorem remade {v F G} (h : related v (0,0) F G) :
    gainPair false (F site site) = joint v (gainPair false (G site site)) ∧
    related v (0,0) (madePairF site false F) (madePairF site false G) := by
  obtain ⟨E,e,rfl⟩ := h
  have z := homeHidden e
  simp only [gainPair,zeroJ,Prod.mk.injEq,Num4.mk.injEq] at z
  have m : gainPair false (together (field v G) E site site) = joint v (gainPair false (G site site)) := by
    rw [← CornerScalar.project]
    simp [together,field,gainPair,nadd,z]
  refine ⟨m,fun _ _ => zeroJ,?_,?_⟩
  · funext p q
    simp [reflect,leftR,rightR,Mirror209.flip,reflectAt,Before117.spin,swapJ,zeroJ]
  · unfold madePairF
    rw [m,CornerScalar.localized]
    funext p q
    ext <;> simp [together,nadd,zeroJ]

theorem test {c : ℤ} (nc : c ≠ 0) {F G} (h : related (c,0) (0,0) F G) :
    TwoWaysGrid.openPairAt site false F ↔ TwoWaysGrid.openPairAt site false G := by
  simp only [TwoWaysGrid.openPairAt,TwoWaysGrid.pairOpen,(remade h).1]
  simp [joint,num,cmul,zeroJ,Prod.ext_iff,Num4.ext_iff,nc]
end

end Seeker.Profile210
