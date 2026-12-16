/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_a_free_second_tick_with_two_live_extremes_cannot_hide_a_missing_predecessor
title: The exposed endpoint test survives the second clock when the two extremes are live
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: The exposed endpoint test survives the second clock when the two extremes are live. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_exposed_row_test_passes_through_each_actual_free_second_tick
import Theorems.Thm_APFSeeker_the_two_travelling_edges_determine_the_free_complex_predecessor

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

theorem carry {X : Wave} (e : edges X) (k : Fin 3) : edges (move k X) ∧ two (move k X) := by
  obtain ⟨u,v,le,a,b,up,dn⟩ := e
  obtain ⟨t,w⟩ := rise a k
  obtain ⟨z,y⟩ := fall b k
  have lt : height (behind k v) < height (ahead k u) := by
    rw [(neighbors _ k).1,(neighbors _ k).2]; omega
  have front : upper (move k X site (ahead k u)) ≠ 0 := by
    rw [w]; simpa [upper] using up
  have rear : lower (move k X site (behind k v)) ≠ 0 := by
    rw [y]
    intro e
    apply dn
    apply Prod.ext
    · have h := congrArg Prod.fst e
      simpa [lower] using h
    · have h := congrArg Prod.snd e
      simpa [lower] using h
  refine ⟨⟨_,_,lt.le,t,z,front,rear⟩,⟨ahead k u,behind k v,?_,?_,?_⟩⟩
  · exact fun r => (ne_of_lt lt) (congrArg height r.symm)
  · intro h; apply front; rw [h]; simp [upper]
  · intro h; apply rear; rw [h]; simp [lower]

theorem must {k : Fin 3} {X : Wave} {F : JField} (h : form k F)
    (u : stays X) (r : both X) (e : see F = X) : possible k X := by
  subst X; exact ⟨F,firstOpen h u r,rfl⟩

theorem cannot {k : Fin 3} {X : Wave} (u : stays X) {q : V3} (t : high X q)
    (a : (X site q).1.1 ≠ 0) (b : (X site q).1.2 ≠ 0) : ¬ possible k X := by
  rintro ⟨F,h,rfl⟩
  exact (frontier h u q t).elim a b

theorem undo {k : Fin 3} {X : Wave} (u : two (move (k+1) X))
    (p : possible (k+1) (move (k+1) X)) : possible k X := by
  obtain ⟨F,h,e⟩ := p
  have isolate (q : V3) (z : ∀ v, v ≠ q → F site v = zeroJ) : False := by
    obtain ⟨r,s,n,l,d⟩ := u
    rw [← e] at l d
    by_cases a : r = q
    · exact d ((zeroRead _).mpr (z s (by subst q; exact Ne.symm n)))
    exact l ((zeroRead _).mpr (z r a))
  generalize hk : k + 1 = j at h
  cases h with
  | side _ s =>
    obtain ⟨q,_,z,_⟩ := s
    exact (isolate q (z site)).elim
  | pair _ p q b J => exact (isolate q (by intro v n; simp [onlyAtJ,n])).elim
  | @more i G hh =>
    have ii : k = i := add_right_cancel hk
    subst i
    rw [tickReads] at e
    exact ⟨G,hh,injMove _ e⟩
end

end Seeker.Mirror209
