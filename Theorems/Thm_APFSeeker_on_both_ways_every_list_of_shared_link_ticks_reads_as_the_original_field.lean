/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_on_both_ways_every_list_of_shared_link_ticks_reads_as_the_original_field
title: A single link table gives both original spatial updates on every finite schedule of held families
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: A single link table gives both original spatial updates on every finite schedule of held families. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFSeeker_the_relay_and_each_direction_of_a_common_link_act_on_held_families

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

theorem exchange (x : Square) : readPair (transpose x) = swapJ (readPair x) := rfl

theorem stepView (L : LinksQ) (b : Bool) (k : Fin 3) (f : Store) :
    field (advance L b k f) =
      if b then tickFirstThrough k (L k) (field f)
      else tickSecondThrough k (L k) (field f) := by
  funext p q
  cases b
  · simp only [field, advance, Bool.false_eq_true, ↓reduceIte, readPair, takeView]
    rfl
  · simp only [field, advance, ↓reduceIte, exchange]
    unfold readPair
    rw [takeView,takeView]
    rfl

theorem allTicks (L : LinksQ) (w : List (Bool × Fin 3)) (f : Store) :
    field (run L w f) = gridRun L w (field f) := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih =>
    change field (run L w (advance L j.1 j.2 f)) = _
    rw [ih,stepView]
    rfl

theorem sameTicks (L : LinksQ) (w : List (Bool × Fin 3)) {f g : Store}
    (h : field f = field g) : field (run L w f) = field (run L w g) := by
  rw [allTicks, allTicks, h]

theorem exactImage (F : JField) : (∃ f, field f = F) ↔
    ∀ p q, (∃ u, view u = (F p q).1) ∧ (∃ v, view v = (F p q).2) := by
  constructor
  · rintro ⟨f,rfl⟩ p q
    exact ⟨⟨(f p q).1,rfl⟩,⟨(f p q).2,rfl⟩⟩
  intro h
  choose a ha using fun p q => (h p q).1
  choose b hb using fun p q => (h p q).2
  exact ⟨fun p q => (a p q,b p q), funext fun p => funext fun q =>
    Prod.ext (ha p q) (hb p q)⟩

end Seeker.Held230
