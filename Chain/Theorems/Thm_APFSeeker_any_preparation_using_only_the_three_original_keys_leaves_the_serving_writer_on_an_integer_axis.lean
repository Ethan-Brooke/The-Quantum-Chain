/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_any_preparation_using_only_the_three_original_keys_leaves_the_serving_writer_on_an_integer_axis
title: Any preparation using the original three addresses places the original pair write on integer axes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on finite words and full charges, the original two-way flight, the flat home return, and the original pair write.
status: Arbitrary finite original native words from either named raw input.
statement: Before the first grid making the two flights have their free shape. With only the three original keys the only possible grid making is the home opposed write at aligned clocks. That making puts the field on integer axes, and all later native words preserve the axes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_first_home_pair_write_after_the_two_native_flights_places_every_corner_on_its_integer_axis
import Theorems.Thm_APFSeeker_every_selected_original_corner_after_a_graded_word_has_integer_square_weight
import Theorems.Thm_APFSeeker_the_original_writer_and_service_finish_supply_the_corner_axes

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (keys)
open Seeker.Phase126 (Valid)
open Seeker.Pre128 (Shape)

namespace Seeker.Three128

theorem onlyGrid (r : TiedGrid.Rc) :
    inlE gTwo r ∈ keys ↔ r = TiedGrid.pairRec (0,0) site false := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [inlE,inrE]

theorem fragment {g h : Ctx} (f : Fr g h) (x : St g) (b : Bool)
    (cheap : keptFrag gTwo g h f ⊆ keys)
    (prior : Shape b g.1.1 g.1.2 x.1.2 ∨ ∃ t, Valid t x.1.2) :
    Shape b h.1.1 h.1.2 (act f x).1.2 ∨ ∃ t, Valid t (act f x).1.2 := by
  rcases prior with sh | ⟨t,v⟩
  · cases f with
    | marks _ _ => exact Or.inl sh
    | knockBoth _ => exact Or.inl (Pre128.turn sh)
    | @grid c c' m k =>
      cases k with
      | tick1 => exact Or.inl (Pre128.first sh)
      | tick2 => exact Or.inl (Pre128.second sh)
      | rd _ _ _ => exact Or.inl sh
      | rdPair _ _ => exact Or.inl sh
      | mk way p s =>
        have key := (onlyGrid (TiedGrid.wayRec way _ p s)).1
          (cheap (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)))
        cases key
      | mkPair p s =>
        have key := (onlyGrid (TiedGrid.pairRec c p s)).1
          (cheap (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)))
        obtain ⟨i,j⟩ := c
        simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at key
        obtain ⟨rfl,rfl,rfl,rfl⟩ := key
        exact Or.inr (Pre128.writeGrade sh)
  · exact Or.inr (Phase126.fragment f x v)

theorem along {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h} (b : Bool)
    (cheap : charge w ⊆ keys) (ran : Executes step w x y)
    (prior : Shape b g.1.1 g.1.2 x.1.2 ∨ ∃ t, Valid t x.1.2) :
    Shape b h.1.1 h.1.2 y.1.2 ∨ ∃ t, Valid t y.1.2 := by
  induction w with
  | nil _ => cases ran; exact prior
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := ran
    exact ih (Finset.Subset.trans Finset.subset_union_right cheap) rest
      (fragment f x b (Finset.Subset.trans Finset.subset_union_left cheap) prior)

/-- Any old-key preparation, including the clock-aligned motion of the server,
followed by the actual writer forces the output into the axis sector. -/
theorem cut (b : Bool) (m : Contact.Memory) (w : Word Fr gTwo gTwo) {v : St gTwo}
    (cheap : charge w ⊆ keys) (ran : Executes step w (FirstPairRecord.start site b m) v) :
    ∃ t, Valid t (act (writer site) v).1.2 := by
  rcases along w b cheap ran (Or.inl (Pre128.initial b m)) with sh | ⟨t,old⟩
  · exact Pre128.writeGrade sh
  · exact Phase126.fragment (writer site) v old

/-- The preparation and the original serving word alone require at least four addresses.
The later word can use any addresses to obtain its selected outgoing corner. -/
theorem lowerBound {h : Ctx} (b : Bool) (m : Contact.Memory) (w : Word Fr gTwo gTwo)
    (u : Word Fr gTwo h) {v : St gTwo} {z : St h}
    (pre : Executes step (w.append Coupling.motion) (FirstPairRecord.start site b m) v)
    (post : Executes step u (act (writer site) v) z)
    (p q : V3) (a d : Bool) (weight : Corner126.score (z.1.2 p q) a d = 128) :
    4 ≤ (charge (w.append Coupling.trial)).card := by
  by_contra! small
  have size : keys.card = 3 := by
    have h := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at h
    exact_mod_cast h
  rw [charge_append,Coupling.cost.2.1] at small
  have eq : keys = charge w ∪ keys :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  have cheap : charge (w.append Coupling.motion) ⊆ keys := by
    rw [charge_append,Coupling.cost.1,Finset.union_empty]
    exact Finset.Subset.trans Finset.subset_union_left eq.symm.subset
  obtain ⟨t,grade⟩ := cut b m _ cheap pre
  exact (Weights126.allCorners grade u post p q a d).2 weight

/-- A history reaching the exact original four-key field has the same all-word
corner obstruction, regardless of how that history prepared the field. -/
theorem restored {g h j : Ctx} {x : St g} {y : St h} {z : St j}
    (w : Word Fr g h) (u : Word Fr h j) (prefixRun : Executes step w x y)
    (whole : Executes step (w.append u) x z) (p q : V3)
    (grid : y.1.2 = TwoWaysGrid.onlyAtJ p q (⟨4,0,0,0⟩,⟨0,4,0,0⟩))
    (r s : V3) (a d : Bool) :
    (∃ n : ℤ, Corner126.score (z.1.2 r s) a d = n^2) ∧
    TwoWays.jweight (TwoWays.gainSecond d (TwoWays.gainFirst a (z.1.2 r s))) ≠ 128 := by
  have grade : Valid (Phase126.height p + Phase126.height q) y.1.2 := by
    rw [grid]
    exact Seeds126.four p q
  exact Weights126.afterPrefix w prefixRun grade u whole r s a d

end Seeker.Three128
