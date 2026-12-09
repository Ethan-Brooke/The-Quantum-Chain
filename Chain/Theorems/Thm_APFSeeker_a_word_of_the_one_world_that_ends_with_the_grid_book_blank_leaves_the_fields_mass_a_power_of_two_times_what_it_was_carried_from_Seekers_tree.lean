/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 343, 2026-12-02; not gated, not reviewed)
name: APFSeeker_a_word_of_the_one_world_that_ends_with_the_grid_book_blank_leaves_the_fields_mass_a_power_of_two_times_what_it_was_carried_from_Seekers_tree
title: A word of the one world that ends with the grid book blank leaves the field's mass a power of two times
 what it was: Seeker's theorems, carried from Seeker's tree into the ledger's
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 14:04 Pacific: "Proceed". Seeker's module RawSelector, lines 12
 to 178, as built here. The definitions file of this pass.
status: PROVED, from the files named. Each theorem is Seeker's, carried with its statement and proof unchanged
 but for the renaming of the namespace APFOne.RawSelector to APFOne.Seeker.RawSelector. Six of Seeker's
 theorems are made public (sparse_tick, tick_mass, turned, sparse_turn, mass_pos and blank_word); the other
 eight stay private.
statement: in words.
 1. (tick_mass, sparse_tick) One record of the rule, for either way, takes a field nought at all but finitely
    many pairs of places to another such, and doubles its mass.
 2. (turned, sparse_turn) The coupled step's turn of the field keeps its mass, and keeps it sparse.
 3. (mass_pos) A field's mass is never below nought.
 4. (blank_word) If a word of the one world runs from x to y, y's grid book is blank, and x's field is sparse,
    then y's field is sparse and its mass is 2 to some power times the mass of x's field. No bound is put on
    the word.
note: The proof runs fragment by fragment: a making leaves a record drawn, so a word that ends blank has
 none; readings and the marks' fragments leave the field alone; the turn keeps the mass; a tick doubles it.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFieldsMassTheSumOfTheSquaresOfItsPartsAndOneRecordOfTheRuleForEitherWayCarriedFromSeekersTree

set_option autoImplicit false
noncomputable section
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

namespace APFOne.Seeker.RawSelector

private theorem finite_read {F : JField} (h : Sparse F) (v : Joint → ℤ) (zero : v zeroJ = 0) :
    (fun z : Loc => v (F z.1 z.2)).HasFiniteSupport := by
  apply h.subset
  intro z nz eq
  exact nz ((congrArg v eq).trans zero)

private theorem parts (way : Bool) (j : Joint) :
    side way false j + side way true j = size j + size j := by
  cases way <;> simp [side,size,square,MarkWorld.relay,swapJ] <;> ring

private theorem tick_size (way : Bool) (k : Fin 3) (F : JField) (z : Loc) :
    size ((tick way k F) z.1 z.2) =
      side way false (F ((shift way k) z).1 ((shift way k) z).2) +
      side way true (F ((shift way k).symm z).1 ((shift way k).symm z).2) := by
  cases way <;> simp [tick,tickFirst,tickSecond,size,square,side,shift,motion,
    swapJ,MarkGrid.tickField,MarkWorld.relay]
  all_goals ring

theorem sparse_tick {F : JField} (h : Sparse F) (way : Bool) (k : Fin 3) :
    Sparse (tick way k F) := by
  let e := shift way k
  apply ((h.preimage e.injective.injOn).union (h.preimage e.symm.injective.injOn)).subset
  intro z nz
  by_contra absent
  change ¬ (F (e z).1 (e z).2 ≠ zeroJ ∨ F (e.symm z).1 (e.symm z).2 ≠ zeroJ) at absent
  push Not at absent
  obtain ⟨l,r⟩ := absent
  apply nz
  cases way with
  | false =>
    change F z.1 (MarkGrid.behind k z.2) = zeroJ at l
    change F z.1 (MarkGrid.ahead k z.2) = zeroJ at r
    simp [tick,tickSecond,MarkGrid.tickField,MarkWorld.relay,l,r,zeroJ]
  | true =>
    change F (MarkGrid.behind k z.1) z.2 = zeroJ at l
    change F (MarkGrid.ahead k z.1) z.2 = zeroJ at r
    simp [tick,tickFirst,MarkGrid.tickField,swapJ,MarkWorld.relay,l,r,zeroJ]

theorem tick_mass {F : JField} (h : Sparse F) (way : Bool) (k : Fin 3) :
    mass (tick way k F) = mass F + mass F := by
  let e := shift way k
  let u := fun z : Loc => side way false (F z.1 z.2)
  let v := fun z : Loc => side way true (F z.1 z.2)
  have hu : u.HasFiniteSupport := finite_read h _ (by cases way <;> rfl)
  have hv : v.HasFiniteSupport := finite_read h _ (by cases way <;> rfl)
  have hF := finite_read h size (by rfl)
  have huc : (fun z => u (e z)).HasFiniteSupport := hu.preimage e.injective.injOn
  have hvc : (fun z => v (e.symm z)).HasFiniteSupport := hv.preimage e.symm.injective.injOn
  unfold mass
  calc
    _ = ∑ᶠ z, (u (e z) + v (e.symm z)) := finsum_congr (tick_size way k F)
    _ = (∑ᶠ z, u z) + (∑ᶠ z, v z) := by rw [finsum_add_distrib huc hvc, finsum_comp_equiv e, finsum_comp_equiv e.symm]
    _ = ∑ᶠ z, (u z + v z) := (finsum_add_distrib hu hv).symm
    _ = ∑ᶠ (z : Loc), (size (F z.1 z.2) + size (F z.1 z.2)) := finsum_congr fun z => parts way _
    _ = _ := finsum_add_distrib hF hF

theorem turned (F : JField) : mass (turnField F) = mass F := by
  apply finsum_congr
  intro z
  simp [turnField,turnJ,APFOne.uTurn,turnInPlace,qmul,size,square]
  ring

theorem sparse_turn {F : JField} (h : Sparse F) : Sparse (turnField F) := by
  apply h.subset
  intro z nz eq
  exact nz ((congrArg turnJ eq).trans (by rfl))

theorem mass_pos (F : JField) : 0 ≤ mass F := by
  apply finsum_nonneg
  intro z
  unfold size square
  positivity

private theorem made_not_blank (c : GCtx) (b : MCtx) (w : Bool) (p : V3) (s : Bool) (x : St (c,b)) :
    ¬ Blank (act (.grid b (.mk c w p s)) x) := by
  intro h
  have bad := h (TiedGrid.wayRec w c p s)
  change Function.update x.1.1 (TiedGrid.wayRec w c p s) true _ = false at bad
  simp at bad

private theorem pair_not_blank (c : GCtx) (b : MCtx) (p : V3) (s : Bool) (x : St (c,b)) :
    ¬ Blank (act (.grid b (.mkPair c p s)) x) := by
  intro h
  have bad := h (TiedGrid.pairRec c p s)
  change Function.update x.1.1 (TiedGrid.pairRec c p s) true _ = false at bad
  simp at bad

private theorem blank_before {g h : Ctx} (f : Fr g h) (x : St g) :
    Blank (act f x) → Blank x := by
  intro hx
  cases f with
  | marks | knockBoth => exact hx
  | grid b f =>
    cases f with
    | mk w p s => exact False.elim (made_not_blank _ _ _ _ _ _ hx)
    | mkPair p s => exact False.elim (pair_not_blank _ _ _ _ _ hx)
    | rd | rdPair | tick1 | tick2 => exact hx

private theorem word_blank_before {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (go : Executes step w x y) (blank : Blank y) : Blank x := by
  induction w with
  | nil => exact go ▸ blank
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    exact blank_before f x (ih _ y rest blank)

private theorem blank_frag {g h : Ctx} (f : Fr g h) (x : St g) (blank : Blank (act f x))
    (H : Sparse x.1.2) :
    Sparse (act f x).1.2 ∧ (mass (act f x).1.2 = mass x.1.2 ∨ mass (act f x).1.2 = mass x.1.2 + mass x.1.2) := by
  cases f with
  | marks => exact ⟨H,Or.inl rfl⟩
  | knockBoth => exact ⟨sparse_turn H,Or.inl (turned _)⟩
  | grid b f =>
    cases f with
    | rd | rdPair => exact ⟨H,Or.inl rfl⟩
    | mk w p s => exact False.elim (made_not_blank _ _ _ _ _ _ blank)
    | mkPair p s => exact False.elim (pair_not_blank _ _ _ _ _ blank)
    | tick1 =>
      exact ⟨sparse_tick H true _,Or.inr (tick_mass H true _)⟩
    | tick2 =>
      exact ⟨sparse_tick H false _,Or.inr (tick_mass H false _)⟩

/-- With the final grid ledger empty, every executed word leaves at least its input's
total integer squared amplitude. This statement does not impose a bound on the word's cost. -/
theorem blank_word {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (go : Executes step w x y) (blank : ∀ i, y.1.1 i = false) (H : Sparse x.1.2) :
    Sparse y.1.2 ∧ ∃ t : ℕ, mass y.1.2 = 2^t * mass x.1.2 := by
  induction w with
  | nil => subst y; exact ⟨H,0,by simp⟩
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    obtain ⟨H',first⟩ := blank_frag f x (word_blank_before tail _ y rest blank) H
    obtain ⟨H'',n,last⟩ := ih _ y rest blank H'
    rcases first with same | twice
    · exact ⟨H'',n,last.trans (congrArg (fun t => 2^n * t) same)⟩
    · refine ⟨H'',n+1,?_⟩
      rw [last,twice,pow_succ]; ring

end APFOne.Seeker.RawSelector
