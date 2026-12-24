/-
name: APFSib_On_the_form_drawn_in_marks_the_runs_of_crossings_do_to_the_outputs_just_what_record_193_says_holds_do_and_two_movers_reach_every_exchange_of_rings
title: On the form drawn in marks the runs of crossings do to the outputs just what record 193 says holds do and two movers reach every exchange of rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 What record 193 says of a hold is here a theorem of one drawn form, and of no other context.
 Proved here: reads_rest, reads_out, asOuts_inj, runs_append, reads_run, four_knocks, a_hold_on_outputs, knocks_run, moves_run, every_hold_is_a_run_of_crossings, a_run_on_outputs, knocks_go_round, every_run_of_crossings_is_a_hold, a_hold_keeps_the_table, every_run_has_a_way_back, what_record_193_says_holds_of_crossings, two_movers_reach_every_exchange.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Theorems.Thm_APFSib_In_a_form_of_rings_and_movers_drawn_in_marks_each_crossing_settles_again_and_it_knocks_one_ring_or_moves_the_rings_as_its_mover_says_and_nothing_else
import Definitions.Def_APFSib_RingsAndMoversDrawnInMarksWithTheLinesThatAreCrossedAndTheStagesOfACrossing

set_option autoImplicit false

namespace APFSib.TheMoverDrawn

open APFSib.MobiusOccupant.ContextHoldReach (Outs mono cknock)

open APFSib.HeldRingWorld (Hold)

open APFBuilder.OccupantRebuilt (Made)

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

theorem reads_rest (p : Fin N → Out) : reads (rest τ p) = asOuts p := by
  funext q; simp [reads, asOuts, rest, ringRest]

theorem reads_out (x : Form N m) : reads x = asOuts (outOf x) := by funext q; simp [reads, asOuts, outOf]

theorem asOuts_inj {p p' : Fin N → Out} (h : asOuts p = asOuts p') : p = p' := by
  funext r
  have a := congrFun h (r, false); have b := congrFun h (r, true)
  simp [asOuts] at a b
  exact Prod.ext a b

theorem runs_append (w w' : List (Name N m)) (p : Fin N → Out) : runs τ (w ++ w') p = runs τ w' (runs τ w p) := List.foldl_append ..

theorem reads_run (w : List (Name N m)) {x : Form N m} (h : Settled τ x) : reads (run τ w x) = asOuts (runs τ w (outOf x)) := by
  conv_lhs => rw [(settled_is_told_by_the_outputs τ x).1 h, a_run_on_a_rest]
  exact reads_rest τ _

theorem four_knocks (p : Out) : on (on (on (on p))) = p := by simp [on]

theorem a_hold_on_outputs (h : Hold N) (p : Fin N → Out) : h.act (asOuts p) = asOuts fun r => on^[howMany (h.b r) (h.c r)] (p (h.σ r)) := by
  funext ⟨r, y⟩
  simp only [Hold.act, mono, asOuts]
  cases h.b r <;> cases h.c r <;> cases y <;> simp [howMany, on]

theorem knocks_run (e : Fin N → ℕ) : ∃ w : List (Name N m), ∀ p, runs τ w p = fun r => on^[e r] (p r) := by
  have rep : ∀ (r : Fin N) (k : ℕ) (p : Fin N → Out), runs τ (List.replicate k (.inl r)) p = Function.update p r (on^[k] (p r)) := fun r k => by
    induction k with
    | zero => intro p; simp [runs]
    | succ k ih =>
      intro p
      rw [List.replicate_succ, show runs τ (.inl r :: List.replicate k (.inl r)) p = runs τ (List.replicate k (.inl r)) (Function.update p r (on (p r))) from List.foldl_cons .., ih]
      simp
  have all : ∀ l : List (Fin N), l.Nodup → ∀ p, runs τ (l.flatMap fun r => List.replicate (e r) (.inl r)) p = fun r => if r ∈ l then on^[e r] (p r) else p r := fun l => by
    induction l with
    | nil => intro _ p; simp [runs]
    | cons a l ih =>
      intro nd p
      rw [List.flatMap_cons, runs_append, rep, ih (List.nodup_cons.1 nd).2]
      funext r
      by_cases ea : r = a
      · subst ea; simp [(List.nodup_cons.1 nd).1]
      · simp [ea]
  exact ⟨_, fun p => (all (List.finRange N) (List.nodup_finRange N) p).trans (by simp)⟩

variable (gen : Subgroup.closure (Set.range τ) = ⊤)

include gen in
theorem moves_run (σ : Equiv.Perm (Fin N)) : ∃ w : List (Name N m), ∀ p, runs τ w p = p ∘ σ := by
  have : σ ∈ Subgroup.closure (Set.range τ) := gen ▸ Subgroup.mem_top σ
  induction this using Subgroup.closure_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ⟨[.inr j], fun p => rfl⟩
  | one => exact ⟨[], fun p => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, hw⟩ := hx; obtain ⟨w', hw'⟩ := hy
    exact ⟨w ++ w', fun p => by rw [runs_append, hw, hw']; rfl⟩
  | inv x _ hx =>
    obtain ⟨w, hw⟩ := hx
    have pw : ∀ k : ℕ, ∃ w' : List (Name N m), ∀ p, runs τ w' p = p ∘ ⇑(x ^ k) := fun k => by
      induction k with
      | zero => exact ⟨[], fun p => rfl⟩
      | succ k ih => obtain ⟨w', h'⟩ := ih; exact ⟨w' ++ w, fun p => by rw [runs_append, h', hw, pow_succ]; rfl⟩
    obtain ⟨w', h'⟩ := pw (orderOf x - 1)
    exact ⟨w', fun p => by rw [h', ← pow_orderOf_eq_one x |> fun h => (show x⁻¹ = x ^ (orderOf x - 1) from by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one])]⟩

include gen in
/-- **Every hold of record 193 is a run of crossings,** whatever settled form it starts from, once the movers together reach every exchange. -/
theorem every_hold_is_a_run_of_crossings (h : Hold N) : ∃ w : List (Name N m), ∀ x, Settled τ x → reads (run τ w x) = h.act (reads x) := by
  obtain ⟨w, hw⟩ := moves_run τ gen h.σ
  obtain ⟨w', hw'⟩ := knocks_run τ fun r => howMany (h.b r) (h.c r)
  refine ⟨w ++ w', fun x hx => ?_⟩
  rw [reads_run τ _ hx, runs_append, hw, hw', reads_out, a_hold_on_outputs]; rfl

omit gen in
theorem a_run_on_outputs (w : List (Name N m)) : ∃ (σ : Equiv.Perm (Fin N)) (e : Fin N → ℕ), ∀ p, runs τ w p = fun r => on^[e r] (p (σ r)) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨1, 0, fun p => rfl⟩
  | append_singleton w ℓ ih =>
    obtain ⟨σ, e, h⟩ := ih
    cases ℓ with
    | inl r₀ =>
      refine ⟨σ, fun r => if r = r₀ then e r + 1 else e r, fun p => ?_⟩
      rw [runs_append, h, show ∀ q, runs τ [.inl r₀] q = Function.update q r₀ (on (q r₀)) from fun q => rfl]
      funext r
      by_cases er : r = r₀
      · subst er; simp [Function.iterate_succ_apply']
      · simp [er]
    | inr j => exact ⟨σ * τ j, e ∘ τ j, fun p => by rw [runs_append, h]; rfl⟩

omit gen in
theorem knocks_go_round (k : ℕ) (p : Out) : on^[4 * k] p = p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply]; exact (congrArg _ (four_knocks p)).trans ih

omit gen in
/-- **Every run of crossings does what one hold of record 193 does:** the listed outputs rearranged, each turned over or not. -/
theorem every_run_of_crossings_is_a_hold (w : List (Name N m)) : ∃ h : Hold N, ∀ x, Settled τ x → reads (run τ w x) = h.act (reads x) := by
  obtain ⟨σ, e, h⟩ := a_run_on_outputs τ w
  have let2 : ∀ k : ℕ, ∃ b c : Bool, ∀ p, on^[k] p = on^[howMany b c] p := fun k => by
    have r : ∀ p, on^[k] p = on^[k % 4] p := fun p => by
      conv_lhs => rw [← Nat.mod_add_div k 4, Function.iterate_add_apply, knocks_go_round]
    have lt := Nat.mod_lt k (show 0 < 4 by decide)
    interval_cases hk : k % 4
    · exact ⟨false, false, r⟩
    · exact ⟨true, true, r⟩
    · exact ⟨false, true, r⟩
    · exact ⟨true, false, r⟩
  choose b c hbc using fun r => let2 (e r)
  refine ⟨⟨σ, b, c⟩, fun x hx => ?_⟩
  rw [reads_run τ _ hx, h, reads_out, a_hold_on_outputs]
  congr 1; funext r; exact hbc r _

omit gen in
theorem a_hold_keeps_the_table (h : Hold N) (o o' : Outs N) : alike (h.act o) (h.act o') = alike o o' := by
  let π : Fin N × Bool ≃ Fin N × Bool :=
    { toFun := fun q => (h.σ q.1, xor q.2 (h.b q.1)), invFun := fun q => (h.σ.symm q.1, xor q.2 (h.b (h.σ.symm q.1)))
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  refine Finset.card_equiv π fun q => ?_
  simp [π, Hold.act, mono]

include gen in
/-- **A step has its way back,** by crossings, and it brings back every mark. -/
theorem every_run_has_a_way_back (w : List (Name N m)) : ∃ w' : List (Name N m), ∀ x, Settled τ x → run τ w' (run τ w x) = x ∧ run τ w (run τ w' x) = x := by
  obtain ⟨σ, e, h⟩ := a_run_on_outputs τ w
  obtain ⟨v, hv⟩ := moves_run τ gen σ⁻¹
  obtain ⟨u, hu⟩ := knocks_run τ fun r => 3 * e (σ⁻¹ r)
  have back : ∀ p, runs τ (v ++ u) (runs τ w p) = p := fun p => by
    rw [runs_append, hv, hu, h]
    funext r
    show on^[3 * e (σ⁻¹ r)] (on^[e (σ⁻¹ r)] (p (σ (σ⁻¹ r)))) = p r
    rw [← Function.iterate_add_apply, show 3 * e (σ⁻¹ r) + e (σ⁻¹ r) = 4 * e (σ⁻¹ r) by omega, knocks_go_round]; simp
  have inj : Function.Injective (runs τ w) := Function.LeftInverse.injective back
  have forth : ∀ p, runs τ w (runs τ (v ++ u) p) = p := fun p => by
    obtain ⟨q, rfl⟩ := (Finite.injective_iff_surjective.1 inj) p
    rw [back]
  refine ⟨v ++ u, fun x hx => ?_⟩
  have rr : ∀ (a b : List (Name N m)), (∀ p, runs τ b (runs τ a p) = p) → run τ b (run τ a x) = x := fun a b hab => by
    rw [(settled_is_told_by_the_outputs τ x).1 hx, a_run_on_a_rest, a_run_on_a_rest]
    exact congrArg (rest τ) (hab _)
  exact ⟨rr _ _ back, rr _ _ forth⟩

include gen in
/-- **Record 193, as a theorem of this form.** Its words are: "A hold of a context rearranges the listed outputs of its held rings, each turned over or not. It respects the common
knock, keeps K1's table, keeps no record in any party of having been taken, has a reverse that is itself a hold, and is reached from doing nothing through holds." Here a hold is a
run of crossings of the form's lines. -/
theorem what_record_193_says_holds_of_crossings :
    -- it rearranges the listed outputs, each turned over or not; and every such rearrangement is had
    (∀ w : List (Name N m), ∃ h : Hold N, ∀ x, Settled τ x → reads (run τ w x) = h.act (reads x)) ∧
    (∀ h : Hold N, ∃ w : List (Name N m), ∀ x, Settled τ x → reads (run τ w x) = h.act (reads x)) ∧
    -- it respects the common knock
    (∀ (w : List (Name N m)) (x y : Form N m), Settled τ x → Settled τ y → reads y = cknock (reads x) → reads (run τ w y) = cknock (reads (run τ w x))) ∧
    -- it keeps K1's table
    (∀ (w : List (Name N m)) (x y : Form N m), Settled τ x → Settled τ y → alike (reads (run τ w x)) (reads (run τ w y)) = alike (reads x) (reads y)) ∧
    -- no mark of the form, the lines among them, keeps a record of its having been taken: it is settled again, every line is at rest, and the whole form is told by its outputs
    (∀ (w w' : List (Name N m)) (x x' : Form N m), Settled τ x → Settled τ x' → Settled τ (run τ w x) ∧
      (reads (run τ w x) = reads (run τ w' x') → run τ w x = run τ w' x')) ∧
    -- its reverse is a run of crossings too, and brings back every mark
    (∀ w : List (Name N m), ∃ w' : List (Name N m), ∀ x, Settled τ x → run τ w' (run τ w x) = x ∧ run τ w (run τ w' x) = x) ∧
    -- it is reached from doing nothing, one step after another
    (∀ x : Form N m, run τ [] x = x) ∧ ∀ (w : List (Name N m)) (ℓ : Name N m) (x : Form N m), run τ (w ++ [ℓ]) x = step τ ℓ (run τ w x) := by
  refine ⟨every_run_of_crossings_is_a_hold τ, every_hold_is_a_run_of_crossings τ gen, fun w x y hx hy e => ?_, fun w x y hx hy => ?_, fun w w' x x' hx hx' => ⟨a_run_leaves_it_settled τ w hx, fun e => ?_⟩,
    every_run_has_a_way_back τ gen, fun x => rfl, fun w ℓ x => run_append τ w [ℓ] x⟩
  · obtain ⟨h, hh⟩ := every_run_of_crossings_is_a_hold τ w
    rw [hh x hx, hh y hy, e]; exact APFSib.HeldRingWorld.holds_respect_the_common_knock h _
  · obtain ⟨h, hh⟩ := every_run_of_crossings_is_a_hold τ w
    rw [hh x hx, hh y hy]; exact a_hold_keeps_the_table h _ _
  · rw [reads_out, reads_out] at e
    exact no_mark_tells_which_run_was_taken τ w w' hx hx' (asOuts_inj e)

omit gen in
theorem two_movers_reach_every_exchange (g : ℕ) : Subgroup.closure (Set.range (twoMovers g)) = ⊤ := by
  have r : Set.range (twoMovers g) = {finRotate (g + 1), Equiv.swap 0 1} := by simp [twoMovers, Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
  rw [r]
  cases g with
  | zero => exact (Subgroup.eq_top_iff' _).2 fun σ => (show σ = 1 from Equiv.ext fun x => Fin.ext (by omega)) ▸ Subgroup.one_mem _
  | succ g =>
    have := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n := g)) (support_finRotate) 0
    simpa using this

open APFBuilder.AnyRule APFSib.K1Experiments APFSib.OnMarks

variable [ru : AfterARecord] (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

end APFSib.TheMoverDrawn
