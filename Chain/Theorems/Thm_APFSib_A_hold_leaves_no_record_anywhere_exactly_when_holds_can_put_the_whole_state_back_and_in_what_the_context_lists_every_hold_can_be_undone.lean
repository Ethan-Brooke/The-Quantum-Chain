/-
name: APFSib_A_hold_leaves_no_record_anywhere_exactly_when_holds_can_put_the_whole_state_back_and_in_what_the_context_lists_every_hold_can_be_undone
title: A hold leaves no record anywhere exactly when holds can put the whole state back and in what the context lists every hold can be undone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The states may take in every other party. A record is what stays: once it is so, no hold undoes it. No party can tell which run was taken, past what the list tells, exactly when the list leaves out nothing that the holds change.
 Proved here: run_app, app_hold, nil_hold, no_record_exactly_when_it_can_be_undone, no_record_in_what_is_listed, no_party_can_tell_exactly_when_nothing_is_left_out, with_nothing_left_out_no_hold_keeps_a_record, it_tells_the_rest_nothing_of_ours, spread_out, size_kept, ways_add_exactly_when_the_party_reads_the_same, a_party_that_stands_aside_is_a_second_piece, what_record_193_says_of_a_hold, flag_run, flag_hold, a_mark_set_beside_is_a_record, a_counter_beside_tells_and_does_not_stay, the_drawn_form_leaves_nothing_out.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatStaysThroughEveryHoldAndAContextWhoseListLeavesNothingOut
import Theorems.Thm_APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
import Theorems.Thm_APFSib_In_any_context_that_is_one_piece_and_reached_its_two_members_compose_as_the_tree_has_it_with_the_holds_of_the_context_alone
import Theorems.Thm_APFSib_The_drawn_form_with_two_movers_is_one_piece_and_reached_at_every_size_and_with_no_mover_it_is_not_one_piece_from_two_rings_up
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds
import Definitions.Def_APFSib_TheFormDrawnInMarksAsAContext

set_option autoImplicit false

namespace APFSib.NoRecord

open APFSib.EveryContext APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix

variable {n : ℕ} (F : Context n)

theorem run_app (u v : List F.Step) (x : F.X) : F.run (u ++ v) x = F.run v (F.run u x) := List.foldl_append ..

theorem app_hold {u v : List F.Step} (hu : IsHold F (F.run u)) (hv : IsHold F (F.run v)) : IsHold F (F.run (u ++ v)) := by
  have r : F.run (u ++ v) = F.run v ∘ F.run u := funext fun x => run_app F u v x
  exact r ▸ holds_after_holds F hu hv

theorem nil_hold : IsHold F (F.run []) := ⟨fun P P' => by rw [show F.run [] = id from rfl, List.map_id, List.map_id], fun _ _ e => e⟩

/-- **1. No record anywhere is the same as being undone everywhere.** Nothing is supposed of the context. -/
theorem no_record_exactly_when_it_can_be_undone (u : List F.Step) :
    KeepsNoRecordAnywhere F u ↔ ∀ x, ∃ v, IsHold F (F.run v) ∧ F.run v (F.run u x) = x := by
  constructor
  · intro h x
    exact h (fun y => ∃ v, IsHold F (F.run v) ∧ F.run v (F.run u x) = y)
      (fun w hw y ⟨v, hv, e⟩ => ⟨v ++ w, app_hold F hv hw, by rw [run_app, e]⟩) x ⟨[], nil_hold F, rfl⟩
  · intro h q hq x hx
    obtain ⟨v, hv, e⟩ := h x
    exact e ▸ hq v hv _ hx

/-- **2. In what the context lists no hold leaves a record,** in any context at all. -/
theorem no_record_in_what_is_listed (u : List F.Step) (hu : IsHold F (F.run u)) (g : Outs n → Prop) (stays : Stays F fun x => g (F.reads x)) (x : F.X)
    (after : g (F.reads (F.run u x))) : g (F.reads x) := by
  obtain ⟨v, hv, e⟩ := every_hold_has_a_way_back F u hu
  exact e x ▸ stays v hv _ after

/-- **3. The two are the same.** -/
theorem no_party_can_tell_exactly_when_nothing_is_left_out : NoPartyCanTell F ↔ NothingLeftOut F := by
  constructor
  · intro h u hu x e
    exact (h (fun y => y = x) u [] hu (nil_hold F) x e).2 rfl
  · intro h q u v hu hv x e
    obtain ⟨v', hv', b⟩ := every_hold_has_a_way_back F v hv
    obtain ⟨v'', hv'', b'⟩ := every_hold_has_a_way_back F v' hv'
    obtain ⟨H, hH⟩ := every_hold_rearranges_the_outputs F hv'
    have same : F.run v' (F.run u x) = F.run v' (F.run v x) := by
      rw [← run_app, ← run_app, h _ (app_hold F hu hv') x (by rw [run_app, hH, e, ← hH, b]), h _ (app_hold F hv hv') x (by rw [run_app, b])]
    have back : ∀ y, F.run v'' (F.run v' y) = y := fun y => by rw [← run_app]; exact h _ (app_hold F hv' hv'') y (by rw [run_app, b'])
    rw [← back (F.run u x), same, back]

/-- **So with nothing left out no hold keeps a record anywhere.** -/
theorem with_nothing_left_out_no_hold_keeps_a_record (h : NothingLeftOut F) (u : List F.Step) (hu : IsHold F (F.run u)) : KeepsNoRecordAnywhere F u :=
  (no_record_exactly_when_it_can_be_undone F u).2 fun x => by
    obtain ⟨v, hv, e⟩ := every_hold_has_a_way_back F u hu
    exact ⟨v, hv, by rw [← run_app]; exact h _ (app_hold F hu hv) x (by rw [run_app, e])⟩

/-- **A hold that leaves our rings to themselves tells the rest nothing of what ours read.** Let `S` be our rings, and let what ours read after go by what ours read before. Then what
the rest read after goes by what the rest read before. -/
theorem it_tells_the_rest_nothing_of_ours (H : Hold n) (S : Fin n → Prop) (ours : ∀ o o' : Outs n, (∀ r b, S r → o (r, b) = o' (r, b)) → ∀ r b, S r → H.act o (r, b) = H.act o' (r, b))
    (o o' : Outs n) (same : ∀ r b, ¬ S r → o (r, b) = o' (r, b)) (r : Fin n) (b : Bool) (hr : ¬ S r) : H.act o (r, b) = H.act o' (r, b) := by
  have from_ : ∀ r, S r → S (H.σ r) := fun r hr => by
    by_contra no
    have := ours (fun _ => true) (fun q => decide (q.1 ≠ H.σ r)) (fun r' b hr' => by
      have : r' ≠ H.σ r := fun e => no (e ▸ hr')
      simp [this]) r true hr
    simp only [Hold.act, mono] at this
    cases H.b r <;> cases H.c r <;> simp at this
  have back : ∀ r, S (H.σ r) → S r := fun r hr => by
    have it : ∀ k : ℕ, S ((H.σ ^ k) (H.σ r)) := fun k => by
      induction k with
      | zero => exact hr
      | succ k ih => rw [pow_succ']; exact from_ _ ih
    obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite H.σ)
    have := it (k - 1)
    rwa [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hk, e] at this
  have hs : ¬ S (H.σ r) := fun h => hr (back r h)
  simp only [Hold.act, mono, same _ _ hs]

theorem spread_out {ι : Type*} [Fintype ι] (a : ι → ℝ) : ∑ i, ∑ j, (a i - a j) ^ 2 = 2 * Fintype.card ι * ∑ i, a i ^ 2 - 2 * (∑ i, a i) ^ 2 := by
  have : ∀ i j, (a i - a j) ^ 2 = a i ^ 2 + a j ^ 2 - 2 * (a i * a j) := fun i j => by ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem size_kept {m : ℕ} (w : List (RMove m)) (φ : Fin m → ℂ) : star (ract w *ᵥ φ) ⬝ᵥ (ract w *ᵥ φ) = star φ ⬝ᵥ φ := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, APFSib.K2Readout.ract_unitary, vecMul_one]

/-- **4. Ways add exactly when the party reads the same.** Merge any runs of ours, each taken together with a run of the party's. Read ours alone. It is what it would be with no party
there, for all runs of ours and all states of ours, exactly when the party reads the same whichever was taken. -/
theorem ways_add_exactly_when_the_party_reads_the_same (hn : 0 < n) {ι : Type*} [Fintype ι] {m : ℕ} (k : ι → List (RMove m)) (φ : Fin m → ℂ) :
    (∀ (w : ι → List (RMove n)) (ψ : Fin n → ℂ), alone (fun i => ract (w i) *ᵥ ψ) (fun i => ract (k i) *ᵥ φ) =
      (star φ ⬝ᵥ φ) • vecMulVec (∑ i, ract (w i) *ᵥ ψ) (star (∑ i, ract (w i) *ᵥ ψ))) ↔ ∀ i j, ract (k i) *ᵥ φ = ract (k j) *ᵥ φ := by
  constructor
  · intro h
    set p := fun i => ract (k i) *ᵥ φ with hp
    have e := congrFun (congrFun (h (fun _ => []) (Pi.single ⟨0, hn⟩ 1)) ⟨0, hn⟩) ⟨0, hn⟩
    simp only [alone, ract, one_mulVec, Pi.single_eq_same, one_mul, Finset.sum_const, Finset.card_univ, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      nsmul_eq_mul, smul_eq_mul] at e
    have sz : ∀ i, ∑ r, ((p i r).re ^ 2 + (p i r).im ^ 2) = ∑ r, ((φ r).re ^ 2 + (φ r).im ^ 2) := fun i => by
      have := congrArg Complex.re (size_kept (k i) φ)
      simpa [dotProduct, Complex.mul_re, ← sq] using this
    have tot : ∑ r, ((∑ i, (p i r).re) ^ 2 + (∑ i, (p i r).im) ^ 2) = (Fintype.card ι : ℝ) ^ 2 * ∑ r, ((φ r).re ^ 2 + (φ r).im ^ 2) := by
      have := congrArg Complex.re e
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.im_sum,
        Complex.mul_im] at this
      ring_nf at this ⊢
      simpa [mul_comm] using this
    have zero : ∑ r, ∑ i, ∑ j, (((p i r).re - (p j r).re) ^ 2 + ((p i r).im - (p j r).im) ^ 2) = 0 := by
      simp only [Finset.sum_add_distrib, spread_out]
      have s : ∑ r, ∑ i, (p i r).re ^ 2 + ∑ r, ∑ i, (p i r).im ^ 2 = Fintype.card ι * ∑ r, ((φ r).re ^ 2 + (φ r).im ^ 2) := by
        rw [← Finset.sum_add_distrib]
        simp only [← Finset.sum_add_distrib]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => sz i]; simp
      rw [Finset.sum_add_distrib] at tot
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination 2 * (Fintype.card ι : ℝ) * s - 2 * tot
    intro i j
    funext r
    have nn : ∀ r i j, 0 ≤ ((p i r).re - (p j r).re) ^ 2 + ((p i r).im - (p j r).im) ^ 2 := fun _ _ _ => by positivity
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn r i j).1 zero r (Finset.mem_univ _)
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn r i j).1 z i (Finset.mem_univ _)
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn r i j).1 z j (Finset.mem_univ _)
    apply Complex.ext <;> nlinarith [sq_nonneg ((p i r).re - (p j r).re), sq_nonneg ((p i r).im - (p j r).im)]
  · intro h w ψ
    ext a b
    rcases isEmpty_or_nonempty ι with e | ⟨⟨i₀⟩⟩
    · simp [alone]
    · have : ∀ i, ract (k i) *ᵥ φ = ract (k i₀) *ᵥ φ := fun i => h i i₀
      simp only [alone, this, ← Finset.sum_mul, star_mul', Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Finset.sum_apply, smul_eq_mul]
      rw [← size_kept (k i₀) φ, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by simp only [Pi.star_apply]; ring

/-- **5. A party that stands aside is a second piece.** If some rings of the list are never mixed with the rest by any hold, the context is not one piece. -/
theorem a_party_that_stands_aside_is_a_second_piece (A : Set (List (RMove n))) (S : Fin n → Prop) [DecidablePred S] (i j : Fin n) (hi : S i) (hj : ¬ S j)
    (aside : ∀ w ∈ A, ∀ a b, ract w a b ≠ 0 → (S a ↔ S b)) : ¬ OnePiece A := fun op => by
  obtain ⟨c, hc⟩ := op (diagonal fun a => if S a then 1 else 0) fun w hw => by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases z : ract w a b = 0
    · simp [z]
    · have := aside w hw a b z
      by_cases s : S a <;> simp [s, ← this]
  have a := congrFun (congrFun hc i) i
  have b := congrFun (congrFun hc j) j
  simp [hi, hj] at a b
  exact absurd (a.trans b.symm) one_ne_zero

/-- **Every clause of record 193, on every context that leaves nothing out.** Its words: "A hold of a context rearranges the listed outputs of its held rings, each turned over or not.
It respects the common knock, keeps K1's table, keeps no record in any party of having been taken, has a reverse that is itself a hold, and is reached from doing nothing through
holds." Only the clause on records, and a reverse that brings back everything present, use that nothing is left out. -/
theorem what_record_193_says_of_a_hold (h : NothingLeftOut F) (u : List F.Step) (hu : IsHold F (F.run u)) :
    -- it rearranges the listed outputs, each turned over or not
    (∃ H : Hold n, ∀ x, F.reads (F.run u x) = H.act (F.reads x)) ∧
    -- it respects the common knock
    (∀ x y, F.reads y = cknock (F.reads x) → F.reads (F.run u y) = cknock (F.reads (F.run u x))) ∧
    -- it keeps K1's table
    (∀ x y, TheMoverDrawn.alike (F.reads (F.run u x)) (F.reads (F.run u y)) = TheMoverDrawn.alike (F.reads x) (F.reads y)) ∧
    -- it keeps no record in any party: none that stays, and none that tells which was taken
    (KeepsNoRecordAnywhere F u ∧ ∀ (q : F.X → Prop) (v : List F.Step), IsHold F (F.run v) → ∀ x, F.reads (F.run u x) = F.reads (F.run v x) → (q (F.run u x) ↔ q (F.run v x))) ∧
    -- it has a reverse that is itself a hold, and brings back everything present
    (∃ v, IsHold F (F.run v) ∧ ∀ x, F.run v (F.run u x) = x) ∧
    -- it is reached from doing nothing, which is a hold
    (IsHold F (F.run []) ∧ ∀ x, F.run u x = F.run u (F.run [] x)) := by
  obtain ⟨H, hH⟩ := every_hold_rearranges_the_outputs F hu
  obtain ⟨v, hv, e⟩ := every_hold_has_a_way_back F u hu
  exact ⟨⟨H, hH⟩, hu.knock, fun x y => by rw [hH, hH]; exact APFSib.TheMoverDrawn.a_hold_keeps_the_table H _ _, ⟨with_nothing_left_out_no_hold_keeps_a_record F h u hu, fun q v hv x e =>
    (no_party_can_tell_exactly_when_nothing_is_left_out F).2 h q u v hu hv x e⟩, ⟨v, hv, fun x => by rw [← run_app]; exact h _ (app_hold F hu hv) x (by rw [run_app, e])⟩,
    nil_hold F, fun x => rfl⟩

theorem flag_run (f : Bool → Bool) (u : List Unit) (x : Outs n × Bool) : (withAFlag n f).run u x = (x.1, f^[u.length] x.2) := by
  induction u generalizing x with
  | nil => rfl
  | cons s u ih => exact (ih (x.1, f x.2)).trans (by rw [List.length_cons, Function.iterate_succ_apply])

theorem flag_hold (f : Bool → Bool) (u : List Unit) : IsHold (withAFlag n f) ((withAFlag n f).run u) := by
  have r : ∀ x, (withAFlag n f).reads ((withAFlag n f).run u x) = (withAFlag n f).reads x := fun x => (congrArg Prod.fst (flag_run f u x) : _)
  have m : ∀ P : List (withAFlag n f).X, ((P.map ((withAFlag n f).run u)).map (withAFlag n f).reads) = P.map (withAFlag n f).reads := fun P => by
    rw [List.map_map]; exact List.map_congr_left fun x _ => r x
  exact ⟨fun P P' => by unfold Alike; rw [m, m], fun x y e => by rw [r, r, e]⟩

/-- **A mark set beside the context is a record,** though the list never shows it. The clause does not come from what a hold is alone. -/
theorem a_mark_set_beside_is_a_record : ¬ KeepsNoRecordAnywhere (withAFlag n fun _ => true) [()] := fun h => by
  have := h (fun x => x.2 = true) (fun v _ x hx => (congrArg Prod.snd (flag_run (fun _ => true) v x)).trans (by
    cases v with
    | nil => exact hx
    | cons s v => exact Function.iterate_succ_apply' (fun _ => true) v.length x.2)) (fun _ => true, false) rfl
  exact Bool.false_ne_true this

/-- **A counter beside the context keeps nothing that stays, and still tells.** So the two senses differ, and it is the second that the merging of ways needs. -/
theorem a_counter_beside_tells_and_does_not_stay : KeepsNoRecordAnywhere (withAFlag n not) [()] ∧ ¬ NoPartyCanTell (withAFlag n not) := by
  constructor
  · refine (no_record_exactly_when_it_can_be_undone _ _).2 fun x => ⟨[()], flag_hold _ _, Prod.ext rfl (Bool.not_not x.2)⟩
  · intro h
    have := h (fun x => x.2 = true) [()] [] (flag_hold _ _) (flag_hold _ _) (fun _ => true, false) rfl
    exact Bool.false_ne_true (this.1 rfl)

/-- **The drawn form with movers leaves nothing out.** -/
theorem the_drawn_form_leaves_nothing_out {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) : NothingLeftOut (drawn τ) := fun u _ x e => by
  have e' : TheMoverDrawn.reads (TheMoverDrawn.run τ u x.1) = TheMoverDrawn.reads (TheMoverDrawn.run τ [] x.1) := (drawn_reads τ u x).symm.trans e
  rw [TheMoverDrawn.reads_out, TheMoverDrawn.reads_out] at e'
  exact Subtype.ext ((drawn_run τ u x).trans (TheMoverDrawn.no_mark_tells_which_run_was_taken τ u [] x.2 x.2 (TheMoverDrawn.asOuts_inj e')))

end APFSib.NoRecord
