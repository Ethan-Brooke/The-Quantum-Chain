/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_the_occupants_moves_on_held_rings_own_steps_knocks_on_any_rings_and_exchanges_of_rings_all_respect_the_twin_so_along_any_run_of_them_families_of_one_number_stay_of_one_number
title: The occupant's moves on held rings (own steps, knocks on any rings, exchanges of rings) all respect the twin,
 so along any run of them families of one number stay of one number
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 22:04 ("Type and check"), to Sib's question of 21:56 whether to cover ring
 exchanges or type the row 540 tie; read as both. A direction, not a ruling. Used: the ninth file of this packet
 (carry, the own step, statement 6), the master's knock and the held ring knocked (APFOne, a held ring knocked is held
 and its two outputs turn a quarter), waysN, tallyN, numN and oppN (row 525).
status: PROVED (standard axioms at most). No definitions.
statement: in words.
 1. An exchange of rings (a renaming by a permutation), done to a context, carries its ways by the renaming.
 2. Knocking any set of rings of a held context carries its ways: each knocked ring's mark 3 reads its mark 7 turned
    over, and its mark 7 reads its mark 3.
 3. Both respect the twin.
 4. Own steps, knocks on any rings and exchanges of rings keep a context's rings held.
 5. Along any run of moves that each keep the rings held and act on held contexts' ways by a map that respects the
    twin, done to every member, families of held rings of one number stay of one number.
 6. So along every run of the occupant's moves (own steps with any sides, knocks on any rings, exchanges of rings,
    in any order) families of held rings of one number stay of one number.
note: What it shows. With the ninth file, every move of the occupant typed on held contexts respects the twin, and
 so D-OM holds along every run of them with no hold, no record premise and no table. Record 144's carrying steps of
 powers of i (Sib 427) are, read on numbers, composites of knocks on single rings and an exchange. A knock on a set
 of rings turns each knocked ring by its own side; it reads the side, which a way and its reverse share, and not
 which of the two a ring holds. Not shown: that every step of a family that keeps no record of its members is one of
 these moves or another that respects the twin (P1″ of Sib 434). No count change is claimed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_step_done_to_each_member_keeps_one_oriented_multiplicity_exactly_when_it_respects_the_twin_the_occupants_own_steps_do_even_called_and_reading_a_way_against_its_reverse_does_not

set_option autoImplicit false

namespace APFSib.MobiusOccupant.TwinRespectRuns

open APFOriented APFSib.MobiusOccupant APFSib.MobiusOccupant.OwnSteps APFSib.MobiusOccupant.TwinRespect
open APFPaper5.K1.SideAndRing APFOccupant.AnyRings

variable {n : ℕ}

/-- 1. **An exchange of rings** (renaming the rings by a permutation), done to a context, carries its ways by the
renaming, on any context. -/
theorem an_exchange_of_rings_carries_the_ways (σ : Equiv.Perm (Fin n)) (c : CtxN n) :
    waysN (c ∘ σ) = carry (fun v : WayN n => (σ.symm v.1, v.2)) (waysN c) := by
  funext v
  obtain ⟨k, a, b⟩ := v
  simp only [carry]
  rw [Finset.sum_eq_single ((σ k, a, b) : WayN n)]
  · simp [waysN]
  · rintro ⟨j, a', b'⟩ _ hne
    rw [if_neg]
    intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := heq
    apply hne
    rw [← h1, Equiv.apply_symm_apply, h2, h3]
  · simp

/-- 2. **Knocking any rings**, done to a context of held rings, carries its ways: each knocked ring's mark 3 reads
its mark 7 turned over and its mark 7 reads its mark 3. -/
theorem knocking_any_rings_carries_a_held_contexts_ways (S : Fin n → Bool) (c : CtxN n) (hc : ∀ k, held (c k)) :
    waysN (fun k => if S k then knock (c k) else c k) =
      carry (fun v : WayN n => if S v.1 then (v.1, !v.2.2, v.2.1) else v) (waysN c) := by
  funext v
  obtain ⟨k, p, q⟩ := v
  simp only [carry]
  rw [Finset.sum_eq_single ((k, (c k).2 3, (c k).2 7) : WayN n)]
  · obtain ⟨_, e3, e7⟩ :=
      APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter (c k) (hc k)
    by_cases hk : S k = true
    · simp [waysN, hk, e3, e7]
    · simp [waysN, hk]
  · rintro ⟨j, a, b⟩ _ hne
    simp only [waysN]
    by_cases hw : (c j).2 3 = a ∧ (c j).2 7 = b
    · have hj : j ≠ k := by
        intro hjk; subst hjk; exact hne (by rw [hw.1, hw.2])
      rw [if_neg]
      intro heq
      apply hj
      by_cases hs : S j = true
      · simp only [hs, if_true, Prod.mk.injEq] at heq; exact heq.1
      · simp only [hs, Bool.false_eq_true, if_false, Prod.mk.injEq] at heq; exact heq.1
    · simp [hw]
  · simp

/-- 3. Exchanges of rings and knocks on any rings respect the twin. -/
theorem exchanges_and_knocks_respect_the_twin (σ : Equiv.Perm (Fin n)) (S : Fin n → Bool) (v : WayN n) :
    (fun w : WayN n => (σ.symm w.1, w.2)) (oppN v) = oppN ((fun w : WayN n => (σ.symm w.1, w.2)) v) ∧
      (fun w : WayN n => if S w.1 then (w.1, !w.2.2, w.2.1) else w) (oppN v) =
        oppN ((fun w : WayN n => if S w.1 then (w.1, !w.2.2, w.2.1) else w) v) := by
  obtain ⟨k, p, q⟩ := v
  refine ⟨rfl, ?_⟩
  cases hk : S k <;> simp [oppN, hk]

/-- 4. The occupant's moves keep a context's rings held: own steps, knocks on any rings and exchanges of rings. -/
theorem the_moves_keep_the_rings_held (ins S : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (c : CtxN n)
    (hc : ∀ k, held (c k)) :
    (∀ k, held (ownStepCtx ins c k)) ∧ (∀ k, held ((fun k => if S k then knock (c k) else c k) k)) ∧
      ∀ k, held ((c ∘ σ) k) := by
  refine ⟨fun k => the_own_step_keeps_a_ring_held (c k) (hc k) (ins k), fun k => ?_, fun k => hc (σ k)⟩
  by_cases hk : S k = true
  · simp only [hk, if_true]
    exact (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter (c k) (hc k)).1
  · simp only [hk, Bool.false_eq_true, if_false]; exact hc k

/-- A run of moves that keep the rings held keeps them held. -/
theorem a_run_of_moves_that_keep_the_rings_held_keeps_them_held {M : Type*} (act : M → CtxN n → CtxN n)
    (hheld : ∀ m c, (∀ k, held (c k)) → ∀ k, held (act m c k)) (run : List M) (c : CtxN n)
    (hc : ∀ k, held (c k)) : ∀ k, held (run.foldr act c k) := by
  induction run with
  | nil => exact hc
  | cons m run ih => exact hheld m _ ih

/-- 5. **Along any run of moves that respect the twin, families of one number stay of one number.** Each move is
done to every member, keeps the rings held, and acts on held contexts' ways by a map that respects the twin. -/
theorem along_a_run_of_moves_that_respect_the_twin_families_of_one_number_stay_of_one_number {M : Type*}
    (act : M → CtxN n → CtxN n) (wmap : M → WayN n → WayN n)
    (hheld : ∀ m c, (∀ k, held (c k)) → ∀ k, held (act m c k))
    (hcarry : ∀ m c, (∀ k, held (c k)) → waysN (act m c) = carry (wmap m) (waysN c))
    (htwin : ∀ m v, wmap m (oppN v) = oppN (wmap m v)) (run : List M) (F F' : FamilyN n)
    (hF : ∀ c ∈ F, ∀ k, held (c k)) (hF' : ∀ c ∈ F', ∀ k, held (c k))
    (h : numN (tallyN F) = numN (tallyN F')) :
    numN (tallyN (F.map fun c => run.foldr act c)) = numN (tallyN (F'.map fun c => run.foldr act c)) := by
  induction run with
  | nil => simpa using h
  | cons m run ih =>
    have e : ∀ G : FamilyN n, (G.map fun c => (m :: run).foldr act c) =
        (G.map fun c => run.foldr act c).map (act m) := fun G => by
      rw [List.map_map]; rfl
    rw [e F, e F']
    have hG : ∀ G : FamilyN n, (∀ c ∈ G, ∀ k, held (c k)) →
        ∀ c ∈ G.map (fun c => run.foldr act c), waysN (act m c) = carry (wmap m) (waysN c) := by
      intro G hG c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      exact hcarry m _ (a_run_of_moves_that_keep_the_rings_held_keeps_them_held act hheld run c0 (hG c0 hc0))
    exact (a_step_that_respects_the_twin_keeps_families_of_one_number_of_one_number (act m) (wmap m) (htwin m)
      _ _ (hG F hF) (hG F' hF')).2 ih

/-- 6. **The occupant's moves.** Own steps with any sides, knocks on any rings and exchanges of rings, in any order:
along every run of them, families of held rings of one number stay of one number. -/
theorem along_every_run_of_the_occupants_moves_families_of_held_rings_of_one_number_stay_of_one_number
    (run : List ((Fin n → Bool) ⊕ (Fin n → Bool) ⊕ Equiv.Perm (Fin n))) (F F' : FamilyN n)
    (hF : ∀ c ∈ F, ∀ k, held (c k)) (hF' : ∀ c ∈ F', ∀ k, held (c k))
    (h : numN (tallyN F) = numN (tallyN F')) :
    numN (tallyN (F.map fun c => run.foldr
        (Sum.elim (fun (ins : Fin n → Bool) (c : CtxN n) => ownStepCtx ins c)
          (Sum.elim (fun (S : Fin n → Bool) (c : CtxN n) (k : Fin n) => if S k then knock (c k) else c k)
            (fun (σ : Equiv.Perm (Fin n)) (c : CtxN n) => c ∘ σ))) c)) =
      numN (tallyN (F'.map fun c => run.foldr
        (Sum.elim (fun (ins : Fin n → Bool) (c : CtxN n) => ownStepCtx ins c)
          (Sum.elim (fun (S : Fin n → Bool) (c : CtxN n) (k : Fin n) => if S k then knock (c k) else c k)
            (fun (σ : Equiv.Perm (Fin n)) (c : CtxN n) => c ∘ σ))) c)) := by
  refine along_a_run_of_moves_that_respect_the_twin_families_of_one_number_stay_of_one_number _
    (Sum.elim (fun (ins : Fin n → Bool) => ownStepWay ins)
      (Sum.elim (fun (S : Fin n → Bool) (w : WayN n) => if S w.1 then (w.1, !w.2.2, w.2.1) else w)
        (fun (σ : Equiv.Perm (Fin n)) (w : WayN n) => (σ.symm w.1, w.2))))
    ?_ ?_ ?_ run F F' hF hF' h
  · rintro (ins | S | σ) c hc
    · exact (the_moves_keep_the_rings_held ins (fun _ => false) 1 c hc).1
    · exact (the_moves_keep_the_rings_held (fun _ => false) S 1 c hc).2.1
    · exact (the_moves_keep_the_rings_held (fun _ => false) (fun _ => false) σ c hc).2.2
  · rintro (ins | S | σ) c hc
    · exact the_own_step_carries_a_held_contexts_ways ins c hc
    · exact knocking_any_rings_carries_a_held_contexts_ways S c hc
    · exact an_exchange_of_rings_carries_the_ways σ c
  · rintro (ins | S | σ) v
    · exact the_own_step_respects_the_twin ins v
    · exact (exchanges_and_knocks_respect_the_twin 1 S v).2
    · exact (exchanges_and_knocks_respect_the_twin σ (fun _ => false) v).1

end APFSib.MobiusOccupant.TwinRespectRuns
