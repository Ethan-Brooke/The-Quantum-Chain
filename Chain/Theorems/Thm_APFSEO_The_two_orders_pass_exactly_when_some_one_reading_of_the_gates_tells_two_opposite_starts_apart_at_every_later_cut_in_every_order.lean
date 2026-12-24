/-
name: APFSEO_The_two_orders_pass_exactly_when_some_one_reading_of_the_gates_tells_two_opposite_starts_apart_at_every_later_cut_in_every_order
title: The two orders pass exactly when some one reading of the gates tells two opposite starts apart at every later cut in every order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. mirror, mask_path, common_end: runs of the one start and of the other.
 2. separated, apart_passes, one_read, two_suffice: so two fixed tests settle it for all delays.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoOppositeStartsThatNoTwoRunsBringTogether
import Theorems.Thm_APFSEO_Two_fixed_orders_of_refreshing_tell_whether_a_crossing_is_safe_for_it_is_so_exactly_when_two_starts_half_a_turn_apart_are_still_apart_after_either_order
import Definitions.Def_APFSEO_TwoFixedListsOfGatesToRefresh

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

theorem mirror {x : St} {k : ℕ} {v : Gates} (a : Path x k v) :
    Path (twin x) k (swapG v) := by
  obtain ⟨r,s,m,rfl⟩ := a
  exact ⟨fun j => swapG (r j),congrArg swapG s,fun i h => twin_move (m i h),rfl⟩

theorem mask_path (x : St) (l : List (Fin 8 → Bool)) :
    ∃ n, Path x n (applyList l x).2 := by
  induction l generalizing x with
  | nil => exact ⟨0,CausalOrder.nil x⟩
  | cons q l ih =>
    obtain ⟨n,b⟩ := ih (update q x)
    change ∃ n, Path x n (applyList l (update q x)).2
    by_cases h : (update q x).2 = x.2
    · have e : update q x = x := Prod.ext rfl h
      rw [e] at b ⊢
      exact ⟨n,b⟩
    · refine ⟨n+1,CausalOrder.cons x (u := (update q x).2) ⟨h,?_⟩ b⟩
      intro i
      change (if q i then eightStep x.1 x.2 i else x.2 i) = _ ∨
        (if q i then eightStep x.1 x.2 i else x.2 i) = _
      cases q i
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- A common cut can be extended together to a common settled state if
    the first response is bounded. -/
theorem common_end {x : St} (t : Settles x) {n j : ℕ} {y : Gates}
    (a : Path x n y) (b : Path (twin x) j y) :
    ∃ v, EndsAt x v ∧ EndsAt (twin x) v := by
  obtain ⟨_,N,_,h⟩ := t
  by_contra! no
  have repeatable (k : ℕ) : ∃ u, Path x (n+k) u ∧ Path (twin x) (j+k) u := by
    induction k with
    | zero => exact ⟨_,a,b⟩
    | succ k ih =>
      obtain ⟨v,r,s⟩ := ih
      have d : eightStep x.1 v ≠ v := fun e => no v ⟨e,_,r⟩ ⟨e,_,s⟩
      have m : TurnsSome x.1 v (eightStep x.1 v) := ⟨d, fun _ => Or.inr rfl⟩
      exact ⟨_,append_one r m,append_one s m⟩
  obtain ⟨_,r,_⟩ := repeatable (N+1)
  have le := (h _ _ r).1
  omega

theorem separated {x : St} (s : Settles x) : apart x := by
  intro n j v a b
  obtain ⟨y,r,e⟩ := common_end s a b
  obtain ⟨k,t⟩ := e.2
  have m : Path x k (swapG y) := by
    have d := mirror t
    rw [twin_twice] at d
    exact d
  have p : EndsAt x (swapG y) := ⟨(gate_symmetry _ _).trans (congrArg swapG r.1),k,m⟩
  exact (opposite (x.1,y) r.1).2.1 (Prod.ext rfl (agree s p r))

theorem apart_passes {x : St} (p : apart x) : passes x := by
  intro b e
  obtain ⟨i,r⟩ := mask_path x (probe b)
  obtain ⟨j,s⟩ := mask_path (twin x) (probe b)
  rw [e] at r
  exact p i j _ r s

theorem one_read (x : St) : recoverable x ↔ apart x := by
  constructor
  · rintro ⟨f,t,e⟩ i j v r s
    exact (by decide : true ≠ false) ((t i v r).symm.trans (e j v s))
  · intro a
    classical
    refine ⟨fun v => decide (∃ k, Path x k v),fun n v r => decide_eq_true ⟨n,r⟩,?_⟩
    intro j v s
    exact decide_eq_false fun ⟨i,r⟩ => a i j v r s

theorem two_suffice {x z : St} (h : Follow true x z)
    (m : ¬ held (CompletionStudy.flip x)) :
    passes (CompletionStudy.flip x) ↔ recoverable (CompletionStudy.flip x) := by
  rw [one_read]
  exact ⟨fun p => separated ((two_probes h).mpr ⟨m,p⟩),apart_passes⟩

end PhaseRetention
