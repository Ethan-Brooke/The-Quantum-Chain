/-
name: APFSEO_A_crossing_is_safe_exactly_when_it_wakes_the_ring_and_leaves_no_way_to_the_state_with_all_eight_gates_blank_so_shutting_out_that_one_state_gives_the_count_of_knocks
title: A crossing is safe exactly when it wakes the ring and leaves no way to the state with all eight gates blank, so shutting out that one state gives the count of knocks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When can the ring cross again?" (Closet apf-seo/time-causal-order-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. oscillates, longer, excludes: from all blank the ring can go round for ever.
 2. route, ordinary_loop, overlap_loop: every other crossing that wakes the ring has a way there.
 3. trap_criterion, equivalence, from_exclusion: so the histories are the same, and so is the count.
note: That the blank state is shut out is a premise. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheStateWithAllGatesBlankAndHistoriesThatShutItOut
import Theorems.Thm_APFSEO_One_wire_that_reads_that_signal_and_crosses_as_early_as_is_safe_takes_a_ring_half_a_turn_in_nine_uses_again_and_again_on_the_paid_service_with_no_new_charge
import Definitions.Def_APFSEO_AWireThatCrossesAsSoonAsTheSignalAllows

set_option autoImplicit false

namespace CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

theorem oscillates (a : Bool) :
    eightStep a dark ≠ dark ∧ eightStep a (eightStep a dark) = dark := by
  cases a <;> decide

theorem longer (x : St) (n : ℕ) (r : Path x n dark) (m : ℕ) :
    Path x (n+2*m) dark := by
  induction m with
  | zero => exact r
  | succ m ih =>
    obtain ⟨a,b⟩ := oscillates x.1
    have f : TurnsSome x.1 dark (eightStep x.1 dark) := ⟨a,fun _ => Or.inr rfl⟩
    have g : TurnsSome x.1 (eightStep x.1 dark) dark :=
      ⟨Ne.symm a,fun i => Or.inr (congrFun b.symm i)⟩
    rw [show n+2*(m+1) = n+2*m+1+1 by omega]
    exact append_one (append_one ih f) g

theorem excludes (x : St) (h : Settles x) : ¬ canLoop x := by
  obtain ⟨_,N,_,b⟩ := h
  rintro ⟨n,r⟩
  have q := (b _ _ (longer x n r (N+1))).1
  omega

theorem route (x : St) (l : List (List (Fin 8))) (h : checks x l = true) :
    canLoop x := by
  induction l generalizing x with
  | nil =>
    have e : x.2 = dark := of_decide_eq_true h
    exact ⟨0,by rw [← e]; exact nil x⟩
  | cons s l ih =>
    rw [checks] at h
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨n,r⟩ := ih _ b
    exact ⟨n+1,cons x (u := batch x.2 s) (by unfold TurnsSome;exact of_decide_eq_true a) r⟩

theorem ordinary_loop (z : St) (a : held z) (k : ℕ)
    (e : k = 1 ∨ k = 2 ∨ k = 3 ∧ z.1 = false) : canLoop (again z k) := by
  rcases e with rfl|rfl|⟨rfl,d⟩
  · rcases four z a with rfl|rfl|rfl|rfl
    · exact route _ [[0,2],[1,2,3],[1,2,3,5,6]] (by decide)
    · exact route _ [[0,1],[1,6],[4,6,7],[0,3,4,6,7]] (by decide)
    · exact route _ [[3,4],[2,3,5],[1,2,3,5,7]] (by decide)
    · exact route _ [[4,5],[5,7],[0,6,7],[0,2,4,6,7]] (by decide)
  · rcases four z a with rfl|rfl|rfl|rfl
    · exact route _ [[0],[1,2,3],[1,2,3,5,6]] (by decide)
    · exact route _ [[0,6],[1],[4,6,7],[0,3,4,6,7]] (by decide)
    · exact route _ [[4],[2,3,5],[1,2,3,5,7]] (by decide)
    · exact route _ [[4,7],[5],[0,6,7],[0,2,4,6,7]] (by decide)
  · rcases four z a with rfl|rfl|rfl|rfl
    · contradiction
    · exact route _ [[0],[1],[4,6,7],[0,3,4,6,7]] (by decide)
    · contradiction
    · exact route _ [[4],[5],[0,6,7],[0,2,4,6,7]] (by decide)

theorem overlap_loop (b : Bool) (i : Fin 9) (h : extra i) (hi : i ≠ 0) :
    canLoop (CompletionStudy.flip (true,node b i)) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact absurd rfl hi
  · cases b
    · exact route _ [[0,1,5],[1,6],[4,6,7],[0,3,4,6,7]] (by decide)
    · exact route _ [[1,4,5],[5,7],[0,6,7],[0,2,4,6,7]] (by decide)
  · cases b
    · exact route _ [[0,5,6],[1],[4,6,7],[0,3,4,6,7]] (by decide)
    · exact route _ [[1,4,7],[5],[0,6,7],[0,2,4,6,7]] (by decide)
  · cases b
    · exact route _ [[0,5],[1],[4,6,7],[0,3,4,6,7]] (by decide)
    · exact route _ [[1,4],[5],[0,6,7],[0,2,4,6,7]] (by decide)

/-- On this reachable domain, excluding just the all-blank trap
    suffices. No premise of confluence or general termination. -/
theorem trap_criterion {x z : St} (h : Follow true x z) :
    Settles (CompletionStudy.flip x) ↔
      ¬ held (CompletionStudy.flip x) ∧ ¬ canLoop (CompletionStudy.flip x) := by
  constructor
  · exact fun s => ⟨s.1,excludes _ s⟩
  · rintro ⟨a,b⟩
    cases h with
    | rest t => exact fresh _ t
    | @normal u k hu hk =>
      have pos : k ≠ 0 := by
        rintro rfl
        apply a
        change eightStep (!(!u.1)) u.2 = u.2
        rw [Bool.not_not]
        exact hu
      have e : ¬ (k = 1 ∨ k = 2 ∨ k = 3 ∧ u.1 = false) :=
        fun d => b (ordinary_loop u hu k d)
      apply (classify u hu k (by omega)).mpr
      cases d : u.1 <;> simp [d] at e ⊢ <;> omega
    | pendingStep c i e j => exact absurd (overlap_loop c i e (j rfl)) b

theorem equivalence (u x : St) (n : ℕ) (p : Bool) :
    Responsive u n p x ↔ History u n p x := by
  constructor
  · intro a
    induction a with
    | start h => exact History.start h
    | gate _ m ih => exact History.gate ih m
    | cross _ d e ih => exact History.cross ih ((trap_criterion (forecast ih)).mpr ⟨d,e⟩)
  · intro a
    induction a with
    | start h => exact Responsive.start h
    | gate _ m ih => exact Responsive.gate ih m
    | cross _ s ih => exact Responsive.cross ih s.1 (excludes _ s)

theorem from_exclusion {u x : St} {n : ℕ} {p : Bool} (h : Responsive u n p x) :
    (held x ∨ Settles x) ∧ (∃ v, EndsAt x v) ∧
    ∀ v, EndsAt x v → (x.1,v) = knock^[n] u :=
  arbitrary_crossings ((equivalence _ _ _ _).mp h)

end CausalOrder
