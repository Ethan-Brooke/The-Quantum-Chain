/-
name: APFSEO_If_two_held_distinctions_that_re_enter_and_start_opposed_can_still_be_told_after_each_of_the_two_orders_then_the_crossing_passes
title: If two held distinctions that re-enter and start opposed can still be told after each of the two orders, then the crossing passes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What has to survive a turn?" (Closet apf-seo/time-retaining-phase-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. bit_step, keep_opposite, parity: two such distinctions stay opposed.
 2. retained, held_bridge, inverse_bridge: with a way to read them after each order, the crossing passes.
 3. all_delays: and then they can be told for all delays.
note: That they can be read after each order is a premise. It carries the weight, and the held sentence does not say it. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ReadingAPairOfDistinctionsAfterEachOfTheTwoOrders
import Theorems.Thm_APFSEO_If_a_crossing_is_allowed_only_when_it_wakes_a_gate_at_the_input_and_passes_the_two_orders_every_history_left_alone_settles_to_its_count_of_knocks
import Theorems.Thm_APFSEO_The_two_orders_pass_exactly_when_some_one_reading_of_the_gates_tells_two_opposite_starts_apart_at_every_later_cut_in_every_order
import Definitions.Def_APFSEO_ACrossingThatWakesAnInputGateAndPassesTheTwoOrders
import Definitions.Def_APFSEO_TwoOppositeStartsThatNoTwoRunsBringTogether

set_option autoImplicit false

namespace PhaseRetention

open CausalOrder

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open CompletionStudy

open APFSib.E4AsWritten

open APFSib.Basement (HeldOnD ReEnters)

theorem bit_step {f : ℕ → Bool} (h : ReEnters f) (i : ℕ) : f (i+1) = !f i := by
  rw [h i]
  cases f i <;> rfl

theorem keep_opposite {f g : ℕ → Bool} (a : ReEnters f) (b : ReEnters g)
    (d : f 0 ≠ g 0) (i : ℕ) : f i ≠ g i := by
  induction i with
  | zero => exact d
  | succ i ih =>
    rw [bit_step a i,bit_step b i]
    exact fun e => ih (by simpa only [Bool.not_not] using congrArg Bool.not e)

theorem parity {f : ℕ → Bool} (a : ReEnters f) (i j : ℕ) (h : i % 2 = j % 2) :
    f i = f j := by
  have p (n : ℕ) : f n = f (n % 2) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases b : n < 2
      · rw [Nat.mod_eq_of_lt b]
      · obtain ⟨k,rfl⟩ : ∃ k, n = k+1+1 := ⟨n-2,by omega⟩
        rw [bit_step a,bit_step a,Bool.not_not,ih k (by omega)]
        congr 1
        omega
  exact (p i).trans ((congrArg f h).trans (p j).symm)

theorem retained {y : St} {f g : ℕ → Bool} (a : ReEnters f) (b : ReEnters g)
    (d : f 0 ≠ g 0) (e : carries y f g) : passes y := by
  intro i eq
  obtain ⟨n,r,s,t⟩ := e i
  exact keep_opposite a b d (n+1) (s.symm.trans ((congrArg r eq).trans t))

/-- A sufficient bridge from the existing held predicate. The hypothesis
    carries has its own physical burden. The two original realizations can
    be on any state space with any set of records. -/
theorem held_bridge {X D R : Type*} {read : D → X → Bool} {allows : R → X → Prop}
    {K : Finset R} {step : X → X} {d : D} {a b : X} {u x : St} {n : ℕ}
    (h : Motion u n x) (w : uptake x)
    (ha : HeldOnD read allows K step d a) (hb : HeldOnD read allows K step d b)
    (op : read d a ≠ read d b)
    (c : carries (CompletionStudy.flip x) (fun k => read d (step^[k] a))
      (fun k => read d (step^[k] b))) :
    Motion u (n+1) (CompletionStudy.flip x) ∧ ¬ canLoop (CompletionStudy.flip x) := by
  have e : permits x := ⟨w,retained ha.2 hb.2 op c⟩
  exact ⟨Motion.cross h e,no_blank h e⟩

/-- An inverse on the two origins is enough. It need not be supplied on
    the other 510 states of a raw ring. -/
theorem inverse_bridge {X : Type*} {y : St} {a b : X} (d : a ≠ b)
    (r : ∀ i, ∃ undo : St → X, undo (applyList (probe i) y) = a ∧
      undo (applyList (probe i) (twin y)) = b) : passes y := by
  intro i eq
  obtain ⟨f,h,k⟩ := r i
  exact d (h.symm.trans ((congrArg f eq).trans k))

/-- Passing the two tests is also sufficient to retain the sign across
    arbitrary delays, even if the two origins are scheduled differently. -/
theorem all_delays {u x : St} {n : ℕ} (h : Motion u n x) (w : uptake x) :
    permits x ↔ recoverable (CompletionStudy.flip x) := by
  constructor
  · intro e
    obtain ⟨_,t⟩ := (histories _ _ _).mp h
    have s := ((local_criterion t).mp ((permission (forecast t)).mp e)).2
    exact (one_read _).mpr (separated s)
  · intro e
    exact ⟨w,apart_passes ((one_read _).mp e)⟩

end PhaseRetention
