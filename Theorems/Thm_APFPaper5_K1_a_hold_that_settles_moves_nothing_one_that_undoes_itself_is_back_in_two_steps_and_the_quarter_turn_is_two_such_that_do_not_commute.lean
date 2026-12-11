/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_a_hold_that_settles_moves_nothing_one_that_undoes_itself_is_back_in_two_steps_and_the_quarter_turn_is_two_such_that_do_not_commute
title: A hold that settles after one step moves nothing; a hold that undoes itself is back in two steps; the quarter turn is one distinction turned over after two are exchanged, two steps that each undo themselves and do not commute
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25 13:39 HST ("Let’s get motion first"), with the seeker seat's
 account of its result of 2026-11-24 on the one-sided defender (its REPORT.md, sha256 63fd7949…ddfa, and
 DefenseMotionBoundary.lean, sha256 43157763…aa4a, compiled by this seat on 2026-11-25). Sentence IV of
 NOTE_derivation_pass_35_2026-11-13 ("A hold takes the record one opposition away, and two steps on the record
 is not where it was"), a NAMED hypothesis that is not in FOUNDATION_INPUTS. Thm_APFPaper5_K1_moves_iff_quarter_turn
 and Thm_APFPaper5_K1_hold_turns_one_over. Paper 5 Supplement v7.33:1714-1723 (a pair {I, -I} gives no
 quarter turn), as cited in Thm_APFPaper5_K1_moves_iff_quarter_turn; not read again on 2026-11-25. The files
 imported are headed at earlier revisions of the inputs and consume none.
consumes_inputs: none.
named_hypotheses: MovesOneAway and TwoStepsNotBack (sentence IV), in a_hold_that_moves_is_one_turned_over_after_two_exchanged
 only.
statement: (settles_and_loses_nothing_moves_nothing) a map that sends no two things to one, and gives the
 same result taken twice as taken once, leaves everything where it is. (hold_that_settles_moves_nothing) so
 does a hold of this model that settles. (undoes_itself_is_back_in_two_steps) a step that undoes itself does
 not meet the second part of sentence IV. (product_back_in_two_steps_iff_commute) for two steps that each
 undo themselves, one after the other is back in two steps exactly when the two commute.
 (turnOver_twice, turnOver_moves_one_away, turnOver_is_back_in_two_steps) turning one distinction over undoes
 itself, takes every record one opposition away, and is back in two steps. (exchange_twice,
 exchange_leaves_a_record_where_it_was, exchange_is_back_in_two_steps) exchanging two distinctions undoes
 itself, leaves some record where it was, and is back in two steps.
 (quarterOn_is_turnOver_after_exchange, turnOver_and_exchange_do_not_commute) the quarter turn of a pair is
 the first turned over after the two are exchanged, and at every record the two orders differ.
 (the_quarter_turn_is_two_holds_that_each_undo_themselves_and_do_not_commute) the six facts together, with
 the two parts of sentence IV for the quarter turn. (a_hold_that_moves_is_one_turned_over_after_two_exchanged)
 every hold of this model that meets sentence IV is of that form.
 (turning_one_fact_over_moves_what_tells_its_sides_apart_and_is_back_in_two_steps) for any states, any
 two-sided fact and any response that turns that fact over at every state: a carrier map that goes with the
 response moves every represented point if the representation tells the two sides apart, and taken twice
 leaves every represented point where it was if the representation holds nothing but that fact.
reading: three kinds of response. One that settles (the seeker seat's one-sided defender) moves nothing on
 anything that loses nothing. One that undoes itself (a response that puts one fact back from either side)
 moves, and is back in two steps: the half turn, which sentence IV shuts out. The quarter turn needs two
 responses that undo themselves and do not commute; in this model they are turning one distinction over
 and exchanging two. The first two have the shape of Spencer-Brown's two laws (again is the same as once;
 twice is the same as not at all). That is a reading of shape; no file is cited for it.
not_claimed: that any process makes either step, or their product; that sentence IV is derived; that the
 seeker seat's two-sided defender is the response of the last theorem (the codebank check was not read by
 this seat); anything about the original process, its task, J or its bill; anything continuous.
-/
import Definitions.Def_APFPaper5_K1_TurnOverAndExchange
import Theorems.Thm_APFPaper5_K1_moves_iff_quarter_turn
import Theorems.Thm_APFPaper5_K1_hold_turns_one_over

set_option autoImplicit false
namespace APFPaper5.K1

theorem settles_and_loses_nothing_moves_nothing {X : Type*} (h : X → X)
    (hinj : Function.Injective h) (hset : ∀ x, h (h x) = h x) : ∀ x, h x = x :=
  fun x => hinj (hset x)

theorem hold_that_settles_moves_nothing {D : Type*} (f : D → Bool) (sigma : D ≃ D)
    (hset : ∀ v, holdStep f sigma (holdStep f sigma v) = holdStep f sigma v) :
    ∀ v, holdStep f sigma v = v :=
  settles_and_loses_nothing_moves_nothing _ (holdStep_injective f sigma) hset

theorem undoes_itself_is_back_in_two_steps {D : Type*} (g : (D → Bool) → D → Bool)
    (hg : ∀ v, g (g v) = v) : ¬ TwoStepsNotBack g :=
  fun h => h (fun _ => false) (hg _)

theorem product_back_in_two_steps_iff_commute {X : Type*} (a b : X → X)
    (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) :
    (∀ x, a (b (a (b x))) = x) ↔ ∀ x, a (b x) = b (a x) := by
  constructor
  · intro h x
    have h1 := congrArg a (h x)
    rw [ha] at h1
    have h2 := congrArg b h1
    rw [hb] at h2
    exact h2
  · intro h x
    rw [h (a (b x)), ha, hb]

theorem turnOver_apply {D : Type*} [DecidableEq D] (d : D) (v : D → Bool) :
    turnOver d v = Function.update v d (!(v d)) := by
  funext c
  show xor (Function.update (fun _ => false) d true c) (v c) = Function.update v d (!(v d)) c
  by_cases hc : c = d
  · subst hc
    rw [Function.update_self, Function.update_self]
    cases v c <;> rfl
  · rw [Function.update_of_ne hc, Function.update_of_ne hc]
    cases v c <;> rfl

theorem turnOver_twice {D : Type*} [DecidableEq D] (d : D) (v : D → Bool) :
    turnOver d (turnOver d v) = v := by
  rw [turnOver_apply, turnOver_apply, Function.update_idem, Function.update_self, Bool.not_not,
    Function.update_eq_self]

theorem turnOver_moves_one_away {D : Type*} [Fintype D] [DecidableEq D] (d : D) :
    MovesOneAway (turnOver d) := by
  intro v
  rw [turnOver_apply]
  exact overlap_turn_one_over v d

theorem turnOver_is_back_in_two_steps {D : Type*} [DecidableEq D] (d : D) :
    ¬ TwoStepsNotBack (turnOver d) :=
  undoes_itself_is_back_in_two_steps _ (turnOver_twice d)

theorem exchange_apply {D : Type*} [DecidableEq D] (d1 d2 : D) (v : D → Bool) (c : D) :
    exchange d1 d2 v c = v (Equiv.swap d1 d2 c) := by
  show xor false (v (Equiv.swap d1 d2 c)) = v (Equiv.swap d1 d2 c)
  cases v (Equiv.swap d1 d2 c) <;> rfl

theorem exchange_twice {D : Type*} [DecidableEq D] (d1 d2 : D) (v : D → Bool) :
    exchange d1 d2 (exchange d1 d2 v) = v := by
  funext c
  rw [exchange_apply, exchange_apply, Equiv.swap_apply_self]

theorem exchange_leaves_a_record_where_it_was {D : Type*} [DecidableEq D] (d1 d2 : D) :
    exchange d1 d2 (fun _ => false) = fun _ => false := by
  funext c
  rw [exchange_apply]

theorem exchange_is_back_in_two_steps {D : Type*} [DecidableEq D] (d1 d2 : D) :
    ¬ TwoStepsNotBack (exchange d1 d2) :=
  undoes_itself_is_back_in_two_steps _ (exchange_twice d1 d2)

theorem quarterOn_is_turnOver_after_exchange {D : Type*} [DecidableEq D] (d1 d2 : D)
    (v : D → Bool) : quarterOn d1 d2 v = turnOver d1 (exchange d1 d2 v) := by
  funext c
  show xor (Function.update (fun _ => false) d1 true c) (v (Equiv.swap d1 d2 c))
      = xor (Function.update (fun _ => false) d1 true c) (xor false (v (Equiv.swap d1 d2 c)))
  rw [Bool.false_xor]

theorem turnOver_and_exchange_do_not_commute {D : Type*} [DecidableEq D] (d1 d2 : D)
    (hne : d1 ≠ d2) (v : D → Bool) :
    turnOver d1 (exchange d1 d2 v) ≠ exchange d1 d2 (turnOver d1 v) := by
  intro h
  have hL : turnOver d1 (exchange d1 d2 v) d1 = !(v d2) := by
    rw [turnOver_apply, Function.update_self, exchange_apply, Equiv.swap_apply_left]
  have hR : exchange d1 d2 (turnOver d1 v) d1 = v d2 := by
    rw [exchange_apply, Equiv.swap_apply_left, turnOver_apply,
      Function.update_of_ne (fun e => hne e.symm)]
  have h1 := congrFun h d1
  rw [hL, hR] at h1
  cases hv : v d2 <;> rw [hv] at h1 <;> exact Bool.noConfusion h1

theorem the_quarter_turn_is_two_holds_that_each_undo_themselves_and_do_not_commute
    {D : Type*} [Fintype D] [DecidableEq D] (d1 d2 : D) (hne : d1 ≠ d2) :
    (∀ v, turnOver d1 (turnOver d1 v) = v) ∧
      (∀ v, exchange d1 d2 (exchange d1 d2 v) = v) ∧
      (∀ v, turnOver d1 (exchange d1 d2 v) ≠ exchange d1 d2 (turnOver d1 v)) ∧
      (∀ v, quarterOn d1 d2 v = turnOver d1 (exchange d1 d2 v)) ∧
      MovesOneAway (quarterOn d1 d2) ∧ TwoStepsNotBack (quarterOn d1 d2) :=
  ⟨turnOver_twice d1, exchange_twice d1 d2, turnOver_and_exchange_do_not_commute d1 d2 hne,
    quarterOn_is_turnOver_after_exchange d1 d2, quarterOn_moves_one_away d1 d2 hne,
    quarterOn_two_steps_not_back d1 d2 hne⟩

theorem a_hold_that_moves_is_one_turned_over_after_two_exchanged {D : Type*} [Fintype D]
    [DecidableEq D] (f : D → Bool) (sigma : D ≃ D) (hmove : MovesOneAway (holdStep f sigma))
    (hnot : TwoStepsNotBack (holdStep f sigma)) :
    ∃ d1 d2 : D, d1 ≠ d2 ∧ ∀ v, holdStep f sigma v = turnOver d1 (exchange d1 d2 v) := by
  obtain ⟨d1, d2, hne, hq⟩ := (moves_iff_quarter_turn f sigma).mp ⟨hmove, hnot⟩
  exact ⟨d1, d2, hne, fun v => by rw [hq]; exact quarterOn_is_turnOver_after_exchange d1 d2 v⟩

theorem turning_one_fact_over_moves_what_tells_its_sides_apart_and_is_back_in_two_steps
    {X Y : Type*} (fact : X → Bool) (resp : X → X) (hresp : ∀ x, fact (resp x) = !(fact x))
    (q : X → Y) (T : Y → Y) (hlink : ∀ x, q (resp x) = T (q x)) :
    ((∀ x y, q x = q y → fact x = fact y) → ∀ x, T (q x) ≠ q x) ∧
      ((∀ x y, fact x = fact y → q x = q y) → ∀ x, T (T (q x)) = q x) := by
  constructor
  · intro hq x h
    have h1 := hq (resp x) x ((hlink x).trans h)
    rw [hresp] at h1
    cases hf : fact x <;> rw [hf] at h1 <;> exact Bool.noConfusion h1
  · intro hq x
    rw [← hlink, ← hlink]
    apply hq
    rw [hresp, hresp, Bool.not_not]

end APFPaper5.K1
