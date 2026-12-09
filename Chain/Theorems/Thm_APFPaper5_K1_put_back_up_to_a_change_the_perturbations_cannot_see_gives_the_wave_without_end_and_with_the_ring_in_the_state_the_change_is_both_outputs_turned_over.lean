/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end_and_with_the_ring_in_the_state_the_change_is_both_outputs_turned_over
title: Where the keeper puts a held state back up to a change the perturbations cannot see, pass 184's hypotheses give the wave without end; and with the ring of eight marks in the state the keeper does not put everything back, the change it leaves is both outputs turned over, and twice there and back puts everything back
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 19:11 Pacific time ("Tee this up after a review of gauge and
 quantum"). Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee. The theorem file of pass 187
 and, through it, those of passes 184 and 186 and the K1 file on the quarter turn. FOUNDATION_INPUTS is
 not consumed: no declared form is used. The files imported are headed at this revision or at earlier
 revisions of the inputs.
consumes_inputs: none.
named_hypotheses: Part 1 has pass 184's hdraw and hfree, with a protocol that keeps no record, and
 PutsBackUpToUnseen for the keeper (THIS SEAT'S WORDING, NOT RULED, IN NO DECLARED FORM). Parts 2 and 3
 are of two supplied worlds and have none.
statement: Part 1. (no_change_is_a_change_the_perturbations_cannot_see)
 (two_changes_the_perturbations_cannot_see_taken_one_after_the_other_are_one_such)
 (no_run_of_perturbations_tells_a_change_they_cannot_see_from_no_change) after such a change, any run of
 perturbations of the class ends where it would have ended, changed by the same change, and the side
 reads the same. (putting_a_held_state_back_is_putting_it_back_up_to_no_change) the hypothesis hput of
 pass 188 is the case where the change is no change.
 (put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end) under pass 184's
 hdraw and hfree and PutsBackUpToUnseen, some perturbation of the class and some held state give a run
 without end of knocking over and bringing back by that one perturbation; every state of the run is
 held and is the first state changed by something the perturbations cannot see; and the sides read are
 the oscillator.
 Part 2. (the_once_only_keeper_leaves_a_change_the_perturbation_can_see) the world OnceOnly of pass 187
 does not meet PutsBackUpToUnseen.
 Part 3, the world SideAndRing. (the_held_states_of_a_side_and_the_ring_are_four) (the_four_are_held)
 (there_and_back_on_the_four_held_states) (the_world_of_a_side_and_the_ring_meets_what_pass_184_asks)
 (with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over) at a held state,
 what the keeper leaves is held, has the side as it was, has the two outputs of the ring both turned
 over, is not the state it started from, and the same again is the state it started from.
 (the_two_outputs_after_there_and_back_are_those_of_two_quarter_turns)
 (with_the_ring_in_the_state_the_keeper_does_not_put_a_held_state_back) hput fails there.
 (there_and_back_is_a_change_the_perturbation_cannot_see)
 (with_the_ring_in_the_state_the_keeper_puts_back_up_to_a_change_the_perturbation_cannot_see)
 (with_the_ring_in_the_state_the_wave_runs_without_end).
reading: between "everything is put back" and "only the side is put back" there is a third thing to say
 of the keeper, and it is enough for the wave with pass 184's hypotheses alone. With the ring in the
 state the side is back after once there and back and the two outputs are back after twice.
not_claimed: that PutsBackUpToUnseen is the author's reading; that a change the perturbations cannot see
 is a gauge change in the sense of Paper 2 (it is said of one side and one class of perturbations, and
 the two outputs of the ring can be read); that the world SideAndRing is a world of the inputs; that a
 settled state of the ring is a kept record, or is held and not recorded; that the wave or any motion is
 derived from the declared forms; that the return is free; time as a primitive.
-/
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input

set_option autoImplicit false
namespace APFPaper5.K1
open LawsOfForm APFPaper1.Enforce

/-! ## Part 1. A change the perturbations cannot see -/

theorem no_change_is_a_change_the_perturbations_cannot_see {X : Type*} (pert : Set (X → X))
    (held : X → Prop) (d : X → Bool) : UnseenByPerturbations pert held d (fun x => x) :=
  ⟨fun _ => rfl, fun _ h => h, fun _ _ _ => rfl⟩

theorem two_changes_the_perturbations_cannot_see_taken_one_after_the_other_are_one_such {X : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (g1 g2 : X → X)
    (h1 : UnseenByPerturbations pert held d g1) (h2 : UnseenByPerturbations pert held d g2) :
    UnseenByPerturbations pert held d (fun x => g2 (g1 x)) := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  refine ⟨fun x => ?_, fun x hx => b2 _ (b1 x hx), fun t ht x => ?_⟩
  · show d (g2 (g1 x)) = d x
    rw [a2, a1]
  · show t (g2 (g1 x)) = g2 (g1 (t x))
    rw [c2 t ht, c1 t ht]

theorem no_run_of_perturbations_tells_a_change_they_cannot_see_from_no_change {X : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (g : X → X)
    (hg : UnseenByPerturbations pert held d g) (ts : List (X → X)) (hts : ∀ t ∈ ts, t ∈ pert)
    (x : X) :
    List.foldr (fun t y => t y) (g x) ts = g (List.foldr (fun t y => t y) x ts) ∧
      d (List.foldr (fun t y => t y) (g x) ts) = d (List.foldr (fun t y => t y) x ts) := by
  have key : List.foldr (fun t y => t y) (g x) ts = g (List.foldr (fun t y => t y) x ts) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have h1 : ∀ t' ∈ ts, t' ∈ pert := fun t' h => hts t' (List.mem_cons.mpr (Or.inr h))
      show t (List.foldr (fun t y => t y) (g x) ts) = g (t (List.foldr (fun t y => t y) x ts))
      rw [ih h1]
      exact hg.2.2 t (hts t (List.mem_cons.mpr (Or.inl rfl))) _
  refine ⟨key, ?_⟩
  rw [key]
  exact hg.1 _

theorem putting_a_held_state_back_is_putting_it_back_up_to_no_change {X P : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (after : P → (X → X) → X → X) (p : P)
    (hput : ∀ t ∈ pert, ∀ x, held x → after p t x = x) :
    PutsBackUpToUnseen pert held d after p :=
  fun t ht x hx =>
    ⟨fun y => y, no_change_is_a_change_the_perturbations_cannot_see pert held d, hput t ht x hx⟩

theorem put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (keeps : P → Prop)
    (hdraw : ∀ p, MaintainsAgainst pert held d (after p) → keeps p)
    (n : P) (hn : ¬ keeps n) (hfree : ∀ t x, d (after n t x) = d (t x))
    (p : P) (hC : PutsBackUpToUnseen pert held d after p) :
    ∃ t ∈ pert, ∃ x, held x ∧ ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧
        (∃ g, UnseenByPerturbations pert held d g ∧ e j = g x) ∧
        d (e j) = oscillator (d x) (2 * j) ∧ d (t (e j)) = oscillator (d x) (2 * j + 1) := by
  obtain ⟨t, ht, x, hx, hne⟩ :=
    some_perturbation_turns_the_side_over pert held d after keeps hdraw n hn hfree
  have e1 : d (t x) = !(d x) := by
    cases h1 : d (t x) <;> cases h2 : d x <;> simp_all
  have inv : ∀ j, held ((fun y => after p t y)^[j] x) ∧
      ∃ g, UnseenByPerturbations pert held d g ∧ (fun y => after p t y)^[j] x = g x := by
    intro j
    induction j with
    | zero =>
      exact ⟨hx, fun y => y, no_change_is_a_change_the_perturbations_cannot_see pert held d, rfl⟩
    | succ j ih =>
      obtain ⟨hj, g, hg, ej⟩ := ih
      obtain ⟨g', hg', eg'⟩ := hC t ht _ hj
      have es : (fun y => after p t y)^[j + 1] x = g' (g x) := by
        rw [Function.iterate_succ_apply']
        show after p t ((fun y => after p t y)^[j] x) = g' (g x)
        rw [eg', ej]
      refine ⟨?_, fun y => g' (g y),
        two_changes_the_perturbations_cannot_see_taken_one_after_the_other_are_one_such
          pert held d g g' hg hg', es⟩
      rw [es, ← ej]
      exact hg'.2.1 _ hj
  refine ⟨t, ht, x, hx, fun j => (fun y => after p t y)^[j] x, rfl, fun j => ?_⟩
  obtain ⟨hj, g, hg, ej⟩ := inv j
  refine ⟨hj, Function.iterate_succ_apply' _ _ _, ⟨g, hg, ej⟩, ?_, ?_⟩
  · show d ((fun y => after p t y)^[j] x) = oscillator (d x) (2 * j)
    rw [ej, hg.1]
    exact (the_wave_at_even_and_at_odd_steps (d x) j).1.symm
  · show d (t ((fun y => after p t y)^[j] x)) = oscillator (d x) (2 * j + 1)
    rw [ej, hg.2.2 t ht, hg.1, e1]
    exact (the_wave_at_even_and_at_odd_steps (d x) j).2.symm

/-! ## Part 2. The once-only world of pass 187 -/

theorem the_once_only_keeper_leaves_a_change_the_perturbation_can_see :
    ¬ PutsBackUpToUnseen OnceOnly.pert (fun _ => True) (fun z : OnceOnly.St => z.1)
        OnceOnly.after true := by
  intro h
  obtain ⟨g, ⟨hd, _, hc⟩, hg⟩ := h (fun z => (xor z.1 z.2, z.2)) rfl (false, true) trivial
  have h1 : g (false, true) = (false, false) := hg.symm
  have h2 : (fun z : OnceOnly.St => (xor z.1 z.2, z.2)) (g (false, true)) =
      g ((fun z : OnceOnly.St => (xor z.1 z.2, z.2)) (false, true)) :=
    hc (fun z => (xor z.1 z.2, z.2)) rfl (false, true)
  rw [h1] at h2
  have h3 : g (true, true) = (false, false) := h2.symm
  have h4 : (g (true, true)).1 = true := hd (true, true)
  rw [h3] at h4
  exact Bool.noConfusion h4

/-! ## Part 3. One side with the ring of eight marks in the state -/

theorem the_held_states_of_a_side_and_the_ring_are_four (z : SideAndRing.St)
    (hz : SideAndRing.held z) :
    z = (false, ![false, false, true, false, true, false, false, true]) ∨
      z = (false, ![true, false, false, true, false, false, true, false]) ∨
      z = (true, ![false, false, true, false, false, true, true, false]) ∨
      z = (true, ![false, true, false, true, false, false, false, true]) := by
  obtain ⟨b, s⟩ := z
  cases b
  · rcases settled_at_unmarked_input_is_one_of_two s hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases settled_at_marked_input_is_one_of_two s hz with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem the_four_are_held :
    SideAndRing.held (false, ![false, false, true, false, true, false, false, true]) ∧
      SideAndRing.held (false, ![true, false, false, true, false, false, true, false]) ∧
      SideAndRing.held (true, ![false, false, true, false, false, true, true, false]) ∧
      SideAndRing.held (true, ![false, true, false, true, false, false, false, true]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show eightStep false ![false, false, true, false, true, false, false, true] = _
    decide
  · show eightStep false ![true, false, false, true, false, false, true, false] = _
    decide
  · show eightStep true ![false, false, true, false, false, true, true, false] = _
    decide
  · show eightStep true ![false, true, false, true, false, false, false, true] = _
    decide

theorem there_and_back_on_the_four_held_states :
    SideAndRing.thereAndBack (false, ![false, false, true, false, true, false, false, true]) =
        (false, ![true, false, false, true, false, false, true, false]) ∧
      SideAndRing.thereAndBack (false, ![true, false, false, true, false, false, true, false]) =
        (false, ![false, false, true, false, true, false, false, true]) ∧
      SideAndRing.thereAndBack (true, ![false, false, true, false, false, true, true, false]) =
        (true, ![false, true, false, true, false, false, false, true]) ∧
      SideAndRing.thereAndBack (true, ![false, true, false, true, false, false, false, true]) =
        (true, ![false, false, true, false, false, true, true, false]) := by
  decide

theorem the_world_of_a_side_and_the_ring_meets_what_pass_184_asks :
    (∀ q, MaintainsAgainst SideAndRing.pert SideAndRing.held (fun z : SideAndRing.St => z.1)
        (SideAndRing.after q) → SideAndRing.keeps q) ∧
      (¬ SideAndRing.keeps false) ∧
      (∀ (t : SideAndRing.St → SideAndRing.St) (z : SideAndRing.St),
        (SideAndRing.after false t z).1 = (t z).1) := by
  refine ⟨?_, fun h => Bool.noConfusion h, fun _ _ => rfl⟩
  intro q hq
  cases q with
  | true => rfl
  | false =>
    have h : (SideAndRing.after false SideAndRing.knock
        (false, ![false, false, true, false, true, false, false, true])).1 = false :=
      hq SideAndRing.knock rfl (false, ![false, false, true, false, true, false, false, true])
        the_four_are_held.1
    have h' : (true : Bool) = false := h
    exact Bool.noConfusion h'

theorem with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over
    (z : SideAndRing.St) (hz : SideAndRing.held z) :
    SideAndRing.after true SideAndRing.knock z = SideAndRing.thereAndBack z ∧
      SideAndRing.held (SideAndRing.thereAndBack z) ∧
      (SideAndRing.thereAndBack z).1 = z.1 ∧
      (SideAndRing.thereAndBack z).2 3 = !(z.2 3) ∧
      (SideAndRing.thereAndBack z).2 7 = !(z.2 7) ∧
      SideAndRing.thereAndBack z ≠ z ∧
      SideAndRing.thereAndBack (SideAndRing.thereAndBack z) = z := by
  obtain ⟨f1, f2, f3, f4⟩ := the_four_are_held
  obtain ⟨t1, t2, t3, t4⟩ := there_and_back_on_the_four_held_states
  rcases the_held_states_of_a_side_and_the_ring_are_four z hz with rfl | rfl | rfl | rfl
  · refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [t1]; exact f2
    · rw [t1]; decide
    · rw [t1]; decide
    · rw [t1]; decide
    · rw [t1, t2]
  · refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [t2]; exact f1
    · rw [t2]; decide
    · rw [t2]; decide
    · rw [t2]; decide
    · rw [t2, t1]
  · refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [t3]; exact f4
    · rw [t3]; decide
    · rw [t3]; decide
    · rw [t3]; decide
    · rw [t3, t4]
  · refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [t4]; exact f3
    · rw [t4]; decide
    · rw [t4]; decide
    · rw [t4]; decide
    · rw [t4, t3]

theorem the_two_outputs_after_there_and_back_are_those_of_two_quarter_turns
    (z : SideAndRing.St) (hz : SideAndRing.held z) :
    (SideAndRing.thereAndBack z).2 3 = quarterOn (3 : Fin 8) 7 (quarterOn (3 : Fin 8) 7 z.2) 3 ∧
      (SideAndRing.thereAndBack z).2 7 =
        quarterOn (3 : Fin 8) 7 (quarterOn (3 : Fin 8) 7 z.2) 7 := by
  obtain ⟨_, _, _, a3, a7, _, _⟩ :=
    with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over z hz
  obtain ⟨q3, q7⟩ := quarterOn_two_steps_turn_both_over (3 : Fin 8) 7 (by decide) z.2
  exact ⟨by rw [a3, q3], by rw [a7, q7]⟩

theorem with_the_ring_in_the_state_the_keeper_does_not_put_a_held_state_back :
    ¬ ∀ t ∈ SideAndRing.pert, ∀ z, SideAndRing.held z → SideAndRing.after true t z = z := by
  intro h
  obtain ⟨e, _, _, _, _, hne, _⟩ :=
    with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over
      (false, ![false, false, true, false, true, false, false, true]) the_four_are_held.1
  exact hne (e ▸ h SideAndRing.knock rfl _ the_four_are_held.1)

theorem there_and_back_is_a_change_the_perturbation_cannot_see :
    UnseenByPerturbations SideAndRing.pert SideAndRing.held (fun z : SideAndRing.St => z.1)
      SideAndRing.thereAndBack := by
  refine ⟨fun _ => rfl, fun z hz =>
    (with_the_ring_in_the_state_the_side_comes_back_and_both_outputs_are_turned_over z hz).2.1, ?_⟩
  intro t ht z
  have e : t = SideAndRing.knock := ht
  subst e
  obtain ⟨b, s⟩ := z
  cases b <;> rfl

theorem with_the_ring_in_the_state_the_keeper_puts_back_up_to_a_change_the_perturbation_cannot_see :
    PutsBackUpToUnseen SideAndRing.pert SideAndRing.held (fun z : SideAndRing.St => z.1)
      SideAndRing.after true := by
  intro t ht z _
  have e : t = SideAndRing.knock := ht
  subst e
  exact ⟨SideAndRing.thereAndBack, there_and_back_is_a_change_the_perturbation_cannot_see, rfl⟩

theorem with_the_ring_in_the_state_the_wave_runs_without_end :
    ∃ t ∈ SideAndRing.pert, ∃ x, SideAndRing.held x ∧ ∃ e : Nat → SideAndRing.St, e 0 = x ∧
      ∀ j, SideAndRing.held (e j) ∧ e (j + 1) = SideAndRing.after true t (e j) ∧
        (∃ g, UnseenByPerturbations SideAndRing.pert SideAndRing.held
            (fun z : SideAndRing.St => z.1) g ∧ e j = g x) ∧
        (e j).1 = oscillator x.1 (2 * j) ∧ (t (e j)).1 = oscillator x.1 (2 * j + 1) := by
  obtain ⟨h1, h2, h3⟩ := the_world_of_a_side_and_the_ring_meets_what_pass_184_asks
  exact put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end
    SideAndRing.pert SideAndRing.held (fun z : SideAndRing.St => z.1) SideAndRing.after
    SideAndRing.keeps h1 false h2 h3 true
    with_the_ring_in_the_state_the_keeper_puts_back_up_to_a_change_the_perturbation_cannot_see

end APFPaper5.K1
