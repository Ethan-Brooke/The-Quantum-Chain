/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_a_step_done_to_each_member_keeps_one_oriented_multiplicity_exactly_when_it_respects_the_twin_the_occupants_own_steps_do_even_called_and_reading_a_way_against_its_reverse_does_not
title: A step done to each member keeps one oriented multiplicity exactly when it respects the twin; the occupant's
 own steps do, even called ones; a step that reads a way against its reverse does not
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 21:48 ("Fam side"), a direction to push the families' open step, P1′ of Sib
 431 (every step of a family that keeps no record of its members is done member by member by a map that rearranges
 the members' outputs). Not a ruling. Used: the master's omult and once (row 517), CtxN, WayN, waysN, tallyN, numN and
 oppN (row 525), tallyN_cons and one number iff one oriented multiplicity (row 528), St, held, knock and LawsOfForm's
 settle and eightStep; this packet's carry, ownStep, ownStepCtx and ownStepWay, pairDrawing and its first file's
 a_mark_beside_its_twin_has_no_oriented_multiplicity.
status: PROVED (standard axioms at most; the finite checks on the ring by decide +kernel). No definitions.
statement: in words. A map of marks carries a drawing; a step done to each member of a family acts on its ways by a
 map of ways when each member's ways after the step are its ways carried by that map. The twin of a way is the way
 crossed on both outputs (oppN), on held rings twice round, the sign.
 1. A map that sends each mark's twin to its image's twin carries oriented multiplicity.
 2. So it sends drawings of one oriented multiplicity to drawings of one oriented multiplicity.
 3. A map that sends some mark's twin elsewhere breaks it: a mark beside its twin, which has the oriented
    multiplicity of nothing, is carried to a drawing whose oriented multiplicity is not nought.
 4. So, with a twin that undoes itself and moves every mark, a map keeps one oriented multiplicity exactly when it
    respects the twin.
 5. A step done to each member, acting on ways by one map, carries the family's tally.
 6. So a step done to each member by a map that respects the twin keeps families of one oriented multiplicity, and
    of one number, of one. No hold, no record premise, no table.
 7. On a held ring the own step (set a side, let the ring settle) is a rest or a knock.
 8. It keeps the ring held.
 9. On held outputs: a ring whose outputs agree sits on the side true; where the side set is its own the outputs
    stay, else mark 3 reads mark 7 turned over and mark 7 reads mark 3.
 10. So the own step acts on every held context's ways by one map, ownStepWay.
 11. That map respects the twin, whatever sides are set.
 12. So every own step of the occupant, done to each member of families of held rings, keeps one oriented
    multiplicity and one number.
 13. The own step is called on held rings (done twice it is done once) and merges two held states; yet by 12 it
    keeps one number. D-OM along a step needs no hold.
 14. Control: on one ring, the step that knocks where mark 3 reads true and rests otherwise reads a way against its
    reverse; its map does not respect the twin, and it breaks one oriented multiplicity.
note: What it shows. For a step done to each member by a map of ways, keeping one oriented multiplicity is exactly
 respecting the twin (4): the sign, twice round. That is weaker than Sib 431's P1′ (a rearrangement of the outputs):
 the own step that sets one side merges states, is called, and is no rearrangement, and still keeps one number (13).
 Every own step of the occupant on held rings respects the twin, so D-OM holds along them with nothing assumed of
 records (12). What breaks it is a step that reads which of a way and its reverse a member holds (14). So the
 families' open step is now: a step of a family that keeps no record of its members is done to each member alike,
 and does not read a member's way against its reverse. Reading that distinction is drawing it, and by B06's fifth
 sentence to draw a distinction is to keep its record; whether that makes the open step a reading of B06 with record
 154, or something more, is for the Auditor. Not shown: that every step of such a family is an own step or another
 step that respects the twin; ring exchanges (record 144) are not covered here. No count change is claimed. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ADrawingCarriedByAMapOfMarksAndTheOccupantsOwnStepSetTheSideAndLetTheRingSettleOnARingAContextAndItsWays
import Theorems.Thm_APFSib_oriented_multiplicity_is_the_raw_forms_own_reading_where_a_mark_beside_its_twin_is_nothing_given_a_twin_that_moves_every_mark_and_on_E4_the_twin_crosses_both_outputs
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace APFSib.MobiusOccupant.TwinRespect

open APFOriented APFSib.MobiusOccupant APFSib.MobiusOccupant.OwnSteps APFPaper5.K1.SideAndRing APFOccupant.AnyRings

/-! ### Drawings carried by a map of marks -/

section Carry

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Carrying adds. -/
theorem carry_add (φ : X → X) (c c' : Drawing X) : carry φ (c + c') = carry φ c + carry φ c' := by
  funext y; simp only [carry, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- Carrying nothing is nothing. -/
theorem carry_zero (φ : X → X) : carry φ (0 : Drawing X) = 0 := by
  funext y; simp [carry]

/-- One mark carried is its image drawn once. -/
theorem carry_once (φ : X → X) (x : X) : carry φ (once x) = once (φ x) := by
  funext y
  simp only [carry, once]
  rw [Finset.sum_eq_single x]
  · by_cases h : φ x = y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb; simp [hb]
  · simp

/-- 1. **A map that respects the twin carries oriented multiplicity.** Where the map sends each mark's twin to its
image's twin, the oriented multiplicity of the carried drawing is the carried oriented multiplicity. -/
theorem a_map_that_respects_the_twin_carries_oriented_multiplicity (tw φ : X → X) (htw : ∀ x, tw (tw x) = x)
    (hφ : ∀ x, φ (tw x) = tw (φ x)) (c : Drawing X) : omult tw (carry φ c) = carry φ (omult tw c) := by
  funext y
  simp only [omult, carry]
  have hinj : ∀ a b : X, tw a = tw b ↔ a = b :=
    fun a b => ⟨fun h => by rw [← htw a, h, htw], fun h => by rw [h]⟩
  have e : (∑ x, if φ x = tw y then c x else 0) = ∑ x, if φ x = y then c (tw x) else 0 := by
    refine (Equiv.sum_comp (Function.Involutive.toPerm tw htw)
      (fun x => if φ x = tw y then c x else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    show (if φ (tw x) = tw y then c (tw x) else 0) = _
    rw [hφ]
    simp only [hinj]
  rw [e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- 2. So such a map sends drawings of one oriented multiplicity to drawings of one oriented multiplicity. -/
theorem a_map_that_respects_the_twin_keeps_one_oriented_multiplicity (tw φ : X → X) (htw : ∀ x, tw (tw x) = x)
    (hφ : ∀ x, φ (tw x) = tw (φ x)) (c c' : Drawing X) (h : omult tw c = omult tw c') :
    omult tw (carry φ c) = omult tw (carry φ c') := by
  rw [a_map_that_respects_the_twin_carries_oriented_multiplicity tw φ htw hφ,
    a_map_that_respects_the_twin_carries_oriented_multiplicity tw φ htw hφ, h]

/-- 3. **A map that does not respect the twin breaks it.** Where the twin moves every mark and the map sends some
mark's twin elsewhere than its image's twin, a mark beside its twin (oriented multiplicity nought, like nothing
drawn) is carried to a drawing whose oriented multiplicity is not nought. -/
theorem a_map_that_does_not_respect_the_twin_breaks_one_oriented_multiplicity (tw φ : X → X)
    (htw : ∀ x, tw (tw x) = x) (hfree : ∀ x, tw x ≠ x) (x₀ : X) (hx : φ (tw x₀) ≠ tw (φ x₀)) :
    omult tw (pairDrawing tw x₀) = omult tw 0 ∧
      omult tw (carry φ (pairDrawing tw x₀)) ≠ omult tw (carry φ 0) := by
  refine ⟨?_, ?_⟩
  · rw [a_mark_beside_its_twin_has_no_oriented_multiplicity tw htw]
    funext y; simp [omult]
  · rw [carry_zero, pairDrawing, carry_add, carry_once, carry_once]
    intro h
    have e := congrFun h (φ x₀)
    have h1 : tw (φ x₀) ≠ φ x₀ := hfree (φ x₀)
    have h2 : φ (tw x₀) ≠ tw (φ x₀) := hx
    simp only [omult, once, Pi.add_apply, Pi.zero_apply, if_neg h1, if_neg (Ne.symm h2),
      if_true] at e
    split_ifs at e <;> omega

/-- 4. **Exactly when.** With a twin that undoes itself and moves every mark, a map of marks keeps one oriented
multiplicity, on every two drawings, exactly when it respects the twin. -/
theorem a_map_keeps_one_oriented_multiplicity_exactly_when_it_respects_the_twin (tw φ : X → X)
    (htw : ∀ x, tw (tw x) = x) (hfree : ∀ x, tw x ≠ x) :
    (∀ c c' : Drawing X, omult tw c = omult tw c' → omult tw (carry φ c) = omult tw (carry φ c')) ↔
      ∀ x, φ (tw x) = tw (φ x) := by
  constructor
  · intro hk x
    by_contra hx
    obtain ⟨e1, e2⟩ := a_map_that_does_not_respect_the_twin_breaks_one_oriented_multiplicity tw φ htw hfree x hx
    exact e2 (hk _ _ e1)
  · intro hφ c c' h
    exact a_map_that_respects_the_twin_keeps_one_oriented_multiplicity tw φ htw hφ c c' h

end Carry

/-! ### Families -/

variable {n : ℕ}

/-- The twin of a way undoes itself and moves every way. -/
theorem oppN_oppN (v : WayN n) : oppN (oppN v) = v := by
  obtain ⟨k, a, b⟩ := v; simp [oppN]

theorem oppN_ne (v : WayN n) : oppN v ≠ v := by
  obtain ⟨k, a, b⟩ := v; simp [oppN]

/-- 5. A step done to each member, acting on each member's ways by one map of ways, carries the family's tally. -/
theorem a_step_done_to_each_member_carries_the_tally (h : CtxN n → CtxN n) (φ : WayN n → WayN n) (F : FamilyN n)
    (hφ : ∀ c ∈ F, waysN (h c) = carry φ (waysN c)) : tallyN (F.map h) = carry φ (tallyN F) := by
  induction F with
  | nil => simp [tallyN, carry_zero]
  | cons c F ih =>
    rw [List.map_cons, tallyN_cons, tallyN_cons, carry_add, hφ c (List.mem_cons_self ..),
      ih fun d hd => hφ d (List.mem_cons_of_mem _ hd)]

/-- 6. **The families' end along a step that respects the twin.** A step done to each member of two families, acting
on their ways by one map that respects the twin, sends families of one oriented multiplicity (and of one number) to
families of one oriented multiplicity (and of one number). No hold, no record premise, no table. -/
theorem a_step_that_respects_the_twin_keeps_families_of_one_number_of_one_number (h : CtxN n → CtxN n)
    (φ : WayN n → WayN n) (hφt : ∀ v, φ (oppN v) = oppN (φ v)) (F F' : FamilyN n)
    (hF : ∀ c ∈ F, waysN (h c) = carry φ (waysN c)) (hF' : ∀ c ∈ F', waysN (h c) = carry φ (waysN c)) :
    (omult oppN (tallyN F) = omult oppN (tallyN F') →
        omult oppN (tallyN (F.map h)) = omult oppN (tallyN (F'.map h))) ∧
      (numN (tallyN F) = numN (tallyN F') → numN (tallyN (F.map h)) = numN (tallyN (F'.map h))) := by
  have key : omult oppN (tallyN F) = omult oppN (tallyN F') →
      omult oppN (tallyN (F.map h)) = omult oppN (tallyN (F'.map h)) := fun e => by
    rw [a_step_done_to_each_member_carries_the_tally h φ F hF,
      a_step_done_to_each_member_carries_the_tally h φ F' hF']
    exact a_map_that_respects_the_twin_keeps_one_oriented_multiplicity oppN φ oppN_oppN hφt _ _ e
  refine ⟨key, fun e => ?_⟩
  rw [one_number_exactly_when_one_oriented_multiplicity] at e ⊢
  exact key e

/-! ### The occupant's own step on held rings -/

/-- 7. On a held ring the own step is a rest or a knock: with the ring's own side it leaves the ring as it is, with
the other side it is the knock. -/
theorem on_a_held_ring_the_own_step_is_a_rest_or_a_knock :
    ∀ z : St, held z → ∀ a : Bool, ownStep a z = if a = z.1 then z else knock z := by
  unfold held; decide +kernel

/-- 8. The own step keeps a ring held. -/
theorem the_own_step_keeps_a_ring_held : ∀ z : St, held z → ∀ a : Bool, held (ownStep a z) := by
  unfold held; decide +kernel

/-- 9. What the own step does to a held ring's outputs: a ring whose two outputs agree sits on the side true; where
the side set is the ring's own the outputs stay, and otherwise mark 3 reads mark 7 turned over and mark 7 reads
mark 3. -/
theorem the_own_step_on_a_held_rings_outputs :
    ∀ z : St, held z → ∀ a : Bool,
      (ownStep a z).2 3 = (if a = (z.2 3 == z.2 7) then z.2 3 else !(z.2 7)) ∧
        (ownStep a z).2 7 = (if a = (z.2 3 == z.2 7) then z.2 7 else z.2 3) := by
  unfold held; decide +kernel

/-- 10. **The own step acts on a held context's ways by one map**, the same for every context of held rings. -/
theorem the_own_step_carries_a_held_contexts_ways (ins : Fin n → Bool) (c : CtxN n) (hc : ∀ k, held (c k)) :
    waysN (ownStepCtx ins c) = carry (ownStepWay ins) (waysN c) := by
  funext v
  obtain ⟨k, p, q⟩ := v
  simp only [carry]
  rw [Finset.sum_eq_single ((k, (c k).2 3, (c k).2 7) : WayN n)]
  · obtain ⟨h3, h7⟩ := the_own_step_on_a_held_rings_outputs (c k) (hc k) (ins k)
    simp only [waysN, ownStepCtx, h3, h7, and_self, if_true, ownStepWay]
    by_cases hk : ins k = ((c k).2 3 == (c k).2 7)
    · simp only [hk, if_true, Prod.mk.injEq, true_and]
    · simp only [hk, if_false, Prod.mk.injEq, true_and]
  · rintro ⟨j, a, b⟩ _ hne
    simp only [waysN]
    by_cases hw : (c j).2 3 = a ∧ (c j).2 7 = b
    · have hj : j ≠ k := by
        intro hjk; subst hjk; exact hne (by rw [hw.1, hw.2])
      have : (ownStepWay ins (j, a, b)).1 = j := by
        simp only [ownStepWay]; split_ifs <;> rfl
      rw [if_neg]
      intro heq
      exact hj (by rw [← this, heq])
    · simp [hw]
  · simp

/-- 11. **The own step respects the twin**, whatever the sides set. -/
theorem the_own_step_respects_the_twin (ins : Fin n → Bool) (v : WayN n) :
    ownStepWay ins (oppN v) = oppN (ownStepWay ins v) := by
  obtain ⟨k, p, q⟩ := v
  cases hk : ins k <;> cases p <;> cases q <;> simp [ownStepWay, oppN, hk]

/-- 12. **So every own step of the occupant, done to each member of families of held rings, keeps one oriented
multiplicity and one number**, whatever sides it sets. -/
theorem the_own_step_done_to_each_member_keeps_families_of_one_number_of_one_number (ins : Fin n → Bool)
    (F F' : FamilyN n) (hF : ∀ c ∈ F, ∀ k, held (c k)) (hF' : ∀ c ∈ F', ∀ k, held (c k)) :
    (omult oppN (tallyN F) = omult oppN (tallyN F') →
        omult oppN (tallyN (F.map (ownStepCtx ins))) = omult oppN (tallyN (F'.map (ownStepCtx ins)))) ∧
      (numN (tallyN F) = numN (tallyN F') →
        numN (tallyN (F.map (ownStepCtx ins))) = numN (tallyN (F'.map (ownStepCtx ins)))) :=
  a_step_that_respects_the_twin_keeps_families_of_one_number_of_one_number (ownStepCtx ins) (ownStepWay ins)
    (the_own_step_respects_the_twin ins) F F'
    (fun c hc => the_own_step_carries_a_held_contexts_ways ins c (hF c hc))
    (fun c hc => the_own_step_carries_a_held_contexts_ways ins c (hF' c hc))

/-- 13. **A called own step keeps one number too.** On held rings the own step done twice is the own step done
once, and it merges two held states; yet by 12 it keeps one oriented multiplicity. So D-OM along a step needs no
hold. -/
theorem the_own_step_is_called_and_merges_two_held_states :
    (∀ z : St, held z → ∀ a : Bool, ownStep a (ownStep a z) = ownStep a z) ∧
      ownStep true (false, ![true, false, false, true, false, false, true, false]) =
        ownStep true (true, ![false, true, false, true, false, false, false, true]) ∧
      ((false, ![true, false, false, true, false, false, true, false]) : St) ≠
        (true, ![false, true, false, true, false, false, false, true]) ∧
      held (false, ![true, false, false, true, false, false, true, false]) ∧
      held (true, ![false, true, false, true, false, false, false, true]) := by
  refine ⟨by unfold held; decide +kernel, by decide +kernel, by decide, by unfold held; decide +kernel,
    by unfold held; decide +kernel⟩

/-- 14. **Control: a step that reads a way against its reverse breaks it.** On one ring, the step that knocks the
ring where mark 3 reads true and leaves it otherwise acts on held ways by a map that does not respect the twin; so
(by 3) it sends a way beside its reverse, like nothing drawn, to a drawing whose oriented multiplicity is not
nought. -/
theorem control_a_step_reading_a_way_against_its_reverse_breaks_one_oriented_multiplicity :
    ¬ (∀ v : WayN 1, (fun w : WayN 1 => if w.2.1 then (w.1, !w.2.2, w.2.1) else w) (oppN v) =
        oppN ((fun w : WayN 1 => if w.2.1 then (w.1, !w.2.2, w.2.1) else w) v)) ∧
      omult oppN (carry (fun w : WayN 1 => if w.2.1 then (w.1, !w.2.2, w.2.1) else w)
          (pairDrawing oppN ((0 : Fin 1), true, false))) ≠
        omult oppN (carry (fun w : WayN 1 => if w.2.1 then (w.1, !w.2.2, w.2.1) else w) 0) := by
  have hx : (fun w : WayN 1 => if w.2.1 then (w.1, !w.2.2, w.2.1) else w) (oppN ((0 : Fin 1), true, false)) ≠
      oppN ((fun w : WayN 1 => if w.2.1 then (w.1, !w.2.2, w.2.1) else w) ((0 : Fin 1), true, false)) := by
    decide
  exact ⟨fun h => hx (h _), (a_map_that_does_not_respect_the_twin_breaks_one_oriented_multiplicity oppN _
    oppN_oppN oppN_ne _ hx).2⟩

end APFSib.MobiusOccupant.TwinRespect
