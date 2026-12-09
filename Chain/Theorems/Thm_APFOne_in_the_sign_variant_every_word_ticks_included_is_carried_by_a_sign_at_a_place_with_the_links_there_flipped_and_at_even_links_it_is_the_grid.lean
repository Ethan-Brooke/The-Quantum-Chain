/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_sign_variant_every_word_ticks_included_is_carried_by_a_sign_at_a_place_with_the_links_there_flipped_and_at_even_links_it_is_the_grid
title: Call 33 (c), the test, passed. In the sign variant, a way's number at a place times minus one, with that way's links into and out of the place flipped, carries every word, ticks included, to itself; no reading sees it; at even links the sign variant is the grid; so every state reached from even links by signs has what can follow the grid state has
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 07:13 Pacific: "Yes test c". The note of pass 234, call 33 and
 section 2. Def_APFOne_TheSignVariantAWaysNumberTimesMinusOneAtAPlaceAndATickThatReadsSignedLinksBetweenPlaces.
 Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks (the places behind and ahead). On general
 knowledge, a Z2 gauge coupled to a field on a lattice (Wegner, J. Math. Phys. 12, 2259, 1971).
status: Every statement is about the SUPPLIED sign variant. Nothing is derived from the inputs. Not shown:
 that a loop of links with an odd count of odd links is never reached from even links by signs.
statement: in words.
 1. Times minus one twice leaves a number; a number is nought exactly when its negative is; the relay and
    the field rule pass a sign through.
 2. A place is neither the place behind it nor the place ahead of it; the place ahead is not the place
    behind; going behind is one to one.
 3. The signed field rule after a sign at a place, with the links into and out of it flipped, is the sign at
    that place after the rule.
 4. So each way's signed tick carries that way's sign with its links flipped, and commutes with the other
    way's sign.
 5. A sign is seen by no side being open: each way's, and the pair's.
 6. A making by either way, and the making of the tie, commute with a sign.
 7. Every fragment runs after a sign exactly when it ran before, and leaves the sign of what it left.
 8. Every word runs after a sign exactly as it ran before, and ends at the sign of where it ended.
 9. So what can follow is unchanged by a sign, at any capacity, and no record is changed by one.
 10. At even links the signed ticks are the grid's, and the sign variant runs as the grid.
 11. So a state reached from even links by any list of signs has, at any capacity, what can follow the grid
     state has.
 12. The links do work: without them, the grid's tick of the first way does not carry a sign at a place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheSignVariantAWaysNumberTimesMinusOneAtAPlaceAndATickThatReadsSignedLinksBetweenPlaces
import Theorems.Thm_APFPaper6_marks_on_the_grid_a_way_between_places_meets_marks

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation

namespace APFOne.Signed

/-- 1. Times minus one twice leaves a number. -/
theorem negN_negN (q : Num4) : negN (negN q) = q := by
  cases q; simp [negN]

theorem negN_eq_zero (q : Num4) : negN q = ⟨0, 0, 0, 0⟩ ↔ q = ⟨0, 0, 0, 0⟩ := by
  cases q; simp [negN]

theorem negJ_eq_zeroJ (J : APFPaper6.TwoWays.Joint2) :
    negJ J = APFPaper6.TwoWaysGrid.zeroJ ↔ J = APFPaper6.TwoWaysGrid.zeroJ := by
  obtain ⟨A, B⟩ := J
  simp only [negJ, APFPaper6.TwoWaysGrid.zeroJ, Prod.mk.injEq, negN_eq_zero]

theorem negJ_zeroJ : negJ APFPaper6.TwoWaysGrid.zeroJ = APFPaper6.TwoWaysGrid.zeroJ := by
  simp [negJ, negN, APFPaper6.TwoWaysGrid.zeroJ]

theorem relay_negN (q : Num4) : APFPaper6.MarkWorld.relay (negN q) = negN (APFPaper6.MarkWorld.relay q) := by
  cases q; simp only [APFPaper6.MarkWorld.relay, negN]; ext <;> simp <;> ring

theorem sg_not (b : Bool) (q : Num4) : sg (!b) q = negN (sg b q) := by
  cases b <;> simp [sg, negN_negN]

theorem sg_negN (b : Bool) (q : Num4) : sg b (negN q) = negN (sg b q) := by
  cases b <;> simp [sg]

theorem assemble_negN (X Y : Num4) : assemble (negN X) (negN Y) = negN (assemble X Y) := by
  simp only [assemble, relay_negN]; rfl

theorem swapJ_negJ (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.swapJ (negJ J) = negJ (APFPaper6.TwoWaysGrid.swapJ J) := rfl

theorem swapJ_negN_pair (X Y : Num4) :
    APFPaper6.TwoWaysGrid.swapJ (negN X, negN Y) = negJ (APFPaper6.TwoWaysGrid.swapJ (X, Y)) := rfl

/-- The signed field rule on a field times minus one. -/
theorem the_signed_rule_on_a_field_times_minus_one (k : Fin 3) (l : V3 → Bool) (ψ : V3 → Num4) :
    tickFieldS k l (fun a => negN (ψ a)) = fun a => negN (tickFieldS k l ψ a) := by
  funext a; simp only [tickFieldS, sg_negN, assemble_negN]

/-- 2. Places. -/
theorem behind_ne (k : Fin 3) (p : V3) : APFPaper6.MarkGrid.behind k p ≠ p := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl
  · intro h; have h' := congrArg V3.x h; rw [APFPaper6.MarkGrid.behind_zero] at h'; simp at h'
  · intro h; have h' := congrArg V3.y h; rw [APFPaper6.MarkGrid.behind_one] at h'; simp at h'
  · intro h; have h' := congrArg V3.z h; rw [APFPaper6.MarkGrid.behind_two] at h'; simp at h'

theorem ahead_ne (k : Fin 3) (p : V3) : APFPaper6.MarkGrid.ahead k p ≠ p := by
  rcases APFPaper6.MarkGrid.every_axis k with rfl | rfl | rfl
  · intro h; have h' := congrArg V3.x h; rw [APFPaper6.MarkGrid.ahead_zero] at h'; simp at h'
  · intro h; have h' := congrArg V3.y h; rw [APFPaper6.MarkGrid.ahead_one] at h'; simp at h'
  · intro h; have h' := congrArg V3.z h; rw [APFPaper6.MarkGrid.ahead_two] at h'; simp at h'

theorem behind_inj (k : Fin 3) {a b : V3} (h : APFPaper6.MarkGrid.behind k a = APFPaper6.MarkGrid.behind k b) :
    a = b := by
  have := congrArg (APFPaper6.MarkGrid.ahead k) h
  rwa [APFPaper6.MarkGrid.the_place_ahead_of_the_place_behind,
    APFPaper6.MarkGrid.the_place_ahead_of_the_place_behind] at this

theorem ahead_ne_behind (k : Fin 3) (p : V3) : APFPaper6.MarkGrid.ahead k p ≠ APFPaper6.MarkGrid.behind k p := by
  intro h
  have := congrArg (APFPaper6.MarkGrid.ahead k) h
  rw [APFPaper6.MarkGrid.the_place_ahead_of_the_place_behind] at this
  exact APFPaper6.MarkGrid.a_place_is_not_two_ahead_of_itself k p this

/-- 3. The signed field rule after a sign at a place, with the links into and out of it flipped, is the
sign at that place after the rule. -/
theorem the_signed_rule_after_a_sign_at_a_place (k : Fin 3) (p : V3) (l : V3 → Bool) (ψ : V3 → Num4) :
    tickFieldS k (flip1 k p l) (sgnAt p ψ) = sgnAt p (tickFieldS k l ψ) := by
  funext a
  simp only [tickFieldS, sgnAt, flip1]
  by_cases ha : a = p
  · subst ha
    have h1 : ¬ APFPaper6.MarkGrid.behind k a = a := behind_ne k a
    have h2 : ¬ APFPaper6.MarkGrid.ahead k a = a := ahead_ne k a
    simp only [h1, h2, true_or, or_true, if_true, if_false]
    rw [sg_not, sg_not, assemble_negN]
  · by_cases hA : a = APFPaper6.MarkGrid.ahead k p
    · subst hA
      have h1 : ¬ APFPaper6.MarkGrid.ahead k p = APFPaper6.MarkGrid.behind k p := ahead_ne_behind k p
      have h2 : ¬ APFPaper6.MarkGrid.ahead k (APFPaper6.MarkGrid.ahead k p) = p :=
        APFPaper6.MarkGrid.a_place_is_not_two_ahead_of_itself k p
      rw [APFPaper6.MarkGrid.the_place_behind_the_place_ahead]
      simp only [ha, h1, h2, true_or, or_false, if_true, if_false]
      rw [sg_not, sg_negN, negN_negN]
    · by_cases hB : a = APFPaper6.MarkGrid.behind k p
      · subst hB
        have h1 : ¬ APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.behind k p) = p :=
          APFPaper6.MarkGrid.a_place_is_not_two_behind_itself k p
        have h2 : ¬ APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.behind k p) = APFPaper6.MarkGrid.behind k p :=
          fun h => behind_ne k p (behind_inj k h)
        rw [APFPaper6.MarkGrid.the_place_ahead_of_the_place_behind]
        simp only [ha, h1, h2, or_true, or_self, if_true, if_false]
        rw [sg_not, sg_negN, negN_negN]
      · have h1 : ¬ APFPaper6.MarkGrid.behind k a = p := by
          intro h; apply hA; rw [← h, APFPaper6.MarkGrid.the_place_ahead_of_the_place_behind]
        have h2 : ¬ APFPaper6.MarkGrid.behind k a = APFPaper6.MarkGrid.behind k p := fun h => ha (behind_inj k h)
        have h3 : ¬ APFPaper6.MarkGrid.ahead k a = p := by
          intro h; apply hB; rw [← h, APFPaper6.MarkGrid.the_place_behind_the_place_ahead]
        simp only [ha, hB, h1, h2, h3, or_self, if_false]

/-- 4. Each way's signed tick carries that way's sign with its links flipped. -/
theorem the_first_ways_signed_tick_carries_its_sign (k : Fin 3) (p : V3) (L : Links)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickFirstS k (flipAround p L) (signField true p Ψ) = signField true p (tickFirstS k L Ψ) := by
  funext a q
  have e1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (signField true p Ψ p' q)).1) =
      sgnAt p (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) := by
    funext p'; by_cases h : p' = p <;> simp [signField, sgnAt, h] <;> rfl
  have e2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (signField true p Ψ p' q)).2) =
      sgnAt p (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) := by
    funext p'; by_cases h : p' = p <;> simp [signField, sgnAt, h] <;> rfl
  simp only [tickFirstS, flipAround]
  rw [e1, e2, the_signed_rule_after_a_sign_at_a_place, the_signed_rule_after_a_sign_at_a_place]
  by_cases ha : a = p
  · simp only [signField, sgnAt, ha, if_true, swapJ_negN_pair, tickFirstS]
  · simp only [signField, sgnAt, ha, if_false, tickFirstS]

theorem the_second_ways_signed_tick_carries_its_sign (k : Fin 3) (p : V3) (L : Links)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickSecondS k (flipAround p L) (signField false p Ψ) = signField false p (tickSecondS k L Ψ) := by
  funext a q
  have e1 : (fun q' => (signField false p Ψ a q').1) = sgnAt p (fun q' => (Ψ a q').1) := by
    funext q'; by_cases h : q' = p <;> simp [signField, sgnAt, h, negJ]
  have e2 : (fun q' => (signField false p Ψ a q').2) = sgnAt p (fun q' => (Ψ a q').2) := by
    funext q'; by_cases h : q' = p <;> simp [signField, sgnAt, h, negJ]
  simp only [tickSecondS, flipAround]
  rw [e1, e2, the_signed_rule_after_a_sign_at_a_place, the_signed_rule_after_a_sign_at_a_place]
  by_cases hq : q = p
  · simp only [signField, sgnAt, hq, if_true, negJ, tickSecondS]
  · simp only [signField, sgnAt, hq, if_false, tickSecondS]

/-- Each way's signed tick commutes with the other way's sign. -/
theorem the_first_ways_signed_tick_commutes_with_the_second_ways_sign (k : Fin 3) (p : V3) (L : Links)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickFirstS k L (signField false p Ψ) = signField false p (tickFirstS k L Ψ) := by
  funext a q
  by_cases hq : q = p
  · subst hq
    have e1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (signField false q Ψ p' q)).1) =
        fun p' => negN (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1 := by
      funext p'; simp [signField]; rfl
    have e2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (signField false q Ψ p' q)).2) =
        fun p' => negN (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2 := by
      funext p'; simp [signField]; rfl
    simp only [tickFirstS]
    rw [e1, e2, the_signed_rule_on_a_field_times_minus_one, the_signed_rule_on_a_field_times_minus_one]
    simp only [signField, if_true, swapJ_negN_pair, tickFirstS]
  · simp [tickFirstS, signField, hq]

theorem the_second_ways_signed_tick_commutes_with_the_first_ways_sign (k : Fin 3) (p : V3) (L : Links)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickSecondS k L (signField true p Ψ) = signField true p (tickSecondS k L Ψ) := by
  funext a q
  by_cases ha : a = p
  · subst ha
    have e1 : (fun q' => (signField true a Ψ a q').1) = fun q' => negN (Ψ a q').1 := by
      funext q'; simp [signField, negJ]
    have e2 : (fun q' => (signField true a Ψ a q').2) = fun q' => negN (Ψ a q').2 := by
      funext q'; simp [signField, negJ]
    simp only [tickSecondS]
    rw [e1, e2, the_signed_rule_on_a_field_times_minus_one, the_signed_rule_on_a_field_times_minus_one]
    simp only [signField, if_true, negJ, tickSecondS]
  · simp [tickSecondS, signField, ha]

/-- 5. A sign is seen by no side being open. -/
theorem firstOpen_negJ (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.firstOpen s (negJ J) ↔ APFPaper6.TwoWays.firstOpen s J := by
  cases s <;> simp [APFPaper6.TwoWays.firstOpen, negJ, negN_eq_zero]

theorem secondOpen_negJ (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.secondOpen s (negJ J) ↔ APFPaper6.TwoWays.secondOpen s J := by
  cases s <;> simp [APFPaper6.TwoWays.secondOpen, APFPaper6.MarkWorld.SideOpen, negJ, negN]

theorem gainPair_negJ (u : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.gainPair u (negJ J) = negJ (APFPaper6.TwoWaysGrid.gainPair u J) := by
  cases u <;> simp [APFPaper6.TwoWaysGrid.gainPair, negJ, negN]

theorem pairOpen_negJ (u : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.pairOpen u (negJ J) ↔ APFPaper6.TwoWaysGrid.pairOpen u J := by
  simp only [APFPaper6.TwoWaysGrid.pairOpen, gainPair_negJ, ne_eq, negJ_eq_zeroJ]

theorem open_after_a_sign (w : Bool) (p : V3) (w' : Bool) (p' : V3) (s : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openAt w' p' s (signField w p Ψ) ↔ APFPaper6.TwoWaysGrid.openAt w' p' s Ψ := by
  cases w <;> cases w' <;>
    simp only [APFPaper6.TwoWaysGrid.openAt, APFPaper6.TwoWaysGrid.openFirstAt,
      APFPaper6.TwoWaysGrid.openSecondAt, signField] <;>
    exact exists_congr fun q => by split_ifs <;> simp [firstOpen_negJ, secondOpen_negJ]

theorem the_pair_open_after_a_sign (w : Bool) (p p' : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openPairAt p' u (signField w p Ψ) ↔ APFPaper6.TwoWaysGrid.openPairAt p' u Ψ := by
  cases w <;> simp only [APFPaper6.TwoWaysGrid.openPairAt, signField] <;> split_ifs <;>
    simp [pairOpen_negJ]

/-- 6. A making by either way, and the making of the tie, commute with a sign. -/
theorem gainFirst_negJ (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.gainFirst s (negJ J) = negJ (APFPaper6.TwoWays.gainFirst s J) := by
  cases s <;> simp [APFPaper6.TwoWays.gainFirst, negJ, negN]

theorem gainSecond_negJ (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.gainSecond s (negJ J) = negJ (APFPaper6.TwoWays.gainSecond s J) := by
  cases s <;> simp [APFPaper6.TwoWays.gainSecond, APFPaper6.MarkWorld.partOn, negJ, negN]

theorem a_making_after_a_sign (w : Bool) (p : V3) (w' : Bool) (p' : V3) (s : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeF w' p' s (signField w p Ψ) = signField w p (APFPaper6.TwoWaysGrid.madeF w' p' s Ψ) := by
  funext a b
  cases w <;> cases w' <;>
    simp only [APFPaper6.TwoWaysGrid.madeF, APFPaper6.TwoWaysGrid.madeFirstF,
      APFPaper6.TwoWaysGrid.madeSecondF, signField] <;>
    split_ifs <;> simp_all [gainFirst_negJ, gainSecond_negJ, negJ_zeroJ]

theorem the_ties_making_after_a_sign (w : Bool) (p p' : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madePairF p' u (signField w p Ψ) =
      signField w p (APFPaper6.TwoWaysGrid.madePairF p' u Ψ) := by
  funext a b
  cases w <;> simp only [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, signField] <;>
    split_ifs <;> simp_all [gainPair_negJ, negJ_zeroJ]

/-- 7. Every fragment runs after a sign exactly when it ran before. -/
theorem a_fragment_runs_after_a_sign_exactly_when_it_ran (w : Bool) (p : V3) {g h : APFPaper6.TiedGrid.Ctx}
    (f : APFPaper6.TiedGrid.Fr g h) (x : SS) : runsS f (gaugeS w p x) ↔ runsS f x := by
  cases f with
  | rd w' p' s => exact Iff.rfl
  | rdPair p' u => exact Iff.rfl
  | mk w' p' s => exact open_after_a_sign w p w' p' s x.1.2
  | mkPair p' u => exact the_pair_open_after_a_sign w p p' u x.1.2
  | tick1 => exact Iff.rfl
  | tick2 => exact Iff.rfl

/-- Every fragment after a sign leaves the sign of what it left. -/
theorem a_fragment_after_a_sign_leaves_the_sign_of_what_it_left (w : Bool) (p : V3)
    {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) (x : SS) :
    actS f (gaugeS w p x) = gaugeS w p (actS f x) := by
  cases f with
  | rd w' p' s => rfl
  | rdPair p' u => rfl
  | mk w' p' s =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact a_making_after_a_sign w p w' p' s x.1.2
  | mkPair p' u =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    exact the_ties_making_after_a_sign w p p' u x.1.2
  | tick1 =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    cases w
    · exact the_first_ways_signed_tick_commutes_with_the_second_ways_sign (g.1 + 1) p x.2.1 x.1.2
    · exact the_first_ways_signed_tick_carries_its_sign (g.1 + 1) p x.2.1 x.1.2
  | tick2 =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    cases w
    · exact the_second_ways_signed_tick_carries_its_sign (g.2 + 1) p x.2.2 x.1.2
    · exact the_second_ways_signed_tick_commutes_with_the_first_ways_sign (g.2 + 1) p x.2.2 x.1.2

/-- 8. Every word runs after a sign exactly as it ran before. -/
theorem a_word_runs_after_a_sign_exactly_as_it_ran (w : Bool) (p : V3) {g h : APFPaper6.TiedGrid.Ctx}
    (ws : Word APFPaper6.TiedGrid.Fr g h) (x z : SS) :
    Executes stepS ws (gaugeS w p x) z ↔ ∃ y, z = gaugeS w p y ∧ Executes stepS ws x y := by
  induction ws generalizing x with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f ws ih =>
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [a_fragment_after_a_sign_leaves_the_sign_of_what_it_left w p f x] at h2
      obtain ⟨y', rfl, h3⟩ := (ih _).1 h2
      exact ⟨y', rfl, _, ⟨(a_fragment_runs_after_a_sign_exactly_when_it_ran w p f x).1 h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨(a_fragment_runs_after_a_sign_exactly_when_it_ran w p f x).2 h1, rfl⟩, ?_⟩
      rw [a_fragment_after_a_sign_leaves_the_sign_of_what_it_left w p f x]
      exact (ih _).2 ⟨y, rfl, h3⟩

/-- 9. What can follow is unchanged by a sign, at any capacity, and no record is changed by one. -/
theorem what_can_follow_is_unchanged_by_a_sign (C : NNReal) (w : Bool) (p : V3) (g : APFPaper6.TiedGrid.Ctx)
    (x : SS) (W : WordFrom APFPaper6.TiedGrid.Fr g) :
    InClassS C g (gaugeS w p x) W ↔ InClassS C g x W := by
  unfold InClassS Cont
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (a_word_runs_after_a_sign_exactly_as_it_ran w p W.2 x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨gaugeS w p y, (a_word_runs_after_a_sign_exactly_as_it_ran w p W.2 x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

theorem no_record_is_changed_by_a_sign (w : Bool) (p : V3) (x : SS) : (gaugeS w p x).1.1 = x.1.1 := rfl

/-- 10. At even links the signed ticks are the grid's, and the sign variant runs as the grid. -/
theorem at_even_links_the_signed_ticks_are_the_grids (k : Fin 3) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickFirstS k (fun _ _ => false) Ψ = APFPaper6.TwoWaysGrid.tickFirst k Ψ ∧
      tickSecondS k (fun _ _ => false) Ψ = APFPaper6.TwoWaysGrid.tickSecond k Ψ := ⟨rfl, rfl⟩

theorem at_even_links_a_word_runs_as_in_the_grid {g h : APFPaper6.TiedGrid.Ctx}
    (ws : Word APFPaper6.TiedGrid.Fr g h) (x : APFPaper6.TiedGrid.St) (z : SS) :
    Executes stepS ws (evenS x) z ↔ ∃ y, z = evenS y ∧ Executes APFPaper6.TiedGrid.step ws x y := by
  have ha : ∀ {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) (x : APFPaper6.TiedGrid.St),
      actS f (evenS x) = evenS (APFPaper6.TiedGrid.act f x) := by
    intro g h f x; cases f <;> rfl
  induction ws generalizing x with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f ws ih =>
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [ha] at h2
      obtain ⟨y', rfl, h3⟩ := (ih _).1 h2
      exact ⟨y', rfl, _, ⟨h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨h1, rfl⟩, ?_⟩
      rw [ha]
      exact (ih _).2 ⟨y, rfl, h3⟩

theorem at_even_links_what_can_follow_is_the_grids (C : NNReal) (g : APFPaper6.TiedGrid.Ctx)
    (x : APFPaper6.TiedGrid.St) (W : WordFrom APFPaper6.TiedGrid.Fr g) :
    InClassS C g (evenS x) W ↔ APFPaper6.TiedGrid.InClass C g x W := by
  unfold InClassS APFPaper6.TiedGrid.InClass Cont
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (at_even_links_a_word_runs_as_in_the_grid W.2 x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨evenS y, (at_even_links_a_word_runs_as_in_the_grid W.2 x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

/-- 11. A state reached from even links by any list of signs has what can follow the grid state has. -/
theorem after_any_signs_from_even_links_what_can_follow_is_the_grids (C : NNReal) (g : APFPaper6.TiedGrid.Ctx)
    (x : APFPaper6.TiedGrid.St) (signs : List (Bool × V3)) (W : WordFrom APFPaper6.TiedGrid.Fr g) :
    InClassS C g (signs.foldr (fun wp y => gaugeS wp.1 wp.2 y) (evenS x)) W ↔
      APFPaper6.TiedGrid.InClass C g x W := by
  induction signs with
  | nil => exact at_even_links_what_can_follow_is_the_grids C g x W
  | cons wp signs ih =>
    rw [List.foldr_cons, what_can_follow_is_unchanged_by_a_sign]
    exact ih

/-- 12. Without the links, the grid's tick of the first way does not carry a sign at a place. -/
theorem without_the_links_the_grids_tick_does_not_carry_a_sign :
    APFPaper6.TwoWaysGrid.tickFirst ((0 : Fin 3) + 1)
        (signField true ⟨0, 0, 0⟩ (fun a b => if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then
          ((⟨1, 0, 0, 0⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4)) else APFPaper6.TwoWaysGrid.zeroJ)) ≠
      signField true ⟨0, 0, 0⟩ (APFPaper6.TwoWaysGrid.tickFirst ((0 : Fin 3) + 1)
        (fun a b => if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then
          ((⟨1, 0, 0, 0⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4)) else APFPaper6.TwoWaysGrid.zeroJ)) := by
  intro h
  have h' := congrFun (congrFun h ⟨0, 1, 0⟩) ⟨0, 0, 0⟩
  revert h'
  decide

end APFOne.Signed
