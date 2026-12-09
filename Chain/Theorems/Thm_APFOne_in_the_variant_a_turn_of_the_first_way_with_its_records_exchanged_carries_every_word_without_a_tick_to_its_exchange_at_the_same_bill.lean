/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_variant_a_turn_of_the_first_way_with_its_records_exchanged_carries_every_word_without_a_tick_to_its_exchange_at_the_same_bill
title: Step 2. In the variant, the first way turned at a place with its own records there exchanged carries every fragment other than a tick, and every word without a tick, to the same with that way's readings and makings there exchanged, at the same bill; the tie's records and readings are not exchanged, and that way's own are
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 06:27 Pacific: "Proceed" (step 2). Def_APFOne_TheVariantTurnedWithItsWaysRecordsExchanged.
 Pass 230 (the making of the tie commutes with a turn). Pass 229 (what is open after a turn).
status: Every statement is about the SUPPLIED variant of the grid half. Nothing is derived from the inputs.
 Not shown: the second way's turn (the same with the roles exchanged); words with a tick (the grid's tick
 runs the turn rule and does not carry a way through a link; pass 231's hop does, in its own state).
statement: in words.
 1. Exchanging the first way's records at a place twice leaves every record; a record of the first way there
    goes to its other side, and every other record stays.
 2. Recording after exchanging is exchanging after recording the exchanged record.
 3. Gaining a side of the first way after its turn is turning after gaining the other side; gaining a side
    of the second way commutes with the turn.
 4. A making by either way, after the turn, is the turn after the exchanged making.
 5. A fragment other than a tick runs after the map exactly when its exchange ran before.
 6. A fragment other than a tick, after the map, leaves the map of what its exchange left.
 7. A word without a tick runs from the map of a state exactly when its exchange runs from the state, and
    ends at the map of where the exchange ends.
 8. A fragment and its exchange keep equally many records.
 9. The first way's own readings at the place see the map, exchanged; the tie's readings do not.
 10. What a word's exchange keeps is what the word keeps, exchanged; so the two keep equally many records and
     bill the same.
 11. So a word without a tick can follow the map of a state, at a bill no more than capacity, exactly when
     its exchange can follow the state.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheVariantTurnedWithItsWaysRecordsExchanged
import Theorems.Thm_APFOne_in_the_variant_with_links_a_turn_keeps_which_makings_of_the_tie_can_run_and_commutes_with_every_making_of_the_tie_while_a_ways_own_side_is_still_seen

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation

namespace APFOne.Linked

/-- 1. Exchanging twice leaves every record. -/
theorem recSwap_twice (p : V3) (r : APFPaper6.TiedGrid.Rc) : recSwap p (recSwap p r) = r := by
  rcases r with ⟨w, q, k, s⟩ | r
  · by_cases h : w = true ∧ q = p
    · simp [recSwap, h]
    · simp [recSwap, h]
  · rfl

theorem recSwap_way (p : V3) (w : Bool) (c : APFPaper6.TiedGrid.Ctx) (q : V3) (s : Bool) :
    recSwap p (APFPaper6.TiedGrid.wayRec w c q s) =
      APFPaper6.TiedGrid.wayRec w c q (if w = true ∧ q = p then !s else s) := by
  by_cases h : w = true ∧ q = p
  · simp [recSwap, APFPaper6.TiedGrid.wayRec, APFPaper6.TwoWaysGrid.recAt, h]
  · simp [recSwap, APFPaper6.TiedGrid.wayRec, APFPaper6.TwoWaysGrid.recAt, h]

theorem recSwap_pair (p : V3) (c : APFPaper6.TiedGrid.Ctx) (q : V3) (u : Bool) :
    recSwap p (APFPaper6.TiedGrid.pairRec c q u) = APFPaper6.TiedGrid.pairRec c q u := rfl

/-- 2. Recording after exchanging is exchanging after recording the exchanged record. -/
theorem update_after_recSwap (p : V3) (f : APFPaper6.TiedGrid.Rc → Bool) (a : APFPaper6.TiedGrid.Rc)
    (v : Bool) : (Function.update f a v) ∘ recSwap p = Function.update (f ∘ recSwap p) (recSwap p a) v := by
  funext r
  by_cases hr : r = recSwap p a
  · subst hr
    simp [Function.update_apply, recSwap_twice]
  · have : recSwap p r ≠ a := fun h => hr (by rw [← h, recSwap_twice])
    simp [Function.update_apply, hr, this]

/-- 3. Gaining after a turn. -/
theorem gaining_after_turning_the_first_way (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.gainFirst s (APFOne.TheRing.turnFirst J) =
        APFOne.TheRing.turnFirst (APFPaper6.TwoWays.gainFirst (!s) J) ∧
      APFPaper6.TwoWays.gainSecond s (APFOne.TheRing.turnFirst J) =
        APFOne.TheRing.turnFirst (APFPaper6.TwoWays.gainSecond s J) := by
  rw [APFOne.TheRing.turnFirst_eq, APFOne.TheRing.turnFirst_eq, APFOne.TheRing.turnFirst_eq]
  cases s <;> exact ⟨rfl, rfl⟩

/-- 4. A making by either way, after the turn, is the turn after the exchanged making. -/
theorem a_making_after_the_turn_is_the_turn_after_the_exchanged_making (p p' : V3) (s : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeFirstF p' s (turnField true p Ψ) =
        turnField true p (APFPaper6.TwoWaysGrid.madeFirstF p' (if p' = p then !s else s) Ψ) ∧
      APFPaper6.TwoWaysGrid.madeSecondF p' s (turnField true p Ψ) =
        turnField true p (APFPaper6.TwoWaysGrid.madeSecondF p' s Ψ) := by
  have g := gaining_after_turning_the_first_way
  constructor
  · funext a q
    simp only [APFPaper6.TwoWaysGrid.madeFirstF, turnField, if_true]
    by_cases hp : p' = p
    · subst hp
      by_cases ha : a = p' <;> simp [ha, (g _ _).1, turnFirst_zero]
    · by_cases ha : a = p'
      · subst ha; simp [hp]
      · have hp' : ¬ p = p' := fun h => hp h.symm
        by_cases hb : a = p
        · subst hb; simp [ha, hp, hp', turnFirst_zero]
        · simp [ha, hb, turnFirst_zero]
  · funext a b
    simp only [APFPaper6.TwoWaysGrid.madeSecondF, turnField, if_true]
    by_cases ha : a = p <;> by_cases hb : b = p' <;> simp [ha, hb, (g _ _).2, turnFirst_zero]

/-- 5. A fragment other than a tick runs after the map exactly when its exchange ran before. -/
theorem a_fragment_runs_after_the_map_exactly_when_its_exchange_ran_before (p : V3)
    {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) (hf : isTick f = false) (x : SL) :
    runsL f (gauge1 p x) ↔ runsL (exch1 p f) x := by
  cases f with
  | rd w' p' s =>
    show (x.1.1 ∘ recSwap p) (APFPaper6.TiedGrid.wayRec w' g p' s) = true ↔ _
    simp only [Function.comp, recSwap_way]
    rfl
  | rdPair p' u => exact Iff.rfl
  | mk w' p' s =>
    show APFPaper6.TwoWaysGrid.openAt w' p' s (turnField true p x.1.2) ↔
      APFPaper6.TwoWaysGrid.openAt w' p' (if w' = true ∧ p' = p then !s else s) x.1.2
    rw [show turnField true p x.1.2 = fun a b => if a = p then APFOne.TheRing.turnFirst (x.1.2 a b)
      else x.1.2 a b from rfl]
    cases w'
    · simp only [APFPaper6.TwoWaysGrid.openAt, Bool.false_eq_true, false_and, if_false]
      exact APFOne.TheLink.open_second_after_turning_the_first_way p p' s x.1.2
    · simp only [APFPaper6.TwoWaysGrid.openAt, true_and]
      exact APFOne.TheLink.open_first_after_turning_the_first_way p p' s x.1.2
  | mkPair p' u =>
    exact in_the_variant_a_turn_keeps_which_makings_of_the_tie_can_run true p g p' u x
  | tick1 => exact Bool.noConfusion hf
  | tick2 => exact Bool.noConfusion hf

/-- 6. A fragment other than a tick, after the map, leaves the map of what its exchange left. -/
theorem a_fragment_after_the_map_leaves_the_map_of_what_its_exchange_left (p : V3)
    {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) (hf : isTick f = false) (x : SL) :
    actL f (gauge1 p x) = gauge1 p (actL (exch1 p f) x) := by
  cases f with
  | rd w' p' s => rfl
  | rdPair p' u => rfl
  | mk w' p' s =>
    have hs : (if w' = true ∧ p' = p then !(if w' = true ∧ p' = p then !s else s)
        else (if w' = true ∧ p' = p then !s else s)) = s := by
      by_cases h : w' = true ∧ p' = p <;> simp [h]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show Function.update (x.1.1 ∘ recSwap p) (APFPaper6.TiedGrid.wayRec w' g p' s) true =
        (Function.update x.1.1 (APFPaper6.TiedGrid.wayRec w' g p' (if w' = true ∧ p' = p then !s else s))
          true) ∘ recSwap p
      rw [update_after_recSwap, recSwap_way, hs]
    · show APFPaper6.TwoWaysGrid.madeF w' p' s (turnField true p x.1.2) =
        turnField true p (APFPaper6.TwoWaysGrid.madeF w' p' (if w' = true ∧ p' = p then !s else s) x.1.2)
      cases w'
      · simp only [APFPaper6.TwoWaysGrid.madeF, Bool.false_eq_true, false_and, if_false]
        exact (a_making_after_the_turn_is_the_turn_after_the_exchanged_making p p' s x.1.2).2
      · simp only [APFPaper6.TwoWaysGrid.madeF, true_and]
        exact (a_making_after_the_turn_is_the_turn_after_the_exchanged_making p p' s x.1.2).1
  | mkPair p' u =>
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show Function.update (x.1.1 ∘ recSwap p) (APFPaper6.TiedGrid.pairRec g p' u) true =
        (Function.update x.1.1 (APFPaper6.TiedGrid.pairRec g p' u) true) ∘ recSwap p
      rw [update_after_recSwap, recSwap_pair]
    · have h := congrArg (fun y : SL => y.1.2)
        (in_the_variant_a_turn_and_a_making_of_the_tie_commute true p g p' u x)
      exact h
  | tick1 => exact Bool.noConfusion hf
  | tick2 => exact Bool.noConfusion hf

/-- 7. A word without a tick runs from the map of a state exactly when its exchange runs from the state,
and ends at the map of where the exchange ends. -/
theorem a_word_without_a_tick_runs_from_the_map_exactly_as_its_exchange_runs (p : V3)
    {g h : APFPaper6.TiedGrid.Ctx} (w : Word APFPaper6.TiedGrid.Fr g h) (hw : NoTick w) (x z : SL) :
    Executes stepL w (gauge1 p x) z ↔ ∃ y, z = gauge1 p y ∧ Executes stepL (exchWord1 p w) x y := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f w ih =>
    obtain ⟨hf, hw'⟩ := hw
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [a_fragment_after_the_map_leaves_the_map_of_what_its_exchange_left p f hf x] at h2
      obtain ⟨y', rfl, h3⟩ := (ih hw' _).1 h2
      exact ⟨y', rfl, _, ⟨(a_fragment_runs_after_the_map_exactly_when_its_exchange_ran_before p f hf x).1 h1,
        rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨(a_fragment_runs_after_the_map_exactly_when_its_exchange_ran_before p f hf x).2 h1, rfl⟩, ?_⟩
      rw [a_fragment_after_the_map_leaves_the_map_of_what_its_exchange_left p f hf x]
      exact (ih hw' _).2 ⟨y, rfl, h3⟩

/-- 8. A fragment and its exchange keep equally many records. -/
theorem a_fragment_and_its_exchange_keep_equally_many_records (p : V3) {g h : APFPaper6.TiedGrid.Ctx}
    (f : APFPaper6.TiedGrid.Fr g h) : (APFPaper6.TiedGrid.kf (exch1 p f)).card = (APFPaper6.TiedGrid.kf f).card := by
  cases f <;> rfl

/-- 9. The first way's own readings at the place see the map, exchanged; the tie's readings do not. -/
theorem the_first_ways_readings_there_see_the_map_and_the_ties_do_not (p : V3) (g : APFPaper6.TiedGrid.Ctx)
    (s : Bool) (q : V3) (u : Bool) (x : SL) :
    APFPaper6.TiedGrid.readSide g (Sum.inl (true, p, s)) (gauge1 p x).1 =
        APFPaper6.TiedGrid.readSide g (Sum.inl (true, p, !s)) x.1 ∧
      APFPaper6.TiedGrid.readSide g (Sum.inr (q, u)) (gauge1 p x).1 =
        APFPaper6.TiedGrid.readSide g (Sum.inr (q, u)) x.1 := by
  refine ⟨?_, rfl⟩
  show (x.1.1 ∘ recSwap p) (APFPaper6.TiedGrid.wayRec true g p s) = _
  simp only [Function.comp, recSwap_way, true_and, if_true]
  rfl

theorem recSwap_injective (p : V3) : Function.Injective (recSwap p) :=
  Function.LeftInverse.injective (recSwap_twice p)

theorem kf_exch1 (p : V3) {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) :
    APFPaper6.TiedGrid.kf (exch1 p f) = (APFPaper6.TiedGrid.kf f).image (recSwap p) := by
  cases f <;> simp [APFPaper6.TiedGrid.kf, exch1, recSwap_way, recSwap_pair]

theorem kept_by_an_exchanged_word (p : V3) (g' : APFPaper6.TiedGrid.Ctx) {g h : APFPaper6.TiedGrid.Ctx}
    (w : Word APFPaper6.TiedGrid.Fr g h) :
    keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g' (exchWord1 p w) =
      (keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g' w).image
        (recSwap p) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    show APFPaper6.TiedGrid.kf (exch1 p f) ∪ _ = (APFPaper6.TiedGrid.kf f ∪ _).image (recSwap p)
    rw [Finset.image_union, kf_exch1, ih]

/-- 10. What a word's exchange keeps is what the word keeps, exchanged, and the two bill the same. -/
theorem a_words_exchange_keeps_what_it_keeps_exchanged_and_bills_the_same (p : V3)
    {g h : APFPaper6.TiedGrid.Ctx} (w : Word APFPaper6.TiedGrid.Fr g h) :
    keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g (exchWord1 p w) =
        (keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g w).image
          (recSwap p) ∧
      APFPaper6.TiedGrid.calibration g (APFPaper6.TiedGrid.resource g ⟨h, exchWord1 p w⟩) =
        APFPaper6.TiedGrid.calibration g (APFPaper6.TiedGrid.resource g ⟨h, w⟩) := by
  have key := kept_by_an_exchanged_word p g w
  refine ⟨key, ?_⟩
  show (((keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g
      (exchWord1 p w)).card : ℕ) : NNReal) = (((keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc)
      APFPaper6.TiedGrid.keptFrag g w).card : ℕ) : NNReal)
  rw [key, Finset.card_image_of_injective _ (recSwap_injective p)]

/-- 11. A word without a tick can follow the map of a state exactly when its exchange can follow the state. -/
theorem a_word_without_a_tick_can_follow_the_map_exactly_when_its_exchange_can_follow_the_state (C : NNReal)
    (p : V3) (g h : APFPaper6.TiedGrid.Ctx) (w : Word APFPaper6.TiedGrid.Fr g h) (hw : NoTick w) (x : SL) :
    InClassL C g (gauge1 p x) ⟨h, w⟩ ↔ InClassL C g x ⟨h, exchWord1 p w⟩ := by
  unfold InClassL Cont
  rw [(a_words_exchange_keeps_what_it_keeps_exchanged_and_bills_the_same p w).2]
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (a_word_without_a_tick_runs_from_the_map_exactly_as_its_exchange_runs p w hw x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨gauge1 p y, (a_word_without_a_tick_runs_from_the_map_exactly_as_its_exchange_runs p w hw x _).2
      ⟨y, rfl, hy⟩⟩, hb⟩

end APFOne.Linked
