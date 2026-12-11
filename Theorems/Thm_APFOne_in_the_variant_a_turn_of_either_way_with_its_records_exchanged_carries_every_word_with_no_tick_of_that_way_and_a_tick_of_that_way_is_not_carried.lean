/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_variant_a_turn_of_either_way_with_its_records_exchanged_carries_every_word_with_no_tick_of_that_way_and_a_tick_of_that_way_is_not_carried
title: Step 2 for either way. In the variant, a way turned at a place with its records there exchanged carries every word with no tick of that way to its exchange, at the same bill, the other way's ticks included; and for each way there is a word with one tick of that way that can follow the map of a state while its exchange cannot follow the state
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 06:38 Pacific: "Proceed". The note of pass 233 (what was not
 shown). The plan of pass 231 (the hop in place of the tick). Pass 230 (the making of the tie and a turn).
 Pass 229 (what is open after a turn). Pass 227 (the two turns of a joint). The grid's tick (tickFirst,
 tickSecond, tickField, relay).
status: Every statement is about the SUPPLIED variant of the grid half. Nothing is derived from the inputs.
statement: in words.
 1. Exchanging twice leaves every record; exchanging is one to one; a record of the way at the place goes
    to its other side and every other record stays; recording after exchanging is exchanging after
    recording the exchanged record.
 2. Pass 233's map is this map for the first way.
 3. Gaining a side of the second way after its turn is turning after gaining the other side; gaining a side
    of the first way commutes with the second way's turn.
 4. A making by either way, after a turn of either way, is the turn after the exchanged making.
 5. After a turn of either way, a way can gain a side exactly when it could gain the exchanged side.
 6. A tick of the first way commutes with a turn of the second way, and a tick of the second way with a
    turn of the first.
 7. A fragment runs after the map exactly when its exchange ran before; one that is no tick of the turned
    way leaves, after the map, the map of what its exchange left.
 8. A word with no tick of the turned way runs from the map of a state exactly when its exchange runs from
    the state, and ends at the map of where the exchange ends.
 9. A word's exchange keeps what the word keeps, exchanged, and bills the same.
 10. So a word with no tick of the turned way can follow the map of a state, at a bill no more than
     capacity, exactly when its exchange can follow the state.
 11. The first way's own tick is not carried: a word of one tick of the first way and one making by it, at
     the place ahead, can follow the map of a state at any capacity of at least one, while its exchange
     cannot follow the state at any capacity.
 12. The same for the second way's own tick.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheVariantTurnedAtAPlaceForEitherWayWithThatWaysRecordsExchanged
import Theorems.Thm_APFOne_in_the_variant_a_turn_of_the_first_way_with_its_records_exchanged_carries_every_word_without_a_tick_to_its_exchange_at_the_same_bill

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation

namespace APFOne.Linked

/-- 1. Exchanging twice leaves every record. -/
theorem recSwapW_twice (w : Bool) (p : V3) (r : APFPaper6.TiedGrid.Rc) : recSwapW w p (recSwapW w p r) = r := by
  rcases r with ⟨v, q, k, s⟩ | r
  · by_cases h : v = w ∧ q = p
    · simp [recSwapW, h]
    · simp [recSwapW, h]
  · rfl

theorem recSwapW_injective (w : Bool) (p : V3) : Function.Injective (recSwapW w p) :=
  Function.LeftInverse.injective (recSwapW_twice w p)

theorem recSwapW_way (w : Bool) (p : V3) (w' : Bool) (c : APFPaper6.TiedGrid.Ctx) (q : V3) (s : Bool) :
    recSwapW w p (APFPaper6.TiedGrid.wayRec w' c q s) =
      APFPaper6.TiedGrid.wayRec w' c q (if w' = w ∧ q = p then !s else s) := by
  by_cases h : w' = w ∧ q = p
  · simp [recSwapW, APFPaper6.TiedGrid.wayRec, APFPaper6.TwoWaysGrid.recAt, h]
  · simp [recSwapW, APFPaper6.TiedGrid.wayRec, APFPaper6.TwoWaysGrid.recAt, h]

theorem recSwapW_pair (w : Bool) (p : V3) (c : APFPaper6.TiedGrid.Ctx) (q : V3) (u : Bool) :
    recSwapW w p (APFPaper6.TiedGrid.pairRec c q u) = APFPaper6.TiedGrid.pairRec c q u := rfl

theorem update_after_recSwapW (w : Bool) (p : V3) (f : APFPaper6.TiedGrid.Rc → Bool)
    (a : APFPaper6.TiedGrid.Rc) (v : Bool) :
    (Function.update f a v) ∘ recSwapW w p = Function.update (f ∘ recSwapW w p) (recSwapW w p a) v := by
  funext r
  by_cases hr : r = recSwapW w p a
  · subst hr
    simp [Function.update_apply, recSwapW_twice]
  · have : recSwapW w p r ≠ a := fun h => hr (by rw [← h, recSwapW_twice])
    simp [Function.update_apply, hr, this]

/-- 2. Pass 233's map is this map for the first way. -/
theorem the_map_of_pass_233_is_this_map_for_the_first_way (p : V3) :
    recSwapW true p = recSwap p ∧ gaugeW true p = gauge1 p ∧
      ∀ {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h), exchW true p f = exch1 p f := by
  have hr : recSwapW true p = recSwap p := by
    funext r; rcases r with r | r <;> rfl
  refine ⟨hr, ?_, ?_⟩
  · funext x; simp only [gaugeW, gauge1, hr]
  · intro g h f; cases f <;> rfl

/-- 3. Gaining after a turn of the second way. -/
theorem gaining_after_turning_the_second_way (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.gainSecond s (APFOne.TheRing.turnSecond J) =
        APFOne.TheRing.turnSecond (APFPaper6.TwoWays.gainSecond (!s) J) ∧
      APFPaper6.TwoWays.gainFirst s (APFOne.TheRing.turnSecond J) =
        APFOne.TheRing.turnSecond (APFPaper6.TwoWays.gainFirst s J) := by
  rw [APFOne.TheRing.turnSecond_eq, APFOne.TheRing.turnSecond_eq, APFOne.TheRing.turnSecond_eq]
  cases s <;> exact ⟨rfl, rfl⟩

theorem a_making_after_turning_the_second_way (p p' : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeSecondF p' s (turnField false p Ψ) =
        turnField false p (APFPaper6.TwoWaysGrid.madeSecondF p' (if p' = p then !s else s) Ψ) ∧
      APFPaper6.TwoWaysGrid.madeFirstF p' s (turnField false p Ψ) =
        turnField false p (APFPaper6.TwoWaysGrid.madeFirstF p' s Ψ) := by
  have g := gaining_after_turning_the_second_way
  constructor
  · funext a b
    simp only [APFPaper6.TwoWaysGrid.madeSecondF, turnField, Bool.false_eq_true, if_false]
    by_cases hp : p' = p
    · subst hp
      by_cases hb : b = p' <;> simp [hb, (g _ _).1, turnSecond_zero]
    · by_cases hb : b = p'
      · subst hb; simp [hp]
      · have hp' : ¬ p = p' := fun h => hp h.symm
        by_cases hc : b = p
        · subst hc; simp [hb, hp, hp', turnSecond_zero]
        · simp [hb, hc, turnSecond_zero]
  · funext a b
    simp only [APFPaper6.TwoWaysGrid.madeFirstF, turnField, Bool.false_eq_true, if_false]
    by_cases ha : a = p' <;> by_cases hb : b = p <;> simp [ha, hb, (g _ _).2, turnSecond_zero]

/-- 4. A making by either way, after a turn of either way, is the turn after the exchanged making. -/
theorem a_making_after_a_turn_is_the_turn_after_the_exchanged_making (w : Bool) (p : V3) (w' : Bool)
    (p' : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeF w' p' s (turnField w p Ψ) =
      turnField w p (APFPaper6.TwoWaysGrid.madeF w' p' (if w' = w ∧ p' = p then !s else s) Ψ) := by
  cases w <;> cases w'
  · simpa [APFPaper6.TwoWaysGrid.madeF] using (a_making_after_turning_the_second_way p p' s Ψ).1
  · simpa [APFPaper6.TwoWaysGrid.madeF] using (a_making_after_turning_the_second_way p p' s Ψ).2
  · simpa [APFPaper6.TwoWaysGrid.madeF] using
      (a_making_after_the_turn_is_the_turn_after_the_exchanged_making p p' s Ψ).2
  · simpa [APFPaper6.TwoWaysGrid.madeF] using
      (a_making_after_the_turn_is_the_turn_after_the_exchanged_making p p' s Ψ).1

/-- 5. After a turn of either way, a way can gain a side exactly when it could gain the exchanged side. -/
theorem open_after_a_turn (w : Bool) (p : V3) (w' : Bool) (p' : V3) (s : Bool)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.openAt w' p' s (turnField w p Ψ) ↔
      APFPaper6.TwoWaysGrid.openAt w' p' (if w' = w ∧ p' = p then !s else s) Ψ := by
  cases w
  · rw [show turnField false p Ψ = fun a b => if b = p then APFOne.TheRing.turnSecond (Ψ a b) else Ψ a b
      from rfl]
    cases w'
    · simp only [APFPaper6.TwoWaysGrid.openAt, true_and]
      exact APFOne.TheLink.open_second_after_turning_the_second_way p p' s Ψ
    · simp only [APFPaper6.TwoWaysGrid.openAt, Bool.true_eq_false, false_and, if_false]
      exact APFOne.TheLink.open_first_after_turning_the_second_way p p' s Ψ
  · rw [show turnField true p Ψ = fun a b => if a = p then APFOne.TheRing.turnFirst (Ψ a b) else Ψ a b
      from rfl]
    cases w'
    · simp only [APFPaper6.TwoWaysGrid.openAt, Bool.false_eq_true, false_and, if_false]
      exact APFOne.TheLink.open_second_after_turning_the_first_way p p' s Ψ
    · simp only [APFPaper6.TwoWaysGrid.openAt, true_and]
      exact APFOne.TheLink.open_first_after_turning_the_first_way p p' s Ψ

/-- 6. A tick of the first way commutes with a turn of the second way. -/
theorem a_tick_of_the_first_way_commutes_with_a_turn_of_the_second (k : Fin 3) (p : V3)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.tickFirst k (turnField false p Ψ) =
      turnField false p (APFPaper6.TwoWaysGrid.tickFirst k Ψ) := by
  have hs : ∀ J, APFPaper6.TwoWaysGrid.swapJ (APFOne.TheRing.turnSecond J) =
      ((APFPaper6.TwoWaysGrid.swapJ J).2, (APFPaper6.TwoWaysGrid.swapJ J).1) := by
    intro J; rw [APFOne.TheRing.turnSecond_eq]; rfl
  have key : ∀ A B : Num4, APFPaper6.TwoWaysGrid.swapJ (B, A) =
      APFOne.TheRing.turnSecond (APFPaper6.TwoWaysGrid.swapJ (A, B)) := by
    intro A B; rw [APFOne.TheRing.turnSecond_eq]; rfl
  rw [show turnField false p Ψ = fun a b => if b = p then APFOne.TheRing.turnSecond (Ψ a b) else Ψ a b
    from rfl, show turnField false p (APFPaper6.TwoWaysGrid.tickFirst k Ψ) = fun a b =>
      if b = p then APFOne.TheRing.turnSecond (APFPaper6.TwoWaysGrid.tickFirst k Ψ a b)
      else APFPaper6.TwoWaysGrid.tickFirst k Ψ a b from rfl]
  funext a q
  by_cases hq : q = p
  · subst hq
    simp only [APFPaper6.TwoWaysGrid.tickFirst, if_true, hs]
    exact key _ _
  · simp only [APFPaper6.TwoWaysGrid.tickFirst, hq, if_false]

/-- A tick of the second way commutes with a turn of the first way. -/
theorem a_tick_of_the_second_way_commutes_with_a_turn_of_the_first (k : Fin 3) (p : V3)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.tickSecond k (turnField true p Ψ) =
      turnField true p (APFPaper6.TwoWaysGrid.tickSecond k Ψ) := by
  rw [show turnField true p Ψ = fun a b => if a = p then APFOne.TheRing.turnFirst (Ψ a b) else Ψ a b
    from rfl, show turnField true p (APFPaper6.TwoWaysGrid.tickSecond k Ψ) = fun a b =>
      if a = p then APFOne.TheRing.turnFirst (APFPaper6.TwoWaysGrid.tickSecond k Ψ a b)
      else APFPaper6.TwoWaysGrid.tickSecond k Ψ a b from rfl]
  funext a q
  by_cases ha : a = p
  · subst ha
    simp only [APFPaper6.TwoWaysGrid.tickSecond, if_true, APFOne.TheRing.turnFirst_eq]
  · simp only [APFPaper6.TwoWaysGrid.tickSecond, ha, if_false]

/-- 7. A fragment runs after the map exactly when its exchange ran before. -/
theorem a_fragment_runs_after_the_map_exactly_when_its_exchange_ran (w : Bool) (p : V3)
    {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) (x : SL) :
    runsL f (gaugeW w p x) ↔ runsL (exchW w p f) x := by
  cases f with
  | rd w' p' s =>
    show (x.1.1 ∘ recSwapW w p) (APFPaper6.TiedGrid.wayRec w' g p' s) = true ↔ _
    simp only [Function.comp, recSwapW_way]
    rfl
  | rdPair p' u => exact Iff.rfl
  | mk w' p' s => exact open_after_a_turn w p w' p' s x.1.2
  | mkPair p' u => exact in_the_variant_a_turn_keeps_which_makings_of_the_tie_can_run w p g p' u x
  | tick1 => exact Iff.rfl
  | tick2 => exact Iff.rfl

/-- A fragment that is no tick of the turned way leaves, after the map, the map of what its exchange left. -/
theorem a_fragment_after_the_map_leaves_the_map_of_what_its_exchange_left' (w : Bool) (p : V3)
    {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) (hf : isTickOf w f = false) (x : SL) :
    actL f (gaugeW w p x) = gaugeW w p (actL (exchW w p f) x) := by
  cases f with
  | rd w' p' s => rfl
  | rdPair p' u => rfl
  | mk w' p' s =>
    have hs : (if w' = w ∧ p' = p then !(if w' = w ∧ p' = p then !s else s)
        else (if w' = w ∧ p' = p then !s else s)) = s := by
      by_cases h : w' = w ∧ p' = p <;> simp [h]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show Function.update (x.1.1 ∘ recSwapW w p) (APFPaper6.TiedGrid.wayRec w' g p' s) true =
        (Function.update x.1.1 (APFPaper6.TiedGrid.wayRec w' g p' (if w' = w ∧ p' = p then !s else s))
          true) ∘ recSwapW w p
      rw [update_after_recSwapW, recSwapW_way, hs]
    · exact a_making_after_a_turn_is_the_turn_after_the_exchanged_making w p w' p' s x.1.2
  | mkPair p' u =>
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show Function.update (x.1.1 ∘ recSwapW w p) (APFPaper6.TiedGrid.pairRec g p' u) true =
        (Function.update x.1.1 (APFPaper6.TiedGrid.pairRec g p' u) true) ∘ recSwapW w p
      rw [update_after_recSwapW, recSwapW_pair]
    · have h := congrArg (fun y : SL => y.1.2)
        (in_the_variant_a_turn_and_a_making_of_the_tie_commute w p g p' u x)
      exact h
  | tick1 =>
    cases w
    · refine Prod.ext (Prod.ext rfl ?_) rfl
      exact a_tick_of_the_first_way_commutes_with_a_turn_of_the_second (g.1 + 1) p x.1.2
    · exact Bool.noConfusion hf
  | tick2 =>
    cases w
    · exact Bool.noConfusion hf
    · refine Prod.ext (Prod.ext rfl ?_) rfl
      exact a_tick_of_the_second_way_commutes_with_a_turn_of_the_first (g.2 + 1) p x.1.2

/-- 8. A word with no tick of the turned way runs from the map exactly as its exchange runs. -/
theorem a_word_with_no_tick_of_the_turned_way_runs_from_the_map_as_its_exchange_runs (w : Bool) (p : V3)
    {g h : APFPaper6.TiedGrid.Ctx} (ws : Word APFPaper6.TiedGrid.Fr g h) (hw : NoTickOf w ws) (x z : SL) :
    Executes stepL ws (gaugeW w p x) z ↔ ∃ y, z = gaugeW w p y ∧ Executes stepL (exchWordW w p ws) x y := by
  induction ws generalizing x with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f ws ih =>
    obtain ⟨hf, hw'⟩ := hw
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [a_fragment_after_the_map_leaves_the_map_of_what_its_exchange_left' w p f hf x] at h2
      obtain ⟨y', rfl, h3⟩ := (ih hw' _).1 h2
      exact ⟨y', rfl, _, ⟨(a_fragment_runs_after_the_map_exactly_when_its_exchange_ran w p f x).1 h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨(a_fragment_runs_after_the_map_exactly_when_its_exchange_ran w p f x).2 h1, rfl⟩, ?_⟩
      rw [a_fragment_after_the_map_leaves_the_map_of_what_its_exchange_left' w p f hf x]
      exact (ih hw' _).2 ⟨y, rfl, h3⟩

/-- 9. A word's exchange keeps what the word keeps, exchanged, and bills the same. -/
theorem kf_exchW (w : Bool) (p : V3) {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) :
    APFPaper6.TiedGrid.kf (exchW w p f) = (APFPaper6.TiedGrid.kf f).image (recSwapW w p) := by
  cases f <;> simp [APFPaper6.TiedGrid.kf, exchW, recSwapW_way, recSwapW_pair]

theorem kept_by_a_word_exchanged (w : Bool) (p : V3) (g' : APFPaper6.TiedGrid.Ctx) {g h : APFPaper6.TiedGrid.Ctx}
    (ws : Word APFPaper6.TiedGrid.Fr g h) :
    keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g' (exchWordW w p ws) =
      (keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g' ws).image
        (recSwapW w p) := by
  induction ws with
  | nil => rfl
  | cons f ws ih =>
    show APFPaper6.TiedGrid.kf (exchW w p f) ∪ _ = (APFPaper6.TiedGrid.kf f ∪ _).image (recSwapW w p)
    rw [Finset.image_union, kf_exchW, ih]

theorem a_word_and_its_exchange_bill_the_same (w : Bool) (p : V3) {g h : APFPaper6.TiedGrid.Ctx}
    (ws : Word APFPaper6.TiedGrid.Fr g h) :
    APFPaper6.TiedGrid.calibration g (APFPaper6.TiedGrid.resource g ⟨h, exchWordW w p ws⟩) =
      APFPaper6.TiedGrid.calibration g (APFPaper6.TiedGrid.resource g ⟨h, ws⟩) := by
  show (((keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc) APFPaper6.TiedGrid.keptFrag g
      (exchWordW w p ws)).card : ℕ) : NNReal) = (((keptByFragments (Rec := fun _ => APFPaper6.TiedGrid.Rc)
      APFPaper6.TiedGrid.keptFrag g ws).card : ℕ) : NNReal)
  rw [kept_by_a_word_exchanged, Finset.card_image_of_injective _ (recSwapW_injective w p)]

/-- 10. A word with no tick of the turned way can follow the map of a state exactly when its exchange can
follow the state. -/
theorem a_word_with_no_tick_of_the_turned_way_can_follow_the_map_exactly_when_its_exchange_can_follow
    (C : NNReal) (w : Bool) (p : V3) (g h : APFPaper6.TiedGrid.Ctx) (ws : Word APFPaper6.TiedGrid.Fr g h)
    (hw : NoTickOf w ws) (x : SL) :
    InClassL C g (gaugeW w p x) ⟨h, ws⟩ ↔ InClassL C g x ⟨h, exchWordW w p ws⟩ := by
  unfold InClassL Cont
  rw [a_word_and_its_exchange_bill_the_same]
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (a_word_with_no_tick_of_the_turned_way_runs_from_the_map_as_its_exchange_runs
      w p ws hw x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨gaugeW w p y, (a_word_with_no_tick_of_the_turned_way_runs_from_the_map_as_its_exchange_runs
      w p ws hw x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

/-- 11. The first way's own tick is not carried. -/
theorem the_first_ways_own_tick_is_not_carried (C : NNReal) (hC : 1 ≤ C) :
    InClassL C (0, 0)
        (gaugeW true ⟨0, 0, 0⟩ ((fun _ => false, fun a b => if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then
          ((⟨1, 0, 0, 0⟩ : Num4), (⟨0, 1, 0, 0⟩ : Num4)) else APFPaper6.TwoWaysGrid.zeroJ), fun _ _ => false))
        ⟨_, .cons (.tick1 (0, 0)) (.cons (.mk ((0 : Fin 3) + 1, 0) true ⟨0, 1, 0⟩ true) (.nil _))⟩ ∧
      ¬ InClassL C (0, 0)
        ((fun _ => false, fun a b => if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then
          ((⟨1, 0, 0, 0⟩ : Num4), (⟨0, 1, 0, 0⟩ : Num4)) else APFPaper6.TwoWaysGrid.zeroJ), fun _ _ => false)
        ⟨_, exchWordW true ⟨0, 0, 0⟩
          (.cons (.tick1 (0, 0)) (.cons (.mk ((0 : Fin 3) + 1, 0) true ⟨0, 1, 0⟩ true) (.nil _)))⟩ := by
  refine ⟨⟨⟨_, _, ⟨trivial, rfl⟩, _, ⟨⟨⟨0, 0, 0⟩, by simp only [APFPaper6.TwoWays.firstOpen]; decide⟩, rfl⟩, rfl⟩,
    ?_⟩, ?_⟩
  · simp only [APFPaper6.TiedGrid.calibration, APFPaper6.TiedGrid.resource, APFPaper6.TiedGrid.cap,
      keptByFragments, APFPaper6.TiedGrid.keptFrag, APFPaper6.TiedGrid.kf, Finset.empty_union,
      Finset.union_empty, Finset.card_singleton, Nat.cast_one]
    exact hC
  · rintro ⟨⟨z, y, ⟨-, rfl⟩, y', ⟨⟨q, hq⟩, rfl⟩, -⟩, -⟩
    change APFPaper6.TwoWays.firstOpen true (APFPaper6.TwoWaysGrid.tickFirst ((0 : Fin 3) + 1)
      (fun a b => if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then ((⟨1, 0, 0, 0⟩ : Num4), (⟨0, 1, 0, 0⟩ : Num4))
        else APFPaper6.TwoWaysGrid.zeroJ) ⟨0, 1, 0⟩ q) at hq
    simp only [APFPaper6.TwoWays.firstOpen] at hq
    apply hq
    by_cases h : q = ⟨0, 0, 0⟩
    · subst h; decide
    · simp [APFPaper6.TwoWaysGrid.tickFirst, APFPaper6.MarkGrid.tickField, APFPaper6.TwoWaysGrid.swapJ, h,
        APFPaper6.TwoWaysGrid.zeroJ, APFPaper6.MarkWorld.relay]

/-- 12. The second way's own tick is not carried. -/
theorem the_second_ways_own_tick_is_not_carried (C : NNReal) (hC : 1 ≤ C) :
    InClassL C (0, 0)
        (gaugeW false ⟨0, 0, 0⟩ ((fun _ => false, fun a b => if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then
          ((⟨1, 0, 0, 1⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4)) else APFPaper6.TwoWaysGrid.zeroJ), fun _ _ => false))
        ⟨_, .cons (.tick2 (0, 0)) (.cons (.mk (0, (0 : Fin 3) + 1) false ⟨0, 1, 0⟩ true) (.nil _))⟩ ∧
      ¬ InClassL C (0, 0)
        ((fun _ => false, fun a b => if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then
          ((⟨1, 0, 0, 1⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4)) else APFPaper6.TwoWaysGrid.zeroJ), fun _ _ => false)
        ⟨_, exchWordW false ⟨0, 0, 0⟩
          (.cons (.tick2 (0, 0)) (.cons (.mk (0, (0 : Fin 3) + 1) false ⟨0, 1, 0⟩ true) (.nil _)))⟩ := by
  refine ⟨⟨⟨_, _, ⟨trivial, rfl⟩, _, ⟨⟨⟨0, 0, 0⟩, by
    simp only [APFPaper6.TwoWays.secondOpen, APFPaper6.MarkWorld.SideOpen]; decide⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · simp only [APFPaper6.TiedGrid.calibration, APFPaper6.TiedGrid.resource, APFPaper6.TiedGrid.cap,
      keptByFragments, APFPaper6.TiedGrid.keptFrag, APFPaper6.TiedGrid.kf, Finset.empty_union,
      Finset.union_empty, Finset.card_singleton, Nat.cast_one]
    exact hC
  · rintro ⟨⟨z, y, ⟨-, rfl⟩, y', ⟨⟨q, hq⟩, rfl⟩, -⟩, -⟩
    change APFPaper6.TwoWays.secondOpen true (APFPaper6.TwoWaysGrid.tickSecond ((0 : Fin 3) + 1)
      (fun a b => if a = (⟨0, 0, 0⟩ : V3) ∧ b = ⟨0, 0, 0⟩ then ((⟨1, 0, 0, 1⟩ : Num4), (⟨0, 0, 0, 0⟩ : Num4))
        else APFPaper6.TwoWaysGrid.zeroJ) q ⟨0, 1, 0⟩) at hq
    simp only [APFPaper6.TwoWays.secondOpen, APFPaper6.MarkWorld.SideOpen] at hq
    by_cases h : q = ⟨0, 0, 0⟩
    · subst h; revert hq; decide
    · revert hq
      simp [APFPaper6.TwoWaysGrid.tickSecond, APFPaper6.MarkGrid.tickField, h,
        APFPaper6.TwoWaysGrid.zeroJ, APFPaper6.MarkWorld.relay]

end APFOne.Linked
