/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
title: The grid's tick, read through links that are quarter turns, carries a quarter turn made place by place, with the links turned to match; the common quarter turn needs no change of links; two quarter turns are the sign of call 33 (c); and no tick through any links carries a side exchange
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: builder MSG_054 (2026-11-27 06:51 Pacific): "If you see a way for a tick through links to carry the
 side exchange, that would answer section 2 of the note of pass 234"; and call 33 of that note, choice (c).
 The definitions are Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace.
status: Theorems about SUPPLIED data: the grid's own tick (MarkGrid.tickField, MarkWorld.relay), the two-way
 ticks (TwoWaysGrid.tickFirst, tickSecond) and the common quarter turn (TwoWays.quarter). Nothing is derived
 from the inputs.
statement: in words.
 1. The turn by the one world's unit is the common quarter turn TwoWays.quarter. Four of them do nothing,
    and two are the sign.
 2. The relay, and so the grid's tick, commutes with the quarter turn. The relay does not commute with the
    side exchange (the turn by ⟨0, 0, 1, 0⟩).
 3. At even links the tick through links is the grid's tick, for one way and for each of two ways.
 4. Turn each place p by g p quarter turns, and turn the link of the step from p to the place ahead by
    g (ahead p) - g p. Then the tick through the turned links of the turned field is the turned tick. The
    same holds for each way's tick on the grid of two ways.
 5. So a turn by the same count at every place needs no change of links: the grid's tick commutes with the
    common quarter turn, and with the sign.
 6. A quarter turn keeps which side of a way can be gained, and its weight.
 7. No tick through maps on what crosses a step (any maps that keep a crossing part nought exactly when it
    was) carries a map that exchanges the two parts at one place, whatever the maps on the steps before and
    after. The side exchange by ⟨0, 0, 1, 0⟩ is such a map, and quarter-turn links are such maps.
 8. On the grid of two ways: each way turned place by place is the joint turned at each pair of places, by
    the first way's own place or the second's. A turn of the joint at each pair of places keeps where every
    side of each way, and of the mark of the pair, can be gained, and commutes with every making (each way's
    and the pair's). Each way's tick commutes with the other way turned place by place, with no change of
    links, and carries its own way turned place by place through links turned to match.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field: the maps are maps of supplied states.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false

namespace APFSib.Links

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld

theorem iTurn_apply (q : Num4) : iTurn q = ⟨-q.x, q.r, -q.z, q.y⟩ := by
  unfold iTurn turnInPlace qmul
  ext <;> simp

/-- 1. The turn by the one world's unit is the common quarter turn of a number. -/
theorem the_turn_by_the_one_worlds_unit_is_the_common_quarter_turn (q : Num4) :
    iTurn q = turnInPlace APFOne.uTurn q ∧ iTurn q = APFPaper6.TwoWays.quarter q := by
  refine ⟨rfl, ?_⟩
  rw [iTurn_apply]
  rfl

theorem four_quarter_turns_do_nothing (q : Num4) : iTurn (iTurn (iTurn (iTurn q))) = q := by
  simp only [iTurn_apply, neg_neg]

theorem iTurn_iterate_four : iTurn^[4] = id := by
  funext q
  exact four_quarter_turns_do_nothing q

theorem iTurn_iterate_mod (m : ℕ) : iTurn^[m] = iTurn^[m % 4] := by
  conv_lhs => rw [← Nat.mod_add_div m 4]
  rw [Function.iterate_add, Function.iterate_mul, iTurn_iterate_four, Function.iterate_id,
    Function.comp_id]

theorem iPow_zero (q : Num4) : iPow 0 q = q := rfl

theorem iPow_add (a b : ZMod 4) (q : Num4) : iPow (a + b) q = iPow a (iPow b q) := by
  unfold iPow
  rw [ZMod.val_add, ← iTurn_iterate_mod, Function.iterate_add_apply]

/-- 1. Two quarter turns are the sign. -/
theorem two_quarter_turns_are_the_sign (q : Num4) : iPow 2 q = ⟨-q.r, -q.x, -q.y, -q.z⟩ := by
  show iTurn (iTurn q) = _
  simp only [iTurn_apply]

/-- 2. The relay commutes with the quarter turn. -/
theorem the_relay_commutes_with_the_quarter_turn (q : Num4) : relay (iTurn q) = iTurn (relay q) := by
  rw [iTurn_apply, iTurn_apply]
  simp only [relay]
  ext <;> simp <;> ring

theorem relay_iPow (n : ZMod 4) (q : Num4) : relay (iPow n q) = iPow n (relay q) := by
  unfold iPow
  exact (Function.Commute.iterate_right
    (show Function.Commute relay iTurn from the_relay_commutes_with_the_quarter_turn) n.val) q

/-- The side exchange: the turn by ⟨0, 0, 1, 0⟩. -/
theorem the_turn_by_the_unit_against_exchanges_the_parts (q : Num4) :
    turnInPlace ⟨0, 0, 1, 0⟩ q = ⟨-q.y, q.z, q.r, -q.x⟩ := by
  unfold turnInPlace qmul
  ext <;> simp

/-- 2. The relay does not commute with the side exchange. -/
theorem the_relay_does_not_commute_with_the_side_exchange :
    relay (turnInPlace ⟨0, 0, 1, 0⟩ ⟨1, 0, 0, 0⟩) ≠ turnInPlace ⟨0, 0, 1, 0⟩ (relay ⟨1, 0, 0, 0⟩) := by
  rw [the_turn_by_the_unit_against_exchanges_the_parts,
    the_turn_by_the_unit_against_exchanges_the_parts]
  simp [relay]

theorem iTurn_trueFrom (a b : Num4) : iTurn (trueFrom a b) = trueFrom (iTurn a) (iTurn b) := by
  simp only [iTurn_apply, trueFrom]

theorem iterate_trueFrom (k : ℕ) : ∀ a b : Num4,
    iTurn^[k] (trueFrom a b) = trueFrom (iTurn^[k] a) (iTurn^[k] b) := by
  induction k with
  | zero => intro a b; rfl
  | succ k ih =>
    intro a b
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      iTurn_trueFrom, ih]

theorem iPow_trueFrom (n : ZMod 4) (a b : Num4) :
    iPow n (trueFrom a b) = trueFrom (iPow n a) (iPow n b) :=
  iterate_trueFrom n.val a b

theorem ahead_behind (k : Fin 3) (p : V3) : ahead k (behind k p) = p := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · simp [ahead, behind]
  · simp [ahead, behind]
  · simp [ahead, behind]
  · omega

theorem behind_ne (k : Fin 3) (p : V3) : behind k p ≠ p := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · intro h; have := congrArg V3.x h; simp [behind] at this
  · intro h; have := congrArg V3.y h; simp [behind] at this
  · intro h; have := congrArg V3.z h; simp [behind] at this
  · omega

theorem behind_ne_ahead (k : Fin 3) (p : V3) : behind k p ≠ ahead k p := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · intro h; have := congrArg V3.x h; simp [behind, ahead] at this; omega
  · intro h; have := congrArg V3.y h; simp [behind, ahead] at this; omega
  · intro h; have := congrArg V3.z h; simp [behind, ahead] at this; omega
  · omega

theorem ahead_ne (k : Fin 3) (p : V3) : ahead k p ≠ p := by
  rcases k with ⟨_ | _ | _ | n, hk⟩
  · intro h; have := congrArg V3.x h; simp [ahead] at this
  · intro h; have := congrArg V3.y h; simp [ahead] at this
  · intro h; have := congrArg V3.z h; simp [ahead] at this
  · omega

/-- 3. At even links the tick through links is the grid's tick. -/
theorem at_even_links_the_tick_through_links_is_the_grids_tick (k : Fin 3) (ψ : V3 → Num4) :
    tickThrough k (fun _ => 0) ψ = tickField k ψ := by
  funext p
  simp only [tickThrough, neg_zero, iPow_zero, trueFrom, tickField]

/-- 4. The tick through the turned links of the turned field is the turned tick. -/
theorem the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place (k : Fin 3)
    (g lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k (turnLinks k g lnk) (turnAtEach g ψ) = turnAtEach g (tickThrough k lnk ψ) := by
  funext p
  simp only [tickThrough, turnAtEach, turnLinks, ahead_behind]
  rw [relay_iPow, relay_iPow, ← iPow_add, ← iPow_add, iPow_trueFrom, ← iPow_add, ← iPow_add]
  congr 2
  · ring
  · ring

theorem turnLinks_const (k : Fin 3) (n : ZMod 4) (lnk : V3 → ZMod 4) :
    turnLinks k (fun _ => n) lnk = lnk := by
  funext p
  simp [turnLinks]

/-- 5. A turn by the same count at every place needs no change of links. -/
theorem the_common_quarter_turn_needs_no_change_of_links (k : Fin 3) (n : ZMod 4)
    (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk (turnAtEach (fun _ => n) ψ) = turnAtEach (fun _ => n) (tickThrough k lnk ψ) := by
  have h := the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place k (fun _ => n) lnk ψ
  rwa [turnLinks_const] at h

/-- 5. The grid's own tick commutes with the common quarter turn and with the sign. -/
theorem the_grids_tick_commutes_with_the_common_quarter_turn (k : Fin 3) (ψ : V3 → Num4) :
    tickField k (fun p => iTurn (ψ p)) = fun p => iTurn (tickField k ψ p) := by
  have h := the_common_quarter_turn_needs_no_change_of_links k 1 (fun _ => 0) ψ
  simp only [at_even_links_the_tick_through_links_is_the_grids_tick] at h
  exact h

/-- 6. A quarter turn keeps which side can be gained. -/
theorem a_quarter_turn_keeps_which_side_can_be_gained (s : Bool) (q : Num4) :
    SideOpen s (iTurn q) ↔ SideOpen s q := by
  rw [iTurn_apply]
  cases s <;> simp only [SideOpen] <;> constructor <;> intro h <;> omega

/-- 6. A quarter turn keeps the weight. -/
theorem a_quarter_turn_keeps_the_weight (q : Num4) : weight (iTurn q) = weight q := by
  rw [iTurn_apply]
  simp only [weight]
  ring

theorem tickThrough_eq_maps (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk ψ =
      tickThroughMaps k (fun p => iPow (lnk (behind k p))) (fun p => iPow (-(lnk p))) ψ := rfl

theorem iTurn_keeps_nought_with : KeepsNoughtWith iTurn := by
  intro q; rw [iTurn_apply]; simp only; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem iTurn_keeps_nought_against : KeepsNoughtAgainst iTurn := by
  intro q; rw [iTurn_apply]; simp only; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem iterate_keeps_nought_with (m : ℕ) : KeepsNoughtWith (iTurn^[m]) := by
  induction m with
  | zero => intro q; rfl
  | succ m ih => intro q; rw [Function.iterate_succ_apply, ih, iTurn_keeps_nought_with]

theorem iterate_keeps_nought_against (m : ℕ) : KeepsNoughtAgainst (iTurn^[m]) := by
  induction m with
  | zero => intro q; rfl
  | succ m ih => intro q; rw [Function.iterate_succ_apply, ih, iTurn_keeps_nought_against]

/-- 7. Quarter-turn links keep a crossing part nought exactly when it was. -/
theorem quarter_turn_links_keep_nought (n : ZMod 4) :
    KeepsNoughtWith (iPow n) ∧ KeepsNoughtAgainst (iPow n) :=
  ⟨iterate_keeps_nought_with n.val, iterate_keeps_nought_against n.val⟩

/-- 7. The side exchange by ⟨0, 0, 1, 0⟩ exchanges the two parts' being nought. -/
theorem the_side_exchange_exchanges_the_parts : ExchangesSides (turnInPlace ⟨0, 0, 1, 0⟩) := by
  intro q
  rw [the_turn_by_the_unit_against_exchanges_the_parts]
  simp only
  constructor <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- 7. No tick through maps on the steps carries a map that exchanges the two parts at one place. -/
theorem no_tick_through_links_carries_a_side_exchange (k : Fin 3) (p0 : V3) (σ : Num4 → Num4)
    (hσ : ExchangesSides σ) (fwd bwd fwd' bwd' : V3 → Num4 → Num4)
    (hf' : ∀ p, KeepsNoughtWith (fwd' p)) (hb : ∀ p, KeepsNoughtAgainst (bwd p)) :
    tickThroughMaps k fwd' bwd' (exchangeAt σ p0 (onlyAt (ahead k p0) ⟨1, 0, 0, 0⟩)) ≠
      exchangeAt σ p0 (tickThroughMaps k fwd bwd (onlyAt (ahead k p0) ⟨1, 0, 0, 0⟩)) := by
  intro h
  have hp := congrFun h p0
  have hbp : behind k p0 ≠ p0 := behind_ne k p0
  have hba : behind k p0 ≠ ahead k p0 := behind_ne_ahead k p0
  -- what arrives at p0 from behind after the exchange is nought
  have hzero : exchangeAt σ p0 (onlyAt (ahead k p0) ⟨1, 0, 0, 0⟩) (behind k p0) = ⟨0, 0, 0, 0⟩ := by
    simp [exchangeAt, onlyAt, hbp, hba]
  have hrelay0 : relay ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by simp [relay]
  have hL := (hf' p0 (relay ⟨0, 0, 0, 0⟩)).2 (by rw [hrelay0]; exact ⟨rfl, rfl⟩)
  -- what arrives at p0 from ahead before the exchange is not nought
  have hahead : onlyAt (ahead k p0) ⟨1, 0, 0, 0⟩ (ahead k p0) = ⟨1, 0, 0, 0⟩ := by simp [onlyAt]
  have hrelay1 : relay ⟨1, 0, 0, 0⟩ = ⟨1, 0, 1, 0⟩ := by simp [relay]
  have hB : ¬ ((bwd p0 (relay ⟨1, 0, 0, 0⟩)).y = 0 ∧ (bwd p0 (relay ⟨1, 0, 0, 0⟩)).z = 0) := by
    rw [hb p0, hrelay1]
    simp
  set A := tickThroughMaps k fwd bwd (onlyAt (ahead k p0) ⟨1, 0, 0, 0⟩) p0 with hA
  have hAy : ¬ (A.y = 0 ∧ A.z = 0) := by
    simp only [hA, tickThroughMaps, trueFrom, hahead]
    exact hB
  have hσA : ¬ ((σ A).r = 0 ∧ (σ A).x = 0) := by
    rw [(hσ A).1]
    exact hAy
  apply hσA
  have hR : exchangeAt σ p0 (tickThroughMaps k fwd bwd (onlyAt (ahead k p0) ⟨1, 0, 0, 0⟩)) p0 = σ A := by
    simp [exchangeAt, hA]
  rw [← hR, ← hp]
  simp only [tickThroughMaps, trueFrom, hzero]
  exact hL

/-- 7. In particular no tick through quarter-turn links carries the side exchange, whatever the links. -/
theorem no_tick_through_quarter_turn_links_carries_the_side_exchange (k : Fin 3) (p0 : V3)
    (lnk lnk' : V3 → ZMod 4) :
    tickThrough k lnk' (exchangeAt (turnInPlace ⟨0, 0, 1, 0⟩) p0 (onlyAt (ahead k p0) ⟨1, 0, 0, 0⟩)) ≠
      exchangeAt (turnInPlace ⟨0, 0, 1, 0⟩) p0 (tickThrough k lnk (onlyAt (ahead k p0) ⟨1, 0, 0, 0⟩)) := by
  rw [tickThrough_eq_maps, tickThrough_eq_maps]
  exact no_tick_through_links_carries_a_side_exchange k p0 _ the_side_exchange_exchanges_the_parts _ _ _ _
    (fun p => (quarter_turn_links_keep_nought _).1) (fun p => (quarter_turn_links_keep_nought _).2)

theorem swapJ_swapJ (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.swapJ J) = J := by
  rcases J with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  rfl

/-- 3. At even links each way's tick through links is that way's tick on the grid of two ways. -/
theorem at_even_links_each_ways_tick_through_links_is_its_tick (k : Fin 3)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickSecondThrough k (fun _ => 0) Ψ = APFPaper6.TwoWaysGrid.tickSecond k Ψ ∧
      tickFirstThrough k (fun _ => 0) Ψ = APFPaper6.TwoWaysGrid.tickFirst k Ψ := by
  refine ⟨?_, ?_⟩
  · funext p q
    simp only [tickSecondThrough, APFPaper6.TwoWaysGrid.tickSecond,
      at_even_links_the_tick_through_links_is_the_grids_tick]
  · funext p q
    simp only [tickFirstThrough, APFPaper6.TwoWaysGrid.tickFirst,
      at_even_links_the_tick_through_links_is_the_grids_tick]

/-- 4. The second way's tick through turned links carries the second way turned place by place. -/
theorem the_second_ways_tick_through_turned_links_carries_its_quarter_turn_made_place_by_place
    (k : Fin 3) (g lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickSecondThrough k (turnLinks k g lnk) (turnSecondAtEach g Ψ) =
      turnSecondAtEach g (tickSecondThrough k lnk Ψ) := by
  funext p q
  simp only [tickSecondThrough, turnSecondAtEach]
  have h1 := congrFun (the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place k g lnk
    (fun q' => (Ψ p q').1)) q
  have h2 := congrFun (the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place k g lnk
    (fun q' => (Ψ p q').2)) q
  exact Prod.ext h1 h2

/-- 4. The first way's tick through turned links carries the first way turned place by place. -/
theorem the_first_ways_tick_through_turned_links_carries_its_quarter_turn_made_place_by_place
    (k : Fin 3) (g lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickFirstThrough k (turnLinks k g lnk) (turnFirstAtEach g Ψ) =
      turnFirstAtEach g (tickFirstThrough k lnk Ψ) := by
  funext p q
  simp only [tickFirstThrough, turnFirstAtEach, swapJ_swapJ]
  have h1 := congrFun (the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place k g lnk
    (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1)) p
  have h2 := congrFun (the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place k g lnk
    (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2)) p
  exact congrArg APFPaper6.TwoWaysGrid.swapJ (Prod.ext h1 h2)

/-! ### 8. The turn at each pair of places and the other fragments of the grid of two ways -/

theorem iTurn_zero : iTurn ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  rw [iTurn_apply]; simp

theorem iPow_zero_num (n : ZMod 4) : iPow n ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ :=
  Function.iterate_fixed iTurn_zero n.val

theorem iTurn_eq_zero_iff (q : Num4) : iTurn q = ⟨0, 0, 0, 0⟩ ↔ q = ⟨0, 0, 0, 0⟩ := by
  rw [iTurn_apply]
  constructor
  · intro h
    simp only [Num4.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    ext <;> simp <;> omega
  · intro h; subst h; simp

theorem iterate_eq_zero_iff (m : ℕ) : ∀ q : Num4, iTurn^[m] q = ⟨0, 0, 0, 0⟩ ↔ q = ⟨0, 0, 0, 0⟩ := by
  induction m with
  | zero => intro q; rfl
  | succ m ih => intro q; rw [Function.iterate_succ_apply, ih, iTurn_eq_zero_iff]

theorem iPow_eq_zero_iff (n : ZMod 4) (q : Num4) : iPow n q = ⟨0, 0, 0, 0⟩ ↔ q = ⟨0, 0, 0, 0⟩ :=
  iterate_eq_zero_iff n.val q

theorem iTurn_partOn (s : Bool) (q : Num4) : iTurn (partOn s q) = partOn s (iTurn q) := by
  cases s <;> simp only [iTurn_apply, partOn, neg_zero]

theorem iPow_partOn (n : ZMod 4) (s : Bool) (q : Num4) : iPow n (partOn s q) = partOn s (iPow n q) :=
  (Function.Commute.iterate_left
    (show Function.Commute iTurn (partOn s) from fun q => iTurn_partOn s q) n.val) q

theorem iterate_keeps_side_open (m : ℕ) (s : Bool) : ∀ q : Num4, SideOpen s (iTurn^[m] q) ↔ SideOpen s q := by
  induction m with
  | zero => intro q; rfl
  | succ m ih =>
    intro q; rw [Function.iterate_succ_apply, ih, a_quarter_turn_keeps_which_side_can_be_gained]

theorem iPow_keeps_side_open (n : ZMod 4) (s : Bool) (q : Num4) : SideOpen s (iPow n q) ↔ SideOpen s q :=
  iterate_keeps_side_open n.val s q

theorem jointPow_zeroJ (n : ZMod 4) : jointPow n APFPaper6.TwoWaysGrid.zeroJ = APFPaper6.TwoWaysGrid.zeroJ := by
  simp only [jointPow, APFPaper6.TwoWaysGrid.zeroJ, iPow_zero_num]

theorem jointPow_eq_zeroJ_iff (n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) :
    jointPow n J = APFPaper6.TwoWaysGrid.zeroJ ↔ J = APFPaper6.TwoWaysGrid.zeroJ := by
  simp only [jointPow, APFPaper6.TwoWaysGrid.zeroJ, Prod.ext_iff, iPow_eq_zero_iff]

theorem jointPow_gainFirst (n : ZMod 4) (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.gainFirst s (jointPow n J) = jointPow n (APFPaper6.TwoWays.gainFirst s J) := by
  cases s <;> simp only [APFPaper6.TwoWays.gainFirst, jointPow, iPow_zero_num]

theorem jointPow_gainSecond (n : ZMod 4) (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.gainSecond s (jointPow n J) = jointPow n (APFPaper6.TwoWays.gainSecond s J) := by
  simp only [APFPaper6.TwoWays.gainSecond, jointPow, iPow_partOn]

theorem gainPair_eq (u : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.gainPair u J = (partOn u J.1, partOn (!u) J.2) := by
  cases u <;> rfl

theorem jointPow_gainPair (n : ZMod 4) (u : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.gainPair u (jointPow n J) = jointPow n (APFPaper6.TwoWaysGrid.gainPair u J) := by
  rw [gainPair_eq, gainPair_eq]
  simp only [jointPow, iPow_partOn]

/-- 8. A quarter turn of a joint keeps which side of each way, and of the mark of the pair, can be gained. -/
theorem a_quarter_turn_of_a_joint_keeps_every_side_that_can_be_gained (n : ZMod 4) (s : Bool)
    (J : APFPaper6.TwoWays.Joint2) :
    (APFPaper6.TwoWays.firstOpen s (jointPow n J) ↔ APFPaper6.TwoWays.firstOpen s J) ∧
      (APFPaper6.TwoWays.secondOpen s (jointPow n J) ↔ APFPaper6.TwoWays.secondOpen s J) ∧
      (APFPaper6.TwoWaysGrid.pairOpen s (jointPow n J) ↔ APFPaper6.TwoWaysGrid.pairOpen s J) := by
  refine ⟨?_, ?_, ?_⟩
  · cases s <;> simp only [APFPaper6.TwoWays.firstOpen, jointPow, ne_eq, iPow_eq_zero_iff]
  · simp only [APFPaper6.TwoWays.secondOpen, jointPow, iPow_keeps_side_open]
  · simp only [APFPaper6.TwoWaysGrid.pairOpen, jointPow_gainPair, ne_eq, jointPow_eq_zeroJ_iff]

/-- 8. A turn at each pair of places keeps where each side can be gained. -/
theorem a_turn_at_each_pair_of_places_keeps_where_each_side_can_be_gained (n : V3 → V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) (p : V3) (s : Bool) :
    (APFPaper6.TwoWaysGrid.openFirstAt p s (turnJointAt n Ψ) ↔ APFPaper6.TwoWaysGrid.openFirstAt p s Ψ) ∧
      (APFPaper6.TwoWaysGrid.openSecondAt p s (turnJointAt n Ψ) ↔
        APFPaper6.TwoWaysGrid.openSecondAt p s Ψ) ∧
      (APFPaper6.TwoWaysGrid.openPairAt p s (turnJointAt n Ψ) ↔ APFPaper6.TwoWaysGrid.openPairAt p s Ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [APFPaper6.TwoWaysGrid.openFirstAt, turnJointAt,
      (a_quarter_turn_of_a_joint_keeps_every_side_that_can_be_gained _ _ _).1]
  · simp only [APFPaper6.TwoWaysGrid.openSecondAt, turnJointAt,
      (a_quarter_turn_of_a_joint_keeps_every_side_that_can_be_gained _ _ _).2.1]
  · simp only [APFPaper6.TwoWaysGrid.openPairAt, turnJointAt,
      (a_quarter_turn_of_a_joint_keeps_every_side_that_can_be_gained _ _ _).2.2]

/-- 8. Every making of the grid of two ways commutes with a turn at each pair of places. -/
theorem every_making_commutes_with_a_turn_at_each_pair_of_places (n : V3 → V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) (p : V3) (s : Bool) :
    APFPaper6.TwoWaysGrid.madeFirstF p s (turnJointAt n Ψ) =
        turnJointAt n (APFPaper6.TwoWaysGrid.madeFirstF p s Ψ) ∧
      APFPaper6.TwoWaysGrid.madeSecondF p s (turnJointAt n Ψ) =
        turnJointAt n (APFPaper6.TwoWaysGrid.madeSecondF p s Ψ) ∧
      APFPaper6.TwoWaysGrid.madePairF p s (turnJointAt n Ψ) =
        turnJointAt n (APFPaper6.TwoWaysGrid.madePairF p s Ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · funext a b
    simp only [APFPaper6.TwoWaysGrid.madeFirstF, turnJointAt]
    split_ifs with h
    · subst h; rw [jointPow_gainFirst]
    · rw [jointPow_zeroJ]
  · funext a b
    simp only [APFPaper6.TwoWaysGrid.madeSecondF, turnJointAt]
    split_ifs with h
    · subst h; rw [jointPow_gainSecond]
    · rw [jointPow_zeroJ]
  · funext a b
    simp only [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ, turnJointAt]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; rw [jointPow_gainPair]
    · rw [jointPow_zeroJ]

theorem jointPow_eq_iterate (n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) :
    jointPow n J = (Prod.map iTurn iTurn)^[n.val] J := by
  rw [Prod.map_iterate]
  rfl

theorem swapJ_commutes_with_the_quarter_turn_of_a_joint :
    Function.Commute APFPaper6.TwoWaysGrid.swapJ (Prod.map iTurn iTurn) := by
  intro J
  simp only [Prod.map, APFPaper6.TwoWaysGrid.swapJ, iTurn_apply]

theorem swapJ_jointPow (n : ZMod 4) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.swapJ (jointPow n J) = jointPow n (APFPaper6.TwoWaysGrid.swapJ J) := by
  rw [jointPow_eq_iterate, jointPow_eq_iterate]
  exact (swapJ_commutes_with_the_quarter_turn_of_a_joint.iterate_right n.val) J

/-- 8. Each way turned at each of its places is the joint turned at each pair of places: the first way by
its own place, the second by its own. -/
theorem each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places (g : V3 → ZMod 4)
    (Ψ : APFPaper6.TwoWaysGrid.JField) :
    turnFirstAtEach g Ψ = turnJointAt (fun p _ => g p) Ψ ∧
      turnSecondAtEach g Ψ = turnJointAt (fun _ q => g q) Ψ := by
  refine ⟨?_, rfl⟩
  funext p q
  show APFPaper6.TwoWaysGrid.swapJ (jointPow (g p) (APFPaper6.TwoWaysGrid.swapJ (Ψ p q))) = jointPow (g p) (Ψ p q)
  rw [swapJ_jointPow, swapJ_swapJ]

/-- 8. The first way's tick commutes with the second way turned place by place, and the second way's
tick with the first way turned place by place: neither needs a change of the other's links. -/
theorem each_ways_tick_commutes_with_the_other_way_turned_place_by_place (k : Fin 3)
    (g lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickFirstThrough k lnk (turnSecondAtEach g Ψ) = turnSecondAtEach g (tickFirstThrough k lnk Ψ) ∧
      tickSecondThrough k lnk (turnFirstAtEach g Ψ) = turnFirstAtEach g (tickSecondThrough k lnk Ψ) := by
  refine ⟨?_, ?_⟩
  · funext p q
    have e : ∀ p', APFPaper6.TwoWaysGrid.swapJ (turnSecondAtEach g Ψ p' q) =
        jointPow (g q) (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)) := fun p' => swapJ_jointPow _ _
    simp only [tickFirstThrough, e]
    have h1 := congrFun (the_common_quarter_turn_needs_no_change_of_links k (g q) lnk
      (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1)) p
    have h2 := congrFun (the_common_quarter_turn_needs_no_change_of_links k (g q) lnk
      (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2)) p
    simp only [turnAtEach] at h1 h2
    show APFPaper6.TwoWaysGrid.swapJ (tickThrough k lnk (fun p' => iPow (g q) (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) p,
        tickThrough k lnk (fun p' => iPow (g q) (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) p) =
      jointPow (g q) (APFPaper6.TwoWaysGrid.swapJ (tickThrough k lnk (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) p,
        tickThrough k lnk (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) p))
    rw [← swapJ_jointPow]
    exact congrArg APFPaper6.TwoWaysGrid.swapJ (Prod.ext h1 h2)
  · funext p q
    rw [(each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places g Ψ).1,
      (each_way_turned_place_by_place_is_the_joint_turned_at_each_pair_of_places g _).1]
    simp only [tickSecondThrough, turnJointAt]
    have h1 := congrFun (the_common_quarter_turn_needs_no_change_of_links k (g p) lnk
      (fun q' => (Ψ p q').1)) q
    have h2 := congrFun (the_common_quarter_turn_needs_no_change_of_links k (g p) lnk
      (fun q' => (Ψ p q').2)) q
    exact Prod.ext h1 h2

end APFSib.Links
