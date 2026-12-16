/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_relay_from_rest_a_coin_of_quarter_turns_loses_nothing_and_brings_every_still_field_of_the_grid_to_rest_exactly_when_it_is_a_frame_of_the_relay_or_of_its_mirror
title: The relay from rest: a coin of quarter turns loses nothing and brings every still field of the grid to rest
 exactly when it is a frame of the relay or of its mirror
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-16 07:13 Pacific: "Let's derive the relays conditions next".
status: RESEARCH, record 196. Not of record.
statement: in words.
 1. A coin's tick takes a still field to the still field of the coin's number; its round, to that of its cube; and
    n rounds, to that of the cube taken n times.
 2. A coin whose cross number is not nought loses nothing; a coin of quarter turns loses nothing exactly when its
    cross number is not nought.
 3. A coin that loses nothing tells apart whatever it was given, and so do its powers taken any number of times.
 4. A coin that loses nothing, under which every still field comes to rest, brings the frame back: its cube is a
    multiple of one. Conversely a coin whose round brings the frame back brings every still field to rest at once.
 5. The relay from rest: a coin of quarter turns loses nothing and brings every still field to rest exactly when it is
    a frame of the relay or of its mirror. Such a coin doubles the weight and its two rounds are the knock.
 6. The grid's own tick is the relay's coin tick, a place's number read as two Gaussian integers; so the grid's walk
    loses nothing and brings every still field to rest.
note: Both conditions of 5 speak only of what a way's records read: nought or not, and the ray (row 1661, record
 218). The weight, which records forget (record 218), and the knock come out as theorems. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_coin_of_quarter_turns_that_loses_nothing_and_whose_round_brings_the_frame_back_doubles_the_weight_and_two_rounds_that_are_the_knock_alone_force_the_relay_or_its_mirror
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith


set_option autoImplicit false

open APFOne.Coins APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFSib.RelayFromRest

theorem gi_eq_of_parts {z w : GI} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp only [GI.mk.injEq]; exact ⟨h1, h2⟩

/-- A product of Gaussian integers is nought only if a factor is. -/
theorem a_product_of_gaussian_integers_is_nought_only_if_a_factor_is (z w : GI) (h : gmul z w = gzero) :
    z = gzero ∨ w = gzero := by
  have h1 : z.re * w.re - z.im * w.im = 0 := congrArg GI.re h
  have h2 : z.re * w.im + z.im * w.re = 0 := congrArg GI.im h
  have hr : (z.re ^ 2 + z.im ^ 2) * w.re = 0 := by linear_combination z.re * h1 + z.im * h2
  have hi : (z.re ^ 2 + z.im ^ 2) * w.im = 0 := by linear_combination z.re * h2 - z.im * h1
  by_cases hz : z.re ^ 2 + z.im ^ 2 = 0
  · left
    have a : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have b : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact gi_eq_of_parts a b
  · right
    exact gi_eq_of_parts ((mul_eq_zero.1 hr).resolve_left hz) ((mul_eq_zero.1 hi).resolve_left hz)

theorem mvec_of_a_product (A B : M2) (x y : GI) :
    mvec (mmul A B) x y = mvec A (mvec B x y).1 (mvec B x y).2 := by
  simp only [mvec, mmul, Prod.mk.injEq]
  constructor <;> apply gi_eq_of_parts <;> simp only [gadd, gmul] <;> ring

theorem mvec_of_one (x y : GI) : mvec mone x y = (x, y) := by
  simp only [mvec, mone, Prod.mk.injEq]
  constructor <;> apply gi_eq_of_parts <;> simp only [gadd, gmul, gzero] <;> ring

theorem mvec_of_a_multiple (A : M2) (g x y : GI) :
    mvec A (gmul g x) (gmul g y) = (gmul g (mvec A x y).1, gmul g (mvec A x y).2) := by
  simp only [mvec, Prod.mk.injEq]
  constructor <;> apply gi_eq_of_parts <;> simp only [gadd, gmul] <;> ring

theorem the_cube_three_times (M : M2) (x y : GI) :
    mvec (mpow M 3) x y = mvec M (mvec M (mvec M x y).1 (mvec M x y).2).1 (mvec M (mvec M x y).1 (mvec M x y).2).2 := by
  have h3 : mpow M 3 = mmul M (mmul M (mmul M mone)) := rfl
  rw [h3, mvec_of_a_product, mvec_of_a_product, mvec_of_a_product, mvec_of_one]

/-- 1. A coin's tick takes a still field to the still field of the coin's number. -/
theorem a_coins_tick_takes_a_still_field_to_the_still_field_of_its_number (M : M2) (k : Fin 3) (x y : GI) :
    coinTick M k (still x y) = still (mvec M x y).1 (mvec M x y).2 := rfl

/-- 1. A coin's round takes a still field to the still field of its cube. -/
theorem a_coins_round_takes_a_still_field_to_the_still_field_of_its_cube (M : M2) (x y : GI) :
    coinRound M (still x y) = still (mvec (mpow M 3) x y).1 (mvec (mpow M 3) x y).2 := by
  rw [the_cube_three_times]; rfl

/-- 1. n rounds take a still field to the still field of the cube taken n times. -/
theorem n_rounds_take_a_still_field_to_the_still_field_of_the_cube_taken_n_times (M : M2) (x y : GI) (n : ℕ) :
    (coinRound M)^[n] (still x y) =
      still ((fun v : GI × GI => mvec (mpow M 3) v.1 v.2)^[n] (x, y)).1
        ((fun v : GI × GI => mvec (mpow M 3) v.1 v.2)^[n] (x, y)).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, a_coins_round_takes_a_still_field_to_the_still_field_of_its_cube,
      Function.iterate_succ_apply' (fun v : GI × GI => mvec (mpow M 3) v.1 v.2)]

/-- 2. A coin whose cross number is not nought loses nothing. -/
theorem a_coin_whose_cross_number_is_not_nought_loses_nothing (M : M2) (hd : cdet M ≠ gzero) : LosesNothing M := by
  intro x y h
  have hu : gadd (gmul M.a x) (gmul M.b y) = gzero := congrArg Prod.fst h
  have hw : gadd (gmul M.c x) (gmul M.d y) = gzero := congrArg Prod.snd h
  have ur : M.a.re * x.re - M.a.im * x.im + (M.b.re * y.re - M.b.im * y.im) = 0 := congrArg GI.re hu
  have ui : M.a.re * x.im + M.a.im * x.re + (M.b.re * y.im + M.b.im * y.re) = 0 := congrArg GI.im hu
  have wr : M.c.re * x.re - M.c.im * x.im + (M.d.re * y.re - M.d.im * y.im) = 0 := congrArg GI.re hw
  have wi : M.c.re * x.im + M.c.im * x.re + (M.d.re * y.im + M.d.im * y.re) = 0 := congrArg GI.im hw
  have hx : gmul (cdet M) x = gzero := by
    apply gi_eq_of_parts <;> simp only [cdet, gadd, gmul, gzero]
    · linear_combination M.d.re * ur - M.d.im * ui - M.b.re * wr + M.b.im * wi
    · linear_combination M.d.re * ui + M.d.im * ur - M.b.re * wi - M.b.im * wr
  have hy : gmul (cdet M) y = gzero := by
    apply gi_eq_of_parts <;> simp only [cdet, gadd, gmul, gzero]
    · linear_combination M.a.re * wr - M.a.im * wi - M.c.re * ur + M.c.im * ui
    · linear_combination M.a.re * wi + M.a.im * wr - M.c.re * ui - M.c.im * ur
  exact ⟨(a_product_of_gaussian_integers_is_nought_only_if_a_factor_is _ _ hx).resolve_left hd,
    (a_product_of_gaussian_integers_is_nought_only_if_a_factor_is _ _ hy).resolve_left hd⟩

theorem a_coins_fourth_entry_is_not_nought : ∀ e : Fin 4 × Fin 4 × Fin 4 × Fin 4, (coin e).d ≠ gzero := by
  decide +kernel

/-- 2. A coin of quarter turns loses nothing exactly when its cross number is not nought. -/
theorem a_coin_of_quarter_turns_loses_nothing_exactly_when_its_cross_number_is_not_nought
    (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) : LosesNothing (coin e) ↔ cdet (coin e) ≠ gzero := by
  refine ⟨fun hl hd => ?_, a_coin_whose_cross_number_is_not_nought_loses_nothing _⟩
  have hz := hl (coin e).d (gmul ⟨-1, 0⟩ (coin e).c) (by
    have h0 : (cdet (coin e)).re = 0 := congrArg GI.re hd
    have h1 : (cdet (coin e)).im = 0 := congrArg GI.im hd
    simp only [cdet, gadd, gmul] at h0 h1
    simp only [mvec, Prod.mk.injEq]
    constructor <;> apply gi_eq_of_parts <;> simp only [gadd, gmul, gzero]
    · linear_combination h0
    · linear_combination h1
    · ring
    · ring)
  exact a_coins_fourth_entry_is_not_nought e hz.1

/-- 3. A coin that loses nothing tells apart whatever it was given. -/
theorem a_coin_that_loses_nothing_tells_apart_what_it_was_given (M : M2) (hl : LosesNothing M) :
    Function.Injective (fun v : GI × GI => mvec M v.1 v.2) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h1 : (mvec M x y).1 = (mvec M x' y').1 := congrArg Prod.fst h
  have h2 : (mvec M x y).2 = (mvec M x' y').2 := congrArg Prod.snd h
  have a1 := congrArg GI.re h1
  have a2 := congrArg GI.im h1
  have a3 := congrArg GI.re h2
  have a4 := congrArg GI.im h2
  simp only [mvec, gadd, gmul] at a1 a2 a3 a4
  have hz := hl (gadd x (gmul ⟨-1, 0⟩ x')) (gadd y (gmul ⟨-1, 0⟩ y')) (by
    simp only [mvec, Prod.mk.injEq]
    constructor <;> apply gi_eq_of_parts <;> simp only [gadd, gmul, gzero]
    · linear_combination a1
    · linear_combination a2
    · linear_combination a3
    · linear_combination a4)
  have b1 : x.re - x'.re = 0 := by have := congrArg GI.re hz.1; simp only [gadd, gmul, gzero] at this; linarith
  have b2 : x.im - x'.im = 0 := by have := congrArg GI.im hz.1; simp only [gadd, gmul, gzero] at this; linarith
  have b3 : y.re - y'.re = 0 := by have := congrArg GI.re hz.2; simp only [gadd, gmul, gzero] at this; linarith
  have b4 : y.im - y'.im = 0 := by have := congrArg GI.im hz.2; simp only [gadd, gmul, gzero] at this; linarith
  simp only [Prod.mk.injEq]
  exact ⟨gi_eq_of_parts (by linarith) (by linarith), gi_eq_of_parts (by linarith) (by linarith)⟩

/-- 4. A coin that loses nothing, under which every still field comes to rest, brings the frame back. -/
theorem a_coin_that_loses_nothing_and_brings_every_still_field_to_rest_brings_the_frame_back (M : M2)
    (hl : LosesNothing M) (hr : ComesToRest M) : RoundBringsFrameBack M := by
  have hinjM := a_coin_that_loses_nothing_tells_apart_what_it_was_given M hl
  have hF : (fun v : GI × GI => mvec (mpow M 3) v.1 v.2) =
      (fun v : GI × GI => mvec M v.1 v.2) ∘ (fun v : GI × GI => mvec M v.1 v.2) ∘
        (fun v : GI × GI => mvec M v.1 v.2) := by
    funext v; simp only [Function.comp, the_cube_three_times]
  have hinj : Function.Injective (fun v : GI × GI => mvec (mpow M 3) v.1 v.2) := by
    rw [hF]; exact hinjM.comp (hinjM.comp hinjM)
  have hlin : ∀ (g : GI) (v : GI × GI) (n : ℕ),
      (fun v : GI × GI => mvec (mpow M 3) v.1 v.2)^[n] (gmul g v.1, gmul g v.2) =
        (gmul g ((fun v : GI × GI => mvec (mpow M 3) v.1 v.2)^[n] v).1,
          gmul g ((fun v : GI × GI => mvec (mpow M 3) v.1 v.2)^[n] v).2) := by
    intro g v n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', mvec_of_a_multiple]
  have hkeep : KeepsEveryRay (mpow M 3) := by
    intro x y
    obtain ⟨N, g, hg⟩ := hr x y
    have h0 := hg ⟨0, 0, 0⟩
    rw [n_rounds_take_a_still_field_to_the_still_field_of_the_cube_taken_n_times,
      n_rounds_take_a_still_field_to_the_still_field_of_the_cube_taken_n_times] at h0
    simp only [still] at h0
    refine ⟨g, ?_⟩
    apply hinj.iterate N
    have e1 : (fun v : GI × GI => mvec (mpow M 3) v.1 v.2)^[N]
        ((fun v : GI × GI => mvec (mpow M 3) v.1 v.2) (x, y)) =
        (fun v : GI × GI => mvec (mpow M 3) v.1 v.2)^[N + 1] (x, y) := (Function.iterate_succ_apply _ N _).symm
    have e2 := hlin g (x, y) N
    simp only at e1 e2 ⊢
    rw [e1, e2]
    exact h0
  exact (a_coin_keeps_every_ray_exactly_when_it_is_a_multiple_of_one (mpow M 3)).1 hkeep

/-- 4. Conversely a coin whose round brings the frame back brings every still field to rest at once. -/
theorem a_coin_whose_round_brings_the_frame_back_brings_every_still_field_to_rest_at_once (M : M2)
    (h : RoundBringsFrameBack M) : ComesToRest M := by
  intro x y
  refine ⟨0, (mpow M 3).a, fun p => ?_⟩
  obtain ⟨hb, hc, had⟩ := h
  show coinRound M (still x y) p = _
  rw [a_coins_round_takes_a_still_field_to_the_still_field_of_its_cube]
  simp only [Function.iterate_zero, id_eq, still, mvec, Prod.mk.injEq]
  rw [hb, hc, ← had]
  constructor <;> apply gi_eq_of_parts <;> simp only [gadd, gmul, gzero] <;> ring

theorem every_frame_of_the_relay_or_of_its_mirror_has_a_cross_number_not_nought_and_brings_the_frame_back :
    ∀ u v n : Fin 4,
      (cdet (frame u v n relayM) ≠ gzero ∧ RoundBringsFrameBack (frame u v n relayM)) ∧
      (cdet (frame u v n mirrorM) ≠ gzero ∧ RoundBringsFrameBack (frame u v n mirrorM)) := by
  decide +kernel

/-- 5. The relay from rest. -/
theorem the_relay_from_rest_a_coin_of_quarter_turns_loses_nothing_and_brings_every_still_field_to_rest_exactly_when_it_is_a_frame_of_the_relay_or_of_its_mirror
    (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    (LosesNothing (coin e) ∧ ComesToRest (coin e)) ↔
      ((∃ u v n : Fin 4, coin e = frame u v n relayM) ∨ (∃ u v n : Fin 4, coin e = frame u v n mirrorM)) := by
  constructor
  · rintro ⟨hl, hr⟩
    exact a_coin_with_cross_number_not_nought_whose_round_brings_the_frame_back_is_a_frame_of_the_relay_or_of_its_mirror e
      ((a_coin_of_quarter_turns_loses_nothing_exactly_when_its_cross_number_is_not_nought e).1 hl)
      (a_coin_that_loses_nothing_and_brings_every_still_field_to_rest_brings_the_frame_back _ hl hr)
  · rintro (⟨u, v, n, h⟩ | ⟨u, v, n, h⟩) <;> rw [h]
    · have := (every_frame_of_the_relay_or_of_its_mirror_has_a_cross_number_not_nought_and_brings_the_frame_back u v n).1
      exact ⟨a_coin_whose_cross_number_is_not_nought_loses_nothing _ this.1,
        a_coin_whose_round_brings_the_frame_back_brings_every_still_field_to_rest_at_once _ this.2⟩
    · have := (every_frame_of_the_relay_or_of_its_mirror_has_a_cross_number_not_nought_and_brings_the_frame_back u v n).2
      exact ⟨a_coin_whose_cross_number_is_not_nought_loses_nothing _ this.1,
        a_coin_whose_round_brings_the_frame_back_brings_every_still_field_to_rest_at_once _ this.2⟩

/-- 5. Such a coin doubles the weight and its two rounds are the knock. -/
theorem a_coin_of_quarter_turns_that_loses_nothing_and_brings_every_still_field_to_rest_doubles_the_weight_and_its_two_rounds_are_the_knock
    (e : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hl : LosesNothing (coin e)) (hr : ComesToRest (coin e)) :
    DoublesWeight (coin e) ∧ TwoRoundsAreTheKnock (coin e) := by
  have hd := (a_coin_of_quarter_turns_loses_nothing_exactly_when_its_cross_number_is_not_nought e).1 hl
  have hb := a_coin_that_loses_nothing_and_brings_every_still_field_to_rest_brings_the_frame_back _ hl hr
  refine ⟨a_cross_number_not_nought_and_the_frame_coming_back_give_the_doubled_weight e hd hb, ?_⟩
  rcases (the_relay_from_rest_a_coin_of_quarter_turns_loses_nothing_and_brings_every_still_field_to_rest_exactly_when_it_is_a_frame_of_the_relay_or_of_its_mirror e).1 ⟨hl, hr⟩ with
    ⟨u, v, n, h⟩ | ⟨u, v, n, h⟩ <;> rw [h]
  · exact ((every_frame_of_the_relay_or_of_its_mirror_has_a_cross_number_not_nought_and_two_rounds_that_are_the_knock u v n).1).2
  · exact ((every_frame_of_the_relay_or_of_its_mirror_has_a_cross_number_not_nought_and_two_rounds_that_are_the_knock u v n).2).2

/-- 6. The grid's own tick is the relay's coin tick, a place's number read as two Gaussian integers. -/
theorem the_grids_tick_is_the_relays_coin_tick (k : Fin 3) (ψ : V3 → Num4) (p : V3) :
    asGI (tickField k ψ p) = coinTick relayM k (fun q => asGI (ψ q)) p := by
  simp only [asGI, tickField, coinTick, mvec, relayM, APFPaper6.MarkWorld.relay, gadd, gmul, Prod.mk.injEq,
    GI.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem the_relay_is_a_coin_of_quarter_turns : coin (0, 1, 0, 3) = relayM := by decide

/-- 6. So the grid's walk loses nothing and brings every still field to rest. -/
theorem the_grids_walk_loses_nothing_and_brings_every_still_field_to_rest :
    LosesNothing relayM ∧ ComesToRest relayM := by
  rw [← the_relay_is_a_coin_of_quarter_turns]
  exact (the_relay_from_rest_a_coin_of_quarter_turns_loses_nothing_and_brings_every_still_field_to_rest_exactly_when_it_is_a_frame_of_the_relay_or_of_its_mirror
    (0, 1, 0, 3)).2 (Or.inl ⟨0, 0, 0, by decide⟩)

end APFSib.RelayFromRest
