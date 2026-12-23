/-
name: APFSib_what_two_rings_hold_that_speaks_of_neither_alone_is_the_sum_or_the_difference_of_their_turns_and_any_one_of_three_statements_says_the_sum_so_it_is_pairOf
title: What two rings hold that speaks of neither alone is the sum or the difference of their turns, and any one of three statements says the sum, so it is pairOf
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from B06's word "joint", Closet 602c0fca3, 23 December 2026, on the author's word to him of 08:08, "we can strengthen this further  - do it"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Joined: what is held of a ring of the one and a ring of the other adds, what a step does to it is fixed by what is held, some turn of the second hides one turn of the first, and turned right over it is not
 what it was.
 1. the_fork: then a turn of either is the same change of it, or each is the other taken back, on every sum of raw pairs.
 2. its_step_is_made_of_theirs: any change of it that adds and goes with a turn of the first is made of the two's own turns.
 3. any_one_settles_it: changing the two over is a hold of it, or it does not stand still when both have stepped, or either's step does its one own step to it or leaves it. Each is true exactly when the two
    turns are the same.
 4. it_is_the_number_on_file, P10_from_irreducibly_joint: then what is held is the number on file, and at every pair of rings of two sides each it is `pairOf` of the two numbers, sums of pairs drawn once, and
    nothing more.
 5. Controls: the_difference_is_such, both_ports_speak_of_one_alone, said_of_each_output_it_is_too_weak. they_can_be_met.
note: That two occupants at one place hold what is irreducibly joint in B06's sense, with the rings as members, is a reading. Which of the two it is, the sum or the difference, is one yes or no and is left
 open. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoRingsHoldThatSpeaksOfNoOneMemberAlone
import Theorems.Thm_APFSib_if_what_is_received_of_two_steps_adds_up_and_does_not_say_whose_step_is_whose_it_is_received_of_their_sum_and_a_step_of_either_is_the_same
import Definitions.Def_APFSib_TheTwoArrivalsTheirSumTheirDifferenceAndAReceiverThatDoesNotSayWho

set_option autoImplicit false

namespace APFSib.SpeaksOfNoOneAlone

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill

open APFSib.WhoSpokeIsNotSaid

variable {W : Type*} [AddCommGroup W]

theorem read_of_four {F : Joint → W} (h : ∀ x y, F (add1 x y) = F x + F y) (x : Joint) :
    F x = x.a • F one + x.b • F (knockA one) + x.c • F (knockB one) + x.d • F (knockA (knockB one)) := by
  let ax (u : Joint) : ℤ →+ W := AddMonoidHom.mk' (fun n => F ⟨n * u.a, n * u.b, n * u.c, n * u.d⟩) fun p q => by
    rw [← h]; congr 1; ext <;> simp [add1, add_mul]
  have e : ∀ (u : Joint) (n : ℤ), F ⟨n * u.a, n * u.b, n * u.c, n * u.d⟩ = n • F u := by
    intro u n
    have t := map_zsmul (ax u) n (1 : ℤ)
    have l : ax u (n • (1 : ℤ)) = F ⟨n * u.a, n * u.b, n * u.c, n * u.d⟩ := by simp [ax]
    have r : ax u 1 = F u := by show F _ = F u; simp
    rw [l, r] at t; exact t
  rw [← e, ← e, ← e, ← e, ← h, ← h, ← h]
  congr 1; ext <;> simp [add1, one, knockA, knockB]

theorem of_neg {F : Joint → W} (h : ∀ x y, F (add1 x y) = F x + F y) (x : Joint) : F (neg1 x) = -F x := by
  rw [read_of_four h, read_of_four h x]; simp only [neg1, neg_smul]; abel

theorem two_turns (x : Joint) : knockA (knockA x) = neg1 x ∧ knockB (knockB x) = neg1 x ∧ knockA (knockB x) = knockB (knockA x) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [knockA, knockB, neg1]

theorem turned_second (F : Joint → W) (n : ∀ x, F (neg1 x) = -F x) (k : ℕ) :
    F (knockA (turnedB k one)) = F (knockA one) ∨ F (knockA (turnedB k one)) = -F (knockA one) ∨
      F (knockA (turnedB k one)) = F (knockA (knockB one)) ∨ F (knockA (turnedB k one)) = -F (knockA (knockB one)) := by
  have step : ∀ k, F (knockA (turnedB (k + 2) one)) = -F (knockA (turnedB k one)) := by
    intro k
    exact n (knockA (turnedB k one))
  induction k using Nat.twoStepInduction with
  | zero => exact Or.inl rfl
  | one => exact Or.inr (Or.inr (Or.inl rfl))
  | more k ih _ =>
      rw [step]
      rcases ih with e | e | e | e <;> rw [e] <;> simp

theorem from_one_pair {F : Joint → W} (h : ∀ x y, F (add1 x y) = F x + F y) :
    ((F (knockA one) = F (knockB one) ∧ F (knockA (knockB one)) = -F one) → Shared F) ∧
    ((F (knockA one) = -F (knockB one) ∧ F (knockA (knockB one)) = F one) → Opposite F) := by
  constructor
  all_goals
    rintro ⟨h1, h2⟩ x
    rw [read_of_four h (knockA x), read_of_four h (knockB x), h1, h2]
    generalize F one = u
    generalize F (knockB one) = v
    simp only [knockA, knockB]
    module

/-- **1. The fork.** What the two hold together is one of two things: a turn of either is the same change of it, or each is the
other taken back. It holds on every raw pair and every sum of them, though the condition was asked of one pair. -/
theorem the_fork {F : Joint → W} (h : Joined F) : Shared F ∨ Opposite F := by
  obtain ⟨k, hk⟩ := h.noOneAlone
  have n := of_neg h.adds
  have hd := h.held
  have na : ∀ x, F (knockA (neg1 x)) = -F (knockA x) := fun x => by
    rw [← n]; rfl
  have nb : ∀ x, F (knockB (neg1 x)) = -F (knockB x) := fun x => by
    rw [← n]; rfl
  have bab : F (knockB (knockA (knockB one))) = -F (knockA one) := by
    rw [← (two_turns _).2.2, (two_turns _).2.1, na]
  rcases turned_second F n k with e | e | e | e <;> rw [e] at hk
  · have := (h.acts _ _ hk).1
    rw [(two_turns _).1, hk] at this
    exact absurd this hd
  · have := (h.acts (knockA one) (neg1 one) (by rw [n, ← hk, neg_neg])).1
    rw [(two_turns _).1, na, hk] at this
    exact absurd this hd
  · have := (h.acts _ _ hk).2
    rw [bab] at this
    exact Or.inr ((from_one_pair h.adds).2 ⟨by rw [← this, neg_neg], hk⟩)
  · have q : F (knockA (knockB one)) = -F one := by rw [← hk, neg_neg]
    have := (h.acts (knockA (knockB one)) (neg1 one) (by rw [q, n])).2
    rw [bab, nb, neg_inj] at this
    exact Or.inl ((from_one_pair h.adds).1 ⟨this, q⟩)

/-- **2. So it has no step of its own.** Any change `K` of what they hold that goes with a turn of the first is made of the two's
own turns. This is line 1 of builder 636, here a theorem. -/
theorem its_step_is_made_of_theirs {F : Joint → W} (h : Joined F) (K : W → W) (z : Joint) (start : K (F one) = F z)
    (goes : ∀ x y, K (F x) = F y → K (F (knockA x)) = F (knockA y)) (adds : ∀ u v, K (u + v) = K u + K v) :
    ∃ p q : ℤ, ∀ x, K (F x) = p • F x + q • F (knockA x) := by
  let L : W →+ W := AddMonoidHom.mk' K adds
  have hL : ∀ w, K w = L w := fun _ => rfl
  have hz := read_of_four h.adds
  have k1 : L (F (knockA one)) = F (knockA z) := goes _ _ start
  have k0 : L (F one) = F z := start
  rcases the_fork h with s | s
  · have b1 : F (knockB one) = F (knockA one) := (s one).symm
    have ab : F (knockA (knockB one)) = -F one := by
      rw [(two_turns _).2.2, ← s, (two_turns _).1, of_neg h.adds]
    refine ⟨z.a - z.d, z.b + z.c, fun x => ?_⟩
    rw [hL, hz x, hz (knockA x), b1, ab]
    simp only [map_add, map_zsmul, map_neg]
    rw [k0, k1, hz z, hz (knockA z), b1, ab]
    generalize F one = u
    generalize F (knockA one) = v
    simp only [knockA]; module
  · have b1 : F (knockB one) = -F (knockA one) := by rw [s one, neg_neg]
    have ab : F (knockA (knockB one)) = F one := by
      have := s (knockA one)
      rw [(two_turns _).1, of_neg h.adds, neg_inj] at this
      rw [(two_turns _).2.2]; exact this.symm
    refine ⟨z.a + z.d, z.b - z.c, fun x => ?_⟩
    rw [hL, hz x, hz (knockA x), b1, ab]
    simp only [map_add, map_zsmul, map_neg]
    rw [k0, k1, hz z, hz (knockA z), b1, ab]
    generalize F one = u
    generalize F (knockA one) = v
    simp only [knockA]; module

theorem not_both {F : Joint → W} (h : Joined F) (s : Shared F) (o : Opposite F) : False := by
  have n := of_neg h.adds
  have e : F (knockB one) = F (neg1 (knockB one)) := by rw [n]; exact (s one).symm.trans (o one)
  have := (h.acts _ _ e).2
  rw [(two_turns _).2.1] at this
  have b : knockB (neg1 (knockB one)) = one := by ext <;> simp [knockB, neg1, one]
  rw [b] at this
  exact h.held this

theorem when_opposite_it_stands_still {F : Joint → W} (h : Joined F) (o : Opposite F) (x : Joint) :
    F (knockA (knockB x)) = F x := by
  have := o (knockA x)
  rw [(two_turns _).1, of_neg h.adds, neg_inj] at this
  rw [(two_turns _).2.2]; exact this.symm

theorem when_shared_it_is_turned_over {F : Joint → W} (h : Joined F) (s : Shared F) (x : Joint) :
    F (knockA (knockB x)) = -F x := by
  rw [(two_turns _).2.2, ← s, (two_turns _).1, of_neg h.adds]

/-- **3. Three plain statements, and any one of them settles it.** Each is false of the difference and true of the sum. -/
theorem any_one_settles_it {F : Joint → W} (h : Joined F) :
    (OverIsAHold F ↔ Shared F) ∧ (ReEntersWhenBothStep F ↔ Shared F) ∧ (OneOwnStep F ↔ Shared F) := by
  have n := of_neg h.adds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨P, goes, hP⟩
    have a1 : P (F one) = F one := (hP one).symm
    have a2 : P (F (knockA one)) = F (knockA one) := goes _ _ a1
    have o2 : over (knockA one) = knockB one := by ext <;> simp [over, knockA, knockB, one]
    have a3 : F (knockB one) = F (knockA one) := by rw [← o2, hP, a2]
    refine (from_one_pair h.adds).1 ⟨a3.symm, ?_⟩
    rw [(two_turns _).2.2, ← (h.acts _ _ a3).2, (two_turns _).2.1, n]
  · intro s
    refine ⟨id, fun _ _ e => (h.acts _ _ e).1, fun x => ?_⟩
    show F (over x) = F x
    rw [read_of_four h.adds (over x), read_of_four h.adds x, s one]
    generalize F one = u
    generalize F (knockB one) = v
    simp only [over]; module
  · intro r
    rcases the_fork h with s | o
    · exact s
    · exact absurd (when_opposite_it_stands_still h o one) r
  · intro s e
    rw [when_shared_it_is_turned_over h s, ← n] at e
    exact h.held e
  · rintro ⟨K, a, b⟩
    have na : ¬ ∀ x, F (knockA x) = F x := fun e => h.held (by rw [← (two_turns _).1, e, e])
    have nb : ¬ ∀ x, F (knockB x) = F x := fun e => h.held (by rw [← (two_turns _).2.1, e, e])
    exact fun x => ((a.resolve_right na) x).trans ((b.resolve_right nb) x).symm
  · intro s
    classical
    refine ⟨fun w => if e : ∃ x, F x = w then F (knockA e.choose) else w, Or.inl fun x => ?_, Or.inl fun x => ?_⟩
    · have e : ∃ y, F y = F x := ⟨x, rfl⟩
      beta_reduce; rw [dif_pos e]; exact ((h.acts _ _ e.choose_spec).1).symm
    · have e : ∃ y, F y = F x := ⟨x, rfl⟩
      beta_reduce; rw [dif_pos e, ← s x]; exact ((h.acts _ _ e.choose_spec).1).symm

theorem shared_reads {F : Joint → W} (h : Joined F) (s : Shared F) (x : Joint) :
    F x = (fold x).re • F one + (fold x).im • F (knockA one) := by
  rw [read_of_four h.adds x, when_shared_it_is_turned_over h s, ← s one]
  generalize F one = u
  generalize F (knockA one) = v
  simp only [fold]; module

/-- **4. Two raw joints are held alike exactly when their number on file is the same.** -/
theorem it_is_the_number_on_file (free : Free W) {F : Joint → W} (h : Joined F) (s : Shared F) (x y : Joint) :
    F x = F y ↔ fold x = fold y := by
  constructor
  · intro e
    -- the difference of the two is held as nought
    set z := add1 x (neg1 y) with hz
    have z0 : F z = 0 := by rw [hz, h.adds, of_neg h.adds, e, add_neg_cancel]
    have fz : fold z = fold x - fold y := by apply Zsqrtd.ext <;> simp [hz, fold, add1, neg1] <;> ring
    have zero : F (add1 one (neg1 one)) = 0 := by rw [h.adds, of_neg h.adds, add_neg_cancel]
    have t0 : F (knockA z) = 0 := by
      have := (h.acts z (add1 one (neg1 one)) (z0.trans zero.symm)).1
      rw [this]; rw [show knockA (add1 one (neg1 one)) = add1 one (neg1 one) by ext <;> simp [knockA, add1, neg1, one]]; exact zero
    have e1 := shared_reads h s z
    have e2 := shared_reads h s (knockA z)
    rw [z0] at e1; rw [t0] at e2
    have r2 : (fold (knockA z)).re = -(fold z).im ∧ (fold (knockA z)).im = (fold z).re := by
      constructor <;> simp [fold, knockA] <;> ring
    rw [r2.1, r2.2] at e2
    have sq : ((fold z).re * (fold z).re + (fold z).im * (fold z).im) • F one = 0 := by
      have : ((fold z).re * (fold z).re + (fold z).im * (fold z).im) • F one =
          (fold z).re • ((fold z).re • F one + (fold z).im • F (knockA one)) -
          (fold z).im • (-(fold z).im • F one + (fold z).re • F (knockA one)) := by module
      rw [this, ← e1, ← e2]; simp
    have ne : F one ≠ 0 := fun q => h.held (by rw [of_neg h.adds, q, neg_zero])
    have q0 : (fold z).re * (fold z).re + (fold z).im * (fold z).im = 0 := by
      by_contra q; exact ne (free _ _ q sq)
    have a0 : (fold z).re = 0 := by nlinarith [mul_self_nonneg (fold z).re, mul_self_nonneg (fold z).im]
    have b0 : (fold z).im = 0 := by nlinarith [mul_self_nonneg (fold z).re, mul_self_nonneg (fold z).im]
    have : fold z = 0 := Zsqrtd.ext a0 b0
    rw [fz] at this; exact sub_eq_zero.mp this
  · intro e
    rw [shared_reads h s x, shared_reads h s y, e]

theorem the_sum_is_such : Joined theSum ∧ Shared theSum := by
  refine ⟨⟨fun x y => ?_, fun x y e => ?_, ⟨3, ?_⟩, ?_⟩, fun x => ?_⟩
  · simp only [theSum, fold, add1, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring
  · simp only [theSum, fold, knockA, knockB, Prod.mk.injEq] at e ⊢
    obtain ⟨p, q⟩ := e; constructor <;> constructor <;> linarith
  · simp [theSum, fold, turnedB, knockA, knockB, one]
  · simp [theSum, fold, neg1, one]
  · simp only [theSum, fold, knockA, knockB, Prod.mk.injEq]; constructor <;> ring

/-- **The difference is irreducibly joint as well.** It passes everything that was asked, and it answers no to the one question. -/
theorem the_difference_is_such : Joined difference ∧ Opposite difference ∧ ¬ OverIsAHold difference ∧
    ¬ ReEntersWhenBothStep difference ∧ ¬ OneOwnStep difference := by
  have h : Joined difference := by
    refine ⟨fun x y => ?_, fun x y e => ?_, ⟨1, ?_⟩, ?_⟩
    · simp only [difference, add1, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring
    · simp only [difference, knockA, knockB, Prod.mk.injEq] at e ⊢
      obtain ⟨p, q⟩ := e; constructor <;> constructor <;> linarith
    · simp [difference, turnedB, knockA, knockB, one]
    · simp [difference, neg1, one]
  have o : Opposite difference := by
    intro x
    simp only [difference, knockA, knockB, Prod.neg_mk, Prod.mk.injEq]; constructor <;> ring
  obtain ⟨p, q, r⟩ := any_one_settles_it h
  exact ⟨h, o, fun e => not_both h (p.1 e) o, fun e => not_both h (q.1 e) o, fun e => not_both h (r.1 e) o⟩

/-- **Both ports at once are not irreducibly joint:** no turning of the second hides a turn of the first. Together they tell of
the first alone whether it has been turned an even number of times. -/
theorem both_ports_speak_of_one_alone : (¬ ∃ k : ℕ, bothPorts (knockA (turnedB k one)) = bothPorts one) ∧
    ∀ i j i' j' : Fin 4, bothPorts (turnedA i (turnedB j one)) = bothPorts (turnedA i' (turnedB j' one)) →
      (i : ℕ) % 2 = (i' : ℕ) % 2 := by
  constructor
  · rintro ⟨k, hk⟩
    have ad : ∀ x y, bothPorts (add1 x y) = bothPorts x + bothPorts y := fun x y =>
      Prod.ext (the_sum_is_such.1.adds x y) (the_difference_is_such.1.adds x y)
    have := turned_second bothPorts (of_neg ad) k
    rw [hk] at this
    revert this; decide
  · decide

/-- It has to be said of the ring, and not of each of its two outputs. Turned right over together, the two rings leave both ports as
they were, so each output by itself is open. -/
theorem said_of_each_output_it_is_too_weak : bothPorts (turnedA 2 (turnedB 2 one)) = bothPorts one := by decide

variable (F : Fin 2 → Fin 2 → Joint → W)

/-- **P10.** At one place, take each ring of the one with each ring of the other. Let what is held of the two be irreducibly joint
(`Joined`), and let any one of the three statements hold. Then:
1. pairs of their two numbers are held alike exactly when `pairOf` is the same;
2. so are families of pairs, each pair drawn once, exactly when the sums of `pairOf` are, and nothing more is held;
3. a turn of either is one and the same change of it, and it is the one quarter turn of the joint. -/
theorem P10_from_irreducibly_joint (free : Free W) (h : ∀ i j, Joined (F i j))
    (yes : ∀ i j, OverIsAHold (F i j) ∨ ReEntersWhenBothStep (F i j) ∨ OneOwnStep (F i j)) :
    (∀ x y x' y' : Num4, HeldAlike F (raw4 x y) (raw4 x' y') ↔ pairOf x y = pairOf x' y') ∧
    (∀ R S, HeldAlike F R S ↔ fold4 R = fold4 S) ∧
    (∀ L, fold4 (family L) = (L.map fun p => pairOf p.1 p.2).foldr
      (fun J K => (⟨J.1.r + K.1.r, J.1.x + K.1.x, J.1.y + K.1.y, J.1.z + K.1.z⟩,
        ⟨J.2.r + K.2.r, J.2.x + K.2.x, J.2.y + K.2.y, J.2.z + K.2.z⟩)) (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)) ∧
    (∀ R, HeldAlike F (knockFirst R) (knockSecond R) ∧ fold4 (knockFirst R) = jquarter (fold4 R) ∧
      fold4 (knockSecond R) = jquarter (fold4 R)) := by
  have s : ∀ i j, Shared (F i j) := fun i j => by
    obtain ⟨p, q, r⟩ := any_one_settles_it (h i j)
    rcases yes i j with e | e | e
    exacts [p.1 e, q.1 e, r.1 e]
  have key : ∀ R S, HeldAlike F R S ↔ fold4 R = fold4 S := by
    intro R S
    have split : fold4 R = fold4 S ↔ (fold R.b00 = fold S.b00 ∧ fold R.b01 = fold S.b01) ∧ fold R.b10 = fold S.b10 ∧
        fold R.b11 = fold S.b11 := by
      simp only [fold4, numOf, Prod.mk.injEq, Num4.mk.injEq, Zsqrtd.ext_iff]; tauto
    rw [split]
    constructor
    · intro e
      exact ⟨⟨(it_is_the_number_on_file free (h 0 0) (s 0 0) _ _).1 (e 0 0), (it_is_the_number_on_file free (h 0 1) (s 0 1) _ _).1 (e 0 1)⟩,
        (it_is_the_number_on_file free (h 1 0) (s 1 0) _ _).1 (e 1 0), (it_is_the_number_on_file free (h 1 1) (s 1 1) _ _).1 (e 1 1)⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ i j
      rw [it_is_the_number_on_file free (h i j) (s i j)]
      fin_cases i <;> fin_cases j
      exacts [a, b, c, d]
  refine ⟨fun x y x' y' => ?_, key, fun L => ?_, fun R => ⟨fun i j => ?_, ?_, ?_⟩⟩
  · rw [key, the_fold_of_the_raw_pair_is_the_paper_6_pair, the_fold_of_the_raw_pair_is_the_paper_6_pair]
  · induction L with
    | nil => rfl
    | cons p L ih =>
        have a : fold4 (family (p :: L)) = fold4 (add4 (raw4 p.1 p.2) (family L)) := rfl
        rw [a, List.map_cons, List.foldr_cons, ← ih, ← the_fold_of_the_raw_pair_is_the_paper_6_pair]
        generalize raw4 p.1 p.2 = P
        generalize family L = Q
        simp only [fold4, numOf, fold, add4, add1, Prod.mk.injEq, Num4.mk.injEq]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ring
  · have := s i j (block R i j)
    fin_cases i <;> fin_cases j <;> exact this
  · exact (both_ways_knocks_fold_to_the_joints_quarter_turn R).1
  · exact (both_ways_knocks_fold_to_the_joints_quarter_turn R).2

/-- The premises can be met: the sum at every pair of rings. -/
theorem they_can_be_met : ∀ _i _j : Fin 2, Joined theSum ∧ OverIsAHold theSum := fun _ _ =>
  ⟨the_sum_is_such.1, (any_one_settles_it the_sum_is_such.1).1.2 the_sum_is_such.2⟩

end APFSib.SpeaksOfNoOneAlone
