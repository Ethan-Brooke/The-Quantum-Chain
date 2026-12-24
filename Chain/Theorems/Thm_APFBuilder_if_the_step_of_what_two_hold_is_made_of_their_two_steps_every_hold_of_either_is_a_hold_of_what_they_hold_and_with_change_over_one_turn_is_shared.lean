/-
name: APFBuilder_if_the_step_of_what_two_hold_is_made_of_their_two_steps_every_hold_of_either_is_a_hold_of_what_they_hold_and_with_change_over_one_turn_is_shared
title: If the step of what two hold is made of their two steps, every hold of either is a hold of what they hold, and with change-over one turn is shared
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's word of 07:55, "We can prove this with math: A hold of either of the two is a hold of what they hold."; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 The raw joint is anything that adds, a and b are the own steps of the two on it, j is what they hold of it, and K is the one step of what they hold.
 1. a_hold_of_either_is_a_hold_of_what_they_hold: let K be made of a and b (`MadeOfTheirSteps`), and let them hold nothing more than what the raw joint gives. Then any hold of either whose effect is fixed by
    what they hold is a change of what they hold that goes with K.
 2. on_the_whole_raw_joint: where they hold the whole raw joint, nothing is asked of it but that it is a hold.
 3. record_248_gives_it: if what they hold takes that one step when the first takes its own, K is so made.
 4. a_turn_of_either_is_the_same: if K is so made, K twice is the reverse, and changing the two over is a hold of what they hold, then a turn of either is one and the same change of it.
 5. their_step_is_that_one_or_it_taken_back: and K is that change, or that change taken back.
note: That K is so made is a premise. Record 248 gives it, and Auditor 269 counts record 248's content inside P10. That changing the two over is a hold of what they hold is a premise too. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AStepOfWhatTwoHoldThatIsMadeOfTheirTwoStepsAndNothingElse

set_option autoImplicit false

namespace APFBuilder.OwnStepOfTheTwo

variable {R W : Type*} [AddCommGroup R] [AddCommGroup W]

variable {a b : R →+ R} {j : R →+ W} {K : W →+ W}

/-- **The author's sentence.** Let the two hold nothing more than what their raw joint gives, and let their step be made of
their two steps. Then any hold `h` of either, if what it does is fixed by what they hold, is a hold of what they hold:
there is a change `P` of what they hold that `h` makes, and `P` goes with the step. -/
theorem a_hold_of_either_is_a_hold_of_what_they_hold (free : Free W) (made : MadeOfTheirSteps a b j K)
    (nothing_more : Function.Surjective j) (h : R →+ R) (ha : ∀ x, h (a x) = a (h x)) (hb : ∀ x, h (b x) = b (h x))
    (fixed : ∀ x y, j x = j y → j (h x) = j (h y)) :
    ∃ P : W →+ W, (∀ w, P (K w) = K (P w)) ∧ ∀ x, j (h x) = P (j x) := by
  let g := Function.surjInv nothing_more
  have gj : ∀ w, j (g w) = w := Function.surjInv_eq nothing_more
  let P : W →+ W :=
    { toFun := fun w => j (h (g w))
      map_zero' := by
        have := fixed (g 0) 0 (by rw [gj, map_zero])
        simpa using this
      map_add' := fun u v => by
        have := fixed (g (u + v)) (g u + g v) (by rw [map_add, gj, gj, gj])
        simpa using this }
  have reach : ∀ x, j (h x) = P (j x) := fun x => (fixed (g (j x)) x (gj _)).symm
  refine ⟨P, fun w => ?_, reach⟩
  obtain ⟨n, hn, p, q, r, s, m⟩ := made
  obtain ⟨x, rfl⟩ := nothing_more w
  rw [← sub_eq_zero]
  refine free n _ hn ?_
  have e : n • P (K (j x)) = n • K (P (j x)) := by
    rw [← map_zsmul P, m x, ← reach x, m (h x), map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      ← reach, ← reach, ← reach, ← reach, ha, hb, ha, hb]
  rw [smul_sub, e, sub_self]

/-- **With the whole raw joint held, nothing is asked of `h` but that it is a hold.** -/
theorem on_the_whole_raw_joint {K : R →+ R} (free : Free R) (made : MadeOfTheirSteps a b (AddMonoidHom.id R) K)
    (h : R →+ R) (ha : ∀ x, h (a x) = a (h x)) (hb : ∀ x, h (b x) = b (h x)) (x : R) : h (K x) = K (h x) := by
  obtain ⟨P, c, r⟩ := a_hold_of_either_is_a_hold_of_what_they_hold free made (fun w => ⟨w, rfl⟩) h ha hb
    (fun _ _ e => congrArg h e)
  have e : ∀ y, h y = P y := r
  rw [e, e]; exact c x

/-- **Record 248 is one case of it:** when either takes its own step, what they hold takes that one step too. -/
theorem record_248_gives_it (one : ∀ x, j (a x) = K (j x)) : MadeOfTheirSteps a b j K :=
  ⟨1, one_ne_zero, 0, 1, 0, 0, fun x => by rw [one]; module⟩

/-- **P10's second sentence, from two that name no way round.** The step of what they hold is made of their two steps, and
changing the two over is a hold of what they hold. Then a turn of either is one and the same change of what they hold. -/
theorem a_turn_of_either_is_the_same (free : Free W) (twice : ∀ w, K (K w) = -w) (hab : ∀ x, a (b x) = b (a x))
    (haa : ∀ x, a (a x) = -x) (hbb : ∀ x, b (b x) = -x) (made : MadeOfTheirSteps a b j K) (over : ChangeOver a b j K)
    (x : R) : j (a x) = j (b x) := by
  obtain ⟨n, hn, p, q, r, s, m⟩ := made
  obtain ⟨S, sa, sb, onto, P, hP, reach⟩ := over
  by_cases e : q = r
  · subst e
    have t : ∀ y, n • K (j (a y) - j (b y)) = (p + s) • (j (a y) - j (b y)) := by
      intro y
      have e1 : a (b (a y)) = -b y := by rw [← hab y, haa]
      have e2 : a (b (b y)) = -a y := by rw [hbb, map_neg]
      rw [map_sub, smul_sub, m, m, e1, e2, haa, hbb, ← hab y]; simp only [map_neg]; module
    have u : (n * n + (p + s) * (p + s)) • (j (a x) - j (b x)) = 0 := by
      have t2 : (n * n) • K (K (j (a x) - j (b x))) = ((p + s) * (p + s)) • (j (a x) - j (b x)) := by
        rw [mul_smul, ← map_zsmul K, t x, map_zsmul K, smul_comm n (p + s), t x, mul_smul]
      rw [twice] at t2
      rw [add_smul, ← t2]; module
    exact sub_eq_zero.mp (free _ _ (by nlinarith [mul_self_pos.mpr hn, mul_self_nonneg (p + s)]) u)
  · obtain ⟨y, rfl⟩ := onto x
    have l : n • K (j (S y)) = p • j (S y) + q • j (b (S y)) + r • j (a (S y)) + s • j (a (b (S y))) := by
      rw [reach y, ← hP, ← map_zsmul P, m y, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        ← reach, ← reach, ← reach, ← reach, sa, sb, sa, sb, ← hab]
    rw [m (S y)] at l
    refine sub_eq_zero.mp (free (q - r) _ (sub_ne_zero.mpr e) ?_)
    linear_combination (norm := module) l

/-- **And the step of what they hold is that one, or that one taken back.** Which of the two is not settled here. -/
theorem their_step_is_that_one_or_it_taken_back (free : Free W) (twice : ∀ w, K (K w) = -w)
    (haa : ∀ x, a (a x) = -x) (made : MadeOfTheirSteps a b j K) (same : ∀ x, j (a x) = j (b x)) (hab : ∀ x, a (b x) = b (a x)) :
    (∀ x, K (j x) = j (a x)) ∨ ∀ x, K (j x) = -j (a x) := by
  obtain ⟨n, hn, p, q, r, s, m⟩ := made
  have ab : ∀ x, j (a (b x)) = -j x := fun x => by rw [hab, ← same, haa, map_neg]
  have m' : ∀ x, n • K (j x) = (p - s) • j x + (q + r) • j (a x) := fun x => by rw [m, ← same, ab]; module
  generalize p - s = u at m'
  generalize q + r = v at m'
  have two : ∀ x, (u * u - v * v + n * n) • j x + (2 * (u * v)) • j (a x) = 0 := by
    intro x
    have k : (n * n) • K (K (j x)) = (u * u - v * v) • j x + (2 * (u * v)) • j (a x) := by
      rw [mul_smul, ← map_zsmul K, m' x, map_add, map_zsmul, map_zsmul, smul_add, smul_comm n u, smul_comm n v, m', m', haa, map_neg]
      module
    rw [twice] at k
    linear_combination (norm := module) -k
  by_cases z : ∀ x, j x = 0
  · exact Or.inl fun x => by rw [z, z, map_zero]
  obtain ⟨x, hx⟩ := not_forall.mp z
  have t2 := two (a x)
  rw [haa, map_neg] at t2
  have norm : ((u * u - v * v + n * n) * (u * u - v * v + n * n) + (2 * (u * v)) * (2 * (u * v))) • j x = 0 := by
    linear_combination (norm := module) (u * u - v * v + n * n) • two x - (2 * (u * v)) • t2
  have c : (u * u - v * v + n * n) * (u * u - v * v + n * n) + (2 * (u * v)) * (2 * (u * v)) = 0 := by
    by_contra c
    exact hx (free _ _ c norm)
  have c1 : u * u - v * v + n * n = 0 := by nlinarith [mul_self_nonneg (u * u - v * v + n * n), mul_self_nonneg (2 * (u * v))]
  have c2 : u * v = 0 := by nlinarith [mul_self_nonneg (u * u - v * v + n * n), mul_self_nonneg (2 * (u * v))]
  have nn : 0 < n * n := mul_self_pos.mpr hn
  have hu : u = 0 := by
    rcases mul_eq_zero.mp c2 with h | h
    · exact h
    · subst h; nlinarith [mul_self_nonneg u]
  subst hu
  have vn : (v - n) * (v + n) = 0 := by linear_combination -c1
  rcases mul_eq_zero.mp vn with h | h
  · left; intro x
    have := m' x
    rw [show v = n by omega, zero_smul, zero_add] at this
    exact sub_eq_zero.mp (free n _ hn (by rw [smul_sub, this, sub_self]))
  · right; intro x
    have := m' x
    rw [show v = -n by omega, zero_smul, zero_add] at this
    exact sub_eq_zero.mp (free n _ hn (by rw [smul_sub, this]; module))

end APFBuilder.OwnStepOfTheTwo
