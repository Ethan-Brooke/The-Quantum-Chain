/-
name: APFSib_on_one_raw_block_the_minimal_predictor_of_a_joint_in_one_sense_has_the_products_as_its_states_and_does_not_see_the_hand
title: On one raw block the minimal predictor of a joint in one sense has the products as its states, and does not see the hand
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Where equal readings stay equal under every step, one future is one reading.
 2. In one sense the predictor's states are the product classes, and it forgets which member turned.
 3. In opposite senses they are the conjugate classes, and it remembers.
 4. The product, and the product read backward, have the same futures: the hand is no fact of the predictor.
 5. On the sixteen settings of two four-step counters, the states are the classes of the total exactly when two checks hold.
note: The sense is a premise. One letter differs from the research file: a map or a type named by a single capital there is V here, for the gate's rule. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTwoKnocksAsStepsTheJointReadingsAsMapsAndTheSettingsOfTwoCounters
import Theorems.Thm_APFBuilder_a_joint_of_one_raw_block_read_onto_one_plane_takes_the_two_knocks_as_one_turn_or_as_opposite_turns_and_is_the_product_or_the_conjugate
import Theorems.Thm_APFSib_one_sense_at_the_joint_reads_exactly_the_products_and_leaves_the_hand_open_and_forward_knocks_fix_it
import Definitions.Def_APFBuilder_OneRawBlockOfTwoMembersTheTwoKnocksTheTwoReadingsAndAJointOntoOnePlane
import Definitions.Def_APFSib_AJointOnWhichBothKnocksTurnBackward

set_option autoImplicit false

namespace APFSib.PredictorAt21Dec

open APFSib.Predictor

theorem where_every_step_keeps_the_readings_classes_one_future_is_one_reading
    {S A O : Type} (step : A → S → S) (read : S → O)
    (hkeep : ∀ a x y, read x = read y → read (step a x) = read (step a y)) (x y : S) :
    SameFuture step read x y ↔ read x = read y := by
  constructor
  · intro h; exact h []
  · intro h w
    induction w generalizing x y with
    | nil => exact h
    | cons a w ih => exact ih (step a x) (step a y) (hkeep a x y h)

open Builder.Orient572 Sib.Orient641

theorem a_joints_classes_are_kept_by_both_knocks (J : Joint) (b : Bool) (x y : Raw)
    (h : J.F x = J.F y) : J.F (knock b x) = J.F (knock b y) := by
  cases b
  · simp only [knock, J.first, h]
  · simp only [knock, J.second, h]

/-- On one raw block with a joint as the reading, one future is one reading of the joint. -/
theorem on_one_block_one_future_is_one_reading_of_the_joint (J : Joint) (x y : Raw) :
    SameFuture knock J.F x y ↔ J.F x = J.F y :=
  where_every_step_keeps_the_readings_classes_one_future_is_one_reading knock J.F
    (a_joints_classes_are_kept_by_both_knocks J) x y

/-- **In one sense, the predictor's states are the product classes.** -/
theorem in_one_sense_one_future_is_one_product (J : Joint) (hsense : 0 < J.T.c * J.V.c)
    (x y : Raw) : SameFuture knock J.F x y ↔ prodR x = prodR y := by
  rw [on_one_block_one_future_is_one_reading_of_the_joint]
  exact one_sense_nothing_more J hsense x y

/-- In one sense the predictor forgets which member turned. -/
theorem in_one_sense_the_predictor_forgets_which_member_turned (J : Joint)
    (hsense : 0 < J.T.c * J.V.c) (x : Raw) :
    SameFuture knock J.F (knock1 x) (knock2 x) := by
  rw [on_one_block_one_future_is_one_reading_of_the_joint]
  exact (one_sense_is_the_product J hsense).1 x

/-- An onto reading that is read through another onto one, with a section, has the same classes. -/
theorem the_classes_agree_when_read_through (F G : Raw →+ Plane) (hF : Function.Surjective F)
    (a b : Raw) (hfac : ∀ x, F x = (G x).1 • F a + (G x).2 • F b) (x y : Raw) :
    F x = F y → G x = G y := by
  intro hxy
  set p := F a
  set q := F b
  obtain ⟨xu, hu⟩ := hF (1, 0)
  obtain ⟨xw, hw⟩ := hF (0, 1)
  rw [hfac] at hu hw
  have hz : F (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [hfac] at hz
  set z := G (x - y) with hzdef
  set u := G xu
  set w := G xw
  have hu1 := congrArg Prod.fst hu
  have hu2 := congrArg Prod.snd hu
  have hw1 := congrArg Prod.fst hw
  have hw2 := congrArg Prod.snd hw
  have hz' := congrArg Prod.fst hz
  have hz'' := congrArg Prod.snd hz
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at hz' hz'' hu1 hu2 hw1 hw2
  have hD : (p.1 * q.2 - q.1 * p.2) * (u.1 * w.2 - u.2 * w.1) = 1 := by
    linear_combination (w.1 * p.2 + w.2 * q.2) * hu1 + hw2 - (u.1 * p.2 + u.2 * q.2) * hw1
  have z1 : z.1 = 0 := by
    linear_combination (-z.1) * hD + (u.1 * w.2 - u.2 * w.1) * (q.2 * hz' - q.1 * hz'')
  have z2 : z.2 = 0 := by
    linear_combination (-z.2) * hD + (u.1 * w.2 - u.2 * w.1) * (p.1 * hz'' - p.2 * hz')
  have h0 : z = 0 := Prod.ext z1 z2
  rw [hzdef, map_sub, sub_eq_zero] at h0
  exact h0

/-- **In opposite senses, the predictor's states are the conjugate classes.** -/
theorem in_opposite_senses_one_future_is_one_conjugate (J : Joint) (hsense : J.T.c * J.V.c < 0)
    (x y : Raw) : SameFuture knock J.F x y ↔ conjR x = conjR y := by
  rw [on_one_block_one_future_is_one_reading_of_the_joint]
  have hfwd := (opposite_senses_is_the_conjugate J hsense).2
  have hfac : ∀ x, J.F x = (conjR x).1 • J.F (1, 0, 0, 0) + (conjR x).2 • J.F (0, 0, 1, 0) := by
    intro x
    have hc : conjR x = conjR (((conjR x).1, 0, (conjR x).2, 0) : Raw) := by
      obtain ⟨x0, x1, x2, x3⟩ := x; simp [conjR]
    rw [hfwd x _ hc]
    have e : (((conjR x).1, 0, (conjR x).2, 0) : Raw) =
        (conjR x).1 • ((1, 0, 0, 0) : Raw) + (conjR x).2 • ((0, 0, 1, 0) : Raw) := by
      simp
    rw [e, map_add, map_zsmul, map_zsmul]
  exact ⟨the_classes_agree_when_read_through J.F conjHom J.onto _ _ hfac x y, hfwd x y⟩

/-- In opposite senses the predictor remembers which member turned. -/
theorem in_opposite_senses_the_predictor_remembers_which_member_turned (J : Joint)
    (hsense : J.T.c * J.V.c < 0) :
    ¬ SameFuture knock J.F (knock1 (1, 0, 0, 0)) (knock2 (1, 0, 0, 0)) := by
  rw [in_opposite_senses_one_future_is_one_conjugate J hsense]
  simp [conjR, knock1, knock2]

/-- **The hand is not a fact of the predictor.** The joint read as the product and the joint read
as conj(a b), on which each knock turns backward (Sib 641), have exactly the same futures. -/
theorem the_predictor_does_not_see_the_hand (x y : Raw) :
    SameFuture knock prodHom x y ↔ SameFuture knock backward.F x y := by
  have hp : ∀ a x y, prodHom x = prodHom y → prodHom (knock a x) = prodHom (knock a y) := by
    intro a x y h
    cases a
    · show prodR (knock1 x) = prodR (knock1 y)
      rw [(prodR_knocks x).1, (prodR_knocks y).1]; exact congrArg turn h
    · show prodR (knock2 x) = prodR (knock2 y)
      rw [(prodR_knocks x).2, (prodR_knocks y).2]; exact congrArg turn h
  rw [where_every_step_keeps_the_readings_classes_one_future_is_one_reading knock prodHom hp,
    on_one_block_one_future_is_one_reading_of_the_joint backward, one_sense_leaves_the_hand.2.2.2.2,
    one_sense_leaves_the_hand.2.2.2.2]
  show prodR x = prodR y ↔ _
  constructor
  · intro h; rw [h]
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (neg_injective h2)

section Settings

variable {O : Type} (f : Setting → O)
  (hre : ∀ a x y, f x = f y → f (advance a x) = f (advance a y))

include hre in
theorem reusable_classes_move_with_every_shift (d : Setting) (x y : Setting) (h : f x = f y) :
    f (x + d) = f (y + d) := by
  have hA : ∀ n : ℕ, ∀ x y : Setting, f x = f y → f (x + ((n : ZMod 4), 0)) = f (y + ((n : ZMod 4), 0)) := by
    intro n
    induction n with
    | zero =>
      intro x y h
      have e : ∀ z : Setting, z + (((0 : ℕ) : ZMod 4), 0) = z := fun z => by ext <;> simp
      rw [e, e]; exact h
    | succ n ih =>
      intro x y h
      have := hre false _ _ (ih x y h)
      simp only [advance] at this
      have e : ∀ z : Setting, z + ((n : ZMod 4), 0) + (1, 0) = z + (((n + 1 : ℕ) : ZMod 4), 0) := by
        intro z; ext <;> simp [add_assoc]
      rwa [e, e] at this
  have hB : ∀ n : ℕ, ∀ x y : Setting, f x = f y → f (x + (0, (n : ZMod 4))) = f (y + (0, (n : ZMod 4))) := by
    intro n
    induction n with
    | zero =>
      intro x y h
      have e : ∀ z : Setting, z + (0, ((0 : ℕ) : ZMod 4)) = z := fun z => by ext <;> simp
      rw [e, e]; exact h
    | succ n ih =>
      intro x y h
      have := hre true _ _ (ih x y h)
      simp only [advance] at this
      have e : ∀ z : Setting, z + (0, (n : ZMod 4)) + (0, 1) = z + (0, ((n + 1 : ℕ) : ZMod 4)) := by
        intro z; ext <;> simp [add_assoc]
      rwa [e, e] at this
  have h1 := hA d.1.val x y h
  have h2 := hB d.2.val _ _ h1
  have e : ∀ z : Setting, z + ((d.1.val : ZMod 4), 0) + (0, (d.2.val : ZMod 4)) = z + d := by
    intro z; ext <;> simp
  rwa [e, e] at h2

include hre in
/-- **Auditor 240's criterion, as the predictor's states.** Where equal answers stay equal under the
same next A and the same next B, the predictor's states are the product classes (one future exactly
when the totals agree) iff A alone and B alone from rest read alike and BB from rest reads apart
from rest. -/
theorem the_predictors_states_are_the_product_classes_iff_two_checks :
    (∀ x y, SameFuture advance f x y ↔ x.1 + x.2 = y.1 + y.2) ↔
      (f (1, 0) = f (0, 1) ∧ f (0, 2) ≠ f (0, 0)) := by
  have hsf := where_every_step_keeps_the_readings_classes_one_future_is_one_reading advance f hre
  constructor
  · intro h
    refine ⟨(hsf _ _).1 ((h _ _).2 (by decide)), fun e => ?_⟩
    have := (h _ _).1 ((hsf _ _).2 e)
    revert this; decide
  · rintro ⟨h10, h2⟩ x y
    rw [hsf]
    have shift : ∀ z : Setting, f (z + (1, 0)) = f (z + (0, 1)) := by
      intro z
      have := reusable_classes_move_with_every_shift f hre z _ _ h10
      rwa [add_comm (1, 0) z, add_comm (0, 1) z] at this
    have slide : ∀ n : ℕ, ∀ z : Setting, f z = f (z + ((n : ZMod 4), -(n : ZMod 4))) := by
      intro n
      induction n with
      | zero =>
        intro z
        have e : z + (((0 : ℕ) : ZMod 4), -((0 : ℕ) : ZMod 4)) = z := by ext <;> simp
        rw [e]
      | succ n ih =>
        intro z
        rw [ih z]
        have := shift (z + ((n : ZMod 4), -(n : ZMod 4)) + (0, -1))
        have e1 : z + ((n : ZMod 4), -(n : ZMod 4)) + (0, -1) + (0, 1) =
            z + ((n : ZMod 4), -(n : ZMod 4)) := by ext <;> simp
        have e2 : z + ((n : ZMod 4), -(n : ZMod 4)) + (0, -1) + (1, 0) =
            z + (((n + 1 : ℕ) : ZMod 4), -((n + 1 : ℕ) : ZMod 4)) := by
          ext <;> simp <;> ring
        rw [e1, e2] at this
        exact this.symm
    have same_total : ∀ x y : Setting, x.1 + x.2 = y.1 + y.2 → f x = f y := by
      intro x y hs
      have := slide (y.1 - x.1).val x
      rw [ZMod.natCast_zmod_val] at this
      rw [this]
      congr 1
      ext
      · simp
      · simp only [Prod.snd_add]; linear_combination hs
    have hrest : ∀ d : ZMod 4, f (d, 0) = f (0, 0) → d = 0 := by
      have h20 : f (2, 0) ≠ f (0, 0) := by
        rw [same_total (2, 0) (0, 2) (by decide)]; exact h2
      have h10' : f (1, 0) ≠ f (0, 0) := by
        intro e
        have := reusable_classes_move_with_every_shift f hre (1, 0) _ _ e
        rw [show ((1, 0) : Setting) + (1, 0) = (2, 0) by decide,
          show ((0, 0) : Setting) + (1, 0) = (1, 0) by decide] at this
        exact h20 (this.trans e)
      intro d hd
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
        have k : ∀ e : ZMod 4, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by decide
        exact k d
      rcases hcases with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hd h10'
      · exact absurd hd h20
      · exfalso
        have := reusable_classes_move_with_every_shift f hre (1, 0) _ _ hd
        rw [show ((3, 0) : Setting) + (1, 0) = (0, 0) by decide,
          show ((0, 0) : Setting) + (1, 0) = (1, 0) by decide] at this
        exact h10' this.symm
    constructor
    · intro hxy
      have hx := same_total x (x.1 + x.2, 0) (by simp)
      have hy := same_total y (y.1 + y.2, 0) (by simp)
      have e : f (x.1 + x.2, 0) = f (y.1 + y.2, 0) := hx.symm.trans (hxy.trans hy)
      have := reusable_classes_move_with_every_shift f hre (-(y.1 + y.2), 0) _ _ e
      have e1 : ((x.1 + x.2, 0) : Setting) + (-(y.1 + y.2), 0) = (x.1 + x.2 - (y.1 + y.2), 0) := by
        ext <;> simp [sub_eq_add_neg]
      have e2 : ((y.1 + y.2, 0) : Setting) + (-(y.1 + y.2), 0) = (0, 0) := by ext <;> simp
      rw [e1, e2] at this
      exact sub_eq_zero.1 (hrest _ this)
    · exact same_total x y

end Settings

end APFSib.PredictorAt21Dec
