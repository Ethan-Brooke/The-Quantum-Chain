/-
name: APFSib_a_duty_that_names_one_member_at_a_time_excludes_the_mirror_where_one_query_answers_for_either_and_separate_queries_leave_it
title: A duty that names one member at a time excludes the mirror where one query answers for either, and separate queries leave it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. If one query answers for either member with its partner at rest, answers alike have equal totals.
 2. If the answer is only what two rings show, and each alone meets the duty, the classes are exactly the totals.
 3. With one display and one order of the two outputs, the sum is left; with either order, the sum or the mirror.
 4. Separate rings meet the duty and keep all sixteen settings. A separate query for each member leaves the mirror.
 5. If each member's own answer can always be had, all sixteen settings stay apart.
note: No source for the one query is on file (MSG Sib 646). It restates the turn in P10 and does not derive it. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AnswersReusableUnderTheNextTurnAndADutyThatNamesOneMemberAtATime
import Theorems.Thm_APFSib_on_one_raw_block_the_minimal_predictor_of_a_joint_in_one_sense_has_the_products_as_its_states_and_does_not_see_the_hand
import Theorems.Thm_APFBuilder_a_joint_of_one_raw_block_read_onto_one_plane_takes_the_two_knocks_as_one_turn_or_as_opposite_turns_and_is_the_product_or_the_conjugate
import Definitions.Def_APFSib_TheTwoKnocksAsStepsTheJointReadingsAsMapsAndTheSettingsOfTwoCounters
import Definitions.Def_APFBuilder_OneRawBlockOfTwoMembersTheTwoKnocksTheTwoReadingsAndAJointOntoOnePlane

set_option autoImplicit false

namespace APFSib.IdleDuty

open APFSib.PredictorAt21Dec

/-- A paid future: which further words run after the word so far. It is reusable of itself. -/
theorem a_paid_future_is_reusable {W : Type} [Monoid W] (runs : W → Prop) (u v c : W)
    (h : (fun s => runs (u * s)) = fun s => runs (v * s)) :
    (fun s => runs (u * c * s)) = fun s => runs (v * c * s) := by
  funext s
  have := congrFun h (c * s)
  simpa [mul_assoc] using this

theorem shift {O : Type} (f : Setting → O) (hre : Reusable f) (d x y : Setting) (h : f x = f y) :
    f (x + d) = f (y + d) := reusable_classes_move_with_every_shift f hre d x y h

/-- **1. Nothing less.** Under the duty, answers alike have equal totals. -/
theorem nothing_less {O Z : Type} (f : Setting → O) (hre : Reusable f) (own : ZMod 4 → Z)
    (hown : Function.Injective own) (q : O → Z) (hd : Duty f own q) (x y : Setting) (h : f x = f y) :
    x.1 + x.2 = y.1 + y.2 := by
  have h1 := shift f hre (-y.1, -x.2) x y h
  have e1 : x + (-y.1, -x.2) = (x.1 - y.1, 0) := by ext <;> simp [sub_eq_add_neg]
  have e2 : y + (-y.1, -x.2) = (0, y.2 - x.2) := by ext <;> simp [sub_eq_add_neg]
  rw [e1, e2] at h1
  have h2 := hown ((hd.1 _).symm.trans ((congrArg q h1).trans (hd.2 _)))
  linear_combination h2

/-- The total itself is a reusable answer that meets the duty. -/
theorem the_total_meets_the_duty {Z : Type} (own : ZMod 4 → Z) :
    Reusable (fun x : Setting => x.1 + x.2) ∧ Duty (fun x : Setting => x.1 + x.2) own own := by
  refine ⟨?_, fun a => by simp, fun b => by simp⟩
  intro a x y h
  cases a
  · simp only [advance, Prod.fst_add, Prod.snd_add] at h ⊢; linear_combination h
  · simp only [advance, Prod.fst_add, Prod.snd_add] at h ⊢; linear_combination h

/-- **2. The required distinctions,** in Void's form. -/
theorem required_distinctions {Z : Type} (own : ZMod 4 → Z) (hown : Function.Injective own)
    (x y : Setting) :
    (∀ (O : Type) (f : Setting → O) (q : O → Z), Reusable f → Duty f own q → f x ≠ f y) ↔
      x.1 + x.2 ≠ y.1 + y.2 := by
  constructor
  · intro h
    exact h (ZMod 4) (fun x => x.1 + x.2) own (the_total_meets_the_duty own).1
      (the_total_meets_the_duty own).2
  · intro h O f q hre hd e
    exact h (nothing_less f hre own hown q hd x y e)

/-- **3. Exactly the product.** The answer is what the two rings show; each ring, asked alone, meets
the duty. -/
theorem both_rings_give_exactly_the_product {Z : Type} (f : Setting → Z × Z) (hre : Reusable f)
    (own : ZMod 4 → Z) (hown : Function.Injective own)
    (h0 : Duty f own Prod.fst) (h1 : Duty f own Prod.snd) (x y : Setting) :
    f x = f y ↔ x.1 + x.2 = y.1 + y.2 := by
  refine ⟨nothing_less f hre own hown Prod.fst h0 x y, fun h => ?_⟩
  have hs := (the_predictors_states_are_the_product_classes_iff_two_checks f hre).2
    ⟨Prod.ext ((h0.1 1).trans (h0.2 1).symm) ((h1.1 1).trans (h1.2 1).symm), fun e => by
      have := hown ((h0.2 2).symm.trans ((congrArg Prod.fst e).trans (h0.2 0)))
      revert this; decide⟩
  exact (hs x y).2 h []

theorem ringShow_injective : Function.Injective ringShow := by unfold Function.Injective; decide

/-- **4.** At the start both rings show 00. In the six trials that turn one member once, twice or three
times, both rings show lit whatever that member's own ring would. That is sixteen positive reads. Then
answers alike have equal totals: nothing less, and no mirror. -/
theorem positive_reads_suffice (f : Setting → Show × Show) (hre : Reusable f)
    (h0 : f (0, 0) = ((false, false), (false, false)))
    (hA : ∀ a, Lit a (f (a, 0)).1 ∧ Lit a (f (a, 0)).2)
    (hB : ∀ b, Lit b (f (0, b)).1 ∧ Lit b (f (0, b)).2) (x y : Setting) (h : f x = f y) :
    x.1 + x.2 = y.1 + y.2 := by
  have dark : ∀ n : ZMod 4, n ≠ 0 → ∀ s : Show × Show, Lit n s.1 ∧ Lit n s.2 →
      s ≠ ((false, false), (false, false)) := by decide
  have both : ∀ m n : ZMod 4, m ≠ n → ∀ s : Show × Show, Lit m s.1 ∧ Lit m s.2 → Lit n s.1 ∧ Lit n s.2 →
      m = 0 ∨ n = 0 ∨ s = ((true, true), (true, true)) := by
    have pt : ∀ (m n : ZMod 4) (t : Show), m ≠ n → m ≠ 0 → n ≠ 0 → Lit m t → Lit n t → t = (true, true) := by
      decide
    intro m n hne s h1 h2
    by_cases hm : m = 0
    · exact Or.inl hm
    by_cases hn : n = 0
    · exact Or.inr (Or.inl hn)
    exact Or.inr (Or.inr (Prod.ext (pt m n _ hne hm hn h1.1 h2.1) (pt m n _ hne hm hn h1.2 h2.2)))
  have full : ∀ s : Show × Show, Lit 2 s.1 ∧ Lit 2 s.2 → s = ((true, true), (true, true)) := by decide
  have h1 := shift f hre (-y.1, -x.2) x y h
  have e1 : x + (-y.1, -x.2) = (x.1 - y.1, 0) := by ext <;> simp [sub_eq_add_neg]
  have e2 : y + (-y.1, -x.2) = (0, y.2 - x.2) := by ext <;> simp [sub_eq_add_neg]
  rw [e1, e2] at h1
  generalize hm : x.1 - y.1 = m at h1
  generalize hn : y.2 - x.2 = n at h1
  have key : m = n := by
    by_contra hne
    rcases both m n hne _ (hA m) (h1 ▸ hB n) with rfl | rfl | hs
    · exact dark n (fun e => hne e.symm) _ (hB n) (h1.symm.trans h0)
    · exact dark m hne _ (hA m) (h1.trans h0)
    · -- both show all four lit, as two turns do, so one of m, n is not two
      by_cases hm2 : m = 2
      · subst hm2
        have e := (h1.symm.trans hs).trans (full _ (hB 2)).symm
        have e' := shift f hre (0, -2) _ _ e
        have : f (0, n - 2) = f (0, 0) := by simpa [sub_eq_add_neg] using e'
        exact dark (n - 2) (fun z => hne (sub_eq_zero.1 z).symm) _ (hB _) (this.trans h0)
      · have e := hs.trans (full _ (hA 2)).symm
        have e' := shift f hre (-2, 0) _ _ e
        have : f (m - 2, 0) = f (0, 0) := by simpa [sub_eq_add_neg] using e'
        exact dark (m - 2) (fun z => hm2 (sub_eq_zero.1 z)) _ (hA _) (this.trans h0)
  linear_combination hm.trans (key.trans hn.symm)

/-- Read in the other order, a ring turned `n` times shows what it would after `n` turns back. -/
theorem the_other_order_is_the_other_way_round (n : ZMod 4) : swapped (ringShow n) = ringShow (-n) := by
  revert n; decide

theorem slide {O : Type} (f : Setting → O) (hre : Reusable f) (c : ZMod 4) (h : f (0, 1) = f (c, 0))
    (n : ℕ) (a : ZMod 4) : f (a, (n : ZMod 4)) = f (a + c * n, 0) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h1 := shift f hre (a, (n : ZMod 4)) _ _ h
    have e1 : ((0, 1) : Setting) + (a, (n : ZMod 4)) = (a, ((n + 1 : ℕ) : ZMod 4)) := by
      ext <;> simp [add_comm]
    have e2 : ((c, 0) : Setting) + (a, (n : ZMod 4)) = (c + a, (n : ZMod 4)) := by ext <;> simp
    rw [e1, e2, ih] at h1
    rw [h1]; congr 2; push_cast; ring

/-- **5a.** One display. With B at rest it shows A as A's own ring does. With A at rest it shows B's two
outputs, in either order. Exactly two answers are left: the sum, and the mirror. -/
theorem one_display_the_sum_or_the_mirror (d : Setting → Show) (hre : Reusable d)
    (hA : ∀ a, d (a, 0) = ringShow a)
    (hB : ∀ b, d (0, b) = ringShow b ∨ d (0, b) = swapped (ringShow b)) :
    (∀ x, d x = ringShow (x.1 + x.2)) ∨ ∀ x, d x = ringShow (x.1 - x.2) := by
  rcases hB 1 with h | h
  · left
    rintro ⟨a, b⟩
    have := slide d hre 1 (h.trans (hA 1).symm) b.val a
    rw [ZMod.natCast_zmod_val] at this
    rw [this, hA]; congr 1; ring
  · right
    rw [the_other_order_is_the_other_way_round] at h
    rintro ⟨a, b⟩
    have := slide d hre (-1) (h.trans (hA (-1)).symm) b.val a
    rw [ZMod.natCast_zmod_val] at this
    rw [this, hA]; congr 1; ring

/-- **5b. One order for every reading leaves the sum.** -/
theorem one_order_leaves_the_sum (d : Setting → Show) (hre : Reusable d)
    (hA : ∀ a, d (a, 0) = ringShow a)
    (hB : ∀ b, d (0, b) = ringShow b ∨ d (0, b) = swapped (ringShow b))
    (order : ∀ b, d (0, b) = ringShow b) (x : Setting) : d x = ringShow (x.1 + x.2) := by
  rcases one_display_the_sum_or_the_mirror d hre hA hB with h | h
  · exact h x
  · have := (order 1).symm.trans (h (0, 1))
    exact absurd this (by decide)

/-- The mirror is reusable, shows A as A's own ring does and B's outputs in the other order; and no
query of it whatever meets the duty. -/
theorem the_mirror :
    Reusable (fun x : Setting => ringShow (x.1 - x.2)) ∧
    (∀ a : ZMod 4, ringShow (a - 0) = ringShow a) ∧
    (∀ b : ZMod 4, ringShow (0 - b) = swapped (ringShow b)) ∧
    ¬ ∃ (Z : Type) (own : ZMod 4 → Z) (q : Show → Z), Function.Injective own ∧
      Duty (fun x : Setting => ringShow (x.1 - x.2)) own q := by
  refine ⟨?_, by simp, fun b => by rw [the_other_order_is_the_other_way_round, zero_sub], ?_⟩
  · intro a x y h
    have h' := ringShow_injective h
    refine congrArg ringShow ?_
    cases a
    · simp only [advance, Prod.fst_add, Prod.snd_add]; linear_combination h'
    · simp only [advance, Prod.fst_add, Prod.snd_add]; linear_combination h'
  · rintro ⟨Z, own, q, hown, h1, h2⟩
    have := hown ((h1 1).symm.trans ((congrArg q (by decide)).trans (h2 3)))
    revert this; decide

/-- Separate rings: reusable, all sixteen kept, and a decoder that adds meets the duty. So the duty met
by a decoder gives nothing less, and does not give nothing more. -/
theorem separate_rings :
    Reusable (fun x : Setting => x) ∧ Function.Injective (fun x : Setting => x) ∧
    Duty (fun x : Setting => x) ringShow (fun x => ringShow (x.1 + x.2)) :=
  ⟨fun _ _ _ h => by simp only at h ⊢; rw [h], fun _ _ h => h, fun a => by simp, fun b => by simp⟩

open Builder.Orient572 in
/-- **7.** On row 557's raw block: an additive reading that, the partner at the unit, reads either
member as it is alone, and keeps equal readings equal when the first member is knocked, is the product. -/
theorem idle_laws_give_the_product_on_the_raw_block (F : Raw →+ Plane)
    (hA : ∀ p q : ℤ, F (raw p q 1 0) = (p, q)) (hB : ∀ r s : ℤ, F (raw 1 0 r s) = (r, s))
    (hre : ∀ x y, F x = F y → F (knock1 x) = F (knock1 y)) (x : Raw) : F x = prodR x := by
  have e0 : F (1, 0, 0, 0) = (1, 0) := by simpa [raw] using hA 1 0
  have e1 : F (0, 1, 0, 0) = (0, 1) := by simpa [raw] using hB 0 1
  have e2 : F (0, 0, 1, 0) = (0, 1) := by simpa [raw] using hA 0 1
  have e3 : F (0, 0, 0, 1) = (-1, 0) := by
    have := hre (0, 1, 0, 0) (0, 0, 1, 0) (e1.trans e2.symm)
    simp only [knock1, neg_zero] at this
    rw [this, show ((-1, 0, 0, 0) : Raw) = -(1, 0, 0, 0) by simp, map_neg, e0]; simp
  obtain ⟨x0, x1, x2, x3⟩ := x
  have hx : ((x0, x1, x2, x3) : Raw) = x0 • ((1, 0, 0, 0) : Raw) + x1 • ((0, 1, 0, 0) : Raw) +
      x2 • ((0, 0, 1, 0) : Raw) + x3 • ((0, 0, 0, 1) : Raw) := by simp
  rw [hx, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, e0, e1, e2, e3]
  simp [prodR]
  ring

/-- **8a.** A separate query for each member, the partner at rest, does not exclude the mirror. So a trial
that draws each member alone, one trial for each, cannot supply the duty. -/
theorem separate_queries_leave_the_mirror :
    ∃ qA qB : Show → Show, (∀ a : ZMod 4, qA (ringShow (a - 0)) = ringShow a) ∧
      ∀ b : ZMod 4, qB (ringShow (0 - b)) = ringShow b :=
  ⟨id, swapped, fun a => by simp,
    fun b => by rw [zero_sub, ← the_other_order_is_the_other_way_round]; rfl⟩

/-- **8b.** If each member's own answer can still be had whatever the other has done, all sixteen settings
stay apart. So a rule that keeps both members' answers forbids the product as well as the mirror. -/
theorem both_members_kept_keeps_all_sixteen {O Z : Type} (f : Setting → O) (own : ZMod 4 → Z)
    (hown : Function.Injective own) (qA qB : O → Z) (hA : ∀ x, qA (f x) = own x.1)
    (hB : ∀ x, qB (f x) = own x.2) : Function.Injective f := fun x y h =>
  Prod.ext (hown ((hA x).symm.trans ((congrArg qA h).trans (hA y))))
    (hown ((hB x).symm.trans ((congrArg qB h).trans (hB y))))

end APFSib.IdleDuty
