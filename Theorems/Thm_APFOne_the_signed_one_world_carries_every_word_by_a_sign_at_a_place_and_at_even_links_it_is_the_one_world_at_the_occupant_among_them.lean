/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_signed_one_world_carries_every_word_by_a_sign_at_a_place_and_at_even_links_it_is_the_one_world_at_the_occupant_among_them
title: Step 3 on the sign turn. In the signed one world a sign at a place, with the links there flipped, carries every word to itself, the coupled step and the marks' fragments included; at even links the signed one world is the one world; so every state reached from even links by signs has what can follow the one world state has, at the occupant among them
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 07:13 Pacific: "Yes test c ... let's continue". The sign
 variant theorems of this pass. Def_APFOne_TheSignedOneWorldTheSignVariantAndTheWorldOfMarksJoined. The one
 world as joined (Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld) and its
 occupant in each context (Def_APFOne_TheEightDeclaredFormsOfTheOneWorld).
status: Every statement is about the SUPPLIED signed one world. Nothing is derived from the inputs.
statement: in words.
 1. The one world's turn in place passes a sign through.
 2. Every fragment of the signed one world runs after a sign exactly when it ran before, and leaves the
    sign of what it left: a grid fragment as in the sign variant, a fragment of the marks untouched, and
    the coupled step since its turn passes a sign through.
 3. Every word runs after a sign exactly as it ran before, and ends at the sign of where it ended.
 4. So what can follow is unchanged by a sign, at any capacity.
 5. At even links the signed one world runs as the one world, and what can follow is the one world's.
 6. So a state reached from even links by any list of signs has what can follow the one world state has,
    at the occupant in each context among them.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheSignedOneWorldTheSignVariantAndTheWorldOfMarksJoined
import Definitions.Def_APFOne_TheEightDeclaredFormsOfTheOneWorld
import Theorems.Thm_APFOne_in_the_sign_variant_every_word_ticks_included_is_carried_by_a_sign_at_a_place_with_the_links_there_flipped_and_at_even_links_it_is_the_grid

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation

namespace APFOne.Signed

/-- 1. The one world's turn in place passes a sign through. -/
theorem qmul_negN (u q : Num4) : qmul u (negN q) = negN (qmul u q) := by
  cases u; cases q; simp only [qmul, negN]; ext <;> simp <;> ring

theorem the_one_worlds_turn_passes_a_sign_through (w : Bool) (p : V3) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFOne.turnField (signField w p Ψ) = signField w p (APFOne.turnField Ψ) := by
  have hJ : ∀ J, APFOne.turnJ (negJ J) = negJ (APFOne.turnJ J) := by
    intro J; simp only [APFOne.turnJ, negJ, turnInPlace, qmul_negN]
  funext a b
  cases w <;> simp only [APFOne.turnField, signField] <;> split_ifs <;> simp [hJ]

/-- 2. Every fragment runs after a sign exactly when it ran before. -/
theorem a_fragment_of_the_signed_one_world_runs_after_a_sign_exactly_when_it_ran (w : Bool) (p : V3)
    {g h : APFOne.Ctx} (f : APFOne.Fr g h) (x : StO g) : runsO f (gaugeO w p x) ↔ runsO f x := by
  cases f with
  | grid b f => exact a_fragment_runs_after_a_sign_exactly_when_it_ran w p f x.1
  | marks a f => exact Iff.rfl
  | knockBoth a => exact Iff.rfl

/-- Every fragment after a sign leaves the sign of what it left. -/
theorem a_fragment_of_the_signed_one_world_after_a_sign_leaves_the_sign_of_what_it_left (w : Bool) (p : V3)
    {g h : APFOne.Ctx} (f : APFOne.Fr g h) (x : StO g) : actO f (gaugeO w p x) = gaugeO w p (actO f x) := by
  cases f with
  | grid b f =>
    exact congrArg (fun y => (y, x.2)) (a_fragment_after_a_sign_leaves_the_sign_of_what_it_left w p f x.1)
  | marks a f => rfl
  | knockBoth a =>
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    exact the_one_worlds_turn_passes_a_sign_through w p x.1.1.2

/-- 3. Every word runs after a sign exactly as it ran before. -/
theorem a_word_of_the_signed_one_world_runs_after_a_sign_exactly_as_it_ran (w : Bool) (p : V3)
    {g h : APFOne.Ctx} (ws : Word APFOne.Fr g h) (x : StO g) (z : StO h) :
    Executes stepO ws (gaugeO w p x) z ↔ ∃ y, z = gaugeO w p y ∧ Executes stepO ws x y := by
  induction ws with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f ws ih =>
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [a_fragment_of_the_signed_one_world_after_a_sign_leaves_the_sign_of_what_it_left w p f x] at h2
      obtain ⟨y', rfl, h3⟩ := (ih _ _).1 h2
      exact ⟨y', rfl, _,
        ⟨(a_fragment_of_the_signed_one_world_runs_after_a_sign_exactly_when_it_ran w p f x).1 h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨(a_fragment_of_the_signed_one_world_runs_after_a_sign_exactly_when_it_ran w p f x).2 h1,
        rfl⟩, ?_⟩
      rw [a_fragment_of_the_signed_one_world_after_a_sign_leaves_the_sign_of_what_it_left w p f x]
      exact (ih _ _).2 ⟨y, rfl, h3⟩

/-- 4. What can follow is unchanged by a sign, at any capacity. -/
theorem what_can_follow_in_the_signed_one_world_is_unchanged_by_a_sign (C : NNReal) (w : Bool) (p : V3)
    (g : APFOne.Ctx) (x : StO g) (W : WordFrom APFOne.Fr g) :
    InClassO C g (gaugeO w p x) W ↔ InClassO C g x W := by
  unfold InClassO Cont
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (a_word_of_the_signed_one_world_runs_after_a_sign_exactly_as_it_ran w p W.2 x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨gaugeO w p y,
      (a_word_of_the_signed_one_world_runs_after_a_sign_exactly_as_it_ran w p W.2 x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

/-- 5. At even links the signed one world runs as the one world. -/
theorem at_even_links_a_fragment_of_the_signed_one_world_runs_and_leaves_as_in_the_one_world
    {g h : APFOne.Ctx} (f : APFOne.Fr g h) (x : APFOne.St g) :
    (runsO f (evenO x) ↔ APFOne.runs f x) ∧ actO f (evenO x) = evenO (APFOne.act f x) := by
  cases f with
  | grid b f =>
    refine ⟨Iff.rfl, ?_⟩
    cases f <;> rfl
  | marks a f => exact ⟨Iff.rfl, rfl⟩
  | knockBoth a => exact ⟨Iff.rfl, rfl⟩

theorem at_even_links_a_word_of_the_signed_one_world_runs_as_in_the_one_world {g h : APFOne.Ctx}
    (ws : Word APFOne.Fr g h) (x : APFOne.St g) (z : StO h) :
    Executes stepO ws (evenO x) z ↔ ∃ y, z = evenO y ∧ Executes APFOne.step ws x y := by
  induction ws with
  | nil =>
    constructor
    · intro hz; exact ⟨x, hz.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f ws ih =>
    obtain ⟨hr, ha⟩ := at_even_links_a_fragment_of_the_signed_one_world_runs_and_leaves_as_in_the_one_world f x
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [ha] at h2
      obtain ⟨y', rfl, h3⟩ := (ih _ _).1 h2
      exact ⟨y', rfl, _, ⟨hr.1 h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨hr.2 h1, rfl⟩, ?_⟩
      rw [ha]
      exact (ih _ _).2 ⟨y, rfl, h3⟩

theorem at_even_links_what_can_follow_in_the_signed_one_world_is_the_one_worlds (C : NNReal) (g : APFOne.Ctx)
    (x : APFOne.St g) (W : WordFrom APFOne.Fr g) : InClassO C g (evenO x) W ↔ APFOne.InClass C g x W := by
  unfold InClassO APFOne.InClass Cont
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (at_even_links_a_word_of_the_signed_one_world_runs_as_in_the_one_world W.2 x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨evenO y,
      (at_even_links_a_word_of_the_signed_one_world_runs_as_in_the_one_world W.2 x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

/-- 6. A state reached from even links by any list of signs has what can follow the one world state has. -/
theorem after_any_signs_from_even_links_what_can_follow_is_the_one_worlds (C : NNReal) (g : APFOne.Ctx)
    (x : APFOne.St g) (signs : List (Bool × V3)) (W : WordFrom APFOne.Fr g) :
    InClassO C g (signs.foldr (fun wp y => gaugeO wp.1 wp.2 y) (evenO x)) W ↔ APFOne.InClass C g x W := by
  induction signs with
  | nil => exact at_even_links_what_can_follow_in_the_signed_one_world_is_the_one_worlds C g x W
  | cons wp signs ih =>
    rw [List.foldr_cons, what_can_follow_in_the_signed_one_world_is_unchanged_by_a_sign]
    exact ih

/-- At the occupant in each context among them. -/
theorem after_any_signs_at_the_occupant_what_can_follow_is_the_one_worlds (C : NNReal) (p0 : V3)
    (g : APFOne.Ctx) (signs : List (Bool × V3)) (W : WordFrom APFOne.Fr g) :
    InClassO C g (signs.foldr (fun wp y => gaugeO wp.1 wp.2 y) (evenO (APFOne.occAt p0 g))) W ↔
      APFOne.InClass C g (APFOne.occAt p0 g) W :=
  after_any_signs_from_even_links_what_can_follow_is_the_one_worlds C g _ signs W

end APFOne.Signed
