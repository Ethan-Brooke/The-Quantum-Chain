/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_step_by_step_a_profile_is_made_of_its_successors_so_where_every_fragment_reads_only_the_number_and_moves_members_alike_families_of_one_oriented_multiplicity_are_one_object
title: Step by step: a profile is made of its successors', so where every fragment reads only the number and moves
 members alike, families of one oriented multiplicity are one object
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 15:04: "Continuation profiles can change based on changes in other
 continuation profiles…. This must therefore be true of families too"; 15:15 "Yes" to typing the step-by-step
 route and finding the fragment that breaks it. Used: the continuation words (Executes's second clause); row 538
 (one_profile_exactly_when_one_execution_on_in_budget_words); row 528 (one number exactly when one oriented
 multiplicity); this packet's tenth file (runs of moves keep one number) and twenty-third (Move, runMoves).
 Basis line: built against master 4612d19, BASIS 58; bears on call 7, on row 538's record premise and on F1; no
 counted end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words.
 1. (a_profile_is_made_of_its_successors) A word f then w runs from a state exactly when w runs from some state f
    can take it to. A state's continuation profile is made of the profiles of what can follow it.
 2. (related_states_run_every_word_alike) Two states related by a relation that every fragment keeps, forth and
    back, run every word alike.
 3. (a_word_telling_apart_two_related_states_meets_a_fragment_that_breaks_the_relation) If a word runs from one of
    two related states and not the other, then somewhere along it a fragment steps from one of two related states
    and no step of it from the other lands in a related state.
 4. (where_every_fragment_reads_only_the_number_states_alike_run_every_word_alike) On a sector read as a held family
    and a rest: if every fragment runs exactly when a guard of the family's number and the rest holds, does one run
    of moves to every member alike, and changes the rest by a function of the rest, then two states of the sector
    alike on oriented multiplicity and on the rest run every word alike.
 5. (so_they_are_one_original_object) So they are one original object (one B01 class), in budget.
 6. (a_word_telling_apart_two_alike_states_meets_a_fragment_that_reads_more_than_the_number) Conversely, a word
    that tells apart two such states meets a fragment that does not read only the number: one whose guard or
    action on members sees more than the family's number and the rest, or whose action leaves the sector.
note: What it shows. The author's point, typed: profiles are made of what can follow, so whether two families are
 one object is settled fragment by fragment, not word by word. In that shape F1 (record-free steps are moves done
 alike to every member) is the action half, and "records read oriented multiplicity" is the guard half: with both,
 D-OM holds on the sector (4, 5). And where D-OM fails, as on Seeker 090's map (record 149, Auditor 033), some
 fragment reads more than the number (6). The Seeker's word there reads ring-interior cells (cellTest90), which
 hold the members themselves; this file does not restate his theorem or name the fragment by proof. Not by this
 file: which fragments of the original world read only the number; a sector closed under every fragment; F1 itself.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_StepByStepTwoStatesAlikeOnTheirFamiliesOrientedMultiplicityAndTheRestAndAFragmentThatReadsOnlyTheNumberAndMovesEveryMemberAlike
import Theorems.Thm_APFSib_row_538s_premise_from_the_occupants_moves_where_every_word_runs_as_a_run_of_moves_read_by_the_number_families_of_held_rings_of_one_oriented_multiplicity_are_one_object

set_option autoImplicit false

namespace APFSib.MobiusOccupant.StepByStep

open APFPaper1.Continuation APFOriented APFOccupant.AnyRings APFOccupant.OnTheOriginal APFSib.MobiusOccupant.Readout

section Words

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)

/-- 1. A word f then w runs from x exactly when w runs from some state f can take x to. -/
theorem a_profile_is_made_of_its_successors {g h k : Context} (f : Frag g h) (w : Word Frag h k) (x : Raw g) :
    (∃ z, Executes step (Word.cons f w) x z) ↔ ∃ y, step g h f x y ∧ ∃ z, Executes step w y z := by
  constructor
  · rintro ⟨z, y, hy, hz⟩
    exact ⟨y, hy, z, hz⟩
  · rintro ⟨y, hy, z, hz⟩
    exact ⟨z, y, hy, hz⟩

/-- 2. Two states related by a relation every fragment keeps, forth and back, run every word alike. -/
theorem related_states_run_every_word_alike (Rel : ∀ g, Raw g → Raw g → Prop)
    (hforth : ∀ g h (f : Frag g h) x x' y, Rel g x x' → step g h f x y → ∃ y', step g h f x' y' ∧ Rel h y y')
    (hback : ∀ g h (f : Frag g h) x x' y', Rel g x x' → step g h f x' y' → ∃ y, step g h f x y ∧ Rel h y y') :
    ∀ {g h : Context} (w : Word Frag g h) (x x' : Raw g), Rel g x x' →
      ((∃ z, Executes step w x z) ↔ (∃ z, Executes step w x' z)) := by
  intro g h w
  induction w with
  | nil g => intro x x' _; exact ⟨fun _ => ⟨x', rfl⟩, fun _ => ⟨x, rfl⟩⟩
  | cons f w ih =>
    intro x x' hr
    constructor
    · rintro ⟨z, y, hy, hz⟩
      obtain ⟨y', hy', hr'⟩ := hforth _ _ f x x' y hr hy
      obtain ⟨z', hz'⟩ := (ih y y' hr').1 ⟨z, hz⟩
      exact ⟨z', y', hy', hz'⟩
    · rintro ⟨z, y', hy', hz⟩
      obtain ⟨y, hy, hr'⟩ := hback _ _ f x x' y' hr hy'
      obtain ⟨z', hz'⟩ := (ih y y' hr').2 ⟨z, hz⟩
      exact ⟨z', y, hy, hz'⟩

/-- 3. A word that runs from one of two related states and not the other meets, somewhere along it, a fragment that
steps from one of two related states while no step of it from the other lands in a related state. -/
theorem a_word_telling_apart_two_related_states_meets_a_fragment_that_breaks_the_relation
    (Rel : ∀ g, Raw g → Raw g → Prop) :
    ∀ {g h : Context} (w : Word Frag g h) (x x' : Raw g), Rel g x x' →
      (∃ z, Executes step w x z) → ¬ (∃ z, Executes step w x' z) →
        ∃ (g' h' : Context) (f : Frag g' h') (y y' : Raw g') (z : Raw h'),
          Rel g' y y' ∧ step g' h' f y z ∧ ∀ z', step g' h' f y' z' → ¬ Rel h' z z' := by
  intro g h w
  induction w with
  | nil g => intro x x' _ _ hx'; exact absurd ⟨x', rfl⟩ hx'
  | cons f w ih =>
    intro x x' hr hx hx'
    obtain ⟨z, y, hy, hz⟩ := hx
    by_cases hk : ∃ z', step _ _ f x' z' ∧ Rel _ y z'
    · obtain ⟨z', hz', hr'⟩ := hk
      refine ih y z' hr' ⟨z, hz⟩ ?_
      rintro ⟨u, hu⟩
      exact hx' ⟨u, z', hz', hu⟩
    · refine ⟨_, _, f, x, x', y, hr, hy, ?_⟩
      intro z' hz' hr'
      exact hk ⟨z', hz', hr'⟩

end Words

section Families

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*} {Rest : Context → Type*}
  {n : ℕ} (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (S : ∀ g, Raw g → Prop) (famOf : ∀ g, Raw g → FamilyN n) (restOf : ∀ g, Raw g → Rest g)

/-- 4. Where every fragment reads only the number and moves members alike, two states of the sector alike on
oriented multiplicity and on the rest run every word alike. -/
theorem where_every_fragment_reads_only_the_number_states_alike_run_every_word_alike
    (hS : ∀ g x, S g x → HeldFam (famOf g x))
    (hf : ∀ g h (f : Frag g h), ReadsOnlyTheNumber step S famOf restOf f) :
    ∀ {g h : Context} (w : Word Frag g h) (x x' : Raw g), OneOMAlike S famOf restOf g x x' →
      ((∃ z, Executes step w x z) ↔ (∃ z, Executes step w x' z)) := by
  have keep : ∀ g h (f : Frag g h) x x' y, OneOMAlike S famOf restOf g x x' → step g h f x y →
      ∃ y', step g h f x' y' ∧ OneOMAlike S famOf restOf h y y' := by
    intro g h f x x' y hr hy
    obtain ⟨hx, hx', hrest, hom⟩ := hr
    obtain ⟨run, G, T, hfx⟩ := hf g h f
    have hn : numN (tallyN (famOf g x)) = numN (tallyN (famOf g x')) :=
      (one_number_exactly_when_one_oriented_multiplicity _ _).2 hom
    have hrun : G (numN (tallyN (famOf g x))) (restOf g x) := ((hfx x hx).1).1 ⟨y, hy⟩
    rw [hn, hrest] at hrun
    obtain ⟨y', hy'⟩ := ((hfx x' hx').1).2 hrun
    obtain ⟨sy, fy, ry⟩ := (hfx x hx).2 y hy
    obtain ⟨sy', fy', ry'⟩ := (hfx x' hx').2 y' hy'
    refine ⟨y', hy', sy, sy', by rw [ry, ry', hrest], ?_⟩
    apply (one_number_exactly_when_one_oriented_multiplicity _ _).1
    rw [fy, fy']
    unfold runMoves
    exact TwinRespectRuns.along_every_run_of_the_occupants_moves_families_of_held_rings_of_one_number_stay_of_one_number
      run _ _ (hS g x hx) (hS g x' hx') hn
  have back : ∀ g h (f : Frag g h) x x' y', OneOMAlike S famOf restOf g x x' → step g h f x' y' →
      ∃ y, step g h f x y ∧ OneOMAlike S famOf restOf h y y' := by
    intro g h f x x' y' hr hy'
    obtain ⟨hx, hx', hrest, hom⟩ := hr
    obtain ⟨y, hy, hr'⟩ := keep g h f x' x y' ⟨hx', hx, hrest.symm, hom.symm⟩ hy'
    obtain ⟨a, b, c, d⟩ := hr'
    exact ⟨y, hy, b, a, c.symm, d.symm⟩
  intro g h w x x' hr
  exact related_states_run_every_word_alike step (OneOMAlike S famOf restOf) keep back w x x' hr

/-- 6. A word telling apart two states alike on oriented multiplicity and the rest meets a fragment that does not
read only the number. -/
theorem a_word_telling_apart_two_alike_states_meets_a_fragment_that_reads_more_than_the_number
    (hS : ∀ g x, S g x → HeldFam (famOf g x)) {g h : Context} (w : Word Frag g h) (x x' : Raw g)
    (hr : OneOMAlike S famOf restOf g x x')
    (hne : ¬ ((∃ z, Executes step w x z) ↔ (∃ z, Executes step w x' z))) :
    ∃ (g' h' : Context) (f : Frag g' h'), ¬ ReadsOnlyTheNumber step S famOf restOf f := by
  by_contra hall
  apply hne
  refine where_every_fragment_reads_only_the_number_states_alike_run_every_word_alike step S famOf restOf hS
    ?_ w x x' hr
  intro g' h' f
  by_contra hf
  exact hall ⟨g', h', f, hf⟩

end Families

section Original

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*} {R : Context → Type*}
  {Rest : Context → Type*} {n : ℕ}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
  (C : Context → NNReal) (S : ∀ g, Raw g → Prop) (famOf : ∀ g, Raw g → FamilyN n)
  (restOf : ∀ g, Raw g → Rest g)

/-- 5. So they are one original object, in budget. -/
theorem so_they_are_one_original_object (hS : ∀ g x, S g x → HeldFam (famOf g x))
    (hf : ∀ g h (f : Frag g h), ReadsOnlyTheNumber step S famOf restOf f) (g : Context) (x x' : Raw g)
    (hr : OneOMAlike S famOf restOf g x x') :
    APFB01.physicalClass (Cont step resource calibration C g) x =
      APFB01.physicalClass (Cont step resource calibration C g) x' := by
  apply Quot.sound
  funext v
  exact propext (((one_profile_exactly_when_one_execution_on_in_budget_words step resource calibration C g _ _).2
    (fun v _ => where_every_fragment_reads_only_the_number_states_alike_run_every_word_alike step S famOf restOf
      hS hf v.2 x x' hr)) v)

end Original

end APFSib.MobiusOccupant.StepByStep
