/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_the_wave_without_end_from_the_forms_on_file_for_B06_and_one_hinge_and_what_holding_at_each_held_state_comes_to
title: Holding a distinction at each held state takes a record exactly when its other end is in reach from each; that hypothesis follows from the forms on file for B06 and one hinge; and with those forms and the hinge a drawn distinction is knocked over and brought back without end
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 18:15 Pacific time ("This is awesome. Let’s derive it to the
 greatest extent possible and prepare to bolt to spine"). The theorem file of pass 187 and, through it,
 those of passes 184 and 186. Def_APFPaper1_Enforce_HoldingIsDrawing. The forms on file for sentences of
 B06, which are candidates and not declared forms: Def_APFPaper1_OneRecordEach (OneRecordEach),
 Def_APFPaper1_DrawingIsKeeping (EveryRecordIsDrawn) and Def_APFPaper5_K2_RecordedSideStill
 (RecordedSideStill). FOUNDATION_INPUTS at revision 2026-11-20.2, B06: "To draw a distinction is to keep
 its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record."; "Every record a protocol keeps is the record of some
 tested distinction or family of tested distinctions, and is used for it."; "In every context some
 protocol draws no distinction."; "A process that keeps no record changes nothing that is recorded."
 FOUNDATION_INPUTS is not consumed: no declared form is used. The files imported are headed at this
 revision or at earlier revisions of the inputs.
consumes_inputs: none.
named_hypotheses: Part 1 has those of passes 184 and 187, and hput: what the protocol p leaves after a
 perturbation of a held state is that state. Part 2 has: the hinge HoldingIsDrawing (NOT RULED, in no
 declared form); the clause of OneRecordEach for a given assignment of records, and that the record of
 the one distinction is not empty; EveryRecordIsDrawn; a protocol that draws no tested distinction; hfree
 for that protocol; a protocol that maintains the distinction on the held states; hback.
statement: Part 1. (holding_at_a_state_takes_a_record_exactly_when_the_other_end_is_in_reach) where every
 protocol that keeps no record changes no side, and some protocol keeps none: at a state, every protocol
 that holds the side there keeps a record exactly when some perturbation of the class takes that state
 to the other side. (holding_at_each_held_state_is_the_hypothesis_of_pass_184_in_every_part_of_what_is_held)
 the hypothesis hat of pass 187 holds exactly when pass 184's hdraw holds for every part of the held
 states that is not empty. (where_the_keeper_puts_a_held_state_back_pass_184_alone_gives_the_wave_without_end)
 under pass 184's hdraw and hfree, and hput, some perturbation of the class and some held state go back
 and forth without end, and the sides read are the oscillator.
 Part 2. (the_form_one_record_each_says_what_it_is_for_a_protocol_to_draw_one_distinction) OneRecordEach
 gives an assignment of records for which a protocol draws a distinction exactly when it maintains the
 distinction's record. (a_distinction_with_a_record_of_its_own_is_drawn_only_by_a_protocol_that_keeps_a_record)
 under that clause, a protocol that draws a distinction whose record is not empty maintains some record.
 (a_protocol_that_draws_no_tested_distinction_keeps_no_record) under EveryRecordIsDrawn.
 (what_keeps_no_record_changes_no_side_from_the_recorded_side_being_still) under RecordedSideStill, if
 what a protocol does after a perturbation is the run of a closed word that keeps no record, it leaves
 every listed distinction reading as the perturbation left it.
 (holding_is_drawing_gives_that_holding_at_each_held_state_takes_a_record) under the hinge, and where
 drawing the distinction takes a record, hat holds.
 (the_wave_without_end_from_the_forms_on_file_and_the_hinge) under the hypotheses of Part 2 there is a
 run without end of knocking over and bringing back, and its sides are the oscillator.
 Part 3. (the_witness_world_of_pass_184_with_its_source_data_meets_the_forms_and_the_hinge) the witness
 world of pass 184, with SourceWitness, meets OneRecordEach, the clause with every distinction's record
 the one record, EveryRecordIsDrawn, has a protocol that draws nothing, and meets the hinge.
reading: the hypothesis that carried pass 187 is the mark having two ends wherever it is held, said in
 the words of cost. It comes apart into the form on file for "to draw a distinction is to keep its
 record" and one sentence that no form has: to hold a distinction at a held state against the admissible
 perturbations is to draw it. That sentence is what B02's word "enforceable" says in the Supplement.
not_claimed: that the hinge is the author's reading; that the forms named are declared forms (they are
 candidates on file, and the inputs file marks them proposed, not certified); that what a protocol does
 after a perturbation is a closed word of the context (it is a hypothesis of one theorem, and nothing
 says a perturbation is a word); that the wave or any motion is derived from the declared forms; that
 the return is free; time as a primitive.
-/
import Definitions.Def_APFPaper1_Enforce_HoldingIsDrawing
import Definitions.Def_APFPaper5_K2_RecordedSideStill
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input

set_option autoImplicit false
namespace APFPaper5.K1
open LawsOfForm APFPaper1.Enforce APFPaper1.Continuation APFPaper1.NarrowOnWords

/-! Part 1. The hypothesis of pass 187, said three ways. -/

theorem holding_at_a_state_takes_a_record_exactly_when_the_other_end_is_in_reach {X P : Type*}
    (pert : Set (X → X)) (d : X → Bool) (after : P → (X → X) → X → X) (keeps : P → Prop)
    (hfreeAll : ∀ q, ¬ keeps q → ∀ t x, d (after q t x) = d (t x)) (n : P) (hn : ¬ keeps n)
    (x : X) :
    (∀ p, (∀ t ∈ pert, d (after p t x) = d x) → keeps p) ↔ ∃ t ∈ pert, d (t x) = !(d x) := by
  constructor
  · intro hx
    exact where_holding_at_a_state_takes_a_record_some_perturbation_takes_it_to_the_other_end pert d
      after keeps n hn (hfreeAll n hn) x hx
  · rintro ⟨t, ht, e⟩ p hp
    by_contra hk
    have h1 := hp t ht
    rw [hfreeAll p hk t x, e] at h1
    cases hd : d x <;> rw [hd] at h1 <;> exact Bool.noConfusion h1

theorem holding_at_each_held_state_is_the_hypothesis_of_pass_184_in_every_part_of_what_is_held
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (keeps : P → Prop) :
    (∀ x, held x → ∀ p, (∀ t ∈ pert, d (after p t x) = d x) → keeps p) ↔
      ∀ H : X → Prop, (∃ x, H x) → (∀ x, H x → held x) →
        ∀ p, MaintainsAgainst pert H d (after p) → keeps p := by
  constructor
  · rintro hat H ⟨x, hx⟩ hH p hp
    exact hat x (hH x hx) p (fun t ht => hp t ht x hx)
  · intro hall x hx p hp
    refine hall (fun y => y = x) ⟨x, rfl⟩ (fun y hy => ?_) p (fun t ht y hy => ?_)
    · have hy' : y = x := hy
      rw [hy']
      exact hx
    · have hy' : y = x := hy
      rw [hy']
      exact hp t ht

theorem where_the_keeper_puts_a_held_state_back_pass_184_alone_gives_the_wave_without_end
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (keeps : P → Prop)
    (hdraw : ∀ p, MaintainsAgainst pert held d (after p) → keeps p)
    (n : P) (hn : ¬ keeps n) (hfree : ∀ t x, d (after n t x) = d (t x))
    (p : P) (hput : ∀ t ∈ pert, ∀ x, held x → after p t x = x) :
    ∃ t ∈ pert, ∃ x, held x ∧ after p t x = x ∧
      ∀ k : Nat, d (if k % 2 = 0 then x else t x) = oscillator (d x) k := by
  obtain ⟨t, ht, x, hx, hne⟩ :=
    some_perturbation_turns_the_side_over pert held d after keeps hdraw n hn hfree
  have e : d (t x) = !(d x) := by
    cases h1 : d (t x) <;> cases h2 : d x <;> simp_all
  refine ⟨t, ht, x, hx, hput t ht x hx, fun k => ?_⟩
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  · have h0 : (2 * j) % 2 = 0 := by omega
    rw [if_pos h0]
    exact (the_wave_at_even_and_at_odd_steps (d x) j).1.symm
  · have h1 : ¬ (2 * j + 1) % 2 = 0 := by omega
    rw [if_neg h1, e]
    exact (the_wave_at_even_and_at_odd_steps (d x) j).2.symm

/-! Part 2. The hypotheses from the forms the spine has on file for B06, and one hinge. -/

theorem the_form_one_record_each_says_what_it_is_for_a_protocol_to_draw_one_distinction
    {D P Record : Type*} (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop)
    (h : APFPaper1.Source.OneRecordEach maintained sufficient usesToRealize) :
    ∃ recordOf : D → Set Record, ∀ (p : P) (d : D),
      DrawsOne maintained sufficient usesToRealize p d ↔ recordOf d ⊆ maintained p := by
  obtain ⟨recordOf, hr⟩ := h
  exact ⟨recordOf, fun p d => hr p d⟩

theorem a_distinction_with_a_record_of_its_own_is_drawn_only_by_a_protocol_that_keeps_a_record
    {D P Record : Type*} (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (recordOf : D → Set Record)
    (hone : ∀ (p : P) (d : D),
      DrawsOne maintained sufficient usesToRealize p d ↔ recordOf d ⊆ maintained p)
    (d0 : D) (hne : (recordOf d0).Nonempty) (p : P)
    (hp : DrawsOne maintained sufficient usesToRealize p d0) : (maintained p).Nonempty := by
  obtain ⟨r, hr⟩ := hne
  exact ⟨r, (hone p d0).1 hp hr⟩

theorem a_protocol_that_draws_no_tested_distinction_keeps_no_record {D P Record : Type*}
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (tested : D → Prop)
    (hevery : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (n : P) (hnone : ∀ d, tested d → ¬ DrawsOne maintained sufficient usesToRealize n d) :
    ¬ (maintained n).Nonempty := by
  rintro ⟨r, hr⟩
  obtain ⟨S, ⟨d, hd⟩, htested, hserves, _⟩ := hevery n r hr
  exact hnone d (htested d hd) (hserves d hd)

theorem what_keeps_no_record_changes_no_side_from_the_recorded_side_being_still
    {Context : Type*} {Frag : Context → Context → Type*} {Raw : Context → Type*}
    {Rec : Context → Type*} [∀ g, DecidableEq (Rec g)] {Dn : Context → Type*}
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (reads : (g : Context) → Dn g → Raw g → Bool) (listed : (g : Context) → Finset (Dn g))
    (hstill : APFPaper5.K2.RecordedSideStill step keptFrag reads listed)
    (g : Context) (d : Dn g) (hd : d ∈ listed g) (answer : (Raw g → Raw g) → Raw g → Raw g)
    (hword : ∀ (t : Raw g → Raw g) (x : Raw g), ∃ W : Word Frag g g,
      keptByFragments keptFrag g W = ∅ ∧ Executes step W (t x) (answer t x)) :
    ∀ (t : Raw g → Raw g) (x : Raw g), reads g d (answer t x) = reads g d (t x) := by
  intro t x
  obtain ⟨W, hk, hex⟩ := hword t x
  exact hstill g W (t x) (answer t x) d hk hex hd

theorem holding_is_drawing_gives_that_holding_at_each_held_state_takes_a_record
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (hhinge : HoldingIsDrawing pert held reads after maintained sufficient usesToRealize)
    (d0 : D)
    (hpos : ∀ p, DrawsOne maintained sufficient usesToRealize p d0 → (maintained p).Nonempty) :
    ∀ x, held x → ∀ p, (∀ t ∈ pert, reads d0 (after p t x) = reads d0 x) →
      (maintained p).Nonempty :=
  fun x hx p hp => hpos p (hhinge p d0 x hx hp)

theorem the_wave_without_end_from_the_forms_on_file_and_the_hinge
    {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (tested : D → Prop)
    (hhinge : HoldingIsDrawing pert held reads after maintained sufficient usesToRealize)
    (recordOf : D → Set Record)
    (hone : ∀ (p : P) (d : D),
      DrawsOne maintained sufficient usesToRealize p d ↔ recordOf d ⊆ maintained p)
    (d0 : D) (hne : (recordOf d0).Nonempty)
    (hevery : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (n : P) (hnone : ∀ d, tested d → ¬ DrawsOne maintained sufficient usesToRealize n d)
    (hfree : ∀ t x, reads d0 (after n t x) = reads d0 (t x))
    (p : P) (hp : MaintainsAgainst pert held (reads d0) (after p))
    (hback : ∀ t ∈ pert, ∀ x, held x → held (after p t x)) (x0 : X) (h0 : held x0) :
    ∃ (e : Nat → X) (τ : Nat → X → X), e 0 = x0 ∧
      ∀ j, held (e j) ∧ τ j ∈ pert ∧ e (j + 1) = after p (τ j) (e j) ∧
        reads d0 (e j) = oscillator (reads d0 x0) (2 * j) ∧
        reads d0 (τ j (e j)) = oscillator (reads d0 x0) (2 * j + 1) :=
  the_two_ends_of_a_drawn_distinction_make_the_wave_without_end pert held (reads d0) after
    (fun q => (maintained q).Nonempty) n
    (a_protocol_that_draws_no_tested_distinction_keeps_no_record maintained sufficient usesToRealize
      tested hevery n hnone)
    hfree
    (holding_is_drawing_gives_that_holding_at_each_held_state_takes_a_record pert held reads after
      maintained sufficient usesToRealize hhinge d0
      (a_distinction_with_a_record_of_its_own_is_drawn_only_by_a_protocol_that_keeps_a_record
        maintained sufficient usesToRealize recordOf hone d0 hne))
    p hp hback x0 h0

/-! Part 3. A world that meets all of Part 2. -/

theorem the_witness_world_of_pass_184_with_its_source_data_meets_the_forms_and_the_hinge :
    APFPaper1.Source.OneRecordEach SourceWitness.maintained SourceWitness.sufficient
        SourceWitness.usesToRealize ∧
      (∀ (q : Bool) (d : Unit),
        DrawsOne SourceWitness.maintained SourceWitness.sufficient SourceWitness.usesToRealize q d ↔
          (Set.univ : Set Unit) ⊆ SourceWitness.maintained q) ∧
      (Set.univ : Set Unit).Nonempty ∧
      APFPaper1.Source.EveryRecordIsDrawn SourceWitness.maintained SourceWitness.sufficient
        SourceWitness.usesToRealize (fun _ => True) ∧
      (∀ d : Unit, ¬ DrawsOne SourceWitness.maintained SourceWitness.sufficient
        SourceWitness.usesToRealize false d) ∧
      HoldingIsDrawing Witness.pert Witness.held (fun (_ : Unit) => Witness.side) Witness.after
        SourceWitness.maintained SourceWitness.sufficient SourceWitness.usesToRealize := by
  have draws : ∀ (q : Bool) (d : Unit),
      DrawsOne SourceWitness.maintained SourceWitness.sufficient SourceWitness.usesToRealize q d ↔
        q = true := by
    intro q d
    constructor
    · rintro ⟨_, _, hs, _⟩
      exact hs
    · intro hq
      exact ⟨∅, fun _ h => absurd h (Set.notMem_empty _), hq, trivial⟩
  have recs : ∀ (q : Bool) (d : Unit),
      DrawsOne SourceWitness.maintained SourceWitness.sufficient SourceWitness.usesToRealize q d ↔
        (Set.univ : Set Unit) ⊆ SourceWitness.maintained q := by
    intro q d
    rw [draws]
    constructor
    · intro hq _ _
      exact hq
    · intro h
      exact h (Set.mem_univ ())
  refine ⟨⟨fun _ => Set.univ, fun q d => recs q d⟩, recs, ⟨(), Set.mem_univ ()⟩, ?_, ?_, ?_⟩
  · intro q r hr
    have hq : q = true := hr
    refine ⟨{()}, ⟨(), Finset.mem_singleton_self ()⟩, fun _ _ => trivial, fun d _ => (draws q d).2 hq,
      ?_⟩
    intro q' hq'
    exact (draws q' ()).1 (hq' () (Finset.mem_singleton_self ()))
  · intro d h
    exact Bool.noConfusion ((draws false d).1 h)
  · intro q d z _ hq
    cases q with
    | true => exact (draws true d).2 rfl
    | false =>
      have h := hq (fun y => (!y.1, y.2)) (Or.inr rfl)
      have h' : (!z.1) = z.1 := h
      cases hz : z.1 <;> rw [hz] at h' <;> exact Bool.noConfusion h'

end APFPaper5.K1
