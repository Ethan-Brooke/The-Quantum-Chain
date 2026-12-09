/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_in_the_still_world_the_hinge_on_all_that_is_held_holds_only_where_the_class_turns_every_distinction_over_then_nothing_is_maintained_and_no_word_does_the_turning
title: In the still world the hinge on all that is held holds only where the class of perturbations turns
 every distinction over; then nothing is maintained, no protocol puts a state back, and no word does the turning
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-02 09:39 Pacific: "proceed", on this seat's line before it: "Next I take the
 second item on the order of work: the hinge's theorem in the still world's own terms, with a class of
 perturbations named for it". The builder's still world of 2026-11-28 (APFOne.StillWorld) with its source data,
 and his theorem that it meets the typed forms of inputs revision 2026-11-20.2 while no word moves any raw
 state. His hinge said of all that is held (APFPaper1.Enforce.HoldingOnAllThatIsHeldIsDrawing, NOT RULED, in
 no declared form), maintaining against a class, drawing one distinction, and the keeper's clause ruled on
 2026-11-25 (PutsBackUpToUnseen). This seat's row 280, which is said of any world.
status: PROVED, about the SUPPLIED still world. Nothing is derived from the inputs. The typed forms name no
 class of perturbations, so the class and what is held are left free here and are named only in items 8 and 9.
 What a protocol at work leaves is taken as what its word leaves; item 1 is why that is where the perturbation
 left the state.
statement: in words. In each context of the still world: a distinction is one of the two of the context's own
 mark, read off the state; a protocol is a word of the context that keeps records of its own mark only; its
 records, what suffices and what is used are the still world's source data.
 1. A protocol's word, run from where a perturbation left a state, ends there.
 2. A protocol draws a distinction exactly when its word keeps that distinction's record. The protocol of the
    empty word draws none.
 3. The hinge on all that is held holds exactly when the class turns each of the context's two distinctions
    over at some held state.
 4. Under the hinge no protocol maintains any distinction.
 5. Under the hinge no protocol puts a held state back: none meets the keeper's clause for any distinction.
 6. Where every perturbation of the class is what some word does, the hinge fails.
 7. Under the hinge, each distinction is turned over at some held state by a perturbation of the class that no
    word carries out there.
 8. For the class of the one perturbation that turns every record over, with every state held, the hinge
    holds in every context; and no word carries that perturbation out at any state.
 9. So the still world meets the typed forms of every commitment of revision 2026-11-20.2, and the hinge for
    that class in every context, and no word moves any raw state.
note: What it shows. In the still world the hinge can hold, but only with perturbations that are no word's
 doing, and then it has nothing under it and there is no keeper. So the typed forms with the hinge added do
 not make a word of the world move anything. With perturbations that are words' doings the hinge fails
 there. What it does not show. Which class of perturbations a context has: the forms on file say in words
 that a context includes its perturbations, and type no class. That the hinge is what "enforceable" says.
 Anything about the forms as typed at revision 2026-11-28.1, which the still world has not been run against.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper1_Enforce_HoldingOnAllThatIsHeldIsDrawing
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Theorems.Thm_APFOne_the_still_world_meets_the_typed_forms_of_inputs_revision_2026_11_20_2_and_no_word_moves_any_state_while_the_mark_world_meets_them_and_moves

set_option autoImplicit false

namespace APFSib.StillHingeWorldThm

open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source APFPaper1.Enforce
open APFPaper6.TurnRule3 APFOne.StillWorld

/-- **A protocol's word, run from where a perturbation left a state, ends there.** -/
theorem in_the_still_world_a_protocols_word_run_from_where_a_perturbation_left_a_state_ends_there
    (g : Fin 3) (p : Pr g) (t : St → St) (x y : St) (h : Executes step p.val.2 (t x) y) : y = t x :=
  no_word_moves_any_raw_state p.val.2 (t x) y h

/-- **A protocol draws a distinction exactly when its word keeps that distinction's record.** -/
theorem in_the_still_world_a_protocol_draws_a_distinction_exactly_when_its_word_keeps_the_distinctions_record
    (g : Fin 3) (p : Pr g) (d : Dist g) :
    DrawsOne (maint g) (suff g) (uses g) p d ↔ recOf g d ∈ maint g p := by
  constructor
  · rintro ⟨sigma, hsub, hs, _⟩
    exact hsub hs
  · intro h
    exact ⟨maint g p, Set.Subset.refl _, h, True.intro⟩

/-- **The protocol of the empty word draws no distinction.** -/
theorem in_the_still_world_the_protocol_of_the_empty_word_draws_no_distinction (g : Fin 3) (d : Dist g) :
    ¬ DrawsOne (maint g) (suff g) (uses g) (pOf g []) d := by
  intro h
  have h' : recOf g d ∈ maint g (pOf g []) :=
    (in_the_still_world_a_protocol_draws_a_distinction_exactly_when_its_word_keeps_the_distinctions_record
      g (pOf g []) d).mp h
  have h'' : recOf g d ∈ (∅ : Finset Rc) := Finset.mem_coe.mp h'
  exact Finset.notMem_empty _ h''

/-- **The hinge on all that is held holds exactly when the class turns each of the context's two distinctions
over at some held state.** What a protocol at work leaves is where the perturbation left the state. -/
theorem in_the_still_world_the_hinge_on_all_that_is_held_holds_exactly_when_the_class_turns_each_distinction_over_at_a_held_state
    (g : Fin 3) (pert : Set (St → St)) (held : St → Prop) :
    HoldingOnAllThatIsHeldIsDrawing pert held (fun (d : Dist g) (x : St) => d.val x)
        (fun (_ : Pr g) (t : St → St) (x : St) => t x) (maint g) (suff g) (uses g) ↔
      ∀ d : Dist g, ∃ t ∈ pert, ∃ x, held x ∧ d.val (t x) = !d.val x := by
  constructor
  · intro hh d
    by_contra hno
    have hm : MaintainsAgainst pert held (fun x : St => d.val x) (fun (t : St → St) (x : St) => t x) := by
      intro t ht x hx
      by_contra hne
      apply hno
      refine ⟨t, ht, x, hx, ?_⟩
      have hne' : d.val (t x) ≠ d.val x := hne
      revert hne'
      cases d.val (t x) <;> cases d.val x <;> simp
    exact in_the_still_world_the_protocol_of_the_empty_word_draws_no_distinction g d (hh (pOf g []) d hm)
  · intro hall p d hm
    obtain ⟨t, ht, x, hx, hflip⟩ := hall d
    have hsame : d.val (t x) = d.val x := hm t ht x hx
    rw [hsame] at hflip
    exact absurd hflip (by cases d.val x <;> simp)

/-- **Under the hinge no protocol maintains any distinction.** -/
theorem in_the_still_world_under_the_hinge_no_protocol_maintains_any_distinction
    (g : Fin 3) (pert : Set (St → St)) (held : St → Prop)
    (hh : HoldingOnAllThatIsHeldIsDrawing pert held (fun (d : Dist g) (x : St) => d.val x)
        (fun (_ : Pr g) (t : St → St) (x : St) => t x) (maint g) (suff g) (uses g))
    (d : Dist g) :
    ¬ MaintainsAgainst pert held (fun x : St => d.val x) (fun (t : St → St) (x : St) => t x) := by
  intro hm
  obtain ⟨t, ht, x, hx, hflip⟩ :=
    (in_the_still_world_the_hinge_on_all_that_is_held_holds_exactly_when_the_class_turns_each_distinction_over_at_a_held_state
      g pert held).mp hh d
  have hsame : d.val (t x) = d.val x := hm t ht x hx
  rw [hsame] at hflip
  exact absurd hflip (by cases d.val x <;> simp)

/-- **Under the hinge no protocol puts a held state back:** none meets the keeper's clause for any
distinction. -/
theorem in_the_still_world_under_the_hinge_no_protocol_meets_the_keepers_clause_for_any_distinction
    (g : Fin 3) (pert : Set (St → St)) (held : St → Prop)
    (hh : HoldingOnAllThatIsHeldIsDrawing pert held (fun (d : Dist g) (x : St) => d.val x)
        (fun (_ : Pr g) (t : St → St) (x : St) => t x) (maint g) (suff g) (uses g))
    (p : Pr g) (d : Dist g) :
    ¬ PutsBackUpToUnseen pert held (fun x : St => d.val x)
        (fun (_ : Pr g) (t : St → St) (x : St) => t x) p := by
  intro hk
  apply in_the_still_world_under_the_hinge_no_protocol_maintains_any_distinction g pert held hh d
  intro t ht x hx
  obtain ⟨c, ⟨hside, _, _⟩, he⟩ := hk t ht x hx
  have he' : t x = c x := he
  have hs : d.val (c x) = d.val x := hside x
  show d.val (t x) = d.val x
  rw [he']
  exact hs

/-- **Where every perturbation of the class is what some word does, the hinge fails.** -/
theorem in_the_still_world_where_every_perturbation_of_the_class_is_what_some_word_does_the_hinge_fails
    (g : Fin 3) (pert : Set (St → St)) (held : St → Prop)
    (hw : ∀ t ∈ pert, ∀ x, ∃ (k h : Fin 3) (w : Word Fr k h), Executes step w x (t x)) :
    ¬ HoldingOnAllThatIsHeldIsDrawing pert held (fun (d : Dist g) (x : St) => d.val x)
        (fun (_ : Pr g) (t : St → St) (x : St) => t x) (maint g) (suff g) (uses g) := by
  intro hh
  obtain ⟨t, ht, x, hx, hflip⟩ :=
    (in_the_still_world_the_hinge_on_all_that_is_held_holds_exactly_when_the_class_turns_each_distinction_over_at_a_held_state
      g pert held).mp hh (dd g true)
  obtain ⟨k, h, w, hex⟩ := hw t ht x
  have e : t x = x := no_word_moves_any_raw_state w x (t x) hex
  rw [e] at hflip
  exact absurd hflip (by cases (dd g true).val x <;> simp)

/-- **Under the hinge, each distinction is turned over at some held state by a perturbation of the class that
no word carries out there.** -/
theorem in_the_still_world_under_the_hinge_each_distinction_is_turned_over_at_a_held_state_by_a_perturbation_that_no_word_carries_out_there
    (g : Fin 3) (pert : Set (St → St)) (held : St → Prop)
    (hh : HoldingOnAllThatIsHeldIsDrawing pert held (fun (d : Dist g) (x : St) => d.val x)
        (fun (_ : Pr g) (t : St → St) (x : St) => t x) (maint g) (suff g) (uses g))
    (d : Dist g) :
    ∃ t ∈ pert, ∃ x, held x ∧ d.val (t x) = !d.val x ∧
      ∀ (k h : Fin 3) (w : Word Fr k h), ¬ Executes step w x (t x) := by
  obtain ⟨t, ht, x, hx, hflip⟩ :=
    (in_the_still_world_the_hinge_on_all_that_is_held_holds_exactly_when_the_class_turns_each_distinction_over_at_a_held_state
      g pert held).mp hh d
  refine ⟨t, ht, x, hx, hflip, ?_⟩
  intro k h w hex
  have e : t x = x := no_word_moves_any_raw_state w x (t x) hex
  rw [e] at hflip
  exact absurd hflip (by cases d.val x <;> simp)

/-- **For the class of the one perturbation that turns every record over, with every state held, the hinge
holds in every context; and no word carries that perturbation out at any state.** -/
theorem in_the_still_world_the_hinge_holds_for_the_one_perturbation_that_turns_every_record_over_and_no_word_carries_it_out
    (g : Fin 3) :
    HoldingOnAllThatIsHeldIsDrawing {t : St → St | t = fun x => (fun r => !x.1 r, x.2)} (fun _ => True)
        (fun (d : Dist g) (x : St) => d.val x) (fun (_ : Pr g) (t : St → St) (x : St) => t x)
        (maint g) (suff g) (uses g) ∧
      ∀ (x : St) (k h : Fin 3) (w : Word Fr k h),
        ¬ Executes step w x ((fun r => !x.1 r, x.2) : St) := by
  constructor
  · rw [in_the_still_world_the_hinge_on_all_that_is_held_holds_exactly_when_the_class_turns_each_distinction_over_at_a_held_state]
    rintro ⟨dv, hd⟩
    refine ⟨fun x => (fun r => !x.1 r, x.2), rfl, probe, True.intro, ?_⟩
    rcases hd with rfl | rfl <;> rfl
  · intro x k h w hex
    have e : ((fun r => !x.1 r, x.2) : St) = x := no_word_moves_any_raw_state w x _ hex
    have e1 := congrFun (congrArg Prod.fst e) ((0 : Fin 3), true)
    have e2 : (!x.1 ((0 : Fin 3), true)) = x.1 ((0 : Fin 3), true) := e1
    exact absurd e2 (by cases x.1 ((0 : Fin 3), true) <;> simp)

/-- **The still world meets the typed forms of every commitment of inputs revision 2026-11-20.2, and the
hinge for that class in every context, and no word moves any raw state.** -/
theorem the_still_world_meets_the_typed_forms_of_revision_2026_11_20_2_and_the_hinge_for_a_class_no_word_carries_out_and_nothing_moves :
    EightHold each_distinction_respects ∧
    APFB02.B02SourceMeaning_r2 (Context := Fin 3) (X := fun _ => St)
      (Q := fun g => WordFrom Fr g) (P := fun g => {p : WordFrom Fr g // p ∈ protocols g})
      (Record := fun _ => Rc) InClass Delta maint suff uses ∧
    APFB06.AmendedB06_proposed_bill_on_processes (Record := fun _ => Rc) step resource calibration
      cap (fun g => APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g))
      protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s))
      (actualJoint each_distinction_respects) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s)
      (fun _ _ => True) (fun _ => 1) ∧
    (∀ g : Fin 3,
      HoldingOnAllThatIsHeldIsDrawing {t : St → St | t = fun x => (fun r => !x.1 r, x.2)} (fun _ => True)
        (fun (d : Dist g) (x : St) => d.val x) (fun (_ : Pr g) (t : St → St) (x : St) => t x)
        (maint g) (suff g) (uses g)) ∧
    (∀ (g h : Fin 3) (W : Word Fr g h) (x y : St), Executes step W x y → y = x) := by
  obtain ⟨h1, h2, h3, h4⟩ := the_still_world_meets_the_typed_forms_of_revision_2026_11_20_2_and_nothing_moves
  exact ⟨h1, h2, h3, fun g =>
    (in_the_still_world_the_hinge_holds_for_the_one_perturbation_that_turns_every_record_over_and_no_word_carries_it_out
      g).1, h4⟩

end APFSib.StillHingeWorldThm
