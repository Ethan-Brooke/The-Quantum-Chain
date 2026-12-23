/-
name: APFSib_in_the_world_of_held_rings_what_can_follow_tells_each_reading_apart_and_does_not_tell_the_common_knock_and_a_word_costs_epsilon_for_each_reading_it_draws
title: In the world of held rings, what can follow tells each reading apart and does not tell the common knock, and a word costs epsilon for each reading it draws
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A state is the outputs of g + 1 rings and the readings whose records are kept. A hold runs where it changes no reading whose
    record is kept, and keeps no record. A reading is drawn where it reads marked, and costs epsilon.
 2. The state after the common knock is the same object: the same words can follow it. What can follow tells each reading apart.
note: A model, made by this seat, and not the world on file. One of three parts of the one source file HeldRingWorld, set apart because its later definitions use its earlier theorems. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfHeldRingsItsHoldsItsDrawingsAndItsBill
import Theorems.Thm_APFSib_in_a_context_of_held_rings_all_it_tells_apart_is_read_off_its_rings_against_one_of_them_and_an_occupant_of_B06_there_has_K1s_typed_form_on_its_own_records
import Definitions.Def_APFSib_AContextOfHeldRingsWhatARecordAllowsAFamilyThatIsEverythingAndWhatK1AsksOfAScore

set_option autoImplicit false

namespace APFSib.HeldRingWorld

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

theorem recOf_injective {g : ℕ} : Function.Injective (recOf (g := g)) := fun a b h => by
  have h1 : a.1.val = b.1.val := congrArg (fun q : ℕ × Bool => q.1) h
  have h2 : a.2 = b.2 := congrArg (fun q : ℕ × Bool => q.2) h
  exact Prod.ext (Fin.ext h1) h2

variable (eps : NNReal) (C : ℕ → NNReal)

theorem kept_is_drawn : ∀ {g h : ℕ} (k : ℕ) (w : Word Fr g h),
    keptByFragments (Rec := Rec) keptFrag k w = (drawn w).image recOf
  | _, _, _, Word.nil _ => by simp [keptByFragments, drawn]
  | _, _, k, Word.cons (Fr.hold _) w => by
      simp only [keptByFragments, drawn, keptFrag, kept_is_drawn k w, Finset.empty_union]
  | _, _, k, Word.cons (Fr.draw o) w => by
      simp only [keptByFragments, drawn, keptFrag, kept_is_drawn k w, Finset.image_insert]
      rfl

theorem drawn_drawAll {g : ℕ} (l : List (Rd g)) : drawn (drawAll l) = l.toFinset := by
  induction l with
  | nil => rfl
  | cons o l ih => simp [drawAll, drawn, ih]

theorem drawAll_runs {g : ℕ} (l : List (Rd g)) (x : St g) (h : ∀ o ∈ l, readAgainst x.1 o = true) :
    ∃ y, Executes step (drawAll l) x y ∧ y.1 = x.1 := by
  induction l generalizing x with
  | nil => exact ⟨x, rfl, rfl⟩
  | cons o l ih =>
      obtain ⟨y, hy, e⟩ := ih (x.1, insert o x.2) (fun q hq => h q (List.mem_cons_of_mem _ hq))
      exact ⟨y, ⟨_, ⟨rfl, h o (List.mem_cons_self)⟩, hy⟩, e⟩

/-- The bill of a word. -/
theorem bill (g : ℕ) (w : WordFrom Fr g) : calibration eps g (resource g w) = eps * (drawn w.2).card := by
  unfold calibration resource
  rw [kept_is_drawn, Finset.card_image_of_injective _ recOf_injective]

theorem holds_respect_the_common_knock {n : ℕ} (h : Hold n) (o : Outs n) : h.act (cknock o) = cknock (h.act o) :=
  mono_respects h.σ h.b h.c o

theorem a_word_runs_alike_after_the_common_knock : ∀ {g h : ℕ} (w : Word Fr g h) (x : St g) (y : St h),
    Executes step w x y → Executes step w (cknock x.1, x.2) (cknock y.1, y.2)
  | _, _, Word.nil _, x, y, e => by
      have e : x = y := e
      subst e; rfl
  | _, _, Word.cons (Fr.hold h) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨(cknock z.1, z.2), ⟨?_, fun o ho => ?_⟩, a_word_runs_alike_after_the_common_knock w z y hw⟩
      · rw [hz]; exact Prod.ext (holds_respect_the_common_knock h x.1).symm rfl
      · show readAgainst (cknock z.1) o = readAgainst (cknock x.1) o
        rw [(read_against_one_more_ring_the_common_knock_changes_nothing z.1).1,
          (read_against_one_more_ring_the_common_knock_changes_nothing x.1).1]
        exact hk o ho
  | _, _, Word.cons (Fr.draw o) w, x, y, e => by
      obtain ⟨z, ⟨hz, hk⟩, hw⟩ := e
      refine ⟨(cknock z.1, z.2), ⟨?_, ?_⟩, a_word_runs_alike_after_the_common_knock w z y hw⟩
      · rw [hz]
      · show readAgainst (cknock x.1) o = true
        rw [(read_against_one_more_ring_the_common_knock_changes_nothing x.1).1]; exact hk

theorem four_common_knocks_are_none {n : ℕ} (o : Outs n) : cknock (cknock (cknock (cknock o))) = o := by
  funext p
  rw [two_common_knocks_turn_every_output_over, two_common_knocks_turn_every_output_over, Bool.not_not]

/-- **After the common knock the state is the same object:** the same words can follow it. -/
theorem the_common_knock_is_not_told (g : ℕ) (x : St g) :
    APFB01.physicalClass (Ct eps C g) (cknock x.1, x.2) = APFB01.physicalClass (Ct eps C g) x := by
  apply Quot.sound
  funext w
  refine propext ⟨?_, ?_⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    refine ⟨⟨(cknock (cknock (cknock y.1)), y.2), ?_⟩, hb⟩
    have := a_word_runs_alike_after_the_common_knock w.2 _ _ (a_word_runs_alike_after_the_common_knock w.2 _ _
      (a_word_runs_alike_after_the_common_knock w.2 _ _ hy))
    simp only [four_common_knocks_are_none] at this
    exact this
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨_, a_word_runs_alike_after_the_common_knock w.2 _ _ hy⟩, hb⟩

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

include hC in
theorem one_reading_is_inside_the_budget (g : ℕ) (o : Rd g) : eps * (1 : ℕ) ≤ C g := by
  refine le_trans ?_ (hC g)
  have : 1 ≤ 2 * g := by have := o.1.pos; omega
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) eps.2

include hC in
/-- **What can follow tells each reading apart.** -/
theorem each_reading_is_fixed_by_what_can_follow (g : ℕ) (o : Rd g) (x y : St g) (h : Ct eps C g x = Ct eps C g y) :
    readAgainst x.1 o = readAgainst y.1 o := by
  have key : ∀ z : St g, Ct eps C g z ⟨g, drawAll [o]⟩ ↔ readAgainst z.1 o = true := by
    intro z
    constructor
    · rintro ⟨⟨u, v, ⟨_, hr⟩, _⟩, _⟩; exact hr
    · intro hr
      obtain ⟨u, hu, _⟩ := drawAll_runs [o] z (by simpa using hr)
      refine ⟨⟨u, hu⟩, ?_⟩
      rw [bill, drawn_drawAll]
      simpa using one_reading_is_inside_the_budget eps C hC g o
  have := (key x).symm.trans ((iff_of_eq (congrFun h _)).trans (key y))
  cases e : readAgainst x.1 o <;> cases e' : readAgainst y.1 o <;> simp_all

end APFSib.HeldRingWorld
