/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_completeness_at_capacity_nothing_after_one_end_tells_two_histories_apart_and_at_a_filled_capacity_no_record_of_the_difference_can_be_kept
title: Completeness at capacity. Nothing after one end tells two histories apart, and at a filled capacity no record
 of the difference can be kept
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 08:06: "You run it", of the test: inside the trial's 3ε budget, can any
 record, order-sensitive ones included, tell the two histories apart?
status: theorems on supplied definitions: Word, WordFrom, Executes, Cont (APFPaper1.Continuation), and this
 packet's cardCal, SameEnd, Full and toy world. Research under record 196; no count change.
statement: in words. In the master's setting of words, with records counted one unit each:
 1. Two histories from one state that reach the same states and keep the same records cannot be told apart by any
    continuation: the continued histories reach the same states, keep the same records and are in the class together;
    and any reading at all of the reached state and the records kept, however it depends on order, agrees.
 2. If the records a history keeps already fill the capacity, no continuation that keeps a record it does not
    already keep is in the class.
 3. So at a filled capacity every continuation in the class keeps exactly the records already kept.
 4. With one unit to spare, one fresh record fits.
 5. Together: two histories with one end, one record set and a filled capacity are told apart by nothing the world
    keeps or can go on to keep.
 6. A witness, in a toy world. Two histories differ before a merge and end in one state with the same three
    records at a capacity of three. At that capacity a fourth record of the difference, the note, cannot be kept.
    At a capacity of four it can, on one history and not the other.
note: What it shows, for Seeker 270's pair. sameTotals gives one end room and one set of three kept addresses for
 the two orders, home make then service and service then home make; the one world's cap at C = 1 is C + 2 = 3; and
 afterThree prices any fresh key at one more ε. With those, statement 5 says: at the trial's own budget, no
 record the world keeps, then or after, tells the two orders apart, order-sensitive readings included. With one
 more unit (C = 2), Seeker 269's 4ε forward extension can tell them apart before the write. The instantiation is
 not typed here: it needs the Seeker's tree at 0a96a3d.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OneRecordACalibrationTwoHistoriesWithOneEndAndACapacityFilled

set_option autoImplicit false

namespace APFSib.CompletenessAtCapacity

open APFPaper1.Continuation

variable {Context : Type} {Frag : Context → Context → Type} {Raw : Context → Type} {Rec : Context → Type}
  [∀ g, DecidableEq (Rec g)]

/-- 1. After one end and one record set, no continuation tells two histories apart. -/
theorem after_one_end_and_one_record_set_no_continuation_tells_two_histories_apart
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → Finset (Rec g)) (cap : Context → NNReal)
    {g : Context} (x0 : Raw g) (a b : Word Frag g g)
    (hend : SameEnd step a b x0)
    (hrec : resource g ⟨g, a⟩ = resource g ⟨g, b⟩)
    (happ : ∀ (w : Word Frag g g) (k : Context) (u : Word Frag g k),
      resource g ⟨k, w.append u⟩ = resource g ⟨g, w⟩ ∪ resource g ⟨k, u⟩)
    (k : Context) (u : Word Frag g k) :
    SameEnd step (a.append u) (b.append u) x0 ∧
      resource g ⟨k, a.append u⟩ = resource g ⟨k, b.append u⟩ ∧
      (Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, a.append u⟩ ↔
        Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, b.append u⟩) ∧
      (∀ ρ : Raw k → Finset (Rec g) → Prop,
        (∃ z, Executes step (a.append u) x0 z ∧ ρ z (resource g ⟨k, a.append u⟩)) ↔
          (∃ z, Executes step (b.append u) x0 z ∧ ρ z (resource g ⟨k, b.append u⟩))) := by
  have hE : SameEnd step (a.append u) (b.append u) x0 := by
    unfold SameEnd at hend ⊢
    intro z
    rw [executes_append, executes_append]
    constructor
    · rintro ⟨y, hy, hu⟩
      exact ⟨y, (hend y).mp hy, hu⟩
    · rintro ⟨y, hy, hu⟩
      exact ⟨y, (hend y).mpr hy, hu⟩
  have hR : resource g ⟨k, a.append u⟩ = resource g ⟨k, b.append u⟩ := by
    rw [happ a k u, happ b k u, hrec]
  refine ⟨hE, hR, ?_, ?_⟩
  · unfold Cont
    rw [hR]
    constructor
    · rintro ⟨⟨y, hy⟩, hc⟩
      exact ⟨⟨y, (hE y).mp hy⟩, hc⟩
    · rintro ⟨⟨y, hy⟩, hc⟩
      exact ⟨⟨y, (hE y).mpr hy⟩, hc⟩
  · intro ρ
    rw [hR]
    constructor
    · rintro ⟨z, hz, hρ⟩
      exact ⟨z, (hE z).mp hz, hρ⟩
    · rintro ⟨z, hz, hρ⟩
      exact ⟨z, (hE z).mpr hz, hρ⟩

/-- 2. At a filled capacity, no continuation that keeps a fresh record is in the class. -/
theorem at_a_filled_capacity_no_continuation_that_keeps_a_fresh_record_is_in_the_class
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → Finset (Rec g)) (cap : Context → NNReal)
    {g : Context} (x0 : Raw g) (a : Word Frag g g)
    (happ : ∀ (w : Word Frag g g) (k : Context) (u : Word Frag g k),
      resource g ⟨k, w.append u⟩ = resource g ⟨g, w⟩ ∪ resource g ⟨k, u⟩)
    (hfull : Full g (resource g ⟨g, a⟩) (cap g))
    (k : Context) (u : Word Frag g k) (r : Rec g) (hr : r ∈ resource g ⟨k, u⟩)
    (hfresh : r ∉ resource g ⟨g, a⟩) :
    ¬ Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, a.append u⟩ := by
  rintro ⟨-, hc⟩
  unfold Full cardCal at hfull
  have hc' : (((resource g ⟨g, a⟩ ∪ resource g ⟨k, u⟩).card : ℕ) : NNReal) ≤
      (((resource g ⟨g, a⟩).card : ℕ) : NNReal) := by
    rw [hfull, ← happ a k u]
    exact hc
  have hle : (resource g ⟨g, a⟩ ∪ resource g ⟨k, u⟩).card ≤ (resource g ⟨g, a⟩).card := by
    exact_mod_cast hc'
  have hlt : (resource g ⟨g, a⟩).card < (resource g ⟨g, a⟩ ∪ resource g ⟨k, u⟩).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
    exact ⟨r, Finset.mem_union_right _ hr, hfresh⟩
  omega

/-- 3. At a filled capacity, every continuation in the class keeps exactly the records already kept. -/
theorem at_a_filled_capacity_every_continuation_in_the_class_keeps_exactly_the_records_already_kept
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → Finset (Rec g)) (cap : Context → NNReal)
    {g : Context} (x0 : Raw g) (a : Word Frag g g)
    (happ : ∀ (w : Word Frag g g) (k : Context) (u : Word Frag g k),
      resource g ⟨k, w.append u⟩ = resource g ⟨g, w⟩ ∪ resource g ⟨k, u⟩)
    (hfull : Full g (resource g ⟨g, a⟩) (cap g))
    (k : Context) (u : Word Frag g k)
    (hadm : Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, a.append u⟩) :
    resource g ⟨k, a.append u⟩ = resource g ⟨g, a⟩ := by
  rw [happ a k u]
  apply Finset.union_eq_left.mpr
  intro r hr
  by_contra hfresh
  exact at_a_filled_capacity_no_continuation_that_keeps_a_fresh_record_is_in_the_class step resource cap x0 a happ
    hfull k u r hr hfresh hadm

/-- 4. With one unit to spare, one fresh record fits. -/
theorem with_one_unit_to_spare_one_fresh_record_fits {g : Context} (A : Finset (Rec g)) (r : Rec g)
    (hr : r ∉ A) (c : NNReal) (hc : cardCal g A + 1 ≤ c) :
    cardCal g (insert r A) ≤ c ∧ cardCal g A < cardCal g (insert r A) := by
  unfold cardCal at hc ⊢
  rw [Finset.card_insert_of_notMem hr]
  push_cast
  exact ⟨hc, by simp⟩

/-- 5. Two histories with one end, one record set and a filled capacity are told apart by nothing the world keeps or
can go on to keep. -/
theorem at_a_filled_capacity_nothing_the_world_keeps_tells_two_histories_with_one_end_apart
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → Finset (Rec g)) (cap : Context → NNReal)
    {g : Context} (x0 : Raw g) (a b : Word Frag g g)
    (hend : SameEnd step a b x0)
    (hrec : resource g ⟨g, a⟩ = resource g ⟨g, b⟩)
    (happ : ∀ (w : Word Frag g g) (k : Context) (u : Word Frag g k),
      resource g ⟨k, w.append u⟩ = resource g ⟨g, w⟩ ∪ resource g ⟨k, u⟩)
    (hfull : Full g (resource g ⟨g, a⟩) (cap g))
    (k : Context) (u : Word Frag g k) :
    SameEnd step (a.append u) (b.append u) x0 ∧
      (Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, a.append u⟩ ↔
        Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, b.append u⟩) ∧
      (Cont step resource (fun g s => cardCal g s) cap g x0 ⟨k, a.append u⟩ →
        resource g ⟨k, a.append u⟩ = resource g ⟨g, a⟩ ∧
          resource g ⟨k, b.append u⟩ = resource g ⟨g, a⟩) ∧
      (∀ ρ : Raw k → Finset (Rec g) → Prop,
        (∃ z, Executes step (a.append u) x0 z ∧ ρ z (resource g ⟨k, a.append u⟩)) ↔
          (∃ z, Executes step (b.append u) x0 z ∧ ρ z (resource g ⟨k, b.append u⟩))) := by
  obtain ⟨hE, hR, hC, hρ⟩ :=
    after_one_end_and_one_record_set_no_continuation_tells_two_histories_apart step resource cap x0 a b hend
      hrec happ k u
  refine ⟨hE, hC, fun hadm => ?_, hρ⟩
  have h1 := at_a_filled_capacity_every_continuation_in_the_class_keeps_exactly_the_records_already_kept step resource
    cap x0 a happ hfull k u hadm
  exact ⟨h1, hR ▸ h1⟩

/-- 6. A witness in a toy world. -/
theorem in_a_toy_world_the_note_of_the_difference_fits_only_with_a_unit_to_spare :
    SameEnd toyStep (toyWord [0, 2]) (toyWord [1, 2]) (0 : Fin 4) ∧
      toyResource () ⟨(), toyWord [0, 2]⟩ = toyResource () ⟨(), toyWord [1, 2]⟩ ∧
      Full (Rec := fun _ : Unit => Fin 4) () (toyResource () ⟨(), toyWord [0, 2]⟩) 3 ∧
      Executes toyStep (toyWord [0]) (0 : Fin 4) 1 ∧ Executes toyStep (toyWord [1]) (0 : Fin 4) 2 ∧
      ¬ Cont toyStep toyResource (fun g s => cardCal (Rec := fun _ : Unit => Fin 4) g s) (fun _ => 3) () (0 : Fin 4) ⟨(), toyWord [0, 3, 2]⟩ ∧
      Cont toyStep toyResource (fun g s => cardCal (Rec := fun _ : Unit => Fin 4) g s) (fun _ => 4) () (0 : Fin 4) ⟨(), toyWord [0, 3, 2]⟩ ∧
      ¬ Cont toyStep toyResource (fun g s => cardCal (Rec := fun _ : Unit => Fin 4) g s) (fun _ => 4) () (0 : Fin 4) ⟨(), toyWord [1, 3, 2]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    simp [toyWord, Executes, toyStep]
  · decide
  · simp [Full, cardCal, toyResource, toyRes, toyWord, toyKeep]
  · simp [toyWord, Executes, toyStep]
  · simp [toyWord, Executes, toyStep]
  · rintro ⟨-, hc⟩
    simp [cardCal, toyResource, toyRes, toyWord, toyKeep] at hc
    norm_num at hc
  · refine ⟨⟨3, ?_⟩, ?_⟩
    · simp [toyWord, Executes, toyStep]
    · simp [cardCal, toyResource, toyRes, toyWord, toyKeep]
  · rintro ⟨⟨y, hy⟩, -⟩
    simp [toyWord, Executes, toyStep] at hy

end APFSib.CompletenessAtCapacity
