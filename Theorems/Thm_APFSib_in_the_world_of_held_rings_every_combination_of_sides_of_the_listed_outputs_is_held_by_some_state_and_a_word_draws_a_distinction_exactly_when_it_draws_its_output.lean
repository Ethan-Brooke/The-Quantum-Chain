/-
name: APFSib_in_the_world_of_held_rings_every_combination_of_sides_of_the_listed_outputs_is_held_by_some_state_and_a_word_draws_a_distinction_exactly_when_it_draws_its_output
title: In the world of held rings, every combination of sides of the listed outputs is held by some state, and a word draws a distinction exactly when it draws its output
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The list of a context is the listed outputs, each read against ring 0. Two outputs are two distinctions.
 2. Every combination of their sides is held by some state (B02).
 3. A record is kept by a word exactly when the word draws its output, and a distinction is drawn exactly then.
note: A model, made by this seat. One of three parts of the one source file HeldRingWorld, set apart because its later definitions use its earlier theorems. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheListOfTheWorldOfHeldRingsItsTasksItsProtocolsAndItsIrreduciblyJointAlignments
import Theorems.Thm_APFSib_in_the_world_of_held_rings_what_can_follow_tells_each_reading_apart_and_does_not_tell_the_common_knock_and_a_word_costs_epsilon_for_each_reading_it_draws
import Definitions.Def_APFSib_TheWorldOfHeldRingsItsHoldsItsDrawingsAndItsBill

set_option autoImplicit false

namespace APFSib.HeldRingWorld

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

variable (eps : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

theorem tk_reads (g : ℕ) (o : Rd g) (x : St g) :
    (tk eps C hC g o).1 (APFB01.physicalClass (Ct eps C g) x) = readAgainst x.1 o := rfl

/-- **Every combination of sides of the listed outputs is held by some state** (B02). -/
theorem every_combination_is_held {g : ℕ} (v : Outs g) : readAgainst (place v) = v := by
  funext p
  exact (read_against_one_more_ring_the_common_knock_changes_nothing (place v)).2.2 rfl rfl p

theorem tk_injective (g : ℕ) : Function.Injective (tk eps C hC g) := by
  intro o o' h
  by_contra hne
  have := congrArg (fun t : Tk eps C hC g => t.1 (APFB01.physicalClass (Ct eps C g) (place (fun p => decide (p = o)), ∅))) h
  simp only [tk_reads, every_combination_is_held] at this
  simp [Ne.symm hne] at this

theorem tk_nm {g : ℕ} (t : Tk eps C hC g) : tk eps C hC g (nm eps C hC t) = t :=
  Subtype.ext (Classical.choose_spec t.2)

theorem nm_tk {g : ℕ} (o : Rd g) : nm eps C hC (tk eps C hC g o) = o := tk_injective eps C hC g (tk_nm eps C hC _)

theorem nm_injective {g : ℕ} : Function.Injective (nm eps C hC (g := g)) := fun t t' h => by
  rw [← tk_nm eps C hC t, ← tk_nm eps C hC t', h]

theorem kept_iff {g : ℕ} (p : Pr g) (o : Rd g) : recOf o ∈ kept g p ↔ o ∈ drawn p.val.2 := by
  show recOf o ∈ (↑(keptByFragments (Rec := Rec) keptFrag g p.val.2) : Set (ℕ × Bool)) ↔ _
  rw [kept_is_drawn, Finset.mem_coe, Finset.mem_image]
  exact ⟨fun ⟨q, hq, e⟩ => recOf_injective e ▸ hq, fun h => ⟨o, h, rfl⟩⟩

theorem draws_iff {g : ℕ} (p : Pr g) (t : Tk eps C hC g) :
    (∃ s : Set (Rec g), s ⊆ kept g p ∧ sufficient eps C hC g p s t ∧ uses eps C hC g p t s) ↔
      nm eps C hC t ∈ drawn p.val.2 := by
  rw [← kept_iff]
  constructor
  · rintro ⟨s, h, h', _⟩; exact h h'
  · intro h; exact ⟨{recOf (nm eps C hC t)}, by simpa using h, rfl, rfl⟩

end APFSib.HeldRingWorld
