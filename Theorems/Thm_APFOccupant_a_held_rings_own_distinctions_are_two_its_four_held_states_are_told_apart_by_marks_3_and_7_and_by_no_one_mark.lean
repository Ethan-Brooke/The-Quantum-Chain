/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark
title: A held ring's own distinctions are two: its four held states are told apart by marks 3 and 7, and by no one mark
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 6 (2b20327c…2f5d), carried into the master tree with credit: her theorems,
 line for line, with her definitions moved to row 526. The author to the builder, 2026-12-09 10:28 Pacific: "I rule
 yes on all three" (record 140): call 8 restated, "A context is held rings, each read as the number of what tells its
 held states apart", under which call 1 leaves. Call 1 (record 109): a place's own distinctions are its two outputs.
 The basement (2026-12-08.1): every ring at a place is held. Row 420: the labelling of a ring's marks is unseen by the
 ends on held rings. Imported: the four held states (row 526).
status: PROVED, by finite check over the 512 states of a side and a ring of eight marks.
statement: in words.
 1. A side and ring is held at exactly four states: two on each side.
 2. Two held states with one mark 3 and one mark 7 are one state.
 3. Every pair of values of marks 3 and 7 is met by some held state. So the held states and the pairs of the two
    outputs are one to one.
 4. No one mark tells the four held states apart.
 5. A held state's side is read off its two outputs: the side is true exactly when the two outputs agree.
 6. Up to crossing, marks 3 and 7 are the pair: on held states mark 2 is mark 3 crossed and mark 6 is mark 7
    crossed. (By finite evaluation, not typed here: a pair of marks tells the four apart exactly when it takes one
    mark from {2, 3} and one from {6, 7}.)
note: What it shows. On a held ring, which the basement says every ring at a place is, what tells its states apart is
 exactly two distinctions, no fewer, read as marks 3 and 7 up to crossing; and the side is not a third, being read off
 the two. So call 1's content, that a place's own distinctions are its two outputs, is a theorem of the modulator,
 under call 8 as restated (record 140): a ring is read by what tells its held states apart. Which two marks are named
 is a labelling, and row 420 shows the ends do not see it. What it does not show. That a context is rings, or that rings are read so: those are call 8 as restated. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheFourHeldStatesOfASideAndRingAndTwoBooleanTestsForTheFiniteCheckThatFindsThem
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFOccupant.HeldRing

open LawsOfForm APFPaper5.K1.SideAndRing

theorem ring_eq (r : Fin 8 → Bool) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := by
  funext i; fin_cases i <;> rfl

theorem all8_iff (f g : Fin 8 → Bool) : all8 f g = true ↔ f = g := by
  constructor
  · intro h
    simp only [all8, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    funext i; fin_cases i <;> assumption
  · rintro rfl; simp [all8]

theorem same_iff (z z' : St) : same z z' = true ↔ z = z' := by
  obtain ⟨s, r⟩ := z; obtain ⟨s', r'⟩ := z'
  simp only [same, Bool.and_eq_true, beq_iff_eq, all8_iff, Prod.mk.injEq]

/-- **1. Held at exactly these four states.** -/
theorem held_iff (z : St) : held z ↔ z = H1 ∨ z = H2 ∨ z = H3 ∨ z = H4 := by
  have key : ∀ s b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      all8 (eightStep s ![b0, b1, b2, b3, b4, b5, b6, b7]) ![b0, b1, b2, b3, b4, b5, b6, b7] =
        (same (s, ![b0, b1, b2, b3, b4, b5, b6, b7]) H1 || same (s, ![b0, b1, b2, b3, b4, b5, b6, b7]) H2 ||
          same (s, ![b0, b1, b2, b3, b4, b5, b6, b7]) H3 || same (s, ![b0, b1, b2, b3, b4, b5, b6, b7]) H4) := by
    intro s b0 b1 b2 b3 b4 b5 b6 b7
    cases s <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl
  obtain ⟨s, r⟩ := z
  have k := key s (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)
  rw [← ring_eq r] at k
  unfold held
  rw [← all8_iff, ← same_iff, ← same_iff, ← same_iff, ← same_iff]
  simp only at k ⊢
  rw [k]
  simp only [Bool.or_eq_true, or_assoc]

theorem forall_held (P : St → Prop) : (∀ z, held z → P z) ↔ P H1 ∧ P H2 ∧ P H3 ∧ P H4 := by
  constructor
  · intro h
    exact ⟨h _ ((held_iff _).2 (Or.inl rfl)), h _ ((held_iff _).2 (Or.inr (Or.inl rfl))),
      h _ ((held_iff _).2 (Or.inr (Or.inr (Or.inl rfl)))), h _ ((held_iff _).2 (Or.inr (Or.inr (Or.inr rfl))))⟩
  · rintro ⟨h1, h2, h3, h4⟩ z hz
    rcases (held_iff z).1 hz with rfl | rfl | rfl | rfl <;> assumption

theorem ne_of_same_false (z z' : St) (h : same z z' = false) : z ≠ z' := by
  intro e; rw [← same_iff, h] at e; exact Bool.false_ne_true e

/-- **2. Marks 3 and 7 tell held states apart.** -/
theorem marks_3_and_7_tell_held_states_apart :
    ∀ z z' : St, held z → held z' → z.2 3 = z'.2 3 → z.2 7 = z'.2 7 → z = z' := by
  intro z z' hz hz'
  rcases (held_iff z).1 hz with rfl | rfl | rfl | rfl <;>
    rcases (held_iff z').1 hz' with rfl | rfl | rfl | rfl <;> intro h3 h7 <;>
      first | rfl | exact absurd h3 (by decide) | exact absurd h7 (by decide)

/-- **3. Every pair of values of marks 3 and 7 is met.** -/
theorem every_pair_of_outputs_is_met : ∀ a b : Bool, ∃ z : St, held z ∧ z.2 3 = a ∧ z.2 7 = b := by
  have h : ∀ z, z = H1 ∨ z = H2 ∨ z = H3 ∨ z = H4 → held z := fun z hz => (held_iff z).2 hz
  intro a b
  cases a <;> cases b
  · exact ⟨H3, h _ (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl⟩
  · exact ⟨H2, h _ (Or.inr (Or.inl rfl)), rfl, rfl⟩
  · exact ⟨H1, h _ (Or.inl rfl), rfl, rfl⟩
  · exact ⟨H4, h _ (Or.inr (Or.inr (Or.inr rfl))), rfl, rfl⟩

theorem d12 : same H1 H2 = false := by decide
theorem d13 : same H1 H3 = false := by decide
theorem d14 : same H1 H4 = false := by decide
theorem d23 : same H2 H3 = false := by decide
theorem d24 : same H2 H4 = false := by decide
theorem d34 : same H3 H4 = false := by decide

theorem anyAgree_all : ∀ i : Fin 8, anyAgree i = true := by decide

/-- **4. No one mark tells the held states apart.** -/
theorem no_one_mark_tells_them_apart :
    ∀ i : Fin 8, ∃ z z' : St, held z ∧ held z' ∧ z ≠ z' ∧ z.2 i = z'.2 i := by
  have h : ∀ z, z = H1 ∨ z = H2 ∨ z = H3 ∨ z = H4 → held z := fun z hz => (held_iff z).2 hz
  have m1 := h H1 (Or.inl rfl)
  have m2 := h H2 (Or.inr (Or.inl rfl))
  have m3 := h H3 (Or.inr (Or.inr (Or.inl rfl)))
  have m4 := h H4 (Or.inr (Or.inr (Or.inr rfl)))
  intro i
  have a := anyAgree_all i
  simp only [anyAgree, Bool.or_eq_true, beq_iff_eq] at a
  rcases a with ((((e | e) | e) | e) | e) | e
  · exact ⟨H1, H2, m1, m2, ne_of_same_false _ _ d12, e⟩
  · exact ⟨H1, H3, m1, m3, ne_of_same_false _ _ d13, e⟩
  · exact ⟨H1, H4, m1, m4, ne_of_same_false _ _ d14, e⟩
  · exact ⟨H2, H3, m2, m3, ne_of_same_false _ _ d23, e⟩
  · exact ⟨H2, H4, m2, m4, ne_of_same_false _ _ d24, e⟩
  · exact ⟨H3, H4, m3, m4, ne_of_same_false _ _ d34, e⟩

/-- **5. The side is read off the two outputs.** -/
theorem the_side_is_read_off_the_two_outputs : ∀ z : St, held z → z.1 = decide (z.2 3 = z.2 7) := by
  rw [forall_held]; exact ⟨by decide, by decide, by decide, by decide⟩

/-- **6. Up to crossing, marks 3 and 7 are the pair:** on held states mark 2 is mark 3 crossed and mark 6 is mark 7
crossed. -/
theorem up_to_crossing_marks_2_and_6_are_3_and_7 : ∀ z : St, held z → z.2 2 = !z.2 3 ∧ z.2 6 = !z.2 7 := by
  rw [forall_held]; exact ⟨by decide, by decide, by decide, by decide⟩

end APFOccupant.HeldRing
