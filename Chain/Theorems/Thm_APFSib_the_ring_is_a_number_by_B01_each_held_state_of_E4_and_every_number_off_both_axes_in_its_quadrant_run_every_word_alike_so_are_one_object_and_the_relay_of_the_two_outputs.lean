/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_the_ring_is_a_number_by_B01_each_held_state_of_E4_and_every_number_off_both_axes_in_its_quadrant_run_every_word_alike_so_are_one_object_and_the_relay_of_the_two_outputs
title: The ring is a number, by B01: each held state of E4 and every number off both axes in its quadrant run every
 word alike, so are one object; and the relay of the two outputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 22:22 Pacific: "proceed", to "Shall I try the B01 move on E4's marks?"
status: PROVED (standard axioms).
statement: in words. Words are knocks and readings of the ring's two outputs (marks 3 and 7 of E4; for a number,
 whether each part is above nought).
 1. The ring's knock is E4's own: at held state c, E4 is at rest, and crossing the input runs it to held state c + 1.
 2. The held numbers are (1 + i) times the powers of i: heldNumber c is the knock done c + 1 times to (1, 1).
 3. Off both axes, the knock turns a number's two outputs a quarter: the first output reads what the second did not,
    and the second reads what the first did. The ring turns its two outputs the same way at every knock.
 4. So a held state of the ring and a number off both axes whose two outputs read alike stay so after a knock.
 5. So they run every word alike: one profile.
 6. So by B01 they are one object.
 7. Each held state c is one object with its held number, (1 + i) i^(c + 1).
 8. Every number's two outputs read as exactly one held state's do; so every number off both axes is one object
    with a held state: the one whose outputs read its signs.
 9. The four held states have four different profiles.
 10. The knock is i on the objects: if a held state and a number are one object, the next held state and i times the
     number are one object.
 11. The relay of the two outputs: for a number (x, y), the relay of the pair whose parts are x and y is
     (x + i y, x − i y), the number and its conjugate. So the relay reads the ring's two outputs with the knock
     between them, one way round and the other; for held state c, it gives its held number and that number's
     conjugate.
note: What it shows. "The relay is the ring's two outputs read with the knock between them" (NOTE builder pass 753,
 MSG builder 443 and 444) needed a dictionary from E4's marks to numbers, which was a reading. Here it is B01's
 verdict: nothing the ring does under knocks, and nothing its two outputs read, tells a held state from a number off
 both axes in its quadrant. So by B01 the held state is that number, as an object; the knock is i (statement 10);
 and the relay of its two outputs is the number and its conjugate (statement 11). B01 is one of the nine. What is
 not shown. (a) Which number of the quadrant: B01 sees the quadrant only, so 2 + 2i and 1 + 2i are the same object
 as 1 + i. That (1 + i) i^(c + 1) is the one held is the fewest (record 198's least), as for the grid's factor.
 (b) That a way's two parts are the ring's two outputs (call 1, counted under call 8 in BASIS 58); statement 11 reads
 the relay on them once they are. (c) The ring between held states (the run of a knock); only held states are
 compared. (d) Any map from E4's eight marks to the eight body diagonals. (e) The words here read only the ring's two
 outputs, its interface. A word that read an inner mark (0, 1, 2, 4, 5 or 6) would have no reading on a number to
 match, so the identification is of the ring as the world reads it through its outputs. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRingAndTheNumbersSideBySideAKnockAndTheTwoOutputsReadingsTheWordsThatRunFromEachAndTheNumberEachHeldStateIsReadAs
import Theorems.Thm_APFSib_with_records_201_and_205_read_at_every_rest_E4_is_the_one_drawing_of_the_narrower_class_with_the_fewest_connections_the_search_typed
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APF_B01_DeclaredInput

set_option autoImplicit false

namespace APFSib.RingAsNumber

open APFSib.EightMarks APFSib.FifthRest

/-- **1.** The ring's knock is E4's own. -/
theorem the_rings_knock_is_E4s_own (c : Fin 4) :
    step e4Net (inputAt c) (e4HeldStates c) = e4HeldStates c ∧
      ∃ T, run e4Net (inputAt (c + 1)) (e4HeldStates c) T = e4HeldStates (ringKnock c) :=
  ⟨e4_meets_the_narrower_class.1.1 c, e4_meets_the_narrower_class.1.2.1 c⟩

/-- **2.** The held numbers are (1 + i) times the powers of i. -/
theorem the_held_numbers_are_one_plus_i_times_powers_of_i (c : Fin 4) :
    heldNumber c = numKnock^[c.val + 1] (1, 1) := by
  fin_cases c <;> rfl

/-- **3a.** Off both axes, the knock keeps a number off both axes and turns its two outputs a quarter. -/
theorem off_both_axes_the_knock_turns_the_outputs_a_quarter (z : ℤ × ℤ) (hz : z.1 ≠ 0 ∧ z.2 ≠ 0) :
    ((numKnock z).1 ≠ 0 ∧ (numKnock z).2 ≠ 0) ∧ numP (numKnock z) = !numQ z ∧ numQ (numKnock z) = numP z := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨⟨by simp [numKnock, h2], by simp [numKnock, h1]⟩, ?_, rfl⟩
  simp only [numP, numQ, numKnock]
  by_cases h : 0 < z.2
  · simp [h, h.le]
  · have : z.2 < 0 := lt_of_le_of_ne (not_lt.1 h) h2
    simp [h, this]

/-- **3b.** The ring turns its two outputs the same way at every knock. -/
theorem the_ring_turns_its_outputs_a_quarter (c : Fin 4) :
    ringP (ringKnock c) = !ringQ c ∧ ringQ (ringKnock c) = ringP c := by
  fin_cases c <;> decide

/-- A held state and a number read alike, the number off both axes. -/
theorem read_alike_stays_so_after_a_knock (c : Fin 4) (z : ℤ × ℤ)
    (h : (z.1 ≠ 0 ∧ z.2 ≠ 0) ∧ numP z = ringP c ∧ numQ z = ringQ c) :
    ((numKnock z).1 ≠ 0 ∧ (numKnock z).2 ≠ 0) ∧ numP (numKnock z) = ringP (ringKnock c) ∧
      numQ (numKnock z) = ringQ (ringKnock c) := by
  obtain ⟨hz, hp, hq⟩ := h
  obtain ⟨hz', hp', hq'⟩ := off_both_axes_the_knock_turns_the_outputs_a_quarter z hz
  obtain ⟨rp, rq⟩ := the_ring_turns_its_outputs_a_quarter c
  exact ⟨hz', by rw [hp', rp, hq], by rw [hq', rq, hp]⟩

/-- **5.** So they run every word alike. -/
theorem read_alike_run_every_word_alike :
    ∀ (w : List Letter) (c : Fin 4) (z : ℤ × ℤ),
      ((z.1 ≠ 0 ∧ z.2 ≠ 0) ∧ numP z = ringP c ∧ numQ z = ringQ c) →
        (profile (.inl c) w ↔ profile (.inr z) w)
  | [], _, _, _ => Iff.rfl
  | Letter.knock :: w, c, z, h => by
    show RunsFrom sideKnock sideP sideQ (.inl (ringKnock c)) w ↔
      RunsFrom sideKnock sideP sideQ (.inr (numKnock z)) w
    exact read_alike_run_every_word_alike w (ringKnock c) (numKnock z) (read_alike_stays_so_after_a_knock c z h)
  | Letter.readP v :: w, c, z, h => by
    show (ringP c = v ∧ RunsFrom sideKnock sideP sideQ (.inl c) w) ↔
      (numP z = v ∧ RunsFrom sideKnock sideP sideQ (.inr z) w)
    rw [h.2.1]
    exact and_congr Iff.rfl (read_alike_run_every_word_alike w c z h)
  | Letter.readQ v :: w, c, z, h => by
    show (ringQ c = v ∧ RunsFrom sideKnock sideP sideQ (.inl c) w) ↔
      (numQ z = v ∧ RunsFrom sideKnock sideP sideQ (.inr z) w)
    rw [h.2.2]
    exact and_congr Iff.rfl (read_alike_run_every_word_alike w c z h)

/-- **5.** One profile. -/
theorem read_alike_have_one_profile (c : Fin 4) (z : ℤ × ℤ)
    (h : (z.1 ≠ 0 ∧ z.2 ≠ 0) ∧ numP z = ringP c ∧ numQ z = ringQ c) :
    profile (.inl c) = profile (.inr z) := by
  funext w
  exact propext (read_alike_run_every_word_alike w c z h)

/-- **6.** So by B01 they are one object. -/
theorem read_alike_are_one_object (c : Fin 4) (z : ℤ × ℤ)
    (h : (z.1 ≠ 0 ∧ z.2 ≠ 0) ∧ numP z = ringP c ∧ numQ z = ringQ c) :
    APFB01.physicalClass profile (.inl c) = APFB01.physicalClass profile (.inr z) :=
  Quot.sound (read_alike_have_one_profile c z h)

/-- **7.** Each held state is one object with its held number. -/
theorem each_held_state_is_one_object_with_its_held_number (c : Fin 4) :
    APFB01.physicalClass profile (.inl c) = APFB01.physicalClass profile (.inr (heldNumber c)) :=
  read_alike_are_one_object c (heldNumber c) (by fin_cases c <;> decide)

/-- **8.** Every number's two outputs read as exactly one held state's do. -/
theorem every_numbers_outputs_read_as_exactly_one_held_states (z : ℤ × ℤ) :
    ∃! c : Fin 4, numP z = ringP c ∧ numQ z = ringQ c := by
  have key : ∀ c d : Fin 4, ringP d = ringP c → ringQ d = ringQ c → c = d := by decide
  have ex : ∀ a b : Bool, ∃ c : Fin 4, a = ringP c ∧ b = ringQ c := by decide
  obtain ⟨c, hc⟩ := ex (numP z) (numQ z)
  exact ⟨c, hc, fun d hd => (key c d (hd.1.symm.trans hc.1) (hd.2.symm.trans hc.2)).symm⟩

/-- **8.** And so it is one object with that held state. -/
theorem every_number_off_both_axes_is_one_object_with_a_held_state (z : ℤ × ℤ) (hz : z.1 ≠ 0 ∧ z.2 ≠ 0) :
    ∃ c : Fin 4, APFB01.physicalClass profile (.inl c) = APFB01.physicalClass profile (.inr z) := by
  obtain ⟨c, hc, -⟩ := every_numbers_outputs_read_as_exactly_one_held_states z
  exact ⟨c, read_alike_are_one_object c z ⟨hz, hc⟩⟩

/-- **9.** The four held states have four different profiles. -/
theorem the_four_held_states_have_four_profiles (c d : Fin 4) (hcd : c ≠ d) :
    profile (.inl c) ≠ profile (.inl d) := by
  intro h
  have hp := congrFun h [Letter.readP (ringP c), Letter.readQ (ringQ c)]
  have : ringP d = ringP c ∧ ringQ d = ringQ c := by
    have := hp.mp ⟨rfl, rfl, trivial⟩
    exact ⟨this.1, this.2.1⟩
  have key : ∀ c d : Fin 4, ringP d = ringP c → ringQ d = ringQ c → c = d := by decide
  exact hcd (key c d this.1 this.2)

/-- **10.** The knock is i on the objects. -/
theorem the_knock_is_i_on_the_objects (c : Fin 4) (z : ℤ × ℤ)
    (h : (z.1 ≠ 0 ∧ z.2 ≠ 0) ∧ numP z = ringP c ∧ numQ z = ringQ c) :
    APFB01.physicalClass profile (.inl (c + 1)) = APFB01.physicalClass profile (.inr (-z.2, z.1)) :=
  read_alike_are_one_object (c + 1) (numKnock z) (read_alike_stays_so_after_a_knock c z h)

/-- **11.** The relay of the two outputs: the number and its conjugate. -/
theorem the_relay_of_the_two_outputs_is_the_number_and_its_conjugate (z : ℤ × ℤ) :
    APFPaper6.MarkWorld.relay ⟨z.1, 0, z.2, 0⟩ = ⟨z.1, z.2, z.1, -z.2⟩ := by
  simp [APFPaper6.MarkWorld.relay]

/-- **11.** For held state c: its held number and that number's conjugate. -/
theorem the_relay_of_a_held_states_two_outputs (c : Fin 4) :
    APFPaper6.MarkWorld.relay ⟨(heldNumber c).1, 0, (heldNumber c).2, 0⟩ =
      ⟨(heldNumber c).1, (heldNumber c).2, (heldNumber c).1, -(heldNumber c).2⟩ :=
  the_relay_of_the_two_outputs_is_the_number_and_its_conjugate (heldNumber c)

end APFSib.RingAsNumber
