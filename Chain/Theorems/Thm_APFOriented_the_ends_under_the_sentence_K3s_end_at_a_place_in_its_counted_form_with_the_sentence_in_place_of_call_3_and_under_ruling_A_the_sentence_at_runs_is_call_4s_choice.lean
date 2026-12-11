/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOriented_the_ends_under_the_sentence_K3s_end_at_a_place_in_its_counted_form_with_the_sentence_in_place_of_call_3_and_under_ruling_A_the_sentence_at_runs_is_call_4s_choice
title: The ends under the sentence: K3's end at a place in its counted form with the sentence in place of call 3, and
 under ruling A the sentence at runs is call 4's choice
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 06:46 Pacific: "Seems like maybe we should just add it",
 of the oriented-multiplicity sentence typed in row 517. A direction, not an install. Rulings named: call 3 (record
 109; record 139); call 4 (record 109); ruling A (now a basement sentence at revision 2026-12-08.1, installed on one
 computer's copy). Imported: row 517 (the test and its definitions); row 514 (K3's end at a place with call 3 said of
 the number, and its statement 3).
status: PROVED, on the named hypotheses of each statement. The sentence is not installed and is no input.
statement: in words.
 1. A way's reverse undoes itself.
 2. K3's end at a place in its counted form (row 514, statement 7): two families of one number are one object,
    with the sentence at counts, in each slot, in place of call 3 said of the number.
 3. Where the context is the same at every place (ruling A), every record reads a run only through the oriented
    multiplicity of its drawing exactly when every record reads a place only through its context or a run only
    through its oriented count (row 371's premise hkind, call 4). At runs, under ruling A, the sentence is call 4's
    choice, no more and no less.
note: With row 517, statement 7 (the grid's end with the sentence in place of call 4), this gives each end that
 calls 3 and 4 ground in its present form, with the sentence in their place. Statement 3 shows nothing is lost or
 added at the grid; row 517, statement 4 shows the same at counts. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOriented_the_oriented_multiplicity_test_at_counts_the_sentence_is_the_reversal_premise_at_runs_it_gives_call_4_calling_and_crossing_fail_it_and_it_must_be_scoped
import Theorems.Thm_APFPaper5_K3_call_2s_setting_is_a_theorem_of_the_number_the_other_way_on_a_ways_line_is_the_way_of_minus_its_number_so_K3s_end_at_a_place_holds_with_call_3_said_of_the_number

set_option autoImplicit false

namespace APFOriented.TheEnds

open APFOriented
open APFOriented.Test
open APFSib.UnitWays
open APFOne.FamilyOnTheRing

/-- **1. A way's reverse is its crossing on both outputs, and it undoes itself.** -/
theorem the_reverse_of_a_way_undoes_itself : Function.Involutive oppU := by
  rintro ⟨a, b, c⟩
  simp [oppU]

/-- **2. K3's end at a place in its counted form, with the sentence at counts in place of call 3.** Two families
of one number are one object, where every count reads a drawing of ways only through its oriented
multiplicity, in each slot. -/
theorem k3s_end_at_a_place_with_the_sentence_in_place_of_call_3 {O ι : Type*}
    (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ m', ReadsOnlyOrientedMultiplicity oppU (countFirst P m')) ∧
      (∀ m', ReadsOnlyOrientedMultiplicity oppU (countSecond P m')) ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' := by
  refine APFPaper5.K3.Call2SettingFromTheNumber.k3s_end_at_a_place_with_call_3_said_of_the_number obj ρ hB01
    (fun k => ?_) fam fam' h
  obtain ⟨P, m, g, h1, h2, hg⟩ := hcounts k
  refine ⟨P, m, g, fun w u v hu => ?_, fun w u v hu => ?_, hg⟩
  · rw [(APFPaper5.K3.Call2SettingFromTheNumber.a_way_has_minus_anothers_number_exactly_when_it_is_the_other_crossed
      w u).1 hu]
    exact call_3_first_slot_from_the_sentence_at_counts _ the_reverse_of_a_way_undoes_itself P h1 w v
  · rw [(APFPaper5.K3.Call2SettingFromTheNumber.a_way_has_minus_anothers_number_exactly_when_it_is_the_other_crossed
      w u).1 hu]
    exact call_3_second_slot_from_the_sentence_at_counts _ the_reverse_of_a_way_undoes_itself P h2 v w

/-- **3. Under ruling A, at runs the sentence is call 4's choice, no more and no less.** Where the context is the
same at every place, every record reads a run only through the oriented multiplicity of its drawing exactly when
every record reads a place only through its context or a run only through its oriented count. -/
theorem under_ruling_A_at_runs_the_sentence_is_call_4s_choice {P C ι : Type*} {d : ℕ}
    (reach : List (Fin d × Bool) → P) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool) (ctx : P → C) (hA : ∀ p q, ctx p = ctx q) :
    (∀ k, ∀ w w', omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
        ρ k (reach w) = ρ k (reach w')) ↔
      ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
        (∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) := by
  constructor
  · intro hOM k
    exact Or.inr (call_4_from_the_sentence_at_runs cnt h0 hs (fun w => ρ k (reach w)) (hOM k))
  · intro hk k w w' hw
    rcases hk k with ⟨l, hl⟩ | ⟨f, hf⟩
    · rw [hl, hl, hA (reach w) (reach w')]
    · rw [hf, hf]
      congr 1
      funext i
      rw [a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs w i,
        a_runs_oriented_count_is_the_oriented_multiplicity_of_its_drawing cnt h0 hs w' i, hw]

end APFOriented.TheEnds
