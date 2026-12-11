/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOriented_where_every_record_of_a_family_reads_it_only_through_the_oriented_multiplicity_of_its_ways_the_ends_at_one_tally_and_one_number_hold_with_no_counts_and_no_reversal_premise
title: Where every record of a family reads it only through the oriented multiplicity of its ways, the ends at one
 tally and one number hold, with no counts one and two at a time and no reversal premise
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 07:04 Pacific: "Sib likes it. I wonder though if we
 could improve it so it takes out more calls?", of the proposed diff of 06:54 (oriented multiplicity into the
 basement). Rulings named: B01 read for records (call 7); 19 November 09:43 (what is counted where ways meet is
 the ways one and two at a time); 21 November 06:10 and the 16 November picture (a record is such a count; NOTE
 472); call 3 (record 109; record 139). Imported: row 517 (the sentence's definitions and test); row 415 (the
 family on the ring, its statement 4).
status: PROVED, on the named hypotheses of each statement. The sentence is not installed and is no input.
statement: in words.
 1. Two tallies have one number exactly when they have one oriented multiplicity.
 2. Where every record of a family reads it only through the oriented multiplicity of its ways, by B01 two
    families of one tally are one object (the end of row 415, statement 5, in that premise).
 3. From the same premise, K3's end at a place: two families of one number are one object.
 4. The premise is no stronger than what it replaces: where every record is a reading of a family's counts one
    and two ways at a time by one table, and the reverse of either way turns the table over (09:43, 06:10 with the
    picture, call 3), every record reads a family only through the oriented multiplicity of its ways.
note: What it shows. The ends at one tally and one number need of a family's records only that they read nothing
 beyond the oriented multiplicity of its ways. They need neither the form of a count (one and two at a time) nor
 the reversal premise. Statement 4 shows the premise follows from those rulings together, so it assumes no more
 than they do. What it does not show. That the premise follows from FOUNDATION_INPUTS. That it holds of a family
 that keeps records of its members (record 132; call 48 (c)): there it fails (Sib's record dichotomy). Anything
 about the quadratic form of 09:43 off the ends. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOriented_the_oriented_multiplicity_test_at_counts_the_sentence_is_the_reversal_premise_at_runs_it_gives_call_4_calling_and_crossing_fail_it_and_it_must_be_scoped
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false

namespace APFOriented.Records

open APFOriented
open APFOriented.Test
open APFSib.UnitWays
open APFOne.FamilyOnTheRing

theorem numT_r (s : Tally) : (numT s).r =
    s (true, false, false) + s (true, false, true) - s (true, true, false) - s (true, true, true) := by
  simp [numT, numU, APFMark.Inside.signZ, Fintype.sum_prod_type]; ring

theorem numT_x (s : Tally) : (numT s).x =
    s (true, false, false) - s (true, false, true) + s (true, true, false) - s (true, true, true) := by
  simp [numT, numU, APFMark.Inside.signZ, Fintype.sum_prod_type]; ring

theorem numT_y (s : Tally) : (numT s).y =
    s (false, false, false) + s (false, false, true) - s (false, true, false) - s (false, true, true) := by
  simp [numT, numU, APFMark.Inside.signZ, Fintype.sum_prod_type]; ring

theorem numT_z (s : Tally) : (numT s).z =
    s (false, false, false) - s (false, false, true) + s (false, true, false) - s (false, true, true) := by
  simp [numT, numU, APFMark.Inside.signZ, Fintype.sum_prod_type]; ring


/-- **1. Two tallies have one number exactly when they have one oriented multiplicity.** So the number of a
tally reads it only through its oriented multiplicity, and loses none of it. -/
theorem two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity (t t' : Tally) :
    numT t = numT t' ↔ omult oppU t = omult oppU t' := by
  constructor
  · intro h
    have hr := congrArg APFPaper6.TurnRule3.Num4.r h
    have hx := congrArg APFPaper6.TurnRule3.Num4.x h
    have hy := congrArg APFPaper6.TurnRule3.Num4.y h
    have hz := congrArg APFPaper6.TurnRule3.Num4.z h
    rw [numT_r, numT_r] at hr
    rw [numT_x, numT_x] at hx
    rw [numT_y, numT_y] at hy
    rw [numT_z, numT_z] at hz
    funext w
    obtain ⟨a, b, c⟩ := w
    cases a <;> cases b <;> cases c <;> simp only [omult, oppU, Bool.not_true, Bool.not_false] <;> omega
  · intro h
    have e : ∀ a b c : Bool, t (a, b, c) - t (a, !b, !c) = t' (a, b, c) - t' (a, !b, !c) :=
      fun a b c => congrFun h (a, b, c)
    have e1 := e true false false
    have e2 := e true false true
    have e3 := e false false false
    have e4 := e false false true
    simp only [Bool.not_true, Bool.not_false] at e1 e2 e3 e4
    apply APFPaper6.TurnRule3.Num4.ext
    · rw [numT_r, numT_r]; omega
    · rw [numT_x, numT_x]; omega
    · rw [numT_y, numT_y]; omega
    · rw [numT_z, numT_z]; omega

/-- **2. Where every record of a family reads it only through the oriented multiplicity of its ways, by B01 two
families of one tally are one object.** -/
theorem families_of_one_tally_are_one_where_records_read_only_oriented_multiplicity {O ι : Type*}
    (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', omult oppU (tallyOf fam) = omult oppU (tallyOf fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : Family) (h : tallyOf fam = tallyOf fam') : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam' (by rw [h])

/-- **3. K3's end at a place, from the same premise:** two families of one number are one object. Neither counts
one and two ways at a time nor the reversal premise is used. -/
theorem k3s_end_at_a_place_where_records_read_only_oriented_multiplicity {O ι : Type*}
    (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', omult oppU (tallyOf fam) = omult oppU (tallyOf fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : Family) (h : numT (tallyOf fam) = numT (tallyOf fam')) : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam'
    ((two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity _ _).1 h)

/-- **4. The premise is no stronger than what it replaces.** Where every record is a reading of a family's counts
one and two ways at a time by one table, and the reverse of either way turns the table over, every record reads
a family only through the oriented multiplicity of its ways. -/
theorem counts_by_tables_the_reverse_turns_over_read_a_family_only_through_oriented_multiplicity {O ι : Type*}
    (obj : Family → O) (ρ : ι → O → Bool)
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w v, P (oppU w) v = -P w v) ∧ (∀ w v, P v (oppU w) = -P v w) ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam)) :
    ∀ k fam fam', omult oppU (tallyOf fam) = omult oppU (tallyOf fam') → ρ k (obj fam) = ρ k (obj fam') := by
  intro k fam fam' hom
  obtain ⟨P, m, g, h1, h2, hg⟩ := hcounts k
  have hrev : Function.Involutive oppU := by
    rintro ⟨a, b, c⟩
    simp [oppU]
  set T := tallyOf fam
  set T' := tallyOf fam'
  have c1 := APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam
  have c1' := APFOne.TheFamilyOnTheRing.counts_one_and_two_ways_at_a_time_read_a_family_on_the_ring_only_through_its_tally P m fam'
  have first : ∀ n : Tally, ReadsOnlyOrientedMultiplicity oppU (countFirst P n) :=
    fun n => at_counts_the_sentence_is_the_reversal_premise oppU hrev P h1 n
  let Q : UWay → UWay → ℤ := fun w w' => P w' w
  have hQ : ∀ w w', Q (oppU w) w' = -Q w w' := fun w w' => by simp only [Q]; exact h2 w w'
  have second : ∀ n : Tally, ReadsOnlyOrientedMultiplicity oppU (countFirst Q n) :=
    fun n => at_counts_the_sentence_is_the_reversal_premise oppU hrev Q hQ n
  have swap : ∀ a b : Tally, countFirst P a b = countFirst Q b a := by
    intro a b
    simp only [countFirst, Q]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have one : countOne P m fam = countOne P m fam' := by
    rw [c1.1, c1'.1]
    exact first m T T' hom
  have two : countTwo P fam = countTwo P fam' := by
    rw [c1.2, c1'.2]
    have s1 : countFirst P T T = countFirst P T T' := first T T T' hom
    have s2 : countFirst P T T' = countFirst P T' T' := by
      rw [swap, swap]
      exact second T' T T' hom
    have := s1.trans s2
    simpa [countFirst] using this
  rw [hg, hg, one, two]

end APFOriented.Records
