/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_keeping_K1s_table_gives_the_real_part_of_K1s_score_and_one_number_and_a_map_rearranging_the_outputs_keeps_one_number_on_families_with_no_table
title: Keeping K1's table gives the real part of K1's score, and one number; and a map that rearranges the
 outputs keeps one number on families with no table
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 20:54 ("Yes, we are going to need that let's derive it now"), to Sib's
 question of 20:47 whether to type the step from "keeps K1's table" to "keeps the score" (ground (b) of Sib 430).
 A direction, not a ruling. Rulings used as the shape of a hold, by the records on file: 15 November 13:23 HST
 ("yes, hold keeps table", typed KeepsTable); 16 November 16:41 HST ("Yes it is": a hold rearranges the listed
 distinctions by a permutation, typed IsHold with RearrangesFamily). Used: the master's IsHold, RearrangesFamily,
 KeepsTable (Def_APFPaper5_K2_Hold, Def_APFPaper5_K2_HoldScore), tableForm and atomTable (Def_APFPaper5_K1_MarkTable),
 row 917's recordForm and its statement 7, row 528's numN_parts, numN_add, numN_zero, tallyN_cons, one number iff
 one oriented multiplicity, the held ring's knock (APFOne, a held ring knocked turns its outputs a quarter); this
 packet's outRead and numCoord, and the fourth packet's statements 1 to 3.
status: PROVED (standard axioms at most). No definitions.
statement: in words. An output is a ring and one of its marks 3 and 7; outRead is what it reads of a context, and
 numCoord the whole coordinate it reads of a number. A map h of contexts rearranges a family's outputs when, on
 every member, each output reads after h what an output sigma of it read before, turned over or not (the typed
 hold's first clause said of the members). The score is tallyHerm.
 1. One context's coordinate at an output is the sign of what the output reads of it.
 2. A family's coordinate at an output is the sum of its members' signs there.
 3. A map that rearranges the members' outputs moves the family's coordinates the same way, with the signs.
 4. Two numbers are one exactly when every output reads them alike.
 5. So such a map sends families of one number to families of one number, and of one oriented multiplicity to
    one oriented multiplicity. No table is used.
 6. Where the map keeps a table with the sign of what it turns over (an entry on two outputs is the entry on the
    two they are rearranged from, times the two turn-overs' signs), it keeps the table's form on every two
    families. With no turn-over that is KeepsTable as typed.
 7. The table c on the diagonal and nought off it is kept with signs by every rearrangement, with any turn-overs.
 8. So where K1's table on records is c on the diagonal and nought off it, c not nought, a map that rearranges the
    outputs keeps the real part of the score of every two families (row 917's statement 7).
 9. A step on tallies that keeps the real part of the score keeps one number: the real part alone is enough.
 10. A hold as typed (IsHold, read on the outputs, done to each member) keeps one number, and at that table the
    real part of the score.
 11. Control: KeepsTable as typed, without the signs of what is turned over, does not keep the form. On one
    ring's two outputs, against the table that is one everywhere, turning mark 7 over keeps the table as typed and
    takes the form of a coordinate with itself from four to nought.
 12. The occupant's common knock on a family of held rings rearranges its members' outputs: mark 3 reads mark 7
    turned over, and mark 7 reads mark 3.
 13. So families of held rings of one number, knocked member by member, are of one number, by 5 with 12.
note: What it shows. Ground (b) of Sib 430, typed: keeping K1's table, with the signs of what is turned over,
 keeps K1's form; at the table c on the diagonal, which every rearrangement keeps, that is keeping the real part of
 the score; and the real part is all one number needs (9). So the fourth packet's premise can be weakened to the
 real part. More: the rearrangement alone keeps one number (5), so for D-OM the table clause of a hold is idle and
 the first clause does the work. The hypothesis is met by the occupant's own knock on held rings (12, 13), so it is
 not empty. Not shown: the imaginary part of the score (that needs the map to go with the knock); that K1's table
 on the occupant's records is c on the diagonal (row 917's statement 9 says when); that every step of a family that
 keeps no record of its members is done member by member by a map that rearranges the outputs. That last is the
 open step, the converse of record 179's clause 3 read with clause 1. Statement 11 is pass 376's question of the
 signs, which at the table c on the diagonal does not arise. No count change is claimed. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatAnOutputReadsOfAContextAndTheWholeCoordinateAnOutputReadsOfANumberOnTheRings
import Definitions.Def_APFPaper5_K2_Hold
import Theorems.Thm_APFSib_K1_on_records_of_tallies_K1s_table_on_records_with_the_occupants_knock_gives_the_hermitian_product_of_tallies_numbers_without_the_raw_forms_matrices
import Theorems.Thm_APFSib_a_step_keeping_K1s_score_keeps_one_number_so_steps_keeping_it_with_records_reading_only_oriented_multiplicity_give_one_profile_for_one_oriented_multiplicity_with_no_call_7

set_option autoImplicit false

namespace APFSib.MobiusOccupant.HoldsOnFamilies

open APFOccupant.AnyRings APFMark.Inside APFPaper5.K1 APFPaper5.K2 APFSib.K1OnRecords APFSib.K1OnRecordsOfTallies
open APFPaper5.K1.SideAndRing
open APFSib.MobiusOccupant.ScoreKeepsNumbers

variable {n : ℕ}

/-- The coordinate of a sum is the sum of the coordinates. -/
theorem numCoord_add (z z' : Fin n → GaussianInt) (o : Fin n × Bool) :
    numCoord (z + z') o = numCoord z o + numCoord z' o := by
  unfold numCoord; split_ifs <;> simp

/-- A sign times itself is one. -/
theorem signZ_mul_self (b : Bool) : signZ b * signZ b = 1 := by cases b <;> simp [signZ]

/-- The sign of a read turned over or not is the sign of the turn-over times the sign of the read. -/
theorem signZ_xor (a b : Bool) : signZ (xor a b) = signZ a * signZ b := by cases a <;> cases b <;> simp [signZ]

/-- 1. One context's number, read at an output, is the sign of what that output reads of it. -/
theorem a_contexts_coordinate_at_an_output_is_the_sign_of_its_read (c : CtxN n) (o : Fin n × Bool) :
    numCoord (numN (waysN c)) o = signZ (outRead o c) := by
  obtain ⟨p1, p2⟩ := numN_parts (waysN c) o.1
  obtain ⟨k, b⟩ := o
  cases b <;> cases h3 : (c k).2 3 <;> cases h7 : (c k).2 7 <;>
    simp_all [numCoord, outRead, waysN, signZ]

/-- 2. A family's coordinate at an output is the sum of its members' signs there. -/
theorem a_familys_coordinate_is_the_sum_of_its_members_signs (F : FamilyN n) (o : Fin n × Bool) :
    numCoord (numN (tallyN F)) o = (F.map fun c => signZ (outRead o c)).sum := by
  induction F with
  | nil => simp [tallyN, numN_zero, numCoord]
  | cons c F ih =>
    rw [tallyN_cons, numN_add, numCoord_add, ih, a_contexts_coordinate_at_an_output_is_the_sign_of_its_read,
      List.map_cons, List.sum_cons]

/-- 3. A map of contexts that rearranges the outputs of a family's members by a permutation, turning some over
(the typed hold's first clause, `RearrangesFamily`, said of the members), moves the family's coordinates the same
way: at each output the family moved reads the coordinate the family read at the output it is rearranged from,
turned over with the output. -/
theorem a_map_that_rearranges_the_outputs_moves_a_familys_coordinates (h : CtxN n → CtxN n)
    (σ : Equiv.Perm (Fin n × Bool)) (flip : Fin n × Bool → Bool) (F : FamilyN n)
    (hR : (∀ c ∈ F, ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c))) (o : Fin n × Bool) :
    numCoord (numN (tallyN (F.map h))) o = signZ (flip o) * numCoord (numN (tallyN F)) (σ o) := by
  rw [a_familys_coordinate_is_the_sum_of_its_members_signs, a_familys_coordinate_is_the_sum_of_its_members_signs,
    List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp_apply]
  rw [hR c hc o, signZ_xor]

/-- The typed rearrangement, said of every context, holds of every member of every family. -/
theorem the_typed_rearrangement_holds_of_every_member (h : CtxN n → CtxN n) (σ : Equiv.Perm (Fin n × Bool))
    (flip : Fin n × Bool → Bool) (hR : RearrangesFamily outRead id h (σ : Fin n × Bool → Fin n × Bool) flip)
    (F : FamilyN n) : (∀ c ∈ F, ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c)) :=
  fun c _ o => by simpa using hR o c

/-- 4. Two numbers are one exactly when every output reads one coordinate of them. -/
theorem numbers_are_one_exactly_when_every_output_reads_them_alike (z z' : Fin n → GaussianInt) :
    z = z' ↔ ∀ o, numCoord z o = numCoord z' o := by
  constructor
  · rintro rfl o; rfl
  · intro h; funext k
    exact Zsqrtd.ext (h (k, false)) (h (k, true))

/-- 5. **A map that rearranges the outputs keeps one number, with no table.** Acting on each member, it sends
families of one number to families of one number, and so families of one oriented multiplicity to families of
one oriented multiplicity. -/
theorem a_map_that_rearranges_the_outputs_sends_families_of_one_number_to_families_of_one_number
    (h : CtxN n → CtxN n) (σ : Equiv.Perm (Fin n × Bool)) (flip : Fin n × Bool → Bool) (F F' : FamilyN n)
    (hRF : (∀ c ∈ F, ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c)))
    (hRF' : (∀ c ∈ F', ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c))) :
    (numN (tallyN F) = numN (tallyN F') → numN (tallyN (F.map h)) = numN (tallyN (F'.map h))) ∧
      (APFOriented.omult oppN (tallyN F) = APFOriented.omult oppN (tallyN F') →
        APFOriented.omult oppN (tallyN (F.map h)) = APFOriented.omult oppN (tallyN (F'.map h))) := by
  have key : numN (tallyN F) = numN (tallyN F') → numN (tallyN (F.map h)) = numN (tallyN (F'.map h)) := by
    intro hF
    rw [numbers_are_one_exactly_when_every_output_reads_them_alike] at hF ⊢
    intro o
    rw [a_map_that_rearranges_the_outputs_moves_a_familys_coordinates h σ flip F hRF,
      a_map_that_rearranges_the_outputs_moves_a_familys_coordinates h σ flip F' hRF', hF]
  refine ⟨key, fun hO => ?_⟩
  rw [← one_number_exactly_when_one_oriented_multiplicity] at hO ⊢
  exact key hO

/-- A table's form is kept by a rearrangement with signs that keeps the table with those signs. -/
theorem the_tables_form_is_kept_by_a_signed_rearrangement_that_keeps_it {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (s : ι → ℝ) (G : ι → ι → ℝ) (hG : ∀ a b, G (σ a) (σ b) = s a * s b * G a b)
    (X Y : ι → ℝ) :
    tableForm G (fun o => s o * X (σ o)) (fun o => s o * Y (σ o)) = tableForm G X Y := by
  unfold tableForm
  have step : ∀ i j, s i * X (σ i) * G i j * (s j * Y (σ j)) = X (σ i) * G (σ i) (σ j) * Y (σ j) := by
    intro i j; rw [hG]; ring
  simp only [step]
  calc ∑ i, ∑ j, X (σ i) * G (σ i) (σ j) * Y (σ j) = ∑ i, ∑ j, X (σ i) * G (σ i) j * Y j :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => X (σ i) * G (σ i) j * Y j)
    _ = ∑ i, ∑ j, X i * G i j * Y j := Equiv.sum_comp σ (fun i => ∑ j, X i * G i j * Y j)

/-- 6. **Keeping K1's table, with the sign of what is turned over, keeps K1's form.** Where the table's entry on
two outputs is the entry on the two they are rearranged from, turned over with each turn-over, the map keeps the
table's form on every two families' coordinates. With no turn-over this is the typed `KeepsTable`. -/
theorem where_it_keeps_the_table_with_signs_it_keeps_the_tables_form (h : CtxN n → CtxN n)
    (σ : Equiv.Perm (Fin n × Bool)) (flip : Fin n × Bool → Bool)
    (G : Fin n × Bool → Fin n × Bool → ℝ)
    (hG : ∀ a b, G (σ a) (σ b) = (signZ (flip a) : ℝ) * (signZ (flip b) : ℝ) * G a b) (F F' : FamilyN n)
    (hRF : (∀ c ∈ F, ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c)))
    (hRF' : (∀ c ∈ F', ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c))) :
    tableForm G (fun o => (numCoord (numN (tallyN (F.map h))) o : ℝ))
        (fun o => (numCoord (numN (tallyN (F'.map h))) o : ℝ)) =
      tableForm G (fun o => (numCoord (numN (tallyN F)) o : ℝ)) (fun o => (numCoord (numN (tallyN F')) o : ℝ)) := by
  have hx : ∀ G' : FamilyN n, (∀ c ∈ G', ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c)) →
      (fun o => (numCoord (numN (tallyN (G'.map h))) o : ℝ)) =
      fun o => (signZ (flip o) : ℝ) * (fun o => (numCoord (numN (tallyN G')) o : ℝ)) (σ o) := fun G' hG' =>
    funext fun o => by
      simp only [a_map_that_rearranges_the_outputs_moves_a_familys_coordinates h σ flip G' hG', Int.cast_mul]
  rw [hx F hRF, hx F' hRF']
  exact the_tables_form_is_kept_by_a_signed_rearrangement_that_keeps_it σ (fun a => (signZ (flip a) : ℝ)) G hG
    (fun o => (numCoord (numN (tallyN F)) o : ℝ)) (fun o => (numCoord (numN (tallyN F')) o : ℝ))

/-- 7. The table that is `c` on the diagonal and nought off it is kept, with signs, by every rearrangement of
the outputs, with any turn-overs. -/
theorem the_table_c_on_the_diagonal_is_kept_with_signs_by_every_rearrangement (c : ℝ)
    (σ : Equiv.Perm (Fin n × Bool)) (flip : Fin n × Bool → Bool) (a b : Fin n × Bool) :
    (if σ a = σ b then c else 0) = (signZ (flip a) : ℝ) * (signZ (flip b) : ℝ) * (if a = b then c else 0) := by
  by_cases hab : a = b
  · subst hab
    have hs : (signZ (flip a) : ℝ) * (signZ (flip a) : ℝ) = 1 := by exact_mod_cast signZ_mul_self (flip a)
    simp [hs]
  · rw [if_neg (fun e => hab (σ.injective e)), if_neg hab, mul_zero]

/-- The coordinates the outputs read of a tally's complex number are its whole coordinates. -/
theorem outCoord_tallyNum_eq (t : WayN n → ℤ) :
    outCoord (tallyNum t) = fun o => (numCoord (numN t) o : ℝ) := by
  funext o
  obtain ⟨k, b⟩ := o
  cases b
  · show (tallyNum t k).re = ((numN t k).re : ℝ)
    exact (GaussianInt.intCast_re _).symm
  · show (tallyNum t k).im = ((numN t k).im : ℝ)
    exact (GaussianInt.intCast_im _).symm

/-- 8. **Keeping K1's table gives keeping the real part of K1's score.** Where K1's table on records is `c` on
the diagonal and nought off it, with `c` not nought, a map of contexts that rearranges the outputs keeps the real
part of the hermitian product of every two families' numbers (by row 917's statement 7). -/
theorem at_K1s_table_c_on_the_diagonal_a_rearrangement_keeps_the_real_part_of_the_score
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ) (hc : c ≠ 0)
    (hT : ∀ o o', atomTable w mark o o' = if o = o' then c else 0)
    (h : CtxN n → CtxN n) (σ : Equiv.Perm (Fin n × Bool)) (flip : Fin n × Bool → Bool) (F F' : FamilyN n)
    (hRF : (∀ c ∈ F, ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c)))
    (hRF' : (∀ c ∈ F', ∀ o, outRead o (h c) = xor (flip o) (outRead (σ o) c))) :
    (tallyHerm (tallyN (F.map h)) (tallyN (F'.map h))).re = (tallyHerm (tallyN F) (tallyN F')).re := by
  have e1 := (where_the_table_is_c_on_the_diagonal_it_and_the_knock_read_the_hermitian_product_of_tallies
    w mark c hT (tallyN (F.map h)) (tallyN (F'.map h))).1
  have e2 := (where_the_table_is_c_on_the_diagonal_it_and_the_knock_read_the_hermitian_product_of_tallies
    w mark c hT (tallyN F) (tallyN F')).1
  have hG : ∀ a b, atomTable w mark (σ a) (σ b) =
      (signZ (flip a) : ℝ) * (signZ (flip b) : ℝ) * atomTable w mark a b := fun a b => by
    rw [hT, hT]; exact the_table_c_on_the_diagonal_is_kept_with_signs_by_every_rearrangement c σ flip a b
  have e3 := where_it_keeps_the_table_with_signs_it_keeps_the_tables_form h σ flip (atomTable w mark) hG F F' hRF hRF'
  rw [APFSib.K1OnRecords.recordForm, outCoord_tallyNum_eq, outCoord_tallyNum_eq] at e1 e2
  rw [e3, e2] at e1
  exact_mod_cast (mul_left_cancel₀ hc e1).symm

/-- 9. **A step that keeps the real part of K1's score keeps one number.** The real part alone is enough: the
size of the difference of two numbers is the real part of the score of each with itself less twice the cross. -/
theorem a_step_that_keeps_the_real_part_of_the_score_keeps_one_number (f : (WayN n → ℤ) → (WayN n → ℤ))
    (hf : ∀ t t', (tallyHerm (f t) (f t')).re = (tallyHerm t t').re) (t t' : WayN n → ℤ)
    (h : numN t = numN t') : numN (f t) = numN (f t') := by
  apply numbers_whose_difference_has_size_nought_are_one
  have hsz := congrArg Zsqrtd.re (the_size_of_a_difference_of_numbers_is_read_from_the_score (f t) (f t'))
  simp only [Zsqrtd.re_intCast, Zsqrtd.re_add, Zsqrtd.re_sub, hf] at hsz
  rw [(tallies_of_one_number_have_one_score t t' t h).1, (tallies_of_one_number_have_one_score t t' t' h).1] at hsz
  have h0 : ∑ k, Zsqrtd.norm (numN (f t) k - numN (f t') k) = 0 := by rw [hsz]; ring
  rw [h0]; simp

/-- 10. **The families' end.** A hold as typed (`IsHold`), read on the occupant's outputs and done to each member,
sends families of one number to families of one number; and where K1's table on records is `c` on the diagonal
and nought off it, with `c` not nought, it keeps the real part of the score of every two families. -/
theorem a_hold_done_to_each_member_keeps_one_number_and_at_the_table_c_on_the_diagonal_the_real_part_of_the_score
    {W : Type*} [Fintype W] (w : W → ℝ) (mark : Fin n × Bool → W → Bool) (c : ℝ) (hc : c ≠ 0)
    (hT : ∀ o o', atomTable w mark o o' = if o = o' then c else 0)
    (h : CtxN n → CtxN n) (σ : Equiv.Perm (Fin n × Bool)) (flip : Fin n × Bool → Bool)
    (hH : IsHold outRead id (atomTable w mark) h σ flip) (F F' : FamilyN n) :
    (numN (tallyN F) = numN (tallyN F') → numN (tallyN (F.map h)) = numN (tallyN (F'.map h))) ∧
      (tallyHerm (tallyN (F.map h)) (tallyN (F'.map h))).re = (tallyHerm (tallyN F) (tallyN F')).re :=
  ⟨(a_map_that_rearranges_the_outputs_sends_families_of_one_number_to_families_of_one_number h σ flip F F'
      (the_typed_rearrangement_holds_of_every_member h σ flip hH.1 F)
      (the_typed_rearrangement_holds_of_every_member h σ flip hH.1 F')).1,
    at_K1s_table_c_on_the_diagonal_a_rearrangement_keeps_the_real_part_of_the_score w mark c hc hT h σ flip F F'
      (the_typed_rearrangement_holds_of_every_member h σ flip hH.1 F)
      (the_typed_rearrangement_holds_of_every_member h σ flip hH.1 F')⟩

/-- 11. **Control: the table kept without signs does not give the form.** On one ring's two outputs, against the
table that is one on every entry, doing nothing to the outputs but turning output 7 over keeps that table as
`KeepsTable` types it, and changes the table's form of a coordinate with itself from four to nought. -/
theorem control_keeping_the_table_without_the_signs_of_what_is_turned_over_does_not_keep_its_form :
    KeepsTable (fun _ _ : Fin 1 × Bool => (1 : ℝ)) ((1 : Equiv.Perm (Fin 1 × Bool)) : Fin 1 × Bool → Fin 1 × Bool) ∧
      tableForm (fun _ _ : Fin 1 × Bool => (1 : ℝ)) (fun o => (signZ o.2 : ℝ) * 1) (fun o => (signZ o.2 : ℝ) * 1) = 0 ∧
      tableForm (fun _ _ : Fin 1 × Bool => (1 : ℝ)) (fun _ => 1) (fun _ => 1) = 4 := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · simp [tableForm, Fintype.sum_prod_type, signZ]
  · simp [tableForm]; norm_num

/-- The exchange of each ring's two outputs. -/
theorem the_exchange_of_each_rings_two_outputs_is_its_own_reverse :
    Function.Involutive (fun o : Fin n × Bool => (o.1, !o.2)) := fun o => by simp

/-- 12. **The occupant's knock meets the hypothesis.** The common knock, done to a context of held rings,
rearranges its outputs: each ring's mark 3 reads its mark 7 turned over, and its mark 7 reads its mark 3. So on a
family of held rings the knock is a rearrangement of the members' outputs, by the exchange of each ring's two
outputs with mark 3 turned over. -/
theorem the_knock_on_a_family_of_held_rings_rearranges_its_members_outputs (F : FamilyN n)
    (hF : ∀ c ∈ F, ∀ k, held (c k)) :
    ∀ c ∈ F, ∀ o, outRead o (knockCtx c) =
      xor (!o.2) (outRead (the_exchange_of_each_rings_two_outputs_is_its_own_reverse.toPerm _ o) c) := by
  intro c hc o
  obtain ⟨k, b⟩ := o
  obtain ⟨_, e3, e7⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter (c k) (hF c hc k)
  cases b <;> simp [outRead, knockCtx, Function.Involutive.coe_toPerm, e3, e7]

/-- 13. So the chain closes on the occupant's own hold: families of held rings of one number, knocked member by
member, are of one number, with the knock's rearrangement and no table. -/
theorem families_of_held_rings_of_one_number_knocked_member_by_member_are_of_one_number (F F' : FamilyN n)
    (hF : ∀ c ∈ F, ∀ k, held (c k)) (hF' : ∀ c ∈ F', ∀ k, held (c k)) (h : numN (tallyN F) = numN (tallyN F')) :
    numN (tallyN (F.map knockCtx)) = numN (tallyN (F'.map knockCtx)) :=
  (a_map_that_rearranges_the_outputs_sends_families_of_one_number_to_families_of_one_number knockCtx
    (the_exchange_of_each_rings_two_outputs_is_its_own_reverse.toPerm _) (fun o => !o.2) F F'
    (the_knock_on_a_family_of_held_rings_rearranges_its_members_outputs F hF)
    (the_knock_on_a_family_of_held_rings_rearranges_its_members_outputs F' hF')).1 h

end APFSib.MobiusOccupant.HoldsOnFamilies
