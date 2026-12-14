/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_rings_as_fields_a_held_ring_is_a_Gaussian_number_two_are_a_grid_place_a_family_is_the_field_there_by_its_oriented_multiplicity_holds_move_rings_and_the_turn_mixes_them
title: Rings as fields. A held ring is a Gaussian number; two are a grid place; a family is the field there, by its
 oriented multiplicity; knocks move rings, and the grid's turn mixes them
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 07:18 and 07:19 ("how our rings related to fields?"; "the filings left behind
 by the influence of a magnetic field… those look like rings"). Used: the master's numN, tallyN, waysN, oppN,
 knockedN (APFOccupant.AnyRings), signZ (APFMark.Inside),
 relay and partOn (APFPaper6.MarkWorld); this packet's fifteenth file (onlyAt_add). Already in the master and
 credited, not retyped: the number as oriented multiplicity (Sib, the gaussian number of a tally is its oriented
 multiplicity), the common knock as i on a place's number (the fields' end), a family as its members superposed,
 and the one world's coupled step keeping numOfTwo's reading (the one world, statement 7).
status: THEOREMS. Not a ruling.
statement: in words. A tally is how many of a family's contexts hold each way; numN reads it as one Gaussian
 number for each ring.
 A. One ring, one number. (numN_ways) One context's number on a ring is the sign of its mark 3 plus i times the sign
    of its mark 7. (one_context_reads_as_a_place) On two rings, read as a place, that is numOfTwo's shape.
 B. Two rings, one place. (placeNum_ringsOf, ringsOf_placeNum) Two rings' numbers and a place's number are one
    thing. (partOn_true_on_two_rings, partOn_false_on_two_rings) A making keeps one ring's number and drops the
    other's.
 C. A family is the field there. (tallyN_append, numN_add, placeNum_add,
    a_family_side_by_side_puts_the_sum_of_their_fields) Families of contexts of two rings, laid side by side at a
    place, put the sum of their fields there. That the number is exactly the tally's oriented multiplicity under
    crossing both outputs, and a tally beside its reverse has none, is the master's, not retyped here
    (two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity,
    the_number_reads_only_oriented_multiplicity, a_tally_beside_its_reverse_has_none).
 D. Knocks move rings. (numN_knockedAt) A knock of one ring multiplies its number by i and leaves the others'.
    That the common knock multiplies every ring's number by i is the master's
    (the_fields_end_under_call_8_and_record_107), not retyped here.
 E. The turn mixes them. (relay_on_two_rings) The grid's turn onto the next axis, read on two rings, is turnRings:
    the first plus i times the second, the first less i times the second. (turnRings_add) It goes side by side;
    (turnRings_common_knock) it respects the common knock; (the_turn_sends_one_context_to_no_one_context) but one
    context's number goes to a number on its first ring that no context has.
note: The magnetic filings are a picture only; nothing here is magnetism. knockedAt is a tally's knock of one ring,
 made as the master's knockedN; that it is what knocking that ring of each context does to the tally is not typed
 here. Not by this file: that a record-free
 family's step acts only through its number (D-OM along the step), and that it is a grid-world fragment there
 (draft v3's bridge G); F1 is not discharged. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoHeldRingsNumbersAsTheNumberOfAPlaceOfTheGridWorldWhatAFamilyOfContextsPutsAtAPlaceTheGridsTurnReadOnTheRingsAndAKnockOfOneRing
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Theorems.Thm_APFSib_side_by_side_on_the_grid_worlds_field_every_fragment_acts_on_the_field_part_by_part_and_only_what_runs_and_the_records_do_not_add

set_option autoImplicit false

namespace APFSib.MobiusOccupant.RingsAsFields

open APFPaper6 APFPaper6.TurnRule3 APFOccupant.AnyRings APFMark.Inside

variable {n : ℕ}

theorem numN_re (t : WayN n → ℤ) (k : Fin n) :
    (numN t k).re = t (k, false, false) + t (k, false, true) - t (k, true, false) - t (k, true, true) := by
  simp only [numN, Fintype.sum_prod_type, Fintype.sum_bool, Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast, signZ]
  simp
  ring

theorem numN_im (t : WayN n → ℤ) (k : Fin n) :
    (numN t k).im = t (k, false, false) - t (k, false, true) + t (k, true, false) - t (k, true, true) := by
  simp only [numN, Fintype.sum_prod_type, Fintype.sum_bool, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast, signZ]
  simp
  ring

/-- A. One context's number on a ring: the sign of its mark 3, plus i times the sign of its mark 7. -/
theorem numN_ways (c : CtxN n) (k : Fin n) : numN (waysN c) k = ⟨signZ ((c k).2 3), signZ ((c k).2 7)⟩ := by
  apply Zsqrtd.ext
  · rw [numN_re]
    cases h3 : (c k).2 3 <;> cases h7 : (c k).2 7 <;> simp [waysN, h3, h7, signZ]
  · rw [numN_im]
    cases h3 : (c k).2 3 <;> cases h7 : (c k).2 7 <;> simp [waysN, h3, h7, signZ]

/-- A. One context of two rings, read as a place: numOfTwo's shape. -/
theorem one_context_reads_as_a_place (c : CtxN 2) :
    placeNum (numN (waysN c)) =
      ⟨signZ ((c 0).2 3), signZ ((c 0).2 7), signZ ((c 1).2 3), signZ ((c 1).2 7)⟩ := by
  simp only [placeNum, numN_ways]

/-- B. Two rings' numbers and a place's number are one thing. -/
theorem ringsOf_placeNum (w : Fin 2 → GaussianInt) : ringsOf (placeNum w) = w := by
  funext i
  fin_cases i <;> rfl

theorem placeNum_ringsOf (q : Num4) : placeNum (ringsOf q) = q := rfl

/-- B. A making on the first heading keeps the first ring's number and drops the second's. -/
theorem partOn_true_on_two_rings (w : Fin 2 → GaussianInt) :
    MarkWorld.partOn true (placeNum w) = placeNum ![w 0, 0] := rfl

/-- B. A making on the second heading keeps the second ring's number and drops the first's. -/
theorem partOn_false_on_two_rings (w : Fin 2 → GaussianInt) :
    MarkWorld.partOn false (placeNum w) = placeNum ![0, w 1] := rfl

/-- C. Families laid side by side: their tallies add. -/
theorem tallyN_append (fam fam' : FamilyN n) : tallyN (fam ++ fam') = tallyN fam + tallyN fam' := by
  simp only [tallyN, List.map_append, List.sum_append]

/-- C. Tallies laid side by side: their numbers add. -/
theorem numN_add (t t' : WayN n → ℤ) : numN (t + t') = numN t + numN t' := by
  funext k
  simp only [numN, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem placeNum_add (w w' : Fin 2 → GaussianInt) : placeNum (w + w') = placeNum w + placeNum w' := rfl

/-- C. Families laid side by side at a place put the sum of their fields. -/
theorem a_family_side_by_side_puts_the_sum_of_their_fields (p : V3) (fam fam' : FamilyN 2) :
    famAt p (fam ++ fam') = famAt p fam + famAt p fam' := by
  simp only [famAt, tallyN_append, numN_add, placeNum_add, GridSideBySide.onlyAt_add]

/-- D. A knock of one ring multiplies its number by i and leaves the others'. -/
theorem numN_knockedAt (k₀ : Fin n) (t : WayN n → ℤ) (k : Fin n) :
    numN (knockedAt k₀ t) k = if k = k₀ then quarter * numN t k else numN t k := by
  by_cases hk : k = k₀
  · rw [if_pos hk]
    apply Zsqrtd.ext
    · rw [numN_re, Zsqrtd.re_mul, numN_im]
      simp only [knockedAt, hk, if_true, quarter, Bool.not_false, Bool.not_true]; ring
    · rw [numN_im, Zsqrtd.im_mul, numN_re]
      simp only [knockedAt, hk, if_true, quarter, Bool.not_false, Bool.not_true]; ring
  · rw [if_neg hk]
    apply Zsqrtd.ext
    · rw [numN_re, numN_re]; simp only [knockedAt, hk, if_false]
    · rw [numN_im, numN_im]; simp only [knockedAt, hk, if_false]

/-- E. The grid's turn onto the next axis, read on two rings. -/
theorem relay_on_two_rings (w : Fin 2 → GaussianInt) :
    MarkWorld.relay (placeNum w) = placeNum (turnRings w) := by
  apply Num4.ext <;>
    simp only [MarkWorld.relay, placeNum, turnRings, quarter, Matrix.cons_val_zero, Matrix.cons_val_one,
      Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- E. The turn goes side by side. -/
theorem turnRings_add (w w' : Fin 2 → GaussianInt) : turnRings (w + w') = turnRings w + turnRings w' := by
  funext i
  fin_cases i <;> simp [turnRings] <;> ring

/-- E. The turn respects the common knock. -/
theorem turnRings_common_knock (w : Fin 2 → GaussianInt) :
    turnRings (fun k => quarter * w k) = fun k => quarter * turnRings w k := by
  funext i
  fin_cases i <;> simp [turnRings] <;> ring

/-- E. The turn sends one context's number to a number on its first ring that no context has. -/
theorem the_turn_sends_one_context_to_no_one_context :
    turnRings ![⟨1, 1⟩, ⟨1, 1⟩] = ![⟨0, 2⟩, ⟨2, 0⟩] ∧
      ∀ c : CtxN 2, numN (waysN c) 0 ≠ ⟨0, 2⟩ := by
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;> decide
  · intro c h
    rw [numN_ways] at h
    have := congrArg Zsqrtd.re h
    simp only at this
    cases h3 : (c 0).2 3 <;> simp [signZ, h3] at this

end APFSib.MobiusOccupant.RingsAsFields
