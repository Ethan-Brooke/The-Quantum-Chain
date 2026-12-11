/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFPlace_the_ends_on_the_two_Gaussian_number_the_members_sum_the_end_at_a_place_the_field_turned_by_i_on_each_heading_said_of_the_places_own_number_and_the_circle
title: The ends on the two-Gaussian number: the members' sum, the end at a place, the field turned by i on each heading
 said of the place's own number, and the circle
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 08:33 Pacific: "Let's get started while we wait for the
 sink" (read: the sync). The candidate tree's D0 with DF's field end (options report, 08:13; side notes 001 and 002 of
 both seats), seconded by Sib (side note 002, 08:25: D0 and D; call 2 out; iTimes grounded by nothing). Rulings
 named: call 7 (B01 read for records); 19 Nov 09:43, 21 Nov 06:10 with the 16 Nov picture, call 3 (records 109, 111,
 139); call 26 (the basement at 2026-12-08.1, one computer's copy); calls 22, 28, 29 and 30, record 106 (the circle,
 record 121); record 107 (a place is the family of contexts at a point). Imported: the two-Gaussian number (row 520);
 row 519 (oriented multiplicity; its statement 4); row 415 (the tally of a family of held rings knocked); row 521 (the
 circle's end with the link read directly); the turn in place (for statement 8 only).
status: PROVED, on the named hypotheses of each statement.
statement: in words.
 1, 2. A tally's number in four parts; the number of a sum is the sum of the numbers.
 3. A family's number is the sum of its members' numbers.
 4. Two tallies have one number exactly when they have one oriented multiplicity.
 5. A step: under row 519's premise (not installed), two families of one number are one object.
 6. K3's end at a place on the two-Gaussian number: with counts one and two ways at a time by tables the reverse of
    either way turns over (call 3 in its own form), by B01 two families of one number are one object.
 7. A tally with every way knocked has i times its number on each heading.
 8. The turn in place by the unit is times i on each heading (a check, off the ends).
 9. The field's end with a field beside the families (call 25), for points of any kind.
 10. The field's end said of the place's own number, for points of any kind: knocking every held ring turns each
     place's number by i on each heading.
 11. Three held ways on the first heading read one and three i.
 12. The circle's end on the two-Gaussian number.
note: What it shows. The ends of the number as the sum (3), at a place (6), at the field (10) and at the circle (12)
 hold with the number at a place read as two Gaussian numbers, and no end reaches the turn rule's four-part number,
 its product or its three axes. Part for part the number is Sib's numT (row 523, statement 1), so nothing the ends
 assert changes; the field's end holds for points of any kind. Statement 10 needs no separate field: under this
 number the grid's number at a point has no meaning but the place's own (call 25 read as record 107 said of the
 number, at two seats). What it does not show: that any premise follows from FOUNDATION_INPUTS. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPlace_TheNumberAtAPlaceAsTwoWholeGaussianNumbersOneForEachHeadingEachWayReadOnItsOwnHeadingAndTheKnockReadAsTimesIOnEach
import Theorems.Thm_APFOriented_where_every_record_of_a_family_reads_it_only_through_the_oriented_multiplicity_of_its_ways_the_ends_at_one_tally_and_one_number_hold_with_no_counts_and_no_reversal_premise
import Theorems.Thm_APFPlace_the_circles_end_with_the_link_read_as_one_and_three_i_directly_row_436s_proof_so_that_no_four_part_number_is_reached_Sibs_statement_0_retyped_with_credit
import Definitions.Def_APFPaper6_ATurnInPlace

set_option autoImplicit false

namespace APFPlace.TwoGaussianEnds

open APFPlace.TwoGaussian APFOriented APFSib.UnitWays APFOne.FamilyOnTheRing

/-- **1. The four parts of a tally's number.** -/
theorem numG_parts (t : Tally) :
    (numG t).1.re = t (true, false, false) + t (true, false, true) - t (true, true, false) - t (true, true, true) ∧
    (numG t).1.im = t (true, false, false) - t (true, false, true) + t (true, true, false) - t (true, true, true) ∧
    (numG t).2.re = t (false, false, false) + t (false, false, true) - t (false, true, false) - t (false, true, true) ∧
    (numG t).2.im = t (false, false, false) - t (false, false, true) + t (false, true, false) - t (false, true, true) := by
  simp [numG, gWay, APFMark.Inside.signZ, Fintype.sum_prod_type]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem numG_ext (t t' : Tally)
    (h1 : (numG t).1.re = (numG t').1.re) (h2 : (numG t).1.im = (numG t').1.im)
    (h3 : (numG t).2.re = (numG t').2.re) (h4 : (numG t).2.im = (numG t').2.im) : numG t = numG t' :=
  Prod.ext (Zsqrtd.ext h1 h2) (Zsqrtd.ext h3 h4)

/-- **2. The number of a sum of tallies is the sum of their numbers.** -/
theorem numG_add (a b : Tally) : numG (a + b) = numG a + numG b := by
  obtain ⟨a1, a2, a3, a4⟩ := numG_parts a
  obtain ⟨b1, b2, b3, b4⟩ := numG_parts b
  obtain ⟨c1, c2, c3, c4⟩ := numG_parts (a + b)
  refine Prod.ext (Zsqrtd.ext ?_ ?_) (Zsqrtd.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Zsqrtd.re_add, Zsqrtd.im_add, Pi.add_apply] at * <;> linarith

theorem numG_zero : numG 0 = 0 := by
  obtain ⟨c1, c2, c3, c4⟩ := numG_parts 0
  refine Prod.ext (Zsqrtd.ext ?_ ?_) (Zsqrtd.ext ?_ ?_) <;> simp_all

/-- **3. The end of the number as the members' sum:** a family's tally has as its number the sum of its members'
numbers. -/
theorem a_familys_number_is_the_sum_of_its_members_numbers (fam : Family) :
    numG (tallyOf fam) = (fam.map fun c => numG (waysOf c)).sum := by
  induction fam with
  | nil => simp [tallyOf, numG_zero]
  | cons c fam ih =>
    rw [show tallyOf (c :: fam) = waysOf c + tallyOf fam by simp [tallyOf], numG_add, ih]
    simp

/-- **4. Two tallies have one number exactly when they have one oriented multiplicity.** -/
theorem one_number_exactly_when_one_oriented_multiplicity (t t' : Tally) :
    numG t = numG t' ↔ omult oppU t = omult oppU t' := by
  obtain ⟨a1, a2, a3, a4⟩ := numG_parts t
  obtain ⟨b1, b2, b3, b4⟩ := numG_parts t'
  constructor
  · intro h
    have e1 : (numG t).1.re = (numG t').1.re := by rw [h]
    have e2 : (numG t).1.im = (numG t').1.im := by rw [h]
    have e3 : (numG t).2.re = (numG t').2.re := by rw [h]
    have e4 : (numG t).2.im = (numG t').2.im := by rw [h]
    funext w
    obtain ⟨a, b, c⟩ := w
    cases a <;> cases b <;> cases c <;> simp only [omult, oppU, Bool.not_true, Bool.not_false] <;> omega
  · intro h
    have e : ∀ a b c : Bool, t (a, b, c) - t (a, !b, !c) = t' (a, b, c) - t' (a, !b, !c) :=
      fun a b c => congrFun h (a, b, c)
    have f1 := e true false false
    have f2 := e true false true
    have f3 := e false false false
    have f4 := e false false true
    simp only [Bool.not_true, Bool.not_false] at f1 f2 f3 f4
    apply numG_ext <;> omega

/-- **5. Where every record of a family reads it only through its ways' oriented multiplicity, by B01 two families of
one number are one object.** A step to statement 6; its premise is row 519's, not installed. -/
theorem one_number_one_object_where_records_read_only_oriented_multiplicity {O ι : Type*} (obj : Family → O)
    (ρ : ι → O → Bool) (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', omult oppU (tallyOf fam) = omult oppU (tallyOf fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : Family) (h : numG (tallyOf fam) = numG (tallyOf fam')) : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam' ((one_number_exactly_when_one_oriented_multiplicity _ _).1 h)

/-- **6. K3's end at a place on the two-Gaussian number:** where every record of a family is a reading of its counts
one and two ways at a time by one table (19 Nov 09:43; 21 Nov 06:10 with the 16 Nov picture), and the reverse of
either way turns the table over (call 3, record 139), by B01 (call 7) two families of one number are one object. -/
theorem k3s_end_at_a_place_on_the_two_gaussian_number {O ι : Type*} (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w v, P (oppU w) v = -P w v) ∧ (∀ w v, P v (oppU w) = -P v w) ∧
      ∀ fam, ρ k (obj fam) = g (countOne P m fam) (countTwo P fam))
    (fam fam' : Family) (h : numG (tallyOf fam) = numG (tallyOf fam')) : obj fam = obj fam' :=
  one_number_one_object_where_records_read_only_oriented_multiplicity obj ρ hB01
    (APFOriented.Records.counts_by_tables_the_reverse_turns_over_read_a_family_only_through_oriented_multiplicity
      obj ρ hcounts) fam fam' h

/-- **7. A tally with every way knocked has i times its number on each heading.** -/
theorem the_number_of_a_knocked_tally_is_i_times (t : Tally) : numG (knockT t) = iTimes (numG t) := by
  obtain ⟨a1, a2, a3, a4⟩ := numG_parts t
  obtain ⟨c1, c2, c3, c4⟩ := numG_parts (knockT t)
  simp only [knockT, Bool.not_true, Bool.not_false] at c1 c2 c3 c4
  refine Prod.ext (Zsqrtd.ext ?_ ?_) (Zsqrtd.ext ?_ ?_) <;>
    simp only [iTimes, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> norm_num <;> omega

/-- **8. The turn in place by the unit is times i on each heading:** (r, x, y, z) goes to (−x, r, −z, y). -/
theorem the_turn_in_place_by_the_unit_is_times_i_on_each_heading (v : APFPaper6.TurnRule3.Num4) :
    APFPaper6.TurnRule3.turnInPlace ⟨0, 1, 0, 0⟩ v = ⟨-v.x, v.r, -v.z, v.y⟩ := by
  simp [APFPaper6.TurnRule3.turnInPlace, APFPaper6.TurnRule3.qmul]

/-- **9. The field's end, with a field beside the families,** for points of any kind: where every ring of every family
is held (call 26) and a point's number is its family's (call 25), knocking every ring turns each point's number by i
on each heading. -/
theorem the_fields_end_with_a_field_beside_the_families {P : Type*} (F : P → GaussianInt × GaussianInt)
    (FF : P → Family)
    (hs : ∀ p, ∀ c ∈ FF p, APFPaper5.K1.SideAndRing.held c.1 ∧ APFPaper5.K1.SideAndRing.held c.2)
    (hF : ∀ p, F p = numG (tallyOf (FF p))) :
    ∀ p, iTimes (F p) =
      numG (tallyOf ((FF p).map fun c => (APFPaper5.K1.SideAndRing.knock c.1, APFPaper5.K1.SideAndRing.knock c.2))) := by
  intro p
  rw [APFOne.TheFamilyOnTheRing.the_tally_of_a_family_of_held_rings_all_knocked_is_its_tally_knocked (FF p) (hs p),
    the_number_of_a_knocked_tally_is_i_times, hF p]

/-- **10. The field's end said of the place's own number,** for points of any kind: where every ring of every family
is held (call 26), knocking every ring turns each place's number (its family's, record 107) by i on each heading. -/
theorem the_fields_end_on_the_places_own_number {P : Type*} (FF : P → Family)
    (hs : ∀ p, ∀ c ∈ FF p, APFPaper5.K1.SideAndRing.held c.1 ∧ APFPaper5.K1.SideAndRing.held c.2) :
    ∀ p, iTimes (numG (tallyOf (FF p))) =
      numG (tallyOf ((FF p).map fun c => (APFPaper5.K1.SideAndRing.knock c.1, APFPaper5.K1.SideAndRing.knock c.2))) :=
  the_fields_end_with_a_field_beside_the_families (fun p => numG (tallyOf (FF p))) FF hs (fun _ => rfl)

/-- **11. Three held ways on the first heading read one and three i.** -/
theorem three_held_ways_read_one_and_three_i :
    (numG (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).1 = ⟨1, 3⟩ := by
  obtain ⟨a1, a2, -, -⟩ := numG_parts (fun v => 2 * single (true, false, false) v + single (true, true, false) v)
  refine Zsqrtd.ext ?_ ?_
  · rw [a1]; simp [single]
  · rw [a2]; simp [single]

/-- **12. The circle's end on the two-Gaussian number** (calls 22, 28, 29, 30, record 106, as in row 436): where one
link carries the number of a tally of three held ways on its heading, the turns runs carry come near every point of
the circle. -/
theorem the_circles_end_on_the_two_gaussian_number {L : Type*} (num : List (L × Bool) → GaussianInt)
    (turn : List (L × Bool) → Circle)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (l₀ : L) (hlink : num [(l₀, true)] = (numG (fun v => 2 * single (true, false, false) v + single (true, true, false) v)).1)
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn :=
  APFPlace.CircleCore.the_circles_end_where_a_link_reads_one_and_three_i num turn hnil hcons hback l₀
    (hlink.trans three_held_ways_read_one_and_three_i) hturn

end APFPlace.TwoGaussianEnds
