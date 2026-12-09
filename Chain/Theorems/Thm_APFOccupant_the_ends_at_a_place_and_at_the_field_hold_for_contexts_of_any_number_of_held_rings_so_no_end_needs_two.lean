/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
title: The ends at a place and at the field hold for contexts of any number of held rings, so no end needs "two"
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 7 (afbd2386…c464), carried into the master tree with credit: her theorems,
 line for line; her two definitions (toN, threeWays) moved to row 525, and her import of her side-tree definitions
 retyped to row 525. The author to the builder, 2026-12-09 10:28 Pacific: "I rule yes on all three" (record 140):
 call 8 restated, "A context is held rings, each read as the number of what tells its held states apart". Rulings
 named: call 3 in its both-slot form (statement 6 only); the basement (2026-12-08.1): every ring at a place is held;
 and (2026-12-09.1) oriented multiplicity said of records. Imported: row 525; row 406 (counts by tables the reverse
 turns over read a collection only through its differences); row 415 (a held ring knocked turns its outputs a
 quarter); rows 520 to 522 (the two-Gaussian number and the circle), for the bridge.
status: PROVED, on the named hypotheses of each statement.
statement: in words.
 1. A tally's number, ring by ring, in its two parts.
 2. The number of a sum is the sum of the numbers; a family's number is its members' sum.
 3. Two tallies have one number exactly when they have one oriented multiplicity.
 4. Counts one and two ways at a time read a family only through its tally.
 5. K3's end at a place, sentence form: where every record reads a family only through its oriented multiplicity,
    two families of one number are one object, by B01.
 6. K3's end at a place, counts form: where every record is a count one and two ways at a time by a table the
    reverse turns over in each slot, two families of one number are one object, by B01.
 7. A context of held rings, every ring knocked, holds its ways knocked; a family of them, its tally knocked.
 8. A knocked tally's number is i times its number, ring by ring.
 9. The field's end on the place's own number: with every ring held, knocking every ring turns the number of each
    ring by i.
 10. With two rings, this is the chain's own number: ring 0 is the first heading and ring 1 the second.
 11, 12. Three held ways on one ring read 1 + 3i, and the circle's end with its link read so.
 13. The end at one tally, for contexts of any number of rings.
note: What it shows. The end at a place (both forms), the family's sum and the field's end on the place's own number
 hold with any number of held rings in a context. No end of these needs that a context has two. With two rings, they
 are rows 520 and 522's ends exactly (10), so nothing the ends assert is lost: each is the case n = 2. What it does
 not show. That a context has any rings at all, or that a place's number is read through rings' outputs: those are
 call 8 as restated (record 140), with call 1 a theorem under it (row 527). The circle's end, which reads one ring's ways on
 one heading and so holds for any n of one or more. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Theorems.Thm_APFPaper6_lead_L2_counts_one_and_two_at_a_time_by_tables_the_reverse_turns_over_read_a_collection_only_through_its_differences_so_call_4s_nothing_more_is_09_43s_said_of_runs
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFPlace_the_circles_end_with_the_link_read_as_one_and_three_i_directly_row_436s_proof_so_that_no_four_part_number_is_reached_Sibs_statement_0_retyped_with_credit
import Theorems.Thm_APFPlace_the_ends_on_the_two_Gaussian_number_the_members_sum_the_end_at_a_place_the_field_turned_by_i_on_each_heading_said_of_the_places_own_number_and_the_circle
set_option autoImplicit false

namespace APFOccupant.AnyRings

open APFPaper5.K1.SideAndRing APFOriented APFMark.Inside

variable {n : ℕ}

/-- **1. A tally's number, ring by ring, in its two parts.** -/
theorem numN_parts (t : WayN n → ℤ) (k : Fin n) :
    (numN t k).re = t (k, false, false) + t (k, false, true) - t (k, true, false) - t (k, true, true) ∧
    (numN t k).im = t (k, false, false) - t (k, false, true) + t (k, true, false) - t (k, true, true) := by
  simp only [numN, Fintype.sum_prod_type, Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_singleton]
  constructor <;> simp [signZ] <;> ring

theorem gext (f g : Fin n → GaussianInt)
    (h : ∀ k, (f k).re = (g k).re ∧ (f k).im = (g k).im) : f = g := by
  funext k; exact Zsqrtd.ext (h k).1 (h k).2

/-- **2. The number of a sum is the sum of the numbers.** -/
theorem numN_add (a b : WayN n → ℤ) : numN (a + b) = numN a + numN b := by
  apply gext; intro k
  obtain ⟨a1, a2⟩ := numN_parts a k
  obtain ⟨b1, b2⟩ := numN_parts b k
  obtain ⟨c1, c2⟩ := numN_parts (a + b) k
  simp only [Pi.add_apply, Zsqrtd.re_add, Zsqrtd.im_add] at *
  constructor <;> linarith

theorem numN_zero : numN (0 : WayN n → ℤ) = 0 := by
  apply gext; intro k
  obtain ⟨a1, a2⟩ := numN_parts (0 : WayN n → ℤ) k
  simp only [Pi.zero_apply] at a1 a2
  exact ⟨by rw [a1]; simp, by rw [a2]; simp⟩

theorem tallyN_cons (c : CtxN n) (fam : FamilyN n) : tallyN (c :: fam) = waysN c + tallyN fam := by
  simp [tallyN]

/-- **2. A family's number is its members' sum.** -/
theorem a_familys_number_is_its_members_sum (fam : FamilyN n) :
    numN (tallyN fam) = (fam.map fun c => numN (waysN c)).sum := by
  induction fam with
  | nil => simpa [tallyN] using numN_zero
  | cons c fam ih => rw [tallyN_cons, numN_add, ih, List.map_cons, List.sum_cons]

/-- **3. One number exactly when one oriented multiplicity.** -/
theorem one_number_exactly_when_one_oriented_multiplicity (t t' : WayN n → ℤ) :
    numN t = numN t' ↔ omult oppN t = omult oppN t' := by
  constructor
  · intro h
    funext v
    obtain ⟨k, a, b⟩ := v
    obtain ⟨p1, p2⟩ := numN_parts t k
    obtain ⟨q1, q2⟩ := numN_parts t' k
    have e1 : (numN t k).re = (numN t' k).re := by rw [h]
    have e2 : (numN t k).im = (numN t' k).im := by rw [h]
    simp only [omult, oppN]
    cases a <;> cases b <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
  · intro h
    apply gext; intro k
    obtain ⟨p1, p2⟩ := numN_parts t k
    obtain ⟨q1, q2⟩ := numN_parts t' k
    have f1 := congrFun h (k, false, false)
    have f2 := congrFun h (k, false, true)
    simp only [omult, oppN, Bool.not_false, Bool.not_true] at f1 f2
    constructor <;> linarith

/-- **4. Counts read a family only through its tally.** -/
theorem counts_read_a_family_only_through_its_tally (P : WayN n → WayN n → ℤ) (m : WayN n → ℤ)
    (fam : FamilyN n) :
    countOneN P m fam = ∑ v, ∑ v', tallyN fam v * P v v' * m v' ∧
      countTwoN P fam = ∑ v, ∑ v', tallyN fam v * P v v' * tallyN fam v' := by
  have one : ∀ L : FamilyN n, (L.map fun c => ∑ v, ∑ v', waysN c v * P v v' * m v').sum =
      ∑ v, ∑ v', tallyN L v * P v v' * m v' := by
    intro L
    induction L with
    | nil => simp [tallyN]
    | cons c L ih =>
      rw [List.map_cons, List.sum_cons, ih, tallyN_cons]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have inner : ∀ (c : CtxN n) (L : FamilyN n),
      (L.map fun c' => ∑ v, ∑ v', waysN c v * P v v' * waysN c' v').sum =
        ∑ v, ∑ v', waysN c v * P v v' * tallyN L v' := by
    intro c L
    induction L with
    | nil => simp [tallyN]
    | cons c' L ih =>
      rw [List.map_cons, List.sum_cons, ih, tallyN_cons]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have two : ∀ L F : FamilyN n, (L.map fun c => ∑ v, ∑ v', waysN c v * P v v' * tallyN F v').sum =
      ∑ v, ∑ v', tallyN L v * P v v' * tallyN F v' := by
    intro L F
    induction L with
    | nil => simp [tallyN]
    | cons c L ih =>
      rw [List.map_cons, List.sum_cons, ih, tallyN_cons]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  refine ⟨one fam, ?_⟩
  simp only [countTwoN, inner]
  exact two fam fam

theorem oppN_involutive : Function.Involutive (oppN : WayN n → WayN n) := by
  rintro ⟨k, a, b⟩; simp [oppN]

/-- **5. K3's end at a place, sentence form.** -/
theorem k3s_end_at_a_place_where_records_read_only_oriented_multiplicity {O ι : Type*}
    (obj : FamilyN n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : FamilyN n) (h : numN (tallyN fam) = numN (tallyN fam')) : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam' ((one_number_exactly_when_one_oriented_multiplicity _ _).1 h)

/-- **6. K3's end at a place, counts form.** -/
theorem k3s_end_at_a_place_by_counts {O ι : Type*} (obj : FamilyN n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : WayN n → WayN n → ℤ) (m : WayN n → ℤ) (g : ℤ → ℤ → Bool),
      (∀ w v, P (oppN w) v = -P w v) ∧ (∀ w v, P v (oppN w) = -P v w) ∧
      ∀ fam, ρ k (obj fam) = g (countOneN P m fam) (countTwoN P fam))
    (fam fam' : FamilyN n) (h : numN (tallyN fam) = numN (tallyN fam')) : obj fam = obj fam' := by
  apply hB01; intro k
  obtain ⟨P, m, g, h1, h2, hg⟩ := hcounts k
  have hd := (one_number_exactly_when_one_oriented_multiplicity _ _).1 h
  have e := APFPaper6.LeadL2.counts_one_and_two_at_a_time_by_a_table_the_reverse_turns_over_read_a_collection_only_through_its_differences
    oppN oppN_involutive P h1 (fun w v => h2 v w) m (tallyN fam) (tallyN fam')
    (fun x => congrFun hd x)
  rw [hg, hg, (counts_read_a_family_only_through_its_tally P m fam).1,
    (counts_read_a_family_only_through_its_tally P m fam).2,
    (counts_read_a_family_only_through_its_tally P m fam').1,
    (counts_read_a_family_only_through_its_tally P m fam').2, e.1, e.2]

/-- **7. A context of held rings, every ring knocked, holds its ways knocked.** -/
theorem a_context_of_held_rings_knocked_holds_its_ways_knocked (c : CtxN n) (hc : ∀ k, held (c k)) :
    waysN (knockCtx c) = knockedN (waysN c) := by
  funext v
  obtain ⟨k, a, b⟩ := v
  obtain ⟨_, e3, e7⟩ :=
    APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter (c k) (hc k)
  simp only [waysN, knockedN, knockCtx, e3, e7]
  generalize (c k).2 3 = p; generalize (c k).2 7 = q
  cases a <;> cases b <;> cases p <;> cases q <;> rfl

/-- **7. A family of contexts of held rings, all knocked, holds its tally knocked.** -/
theorem a_family_of_held_rings_knocked_holds_its_tally_knocked (fam : FamilyN n)
    (hs : ∀ c ∈ fam, ∀ k, held (c k)) : tallyN (fam.map knockCtx) = knockedN (tallyN fam) := by
  induction fam with
  | nil => funext v; simp [tallyN, knockedN]
  | cons c fam ih =>
    rw [List.map_cons, tallyN_cons, tallyN_cons,
      a_context_of_held_rings_knocked_holds_its_ways_knocked c (hs c (List.mem_cons_self ..)),
      ih fun d hd => hs d (List.mem_cons_of_mem _ hd)]
    funext v; simp [knockedN]

/-- **8. A knocked tally's number is `i` times its number, ring by ring.** -/
theorem a_knocked_tallys_number_is_i_times (t : WayN n → ℤ) :
    numN (knockedN t) = fun k => ⟨0, 1⟩ * numN t k := by
  apply gext; intro k
  obtain ⟨p1, p2⟩ := numN_parts (knockedN t) k
  obtain ⟨q1, q2⟩ := numN_parts t k
  simp only [knockedN, Bool.not_true, Bool.not_false] at p1 p2
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  constructor
  · rw [p1]; simp only [q2]; ring_nf
  · rw [p2]; simp only [q1]; ring_nf

/-- **9. The field's end on the place's own number.** -/
theorem the_fields_end_on_the_places_own_number {Pt : Type*} (FF : Pt → FamilyN n)
    (hs : ∀ p, ∀ c ∈ FF p, ∀ k, held (c k)) :
    ∀ p, numN (tallyN ((FF p).map knockCtx)) = fun k => ⟨0, 1⟩ * numN (tallyN (FF p)) k := by
  intro p
  rw [a_family_of_held_rings_knocked_holds_its_tally_knocked (FF p) (hs p), a_knocked_tallys_number_is_i_times]

theorem ways_on_ring_0 (c : APFOne.FamilyOnTheRing.Ctx2) (a b : Bool) :
    waysN (toN c) (0, a, b) = APFOne.FamilyOnTheRing.waysOf c (true, a, b) := by
  simp only [waysN, toN, APFOne.FamilyOnTheRing.waysOf, APFSib.UnitWays.single, Matrix.cons_val_zero]
  by_cases h1 : c.1.2 3 = a <;> by_cases h2 : c.1.2 7 = b <;>
    simp [h1, h2, Prod.mk.injEq, eq_comm (a := a), eq_comm (a := b)]

theorem ways_on_ring_1 (c : APFOne.FamilyOnTheRing.Ctx2) (a b : Bool) :
    waysN (toN c) (1, a, b) = APFOne.FamilyOnTheRing.waysOf c (false, a, b) := by
  simp only [waysN, toN, APFOne.FamilyOnTheRing.waysOf, APFSib.UnitWays.single, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  by_cases h1 : c.2.2 3 = a <;> by_cases h2 : c.2.2 7 = b <;>
    simp [h1, h2, Prod.mk.injEq, eq_comm (a := a), eq_comm (a := b)]

theorem tally_on_rings (fam : APFOne.FamilyOnTheRing.Family) (a b : Bool) :
    tallyN (fam.map toN) (0, a, b) = APFOne.FamilyOnTheRing.tallyOf fam (true, a, b) ∧
    tallyN (fam.map toN) (1, a, b) = APFOne.FamilyOnTheRing.tallyOf fam (false, a, b) := by
  induction fam with
  | nil => simp [tallyN, APFOne.FamilyOnTheRing.tallyOf]
  | cons c fam ih =>
    have e : APFOne.FamilyOnTheRing.tallyOf (c :: fam) =
        APFOne.FamilyOnTheRing.waysOf c + APFOne.FamilyOnTheRing.tallyOf fam := by
      simp [APFOne.FamilyOnTheRing.tallyOf]
    rw [List.map_cons, tallyN_cons, e]
    simp only [Pi.add_apply, ways_on_ring_0, ways_on_ring_1, ih.1, ih.2, and_self]

/-- **10. With two rings, this is the chain's own number:** ring 0 is the first heading, ring 1 the second. -/
theorem with_two_rings_it_is_the_chains_number (fam : APFOne.FamilyOnTheRing.Family) :
    numN (tallyN (fam.map toN)) 0 = (APFPlace.TwoGaussian.numG (APFOne.FamilyOnTheRing.tallyOf fam)).1 ∧
    numN (tallyN (fam.map toN)) 1 = (APFPlace.TwoGaussian.numG (APFOne.FamilyOnTheRing.tallyOf fam)).2 := by
  obtain ⟨g1, g2, g3, g4⟩ := APFPlace.TwoGaussianEnds.numG_parts (APFOne.FamilyOnTheRing.tallyOf fam)
  obtain ⟨p1, p2⟩ := numN_parts (tallyN (fam.map toN)) 0
  obtain ⟨q1, q2⟩ := numN_parts (tallyN (fam.map toN)) 1
  simp only [(tally_on_rings fam _ _).1, (tally_on_rings fam _ _).2] at p1 p2 q1 q2
  exact ⟨Zsqrtd.ext (by rw [p1, g1]) (by rw [p2, g2]), Zsqrtd.ext (by rw [q1, g3]) (by rw [q2, g4])⟩

/-- **11. Three held ways on one ring read 1 + 3i.** -/
theorem three_ways_read_one_and_three_i : numN threeWays 0 = ⟨1, 3⟩ := by
  obtain ⟨p1, p2⟩ := numN_parts threeWays 0
  exact Zsqrtd.ext (by rw [p1]; decide) (by rw [p2]; decide)

/-- **12. The circle's end, with the link read on one ring.** Calls 22, 28, 29 and 30 as in row 436; the link's number
is the number of a tally of three held ways on one ring. -/
theorem the_circles_end_on_one_ring {L : Type*} (num : List (L × Bool) → GaussianInt)
    (turn : List (L × Bool) → Circle)
    (hnil : num [] = 1) (hcons : ∀ h w, num (h :: w) = num [h] * num w)
    (hback : ∀ l, num [(l, false)] = star (num [(l, true)]))
    (l₀ : L) (hlink : num [(l₀, true)] = numN threeWays 0)
    (hturn : ∀ w, (turn w : ℂ) * ((star (num w) : GaussianInt) : ℂ) = ((num w : GaussianInt) : ℂ)) :
    DenseRange turn :=
  APFPlace.CircleCore.the_circles_end_where_a_link_reads_one_and_three_i num turn hnil hcons hback l₀
    (hlink.trans three_ways_read_one_and_three_i) hturn

/-- **13. The end at one tally:** where every record reads a family only through its oriented multiplicity, by B01
two families of one tally are one object. -/
theorem families_of_one_tally_are_one {O ι : Type*} (obj : FamilyN n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : FamilyN n) (h : tallyN fam = tallyN fam') : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam' (by rw [h])

end APFOccupant.AnyRings
