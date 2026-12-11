/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFOne_the_labelling_is_unseen_by_the_ends_on_held_rings_every_labelling_moves_a_familys_tally_and_number_by_one_fixed_map_so_the_same_families_are_one_and_the_fields_end_holds
title: The labelling is unseen by the ends: the ends at a place hold for any reading of a context as a tally, and
 on held rings every labelling moves a family's tally and number by one fixed map, so the same families are one,
 the field's end holds with the turn's sense, and the knock is a hold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 14:24 Pacific: "yes to all, proceed as advised"
 (record 119), to the advice that the labelling may go if it can be typed as unseen by the ends. BASIS version
 12, section 3: the labelling is which ring is first, which of a mark and its turned-over twin is the output,
 and the order of the two outputs. Sib's row 419: statement 5, a pair of marks tells the held rings apart
 exactly when one is mark 2 or 3 and the other mark 6 or 7; statement 6, on a held ring mark 2 is mark 3 turned
 over and mark 6 is mark 7 turned over; statement 11, exchanging the rings exchanges the headings. Rulings
 named, by the records on file: B01 as call 7 reads it; call 6 (record 111), a family's records are its counts
 one and two ways at a time; record 104 with calls 2 and 3; call 11 with the knock a hold; record 116 (call
 21); call 19 (record 115), held is settled; calls 8 and 25, the grid's number at a point is the family's
 number. Imported: row 414; row 415 (statements 1 and 3); Sib's rows 412 (statement 4) and 419 (statement 6);
 the K2 and K3 files on file.
status: PROVED, of the definitions of row 414, K1's ring and Sib's tallies, from the named hypotheses of each
 statement. No definition is added.
statement: in words. A labelling is which ring of a context reads on the first heading, and which two marks of
 a ring are read as its outputs, in which order, from among the pairs of Sib's row 419, statement 5. Row 414
 reads the first ring first, and marks 3 and 7 (statement 11).
 1. For any reading of a context as a tally, counts one and two ways at a time read a family only through the
    tally its members' readings add to.
 2. Row 375's first end, for any reading: where a family's records are its counts, by B01 two families of one
    tally are one.
 3. Row 375's second end, for any reading: a family's number is its members' numbers added, part by part.
 4. The end at a place (record 116), for any reading: where every record is a count by a table the knock keeps
    and the reverse turns over, two families of one number are one object.
 5. On held rings, every labelling reads a family's tally as row 414's tally moved by one fixed one-to-one
    relabelling of unit ways.
 6. So two families of held rings hold one tally by a labelling exactly when they hold one tally by row 414.
 7. On held rings, every labelling reads a family's number as row 414's number moved by one fixed one-to-one
    map; that map carries the turn in place by the unit to the turn in place by the unit, or by its reverse
    exactly when one twin is read or the order is exchanged, and not both.
 8. So two families of held rings have one number by a labelling exactly when they have one number by row 414.
 9. The field's end, by every labelling: with every ring held, a field of the grid's numbers in step with a
    field of families stays in step when the grid turns in place by the unit, or by its reverse as in 7, and
    every ring is knocked.
 10. By every labelling of a held ring's outputs, the knock read on them is a hold against the overlap's table,
    with the outputs exchanged and one turned over.
 11. Row 414's reading is the labelling with the first ring first and marks 3 and 7.
note: What it shows. The ends at a place do not read how a context is read as a tally at all (1 to 4). On held
 rings, every labelling makes the same families one, by tally and by number (5 to 8), and the field's end and
 the knock's being a hold hold under each (9 and 10). Which sense of the turn the field's end names turns on
 the labelling; it is a quarter turn about the first axis either way. WHAT IT DOES NOT SHOW. On a ring that is
 not held a twin is not a turned-over mark, so for twins, 5 to 8 are said of families of held rings only: that
 a place's rings are held is not ruled here. That the sense of the turn is unseen is not shown here. That
 space has three directions is not touched. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring
import Theorems.Thm_APFSib_the_eight_choices_a_way_is_a_heading_and_a_held_ring_its_outputs_are_forced_up_to_sign_and_order_and_a_familys_order_and_pairing_are_unread_by_its_tally
import Theorems.Thm_APFPaper5_K2_the_knock_rearranges_a_places_two_outputs_by_a_permutation_with_one_turned_over_keeps_the_table_that_treats_them_alike_and_comes_back_in_four_so_it_is_a_hold

set_option autoImplicit false

namespace APFOne.TheLabellingUnseen

open APFOne.FamilyOnTheRing APFSib.UnitWays LawsOfForm APFPaper6.TurnRule3 APFMark.Inside
open APFPaper5.K1.SideAndRing (held knock)
open APFPaper5.K2 (IsHold)

/-- **1. For any reading of a context as a tally, counts one and two ways at a time read a family only through
the tally its members' readings add to.** -/
theorem for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally
    (R : Ctx2 → Tally) (P : UWay → UWay → ℤ) (m : Tally) (fam : Family) :
    (fam.map fun c => ∑ v, ∑ v', R c v * P v v' * m v').sum = ∑ v, ∑ v', (fam.map R).sum v * P v v' * m v' ∧
      (fam.map fun c => (fam.map fun c' => ∑ v, ∑ v', R c v * P v v' * R c' v').sum).sum =
        ∑ v, ∑ v', (fam.map R).sum v * P v v' * (fam.map R).sum v' := by
  have lin1 : ∀ (L : Family) (n : Tally),
      (L.map fun c => ∑ v, ∑ v', R c v * P v v' * n v').sum = ∑ v, ∑ v', (L.map R).sum v * P v v' * n v' := by
    intro L n
    induction L with
    | nil => simp
    | cons c L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have lin2 : ∀ (L : Family) (n : Tally),
      (L.map fun c' => ∑ v, ∑ v', n v * P v v' * R c' v').sum = ∑ v, ∑ v', n v * P v v' * (L.map R).sum v' := by
    intro L n
    induction L with
    | nil => simp
    | cons c L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  refine ⟨lin1 fam m, ?_⟩
  rw [← lin1 fam ((fam.map R).sum)]
  congr 1
  apply List.map_congr_left
  intro c _
  exact lin2 fam (R c)

/-- **2. Row 375's first end, for any reading: where a family's records are its counts, by B01 two families of
one tally are one.** -/
theorem for_any_reading_where_a_familys_records_are_its_counts_by_B01_two_families_of_one_tally_are_one
    {O ι : Type*} (R : Ctx2 → Tally) (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      ∀ fam, ρ k (obj fam) = g ((fam.map fun c => ∑ v, ∑ v', R c v * P v v' * m v').sum)
        ((fam.map fun c => (fam.map fun c' => ∑ v, ∑ v', R c v * P v v' * R c' v').sum).sum))
    (fam fam' : Family) (h : (fam.map R).sum = (fam'.map R).sum) : obj fam = obj fam' := by
  apply hB01
  intro k
  obtain ⟨P, m, g, hg⟩ := hcounts k
  rw [hg, hg, (for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally R P m fam).1,
    (for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally R P m fam).2,
    (for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally R P m fam').1,
    (for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally R P m fam').2, h]

/-- **3. Row 375's second end, for any reading: a family's number is its members' numbers added, part by
part.** -/
theorem for_any_reading_a_familys_number_is_its_members_numbers_added_part_by_part (R : Ctx2 → Tally)
    (fam : Family) : numT ((fam.map R).sum) =
      ⟨(fam.map fun c => (numT (R c)).r).sum, (fam.map fun c => (numT (R c)).x).sum,
        (fam.map fun c => (numT (R c)).y).sum, (fam.map fun c => (numT (R c)).z).sum⟩ := by
  induction fam with
  | nil => ext <;> simp [numT]
  | cons c fam ih =>
    rw [List.map_cons, List.sum_cons]
    have e : ∀ n m : Tally, numT (n + m) = ⟨(numT n).r + (numT m).r, (numT n).x + (numT m).x,
        (numT n).y + (numT m).y, (numT n).z + (numT m).z⟩ := by
      intro n m
      ext <;> simp [numT, add_mul, Finset.sum_add_distrib]
    rw [e, ih]
    ext <;> simp

/-- **4. The end at a place (record 116), for any reading: where every record is a count by a table the knock
keeps and the reverse turns over, two families of one number are one object.** -/
theorem for_any_reading_the_end_at_a_place_two_families_of_one_number_are_one_object_by_B01
    {O ι : Type*} (R : Ctx2 → Tally) (obj : Family → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hcounts : ∀ k, ∃ (P : UWay → UWay → ℤ) (m : Tally) (g : ℤ → ℤ → Bool),
      (∀ w w', P (knockU w) (knockU w') = P w w') ∧ (∀ w w', P (oppU w) w' = -P w w') ∧
      ∀ fam, ρ k (obj fam) = g ((fam.map fun c => ∑ v, ∑ v', R c v * P v v' * m v').sum)
        ((fam.map fun c => (fam.map fun c' => ∑ v, ∑ v', R c v * P v v' * R c' v').sum).sum))
    (fam fam' : Family) (h : numT ((fam.map R).sum) = numT ((fam'.map R).sum)) : obj fam = obj fam' := by
  apply hB01
  intro k
  obtain ⟨P, m, g, hk, hr, hg⟩ := hcounts k
  have hr2 : ∀ w w', P w (oppU w') = -P w w' := by
    intro w w'
    have e1 := hk (knockU (knockU (knockU w))) (knockU w')
    have e2 := hk (knockU (knockU w)) w'
    rw [APFPaper5.K3.CountsReadOnlyTheNumber.the_knock_done_four_times_is_doing_nothing] at e1
    rw [← APFPaper5.K3.CountsReadOnlyTheNumber.the_knock_done_twice_is_the_reverse w', e1, e2,
      APFPaper5.K3.CountsReadOnlyTheNumber.the_knock_done_twice_is_the_reverse, hr]
  have first : ∀ t : Tally, ∑ w, ∑ w', (fam.map R).sum w * P w w' * t w' =
      ∑ w, ∑ w', (fam'.map R).sum w * P w w' * t w' := fun t =>
    APFPaper5.K3.CountsReadOnlyTheNumber.a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number
      P hr _ _ t h
  have second : ∀ t : Tally, ∑ w, ∑ w', t w * P w w' * (fam.map R).sum w' =
      ∑ w, ∑ w', t w * P w w' * (fam'.map R).sum w' := by
    intro t
    have e := APFPaper5.K3.CountsReadOnlyTheNumber.a_table_the_reverse_turns_over_reads_a_tally_only_through_its_number
      (fun w w' => P w' w) (fun w w' => hr2 w' w) ((fam.map R).sum) ((fam'.map R).sum) t h
    have sw : ∀ u : Tally, ∑ w, ∑ w', t w * P w w' * u w' = ∑ w, ∑ w', u w * P w' w * t w' := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      ring
    rw [sw ((fam.map R).sum), sw ((fam'.map R).sum)]
    exact e
  rw [hg, hg, (for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally R P m fam).1,
    (for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally R P m fam).2,
    (for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally R P m fam').1,
    (for_any_reading_of_a_context_counts_one_and_two_ways_at_a_time_read_a_family_only_through_its_tally R P m fam').2,
    first m, first ((fam.map R).sum), second ((fam'.map R).sum)]

/-- **5. On held rings, every labelling reads a family's tally as row 414's tally moved by one fixed one-to-one
relabelling of unit ways.** -/
theorem on_held_rings_every_labelling_reads_a_familys_tally_as_row_414s_moved_by_one_fixed_relabelling_of_unit_ways
    (s : Bool) (p q : Fin 8)
    (hpq : ((p = 2 ∨ p = 3) ∧ (q = 6 ∨ q = 7)) ∨ ((p = 6 ∨ p = 7) ∧ (q = 2 ∨ q = 3)))
    (R : Ctx2 → Tally)
    (hR : ∀ c : Ctx2, R c = fun v => single (true, (if s then c.2 else c.1).2 p, (if s then c.2 else c.1).2 q) v +
      single (false, (if s then c.1 else c.2).2 p, (if s then c.1 else c.2).2 q) v) :
    ∃ σ : UWay → UWay, Function.Bijective σ ∧
      ∀ fam : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) → ∀ v, (fam.map R).sum v = tallyOf fam (σ v) := by
  let tp : Bool := decide (p = 2 ∨ p = 6)
  let tq : Bool := decide (q = 2 ∨ q = 6)
  let o : Bool := decide (p = 6 ∨ p = 7)
  let σ : UWay → UWay := fun v =>
    (xor v.1 s, if o then (xor tq v.2.2, xor tp v.2.1) else (xor tp v.2.1, xor tq v.2.2))
  have hbij : Function.Bijective σ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    rcases hpq with ⟨hp | hp, hq | hq⟩ | ⟨hp | hp, hq | hq⟩ <;> subst hp <;> subst hq <;> cases s <;> decide
  have hsingle : ∀ w v, single w v = single (σ w) (σ v) := by
    intro w v
    simp only [single, hbij.1.eq_iff]
  have hctx : ∀ c : Ctx2, held c.1 → held c.2 → ∀ v, R c v = waysOf c (σ v) := by
    intro c h1 h2 v
    have m1 := APFSib.TheEightChoices.on_a_held_ring_mark_2_is_mark_3_turned_over_and_mark_6_is_mark_7_turned_over c.1 h1
    have m2 := APFSib.TheEightChoices.on_a_held_ring_mark_2_is_mark_3_turned_over_and_mark_6_is_mark_7_turned_over c.2 h2
    rw [hR c]
    show single _ v + single _ v = single _ (σ v) + single _ (σ v)
    rw [hsingle _ v, hsingle (false, _, _) v]
    rcases hpq with ⟨hp | hp, hq | hq⟩ | ⟨hp | hp, hq | hq⟩ <;> subst hp <;> subst hq <;> cases s <;>
      simp [σ, tp, tq, o, m1.1, m1.2, m2.1, m2.2] <;> ring
  refine ⟨σ, hbij, ?_⟩
  intro fam hs
  induction fam with
  | nil => intro v; simp [tallyOf]
  | cons c fam ih =>
    intro v
    have hc := hs c (List.mem_cons_self ..)
    have hrest : ∀ d ∈ fam, held d.1 ∧ held d.2 := fun d hd => hs d (List.mem_cons_of_mem _ hd)
    have e : tallyOf (c :: fam) = waysOf c + tallyOf fam := by simp [tallyOf]
    rw [e, List.map_cons, List.sum_cons, Pi.add_apply, Pi.add_apply, ih hrest v, hctx c hc.1 hc.2 v]

/-- **6. So two families of held rings hold one tally by a labelling exactly when they hold one tally by row
414.** -/
theorem so_two_families_of_held_rings_hold_one_tally_by_a_labelling_exactly_when_they_do_by_row_414
    (s : Bool) (p q : Fin 8)
    (hpq : ((p = 2 ∨ p = 3) ∧ (q = 6 ∨ q = 7)) ∨ ((p = 6 ∨ p = 7) ∧ (q = 2 ∨ q = 3)))
    (R : Ctx2 → Tally)
    (hR : ∀ c : Ctx2, R c = fun v => single (true, (if s then c.2 else c.1).2 p, (if s then c.2 else c.1).2 q) v +
      single (false, (if s then c.1 else c.2).2 p, (if s then c.1 else c.2).2 q) v)
    (fam fam' : Family) (hs : ∀ c ∈ fam, held c.1 ∧ held c.2) (hs' : ∀ c ∈ fam', held c.1 ∧ held c.2) :
    (fam.map R).sum = (fam'.map R).sum ↔ tallyOf fam = tallyOf fam' := by
  obtain ⟨σ, hb, hσ⟩ :=
    on_held_rings_every_labelling_reads_a_familys_tally_as_row_414s_moved_by_one_fixed_relabelling_of_unit_ways
      s p q hpq R hR
  constructor
  · intro h
    funext w
    obtain ⟨v, rfl⟩ := hb.2 w
    rw [← hσ fam hs v, ← hσ fam' hs' v, h]
  · intro h
    funext v
    rw [hσ fam hs v, hσ fam' hs' v, h]

/-- **7. On held rings, every labelling reads a family's number as row 414's number moved by one fixed
one-to-one map, which carries the turn in place by the unit to the turn in place by the unit, or by its
reverse exactly when one twin is read or the order is exchanged, and not both.** -/
theorem on_held_rings_every_labelling_reads_a_familys_number_as_row_414s_moved_by_one_fixed_map_that_carries_the_turn_by_the_unit_to_it_or_its_reverse
    (s : Bool) (p q : Fin 8)
    (hpq : ((p = 2 ∨ p = 3) ∧ (q = 6 ∨ q = 7)) ∨ ((p = 6 ∨ p = 7) ∧ (q = 2 ∨ q = 3)))
    (R : Ctx2 → Tally)
    (hR : ∀ c : Ctx2, R c = fun v => single (true, (if s then c.2 else c.1).2 p, (if s then c.2 else c.1).2 q) v +
      single (false, (if s then c.1 else c.2).2 p, (if s then c.1 else c.2).2 q) v) :
    ∃ A : Num4 → Num4, Function.Injective A ∧
      (∀ n, A (turnInPlace ⟨0, 1, 0, 0⟩ n) =
        turnInPlace ⟨0, if xor (xor (decide (p = 2 ∨ p = 6)) (decide (q = 2 ∨ q = 6))) (decide (p = 6 ∨ p = 7))
          then -1 else 1, 0, 0⟩ (A n)) ∧
      ∀ fam : Family, (∀ c ∈ fam, held c.1 ∧ held c.2) → numT ((fam.map R).sum) = A (numT (tallyOf fam)) := by
  have sn : ∀ b : Bool, signZ (!b) = -signZ b := by intro b; cases b <;> rfl
  have two : ∀ a b a' b' : Bool,
      numT (fun v => single (true, a, b) v + single (false, a', b') v) = ⟨signZ a, signZ b, signZ a', signZ b'⟩ := by
    intro a b a' b'
    ext <;> simp [numT, numU, single, Fintype.sum_prod_type] <;> cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp [signZ]
  let ep : ℤ := if p = 2 ∨ p = 6 then -1 else 1
  let eq : ℤ := if q = 2 ∨ q = 6 then -1 else 1
  let A : Num4 → Num4 := fun n =>
    let f : ℤ → ℤ → ℤ × ℤ := fun a b =>
      if p = 6 ∨ p = 7 then (ep * b, eq * a) else (ep * a, eq * b)
    if s then ⟨(f n.y n.z).1, (f n.y n.z).2, (f n.r n.x).1, (f n.r n.x).2⟩
    else ⟨(f n.r n.x).1, (f n.r n.x).2, (f n.y n.z).1, (f n.y n.z).2⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro n m h
    rcases hpq with ⟨hp | hp, hq | hq⟩ | ⟨hp | hp, hq | hq⟩ <;> subst hp <;> subst hq <;> cases s <;>
      simp [A, ep, eq, Num4.ext_iff] at h <;> ext <;> omega
  · intro n
    rcases hpq with ⟨hp | hp, hq | hq⟩ | ⟨hp | hp, hq | hq⟩ <;> subst hp <;> subst hq <;> cases s <;>
      ext <;> simp [A, ep, eq, turnInPlace, qmul]
  · intro fam hs
    have hctx : ∀ c ∈ fam, numT (R c) = A (numT (waysOf c)) := by
      intro c hc
      have m1 := APFSib.TheEightChoices.on_a_held_ring_mark_2_is_mark_3_turned_over_and_mark_6_is_mark_7_turned_over c.1 (hs c hc).1
      have m2 := APFSib.TheEightChoices.on_a_held_ring_mark_2_is_mark_3_turned_over_and_mark_6_is_mark_7_turned_over c.2 (hs c hc).2
      rw [hR c, two]
      show _ = A (numT (fun v => single (true, c.1.2 3, c.1.2 7) v + single (false, c.2.2 3, c.2.2 7) v))
      rw [two]
      rcases hpq with ⟨hp | hp, hq | hq⟩ | ⟨hp | hp, hq | hq⟩ <;> subst hp <;> subst hq <;> cases s <;>
        simp [A, ep, eq, m1.1, m1.2, m2.1, m2.2, sn]
    have hmap : ∀ g : Num4 → ℤ, (fam.map fun c => g (numT (R c))) = fam.map fun c => g (A (numT (waysOf c))) :=
      fun g => List.map_congr_left fun c hc => by rw [hctx c hc]
    have hneg : ∀ (L : Family) (g : Ctx2 → ℤ), (L.map fun c => -g c).sum = -(L.map g).sum := by
      intro L g
      induction L with
      | nil => simp
      | cons c L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [for_any_reading_a_familys_number_is_its_members_numbers_added_part_by_part R fam,
      show tallyOf fam = (fam.map waysOf).sum from rfl,
      for_any_reading_a_familys_number_is_its_members_numbers_added_part_by_part waysOf fam,
      hmap (fun n => n.r), hmap (fun n => n.x), hmap (fun n => n.y), hmap (fun n => n.z)]
    rcases hpq with ⟨hp | hp, hq | hq⟩ | ⟨hp | hp, hq | hq⟩ <;> subst hp <;> subst hq <;> cases s <;>
      ext <;> simp [A, ep, eq, hneg]

/-- **8. So two families of held rings have one number by a labelling exactly when they have one number by row
414.** -/
theorem so_two_families_of_held_rings_have_one_number_by_a_labelling_exactly_when_they_do_by_row_414
    (s : Bool) (p q : Fin 8)
    (hpq : ((p = 2 ∨ p = 3) ∧ (q = 6 ∨ q = 7)) ∨ ((p = 6 ∨ p = 7) ∧ (q = 2 ∨ q = 3)))
    (R : Ctx2 → Tally)
    (hR : ∀ c : Ctx2, R c = fun v => single (true, (if s then c.2 else c.1).2 p, (if s then c.2 else c.1).2 q) v +
      single (false, (if s then c.1 else c.2).2 p, (if s then c.1 else c.2).2 q) v)
    (fam fam' : Family) (hs : ∀ c ∈ fam, held c.1 ∧ held c.2) (hs' : ∀ c ∈ fam', held c.1 ∧ held c.2) :
    numT ((fam.map R).sum) = numT ((fam'.map R).sum) ↔ numT (tallyOf fam) = numT (tallyOf fam') := by
  obtain ⟨A, hA, _, hfam⟩ :=
    on_held_rings_every_labelling_reads_a_familys_number_as_row_414s_moved_by_one_fixed_map_that_carries_the_turn_by_the_unit_to_it_or_its_reverse
      s p q hpq R hR
  rw [hfam fam hs, hfam fam' hs']
  exact hA.eq_iff

/-- **9. The field's end, by every labelling: with every ring held, a field of the grid's numbers in step with a
field of families stays in step when the grid turns in place by the unit, or by its reverse as in 7, and every
ring is knocked.** -/
theorem the_fields_end_by_every_labelling_a_field_in_step_stays_in_step_when_the_grid_turns_by_the_unit_or_its_reverse_and_every_ring_is_knocked
    (s : Bool) (p q : Fin 8)
    (hpq : ((p = 2 ∨ p = 3) ∧ (q = 6 ∨ q = 7)) ∨ ((p = 6 ∨ p = 7) ∧ (q = 2 ∨ q = 3)))
    (R : Ctx2 → Tally)
    (hR : ∀ c : Ctx2, R c = fun v => single (true, (if s then c.2 else c.1).2 p, (if s then c.2 else c.1).2 q) v +
      single (false, (if s then c.1 else c.2).2 p, (if s then c.1 else c.2).2 q) v)
    (F : V3 → Num4) (FF : FamilyField)
    (hs : ∀ x, ∀ c ∈ FF x, held c.1 ∧ held c.2) (hF : ∀ x, F x = numT ((FF x).map R).sum) :
    ∀ x, turnInPlace ⟨0, if xor (xor (decide (p = 2 ∨ p = 6)) (decide (q = 2 ∨ q = 6))) (decide (p = 6 ∨ p = 7))
          then -1 else 1, 0, 0⟩ (F x) =
      numT ((((FF x).map fun c => (knock c.1, knock c.2)).map R).sum) := by
  intro x
  obtain ⟨A, _, hcomm, hfam⟩ :=
    on_held_rings_every_labelling_reads_a_familys_number_as_row_414s_moved_by_one_fixed_map_that_carries_the_turn_by_the_unit_to_it_or_its_reverse
      s p q hpq R hR
  have hk : ∀ c ∈ (FF x).map (fun c => (knock c.1, knock c.2)), held c.1 ∧ held c.2 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact ⟨(APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter d.1 (hs x d hd).1).1,
      (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter d.2 (hs x d hd).2).1⟩
  rw [hF x, hfam (FF x) (hs x), ← hcomm, hfam _ hk,
    APFOne.TheFamilyOnTheRing.the_tally_of_a_family_of_held_rings_all_knocked_is_its_tally_knocked (FF x) (hs x),
    APFSib.AFieldOfFamilies.the_number_of_a_knocked_tally_is_the_turn_in_place_by_the_unit_of_its_number]

/-- **10. By every labelling of a held ring's outputs, the knock read on them is a hold against the overlap's
table, with the outputs exchanged and one turned over.** -/
theorem by_every_labelling_of_a_held_rings_outputs_the_knock_read_on_them_is_a_hold_against_the_overlaps_table
    (p q : Fin 8) (hpq : ((p = 2 ∨ p = 3) ∧ (q = 6 ∨ q = 7)) ∨ ((p = 6 ∨ p = 7) ∧ (q = 2 ∨ q = 3))) :
    IsHold (fun (i : Bool) (z : {z : APFPaper5.K1.SideAndRing.St // held z}) => if i then z.1.2 p else z.1.2 q) id
      (fun i j : Bool => if i = j then (1 : ℝ) else 0)
      (fun z => ⟨knock z.1,
        (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z.1 z.2).1⟩)
      (Equiv.swap true false)
      (fun i => xor i (xor (xor (decide (p = 2 ∨ p = 6)) (decide (q = 2 ∨ q = 6))) (decide (p = 6 ∨ p = 7)))) := by
  refine ⟨?_, (APFPaper5.K2.TheKnockIsAHold.the_knock_keeps_a_table_exactly_when_the_table_treats_the_two_outputs_alike _).2
    ⟨by simp, by simp⟩⟩
  intro i z
  obtain ⟨hk, e3, e7⟩ := APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter z.1 z.2
  have m := APFSib.TheEightChoices.on_a_held_ring_mark_2_is_mark_3_turned_over_and_mark_6_is_mark_7_turned_over z.1 z.2
  have mk := APFSib.TheEightChoices.on_a_held_ring_mark_2_is_mark_3_turned_over_and_mark_6_is_mark_7_turned_over _ hk
  rcases hpq with ⟨hp | hp, hq | hq⟩ | ⟨hp | hp, hq | hq⟩ <;> subst hp <;> subst hq <;> cases i <;>
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right, e3, e7, m.1, m.2, mk.1, mk.2]

/-- **11. Row 414's reading is the labelling with the first ring first and marks 3 and 7.** -/
theorem row_414s_reading_is_the_labelling_with_the_first_ring_first_and_marks_3_and_7 (c : Ctx2) :
    waysOf c = fun v => single (true, (if false then c.2 else c.1).2 3, (if false then c.2 else c.1).2 7) v +
      single (false, (if false then c.1 else c.2).2 3, (if false then c.1 else c.2).2 7) v := rfl

end APFOne.TheLabellingUnseen
