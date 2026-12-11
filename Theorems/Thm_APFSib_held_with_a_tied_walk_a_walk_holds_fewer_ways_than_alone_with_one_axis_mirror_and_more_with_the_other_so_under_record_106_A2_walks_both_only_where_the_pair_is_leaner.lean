/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_held_with_a_tied_walk_a_walk_holds_fewer_ways_than_alone_with_one_axis_mirror_and_more_with_the_other_so_under_record_106_A2_walks_both_only_where_the_pair_is_leaner
title: Are both of two tied walks walked? The cost side. Held together, two tallies never hold more ways than
 apart. A walk held with its mirror holds twice its first difference, and held with its mirror in the other
 axis twice its second. So off the two diagonals one of these pairs is leaner than the walk alone and the other
 is fatter. Under record 106, where A2 realizes a number of the fewest ways that does a job, it does not
 realize a walk alone where a leaner pair does the same job, and it does not realize a fatter pair where the
 walk alone does it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 14:45 Pacific: "proceed", to this seat's next step: to take the
 first open piece, that both of two tied walks are walked. A direction, NOT a ruling. The builder's RULING
 RECORD, record 106 (13:21 Pacific): A2 compares the tallies of held ways that do one job and realizes a
 cheapest one; each held way uses epsilon of capacity. The builder's row 354 (pass 362), whose A2 is "no tally
 that does the job holds fewer ways", and his row 358 (pass 363): on a heading a tally with no way held with
 its reverse holds as many ways as the sizes of its two differences. This seat's reading on row 270
 (2026-12-01): a sum of two readings is two ways that reach one place with no record of which. The builder's
 word to the author of 14:06, relayed by the author at 14:09, that held together costs "never more than the
 parts": statement 1 types it. This seat's table of 14:11 (MSG_sib_098), by script there: statement 5 types
 it. No file is imported.
status: PROVED on their hypotheses. A number here is a pair of differences (u, v) on one heading, and the ways
 it holds are |u| + |v|, as row 358 has it of a tally with no way held with its reverse. No form of an input
 is declared, assumed or consumed, and no world of the six is built here. READINGS, named and not typed: that
 two walks held together with no record of which are held as the sum of their numbers; that a pair "does the
 job" a single walk does. NOT typed: that both of two tied walks are walked where the pair is fatter; that
 raw form is a superposition; what a job reads.
statement: in words. The mirror of (u, v) is (u, -v). Its mirror in the other axis is (-u, v). (1) Held
 together, two numbers hold at most the ways they hold apart. (2) A walk held with its mirror holds twice the
 size of its first difference; held with its mirror in the other axis, twice the size of its second. (3) So
 held with its mirror a walk holds fewer ways than alone exactly when its first difference is the smaller,
 and more exactly when it is the larger; and the other way about for the other axis. (4) Off the two diagonals
 one of the two pairs is leaner than the walk alone and the other is fatter. (5) For two and one: alone three
 ways; with its mirror four; with its mirror in the other axis two; with (1, 2) six; with (-1, -2) two; with
 its reverse none. (6) Where A2 realizes a number of the fewest ways among those that do a job, and a walk
 held with another does the job the walk does and holds fewer ways, the walk alone is not realized.
 (7) Where the pair holds more ways and the walk alone does the job the pair does, the pair is not realized.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace APFSib.BothWalked

/-- (1) Held together, two numbers hold at most the ways they hold apart. -/
theorem held_together_two_numbers_hold_at_most_the_ways_they_hold_apart (a b c d : ℤ) :
    (a + c).natAbs + (b + d).natAbs ≤ (a.natAbs + b.natAbs) + (c.natAbs + d.natAbs) := by
  omega

/-- (2) A walk held with its mirror holds twice the size of its first difference; held with its mirror in the
other axis, twice the size of its second. -/
theorem a_walk_held_with_its_mirror_holds_twice_its_first_difference_and_with_its_mirror_in_the_other_axis_twice_its_second
    (u v : ℤ) :
    (u + u).natAbs + (v + -v).natAbs = 2 * u.natAbs ∧ (u + -u).natAbs + (v + v).natAbs = 2 * v.natAbs := by
  constructor <;> omega

/-- (3) Held with its mirror a walk holds fewer ways than alone exactly when its first difference is the
smaller, and more exactly when it is the larger; and the other way about for the other axis. -/
theorem held_with_its_mirror_a_walk_holds_fewer_ways_than_alone_exactly_when_its_first_difference_is_the_smaller
    (u v : ℤ) :
    ((u + u).natAbs + (v + -v).natAbs < u.natAbs + v.natAbs ↔ u.natAbs < v.natAbs) ∧
      (u.natAbs + v.natAbs < (u + u).natAbs + (v + -v).natAbs ↔ v.natAbs < u.natAbs) ∧
      ((u + -u).natAbs + (v + v).natAbs < u.natAbs + v.natAbs ↔ v.natAbs < u.natAbs) ∧
      (u.natAbs + v.natAbs < (u + -u).natAbs + (v + v).natAbs ↔ u.natAbs < v.natAbs) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- (4) Off the two diagonals one of the two pairs is leaner than the walk alone and the other is fatter. -/
theorem off_the_two_diagonals_one_axis_mirror_makes_the_pair_leaner_than_the_walk_alone_and_the_other_makes_it_fatter
    (u v : ℤ) (h : u.natAbs ≠ v.natAbs) :
    ((u + u).natAbs + (v + -v).natAbs < u.natAbs + v.natAbs ∧
        u.natAbs + v.natAbs < (u + -u).natAbs + (v + v).natAbs) ∨
      ((u + -u).natAbs + (v + v).natAbs < u.natAbs + v.natAbs ∧
        u.natAbs + v.natAbs < (u + u).natAbs + (v + -v).natAbs) := by
  omega

/-- (5) For two and one: alone three ways; with its mirror four; with its mirror in the other axis two; with
(1, 2) six; with (-1, -2) two; with its reverse none. -/
theorem for_two_and_one_the_ways_held_alone_and_with_each_tied_walk :
    (2 : ℤ).natAbs + (1 : ℤ).natAbs = 3 ∧
      (2 + 2 : ℤ).natAbs + (1 + -1 : ℤ).natAbs = 4 ∧
      (2 + -2 : ℤ).natAbs + (1 + 1 : ℤ).natAbs = 2 ∧
      (2 + 1 : ℤ).natAbs + (1 + 2 : ℤ).natAbs = 6 ∧
      (2 + -1 : ℤ).natAbs + (1 + -2 : ℤ).natAbs = 2 ∧
      (2 + -2 : ℤ).natAbs + (1 + -1 : ℤ).natAbs = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- (6) Where A2 realizes a number of the fewest ways among those that do a job, and a walk held with another
does the job the walk does and holds fewer ways, the walk alone is not realized. -/
theorem where_a_leaner_pair_does_the_job_A2_does_not_realize_the_walk_alone
    {κ : Type*} (job : ℤ × ℤ → κ) (z w : ℤ × ℤ) (hjob : job (z + w) = job z)
    (hlean : (z + w).1.natAbs + (z + w).2.natAbs < z.1.natAbs + z.2.natAbs) :
    ¬ ∀ m : ℤ × ℤ, job m = job z → z.1.natAbs + z.2.natAbs ≤ m.1.natAbs + m.2.natAbs := by
  intro hA2
  have h := hA2 (z + w) hjob
  omega

/-- (7) Where the pair holds more ways and the walk alone does the job the pair does, the pair is not
realized. -/
theorem where_the_pair_is_fatter_and_the_walk_alone_does_the_job_A2_does_not_realize_the_pair
    {κ : Type*} (job : ℤ × ℤ → κ) (z w : ℤ × ℤ) (hjob : job z = job (z + w))
    (hfat : z.1.natAbs + z.2.natAbs < (z + w).1.natAbs + (z + w).2.natAbs) :
    ¬ ∀ m : ℤ × ℤ, job m = job (z + w) →
        (z + w).1.natAbs + (z + w).2.natAbs ≤ m.1.natAbs + m.2.natAbs := by
  intro hA2
  have h := hA2 z hjob
  omega

end APFSib.BothWalked
