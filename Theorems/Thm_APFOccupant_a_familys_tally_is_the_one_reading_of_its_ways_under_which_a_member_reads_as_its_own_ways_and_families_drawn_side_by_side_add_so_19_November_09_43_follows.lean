/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_a_familys_tally_is_the_one_reading_of_its_ways_under_which_a_member_reads_as_its_own_ways_and_families_drawn_side_by_side_add_so_19_November_09_43_follows
title: A family's tally is the one reading of its ways under which a member reads as its own ways and families drawn
 side by side add; so it counts repeats and ignores order, and 19 November 09:43 follows from the installed sentence
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 16:54 Pacific: "proceed" (records 147 and 148: an item
 leaves only by a theorem on the tree; start on 19 November 09:43 from the oriented-multiplicity sentence).
 FOUNDATION_INPUTS 2026-12-09.1, the sentence said of records: "A record of a family that keeps no record of its
 members reads the family's ways ... only through their oriented multiplicity: marks of one kind drawn side by side
 add, and a mark drawn beside its reverse leaves nothing." 19 November 09:43 (record 119's reading): what is counted
 is the ways, and a count counts repeats. Imported: the context of any number of held rings, its ways, family and
 tally (APFOccupant.AnyRings).
status: PROVED.
statement: in words. Of families of contexts of n held rings, and their tallies.
 1. A one-member family's tally is that member's ways.
 2. Families drawn side by side add: the tally of two families together is the sum of their tallies.
 3. Nothing drawn tallies nought.
 4. A count counts repeats: a member drawn twice is counted twice.
 5. Order does not matter: families that are rearrangements of each other have one tally.
 6. (The one reading.) Any reading of families as drawings of ways under which a one-member family reads as its
    member's ways and families drawn side by side add is the tally.
note: What it changes. The ends read a family through tallyN, whose meaning was 19 November 09:43's. By 6, tallyN is
 forced by two phrases of the installed sentence, typed: "reads the family's ways" (1: a member reads as its own
 ways) and "marks of one kind drawn side by side add" (2). So 09:43 leaves the count; tallyN is grounded in the
 sentence (record 147: a theorem on the tree takes the installed sentence to it). For the Auditor: whether those two
 typings are the sentence's own. What it does not show. Call 24 (a place may hold the same context more than once):
 the sentence says how records read families, not what a place holds; it does not give call 24, which stays. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFOccupant.AnyRings

variable {n : ℕ}

/-- **1. A one-member family's tally is that member's ways.** -/
theorem a_members_tally_is_its_ways (c : CtxN n) : tallyN [c] = waysN c := by
  simp [tallyN]

/-- **2. Families drawn side by side add.** -/
theorem families_drawn_side_by_side_add (f f' : FamilyN n) : tallyN (f ++ f') = tallyN f + tallyN f' := by
  simp [tallyN, List.map_append, List.sum_append]

/-- **3. Nothing drawn tallies nought.** -/
theorem nothing_drawn_tallies_nought : tallyN ([] : FamilyN n) = 0 := by
  simp [tallyN]

/-- **4. A count counts repeats.** -/
theorem a_count_counts_repeats (c : CtxN n) (f : FamilyN n) :
    tallyN (c :: c :: f) = waysN c + waysN c + tallyN f := by
  simp [tallyN, add_assoc]

/-- **5. Order does not matter.** -/
theorem order_does_not_matter (f f' : FamilyN n) (h : f.Perm f') : tallyN f = tallyN f' := by
  unfold tallyN
  exact (h.map waysN).sum_eq

/-- **6. The tally is the one reading of a family's ways under which a member reads as its own ways and families
drawn side by side add.** -/
theorem the_tally_is_the_one_side_by_side_reading_of_the_ways (T : FamilyN n → (WayN n → ℤ))
    (hone : ∀ c, T [c] = waysN c) (hadd : ∀ f f', T (f ++ f') = T f + T f') : T = tallyN := by
  have h0 : T [] = 0 := by
    funext w
    have e := congrFun (hadd [] []) w
    simp only [List.nil_append, Pi.add_apply] at e
    simp only [Pi.zero_apply]
    linarith
  funext f
  induction f with
  | nil => rw [h0, nothing_drawn_tallies_nought]
  | cons c f ih =>
    have e := hadd [c] f
    simp only [List.singleton_append] at e
    rw [e, hone, ih]
    simp [tallyN]

end APFOccupant.AnyRings
