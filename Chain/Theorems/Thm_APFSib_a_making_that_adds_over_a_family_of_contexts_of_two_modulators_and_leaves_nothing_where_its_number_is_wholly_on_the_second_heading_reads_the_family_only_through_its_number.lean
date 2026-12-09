/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_a_making_that_adds_over_a_family_of_contexts_of_two_modulators_and_leaves_nothing_where_its_number_is_wholly_on_the_second_heading_reads_the_family_only_through_its_number
title: A making that adds over a family of contexts of two modulators, and leaves nothing where the family's
 number is wholly on the second heading, reads the family only through its number on the first heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 17:26 Pacific: "Proceed". A direction; not a
 ruling. The builder's MSG 060 and 061 of 17:27 and 17:37 ask this seat's view on call 9 (whether contexts of
 one modulator belong to the family at a point). Rulings used, by the records on file: record 107 (a place is
 the family of contexts at a point); record 109, call 8 (the context of marks at a point is two modulators,
 read as the number there); 19 November 05:56 HST as the builder's row 351 words it at the second pole (where
 only the second component is held, side a cannot be gained). Call 9 is held, not ruled.
status: PROVED, of a SUPPLIED setting of this seat: a family is a list of contexts, each a way on the first
 heading and a way on the second (one way on each heading, this seat's theorem of 1 December; the builder's
 row 375, statement 1). Taken as hypotheses, and named:
 (L) the making adds over the family's members: what it leaves from a family is the sum of what it leaves
     from each context (mu is one real part of that);
 (pole) at a family of two contexts whose first-heading ways are a way and its reverse and whose second-
     heading ways are not, so that its number lies wholly on the second heading and is not nought, the making of
     side a leaves nothing. This is 05:56 at the second pole with row 351's R0, read for a family by its number.
 Nothing is derived from the six inputs.
statement: in words.
 1. Under L and the pole, two families whose numbers agree on the first heading leave the same. So the making
    of side a reads a family only through the first heading's number: not how many contexts it has, not a way
    held with its reverse, not anything on the second heading.
 2. Control, for call 9. Where a context may hold a way on the second heading only, a making that leaves
    nothing at every family holding no way on the first heading, and adds, can still tell a family holding a
    way with its reverse on the first heading from one of the same number holding none.
note: In statement 1 the pole has no weaker reading to fall back on: a family of contexts of two modulators
 never holds ways on one heading only, so a family whose number is wholly on the second heading always holds
 ways on the first whose numbers cancel. Statement 2 is what changes if call 9 is answered yes. Not shown: L;
 that 05:56's second pole is, for a family, where its number is wholly on the second heading. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.AMakingReadsAFamilyByItsNumber

open APFPaper6.TurnRule3 APFMark.Inside APFSib.UnitWays

/-- 1. Under L and the pole, families whose numbers agree on the first heading leave the same. -/
theorem a_making_that_adds_over_a_family_and_leaves_nothing_at_the_second_pole_reads_the_family_only_through_the_first_headings_number
    (mu : UWay → UWay → ℝ)
    (hpole : ∀ w v v' : UWay, w.1 = true → v.1 = false → v'.1 = false → v' ≠ oppU v →
      mu w v + mu (oppU w) v' = 0)
    (fam fam' : List (UWay × UWay))
    (hfam : ∀ c ∈ fam, c.1.1 = true ∧ c.2.1 = false)
    (hfam' : ∀ c ∈ fam', c.1.1 = true ∧ c.2.1 = false)
    (hr : (fam.map (fun c => ((numU c.1).r : ℝ))).sum = (fam'.map (fun c => ((numU c.1).r : ℝ))).sum)
    (hx : (fam.map (fun c => ((numU c.1).x : ℝ))).sum = (fam'.map (fun c => ((numU c.1).x : ℝ))).sum) :
    (fam.map (fun c => mu c.1 c.2)).sum = (fam'.map (fun c => mu c.1 c.2)).sum := by
  have oo : ∀ w : UWay, oppU (oppU w) = w := by decide
  have o1 : ∀ w : UWay, (oppU w).1 = w.1 := by decide
  have k1 : ∀ v : UWay, (knockU v).1 = v.1 := by decide
  have ne1 : ∀ v : UWay, v ≠ oppU v := by decide
  have ne2 : ∀ v : UWay, knockU v ≠ oppU v := by decide
  have cyc : ∀ v v' : UWay, v.1 = v'.1 →
      v' = v ∨ v' = knockU v ∨ v' = knockU (knockU v) ∨ v' = knockU (knockU (knockU v)) := by decide
  -- what a context leaves is minus what the context with the first way reversed leaves
  have key : ∀ w v v' : UWay, w.1 = true → v.1 = false → v'.1 = false → v' ≠ oppU v →
      mu w v' = -mu (oppU w) v := by
    intro w v v' hw hv hv' hne
    have h := hpole (oppU w) v v' (by rw [o1]; exact hw) hv hv' hne
    rw [oo] at h
    linarith
  -- it does not read the knock of the second way
  have hk : ∀ w v : UWay, w.1 = true → v.1 = false → mu w (knockU v) = mu w v := by
    intro w v hw hv
    rw [key w v (knockU v) hw hv (by rw [k1]; exact hv) (ne2 v), key w v v hw hv hv (ne1 v)]
  -- so it does not read the second way
  have hc : ∀ w v v' : UWay, w.1 = true → v.1 = false → v'.1 = false → mu w v' = mu w v := by
    intro w v v' hw hv hv'
    have hv1 : (knockU v).1 = false := by rw [k1]; exact hv
    have hv2 : (knockU (knockU v)).1 = false := by rw [k1]; exact hv1
    rcases cyc v v' (by rw [hv, hv']) with e | e | e | e
    · rw [e]
    · rw [e, hk w v hw hv]
    · rw [e, hk w _ hw hv1, hk w v hw hv]
    · rw [e, hk w _ hw hv2, hk w _ hw hv1, hk w v hw hv]
  -- and the reverse of the first way leaves minus
  have hodd : ∀ w v : UWay, w.1 = true → v.1 = false → mu (oppU w) v = -mu w v := by
    intro w v hw hv
    have h := hpole w v v hw hv hv (ne1 v)
    linarith
  -- so what a context leaves is two fixed numbers times the two parts of its first way's number
  have hmu : ∀ w v : UWay, w.1 = true → v.1 = false →
      mu w v = (mu (true, false, false) (false, false, false) - mu (true, true, false) (false, false, false)) / 2
            * ((numU w).r : ℝ)
          + (mu (true, false, false) (false, false, false) + mu (true, true, false) (false, false, false)) / 2
            * ((numU w).x : ℝ) := by
    intro w v hw hv
    rw [hc w (false, false, false) v hw rfl hv]
    have e3 := hodd (true, false, false) (false, false, false) rfl rfl
    have e4 := hodd (true, true, false) (false, false, false) rfl rfl
    have o3 : oppU (true, false, false) = (true, true, true) := by decide
    have o4 : oppU (true, true, false) = (true, false, true) := by decide
    rw [o3] at e3
    rw [o4] at e4
    obtain ⟨a, b, c⟩ := w
    simp only at hw
    subst hw
    cases b <;> cases c <;> simp [numU, signZ] <;> linarith
  have hsum : ∀ l : List (UWay × UWay), (∀ c ∈ l, c.1.1 = true ∧ c.2.1 = false) →
      (l.map (fun c => mu c.1 c.2)).sum =
        (mu (true, false, false) (false, false, false) - mu (true, true, false) (false, false, false)) / 2
            * (l.map (fun c => ((numU c.1).r : ℝ))).sum
          + (mu (true, false, false) (false, false, false) + mu (true, true, false) (false, false, false)) / 2
            * (l.map (fun c => ((numU c.1).x : ℝ))).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons c t ih =>
      intro h
      have hc0 := h c (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun d hd => h d (List.mem_cons_of_mem _ hd)), hmu c.1 c.2 hc0.1 hc0.2]
      ring
  rw [hsum fam hfam, hsum fam' hfam', hr, hx]

/-- 2. Control, for call 9: where a context may hold a way on the second heading only. -/
theorem control_where_a_context_may_hold_the_second_headings_way_only_a_making_that_leaves_nothing_where_no_first_way_is_held_can_read_a_way_held_with_its_reverse :
    ∃ mu : Option UWay → UWay → ℝ,
      (∀ v : UWay, mu none v = 0) ∧
      (([(some (true, false, false), (false, false, false)),
          (some (true, true, true), (false, false, false))] : List (Option UWay × UWay)).map
            (fun c => mu c.1 c.2)).sum ≠
        (([(none, (false, false, false)), (none, (false, false, false))] : List (Option UWay × UWay)).map
            (fun c => mu c.1 c.2)).sum ∧
      oppU (true, false, false) = (true, true, true) := by
  refine ⟨fun o _ => if o.isSome then 1 else 0, fun v => by simp, ?_, by decide⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Option.isSome_some, Option.isSome_none]
  norm_num

end APFSib.AMakingReadsAFamilyByItsNumber
