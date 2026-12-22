/-
name: APFBuilder_a_settled_family_of_loops_is_held_on_a_line_of_growing_regions_each_whole_in_the_next_with_a_free_way_on_and_a_free_way_back
title: A settled family of loops is held on a line of growing regions, each whole in the next, with a free way on and a free way back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Coherent623 and Growing623, 22 December 2026, on the Auditor's message 287 to this seat; research, carried under record 196.
 Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. the_kth_loop_in_the_kth_region: the k-th region has rings for each member of the k-th loop, and beside them the whole region before. One run there
    does the loop on the new rings and leaves the rest.
 2. a_settled_family_is_held_on_a_line_of_growing_regions: this for every settled family. The runs keep no record and cost nothing, and walked back
    bring the same object. The k-th run, carried into the next region, is a run there; one free run then walks it back and does the next loop's, and
    there is such a run back, to the very same object. And to any fineness, in every region of the line from some place on, every completed score is
    as near as is asked to where the family settles.
 3. loops_whose_scores_settle_as_the_regions_grow_are_a_settled_family: the other way about.
note: Offered on the one question that Auditor 287 leaves open for K3. That each region is whole in the next, and coherently so, is rows 4220 and 4226. The turn
 where a family settles need not be the turn of any one region: finite loops miss some turns. K3 is not marked discharged by this row. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_HowManyRingsEachRegionOfTheLineHasWhereEachLoopsMembersHaveTheirsAndWhenARunGoesFreely
import Theorems.Thm_APFBuilder_a_larger_region_of_held_rings_holds_a_smaller_one_whole_and_every_large_enough_region_turns_one_ring_by_one_closed_run_as_near_as_is_asked
import Theorems.Thm_APFBuilder_going_into_a_larger_region_by_way_of_a_middle_one_is_going_in_directly_for_what_is_read_what_is_drawn_and_what_is_done
import Definitions.Def_APFBuilder_TheOutputsOfASmallerRegionAmongThoseOfALargerAndWhereEachMemberOfAFamilyHasItsRings
import Definitions.Def_APFBuilder_TheRingsOfThreePartsCountedInEitherOrder

set_option autoImplicit false

namespace APFBuilder.Regions623

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant Filter

variable {n : ℕ}

variable (m : Made) (e : NNReal) (C : ℕ → NNReal)

include m e C in
/-- One run of the `k`th region does the `k`th loop on its new rings and leaves the region before as it was. -/
theorem the_kth_loop_in_the_kth_region (L : ℕ → ℕ) (S : ℕ → List (List (RMove n))) (hS : ∀ k, LoopNum (L k) (S k)) (k : ℕ) :
    ∃ W : List (RMove (lineSize S k)),
      (∀ (p : Outs n) (q : Outs (lineSize S k)), (∀ i x, q (ringsAt S k (i, x.1), x.2) = p x) →
        let ends := List.ofFn fun i : Fin (S k).length => fun x : Rd n => doneTo (holdsOf W) q (ringsAt S k (i, x.1), x.2)
        ends = endsAfter (S k) [p] ∧ famNum ends = (L k : ℝ) • (turnOf (L k) (S k) *ᵥ phases p)) ∧
      ∀ (q : Outs (lineSize S k)) (g : Fin (lineSize S k)), (∀ a, ringsAt S k a ≠ g) → ∀ y, doneTo (holdsOf W) q (g, y) = q (g, y) := by
  have all : ∀ (K : ℕ) (p : Outs n) (q : Outs (rings n K)), (∀ i x, q (ringsOf n K i x.1, x.2) = p x) → q = many p K := by
    intro K p q hq
    apply members_tell_all
    rw [members_many, members_by_their_rings, ← List.ofFn_const]
    congr 1; funext i x; exact hq i x
  cases k with
  | zero =>
      obtain ⟨W, w, _, _⟩ := a_loop_is_one_closed_run m e C (L 0) (S 0) (hS 0)
      refine ⟨W, fun p q hq => ?_, fun q g hg => ?_⟩
      · have old := all _ p q hq
        have e1 : (List.ofFn fun i : Fin (S 0).length => fun x : Rd n => doneTo (holdsOf W) q (ringsAt S 0 (i, x.1), x.2)) =
            members (S 0).length (doneTo (holdsOf W) (many p (S 0).length)) := by
          rw [members_by_their_rings, old]; rfl
        exact ⟨e1.trans (w p).1, (congrArg famNum e1).trans (w p).2⟩
      · obtain ⟨a, ha⟩ := the_members_take_all_the_rings (n := n) (S 0).length g
        exact absurd ha (hg a)
  | succ k =>
      obtain ⟨W₀, w, _, _⟩ := a_loop_is_one_closed_run m e C (L (k + 1)) (S (k + 1)) (hS (k + 1))
      obtain ⟨W, hW⟩ := holds_are_a_run ((holdsOf W₀).map (left (lineSize S k)))
      have does : ∀ q : Outs (lineSize S (k + 1)), doneTo (holdsOf W) q =
          beside (doneTo (holdsOf W₀) fun x => q (Fin.castAdd (lineSize S k) x.1, x.2)) (fun x : Rd (lineSize S k) => q (Fin.natAdd _ x.1, x.2)) := by
        intro q
        refine (hW q).trans ?_
        conv_lhs => rw [two_parts (a := rings n (S (k + 1)).length) (b := lineSize S k) q]
        exact left_run _ _ _
      refine ⟨W, fun p q hq => ?_, fun q g hg y => ?_⟩
      · have old := all _ p (fun x => q (Fin.castAdd (lineSize S k) x.1, x.2)) hq
        have e1 : (List.ofFn fun i : Fin (S (k + 1)).length => fun x : Rd n => doneTo (holdsOf W) q (ringsAt S (k + 1) (i, x.1), x.2)) =
            members (S (k + 1)).length (doneTo (holdsOf W₀) (many p (S (k + 1)).length)) := by
          rw [members_by_their_rings, does q, old]
          congr 1; funext i x
          exact new_part _ _ _ _
        exact ⟨e1.trans (w p).1, (congrArg famNum e1).trans (w p).2⟩
      · refine (congrFun (does q) (g, y)).trans ?_
        change Fin (rings n (S (k + 1)).length + lineSize S k) at g
        induction g using Fin.addCases with
        | left i =>
            obtain ⟨a, ha⟩ := the_members_take_all_the_rings (n := n) (S (k + 1)).length i
            exact absurd (congrArg (Fin.castAdd (lineSize S k)) ha) (hg a)
        | right j => exact congrFun (old_part _ _) (j, y)

/-- **A settled family is held on a line of growing regions.** For every family of loops whose completed scores settle there are loops
that do what it does, and a line of regions, each with the whole of the one before it and new rings beside it. In the `k`th region
one run does the `k`th loop on new rings, leaves the rest of the region, and goes freely; and walked back it comes to the same
object, freely. The `k`th run, carried into the next region, is a run there; when it has been done, one run walks it back and does
the next loop's, freely; and there is such a run back, to the very same object. And to any fineness, in every region of the line
from some place on, every completed score is as near as is asked to where the family settles. -/
theorem a_settled_family_is_held_on_a_line_of_growing_regions (s : Settled n) :
    ∃ (L : ℕ → ℕ) (S : ℕ → List (List (RMove n))), (∀ k, LoopNum (L k) (S k) ∧ turnOf (L k) (S k) = doing s.1 k) ∧
      (∀ k, Function.Injective (ringsAt S k)) ∧
      (∃ W : ∀ k, List (RMove (lineSize S k)), ∀ k,
        (∀ (p : Outs n) (q : Outs (lineSize S k)), (∀ i x, q (ringsAt S k (i, x.1), x.2) = p x) →
          let ends := List.ofFn fun i : Fin (S k).length => fun x : Rd n => doneTo (holdsOf (W k)) q (ringsAt S k (i, x.1), x.2)
          ends = endsAfter (S k) [p] ∧ famNum ends = (L k : ℝ) • (doing s.1 k *ᵥ phases p)) ∧
        (∀ (q : Outs (lineSize S k)) (g : Fin (lineSize S k)), (∀ a, ringsAt S k a ≠ g) → ∀ y, doneTo (holdsOf (W k)) q (g, y) = q (g, y)) ∧
        (∀ x : StM m (lineSize S k), x.2 = ∅ → ∃ y x' : StM m (lineSize S k), GoesFree m e C (W k) x y ∧
          readAgainst (m.outs (lineSize S k) y.1) = doneTo (holdsOf (W k)) (readAgainst (m.outs (lineSize S k) x.1)) ∧
          GoesFree m e C (rwalkBack (W k)) y x' ∧
          APFB01.physicalClass (CtM m e C (lineSize S k)) x' = APFB01.physicalClass (CtM m e C (lineSize S k)) x) ∧
        ∃ V : List (RMove (lineSize S (k + 1))), (∀ o : Outs (lineSize S (k + 1)),
            doneTo (holdsOf V) o = doneTo ((holdsOf (W k)).map (right (rings n (S (k + 1)).length))) o) ∧
          ∀ (o : Outs (lineSize S (k + 1))) (x : StM m (lineSize S (k + 1))), x.2 = ∅ →
            readAgainst (m.outs (lineSize S (k + 1)) x.1) = doneTo (holdsOf V) o →
            ∃ y x' : StM m (lineSize S (k + 1)), GoesFree m e C (W (k + 1) ++ rwalkBack V) x y ∧
              readAgainst (m.outs (lineSize S (k + 1)) y.1) = doneTo (holdsOf (W (k + 1))) o ∧
              GoesFree m e C (V ++ rwalkBack (W (k + 1))) y x' ∧
              APFB01.physicalClass (CtM m e C (lineSize S (k + 1))) x' = APFB01.physicalClass (CtM m e C (lineSize S (k + 1))) x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ K, ∀ o p : Outs n,
        |table n (turnOf (L k) (S k)) o p - table n ((settledAt n s : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) o p| < ε := by
  have h : ∀ k, ∃ (L : ℕ) (S : List (List (RMove n))), LoopNum L S ∧ turnOf L S = doing s.1 k := fun k => by
    obtain ⟨L, S, h1, h2⟩ := (s.1 k).2
    exact ⟨L, S, h1, h2.symm⟩
  choose L S hLS using h
  choose W w1 w2 using the_kth_loop_in_the_kth_region m e C L S fun k => (hLS k).1
  refine ⟨L, S, hLS, fun k => ?_, ⟨W, fun k => ⟨fun p q hq => ?_, w2 k, fun x hx => ?_, ?_⟩⟩, fun ε hε => ?_⟩
  · cases k with
    | zero => exact each_member_has_rings_of_its_own _
    | succ k => exact fun a b h => each_member_has_rings_of_its_own _ (Fin.castAdd_injective _ _ h)
  · have := w1 k p q hq
    rw [(hLS k).2] at this; exact this
  · obtain ⟨⟨y, y1, y2, y3⟩, y4, y5⟩ := a_run_is_free m e C (W k) x hx
    obtain ⟨⟨x', x1, x2, x3⟩, x4, x5⟩ := a_run_is_free m e C (rwalkBack (W k)) y y1
    refine ⟨y, x', ⟨y1, y2, y4, y5⟩, y3, ⟨x1, x2, x4, x5⟩, what_reads_alike_is_one_object m e C x' x x1 hx ?_⟩
    rw [x3, y3]
    apply phases_tell_all
    rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, ract_back, mulVec_mulVec, ract_unitary, one_mulVec]
  · obtain ⟨V, hV⟩ := holds_are_a_run ((holdsOf (W k)).map (right (rings n (S (k + 1)).length)))
    refine ⟨V, hV, fun o x hx h => ?_⟩
    obtain ⟨y, y1, y2, y3, y4, y5, x', x1, x2, x3, x4, x5⟩ := a_way_between_two_resolutions_and_a_way_back m e C V (W (k + 1)) o x hx h
    exact ⟨y, x', ⟨y1, y2, y4, y5⟩, y3, ⟨x1, x2, x3, x4⟩, x5⟩
  · have ct : Continuous (APFSib.K3OnTheOccupant.table n) := LinearMap.continuous_of_finiteDimensional _
    have lim := (ct.tendsto _).comp (it_settles_there s)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 lim) ε hε
    refine ⟨K, fun k hk o p => ?_⟩
    have a := (dist_pi_lt_iff hε).1 ((dist_pi_lt_iff hε).1 (hK k hk) o) p
    rw [(hLS k).2, ← Real.dist_eq]; exact a

/-- **And the other way about.** Loops, one for each region of such a line, whose every completed score settles as the regions grow
are a settled family. So the two are one thing: a settled family, and a line of growing regions on which every completed score settles. -/
theorem loops_whose_scores_settle_as_the_regions_grow_are_a_settled_family (L : ℕ → ℕ) (S : ℕ → List (List (RMove n)))
    (hS : ∀ k, LoopNum (L k) (S k))
    (h : ∀ o p : Outs n, ∃ c : ℝ, Tendsto (fun k => APFSib.K3OnTheOccupant.table n (turnOf (L k) (S k)) o p) atTop (nhds c)) :
    ∃ s : Settled n, ∀ k, doing s.1 k = turnOf (L k) (S k) := by
  have un : ∀ k, turnOf (L k) (S k) ∈ Matrix.unitaryGroup (Fin n) ℂ := fun k => mem_unitaryGroup_iff'.2 (turnOf_unitary (L k) (S k) (hS k))
  exact ⟨⟨fun k => ⟨⟨turnOf (L k) (S k), un k⟩, L k, S k, hS k, rfl⟩, h⟩, fun k => rfl⟩

end APFBuilder.Regions623
