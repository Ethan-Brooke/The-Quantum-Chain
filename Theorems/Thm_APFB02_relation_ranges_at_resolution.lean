/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_relation_ranges_at_resolution
title: From B02's second sentence the relation between two states of a region of n distinctions ranges over its interval at fineness 1/n; the re-read continuity clause stands together with "told apart"
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS.json revision 2026-11-14.1, declared input B02, second sentence ("Every combination
 of sides of every finite family of distinctions is held by some potential state").
 Def_APFPaper5_K3_ContinuityAtResolution (the author's ruling of 2026-11-14 12:47 HST,
 RULING_continuity_reread_2026-11-14). Def_APFB02_ToldApart (the author's statement of 2026-11-14 03:12 HST;
 named). Paper 5 Supplement v7.33:3049-3058 (K3).
consumes_inputs: B02's second sentence, as the hypothesis EveryCombinationHeld, in
 relation_ranges_at_resolution.
named_hypotheses: none in relation_ranges_at_resolution. The second theorem is about supplied data.
statement: (relation_ranges_at_resolution) let every combination of sides of every finite family of a
 region's distinctions be held, the region having n distinctions, n at least 1. Then every real value between
 -1 and 1 is no further than 1/n from the relation of some two states, the relation being their overlap as a
 fraction of n. (reread_clause_stands_with_told_apart) with the states of a region taken to be the alignments
 of its distinctions, B02's second sentence, "told apart" and the re-read continuity clause at fineness 1/n
 hold together.
reading: the first part of the continuity clause, "the number in a relation ranges over an interval", as
 re-read, follows from B02. The clash of pass 43 between the clause and "told apart" does not arise for the
 re-read clause.
not_claimed: the second and third parts of the clause for states (that a turn changing the relation is
 admitted, and loses nothing); those need holds that move, which the inputs do not give
 (Thm_APFPaper5_Worlds_nothing_moves_with_the_readings). That a region has many distinctions.
-/
import Definitions.Def_APFB02_ToldApart
import Theorems.Thm_APFB02_cube_in_use
import Theorems.Thm_APFPaper5_K1_records_meet_continuity_at_resolution

set_option autoImplicit false
namespace APFB02

open APFPaper5.K1 APFPaper5.K3

theorem relation_ranges_at_resolution {X D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (reads : D → X → Bool) (hcube : EveryCombinationHeld reads) :
    RangesAtResolution
      (fun p : X × X =>
        overlapOn Finset.univ (fun d => reads d p.1) (fun d => reads d p.2)
          / (Fintype.card D : ℝ))
      (-1) 1 (1 / (Fintype.card D : ℝ)) := by
  refine ⟨by norm_num, fun t h1 h2 => ?_⟩
  obtain ⟨k, hk, hb⟩ := count_value_near (Fintype.card D) Fintype.card_pos t h1 h2
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (n := k) (s := (Finset.univ : Finset D))
    (hk.trans_eq Finset.card_univ.symm)
  obtain ⟨x, y, _, hxy⟩ := relation_takes_every_value reads hcube Finset.univ T hT
  refine ⟨(x, y), ?_⟩
  show |overlapOn Finset.univ (fun d => reads d x) (fun d => reads d y)
      / (Fintype.card D : ℝ) - t| ≤ _
  rw [hxy, Finset.card_univ, hc]
  exact hb

theorem reread_clause_stands_with_told_apart (D : Type*) [Fintype D] [DecidableEq D]
    [Nonempty D] :
    EveryCombinationHeld (fun (d : D) (x : D → Bool) => x d) ∧
    ToldApart (fun (x q : D → Bool) => x = q) (fun (d : D) (x : D → Bool) => x d) ∧
    ContinuityAtResolution (relOfPair (D := D)) (-1) 1 (1 / (Fintype.card D : ℝ))
      (pairTurns D) := by
  refine ⟨fun _ v => ⟨v, fun _ _ => rfl⟩, fun x y h => ?_,
    records_meet_continuity_at_resolution D⟩
  have e : x = y := funext h
  rw [e]

end APFB02
