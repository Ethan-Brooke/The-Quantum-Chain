/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_pass_world_readings
title: In the pass world, at both contexts, the four record sentences, "told apart" and B02's second sentence are met, and a family costs the number of records it needs
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_PassWorld). The readings checked are the other Claude seat's four
 sentences on records and bills as recorded in RULING_calls_2026-11-14 (session EthanBrooke-01WrrBvv), in
 the shapes of its Thm_APFPaper1_Cont_sum_keep_worlds and Thm_APFPaper1_familyCost_count; and "told apart"
 (2026-11-14 03:12 HST). FOUNDATION_INPUTS B02's second sentence is proved of the data.
consumes_inputs: none as hypotheses. Readings and one input sentence are PROVED of supplied data, which
 certifies nothing about the physical inputs.
statement: (sum_holds, keep_holds, after_holds, capacity_holds, empty_keeps_nothing) the bill of a word is
 the sum of the costs of the records it keeps; a step erases nothing, also a step that crosses to the other
 context; what a word keeps alone it keeps after another fragment; capacity does not shrink along a word;
 the empty word keeps nothing. (available) at each context every family has a protocol keeping exactly the
 records it needs. (cost_eq_card) so a family costs the number of records it needs. (told_apart) at each
 context the two distinctions tell the states apart. (every_combination_held) at each context every
 combination of sides is held.
reading: the record sentences hold in a world with two contexts and words that cross between them. The
 capacity sentence is tested across contexts for the first time, with equal capacities.
not_claimed: anything about unequal capacities. The eight declared forms are in
 Thm_APFPaper5_Worlds_pass_world_eight; the pass itself is in Thm_APFPaper5_Worlds_pass_world_passing.
-/
import Definitions.Def_APFPaper5_Worlds_PassWorld
import Definitions.Def_APFB02_ToldApart
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.Worlds.PassWorld

theorem keptW_append {g h k : Ctx} (w : Word Frag g h) (u : Word Frag h k) :
    keptW (w.append u) = keptW w ∪ keptW u := by
  induction w with
  | nil g =>
    show keptW u = ∅ ∪ keptW u
    rw [Finset.empty_union]
  | cons f w ih =>
    show fragRec f ∪ keptW (w.append u) = (fragRec f ∪ keptW w) ∪ keptW u
    rw [ih, Finset.union_assoc]

theorem sum_holds (g : Ctx) (w : WordFrom Frag g) :
    calibration g (resource g w) = ∑ r ∈ kept g w, cost r := by
  show ((kept g w).card : NNReal) = ∑ _r ∈ kept g w, (1 : NNReal)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem keep_holds (g h k : Ctx) (w : Word Frag g h) (f : Frag h k) :
    kept g ⟨h, w⟩ ⊆ kept g ⟨k, w.append (Word.single f)⟩ := by
  show keptW w ⊆ keptW (w.append (Word.single f))
  rw [keptW_append]
  exact Finset.subset_union_left

theorem after_holds (g h k : Ctx) (f : Frag g h) (w : Word Frag h k) :
    kept h ⟨k, w⟩ ⊆ kept g ⟨k, Word.cons f w⟩ :=
  Finset.subset_union_right

theorem capacity_holds (g a : Ctx) (_ : Word Frag g a) : C g ≤ C a := le_refl _

theorem empty_keeps_nothing (g : Ctx) : kept g (nullWord g) = ∅ := rfl

theorem mem_kept_wBoth (g : Ctx) (r : Rec) : r ∈ kept g (wBoth g) := by
  show r ∈ (({true} : Finset Rec) ∪ ({false} ∪ ∅))
  cases r <;> decide

theorem mem_kept_wM (g : Ctx) (r : Rec) : r ∈ kept g (wM g) ↔ r = true := by
  show r ∈ (({true} : Finset Rec) ∪ ∅) ↔ r = true
  cases r <;> decide

theorem mem_kept_wS (g : Ctx) (r : Rec) : r ∈ kept g (wS g) ↔ r = false := by
  show r ∈ (({false} : Finset Rec) ∪ ∅) ↔ r = false
  cases r <;> decide

theorem kept_wordOfSet (g : Ctx) (T : Finset Rec) : kept g (wordOfSet g T) = T := by
  apply Finset.ext
  intro r
  unfold wordOfSet
  by_cases h1 : true ∈ T <;> by_cases h2 : false ∈ T
  · rw [if_pos h1, if_pos h2]
    exact ⟨fun _ => by cases r; exact h2; exact h1, fun _ => mem_kept_wBoth g r⟩
  · rw [if_pos h1, if_neg h2, mem_kept_wM]
    exact ⟨fun e => e ▸ h1, fun h => by cases r; exact absurd h h2; rfl⟩
  · rw [if_neg h1, if_pos h2, mem_kept_wS]
    exact ⟨fun e => e ▸ h2, fun h => by cases r; rfl; exact absurd h h1⟩
  · rw [if_neg h1, if_neg h2]
    exact ⟨fun h => absurd h (Finset.notMem_empty r), fun h => by
      cases r; exact absurd h h2; exact absurd h h1⟩

theorem available (g : Ctx) (S : Finset (Dist g)) :
    ∃ p : Proto g, kept g p.val = S.biUnion need ∧ ∀ d ∈ S, ∃ sigma : Set Rec,
      sigma ⊆ maint g p ∧ suff g p sigma d ∧ uses g p d sigma := by
  refine ⟨⟨wordOfSet g (S.biUnion need), Set.mem_univ _⟩, kept_wordOfSet g _, fun d hd => ?_⟩
  refine ⟨maint g ⟨wordOfSet g (S.biUnion need), Set.mem_univ _⟩, subset_rfl, ?_, trivial⟩
  show (↑(need d) : Set Rec) ⊆ (↑(kept g (wordOfSet g (S.biUnion need))) : Set Rec)
  rw [kept_wordOfSet]
  exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem need hd)

theorem cost_eq_card (g : Ctx) (S : Finset (Dist g)) :
    APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S
      = ((S.biUnion need).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes g) (calibration g) (maint g)
    (suff g) (uses g) (fun p : Proto g => kept g p.val) need
    (fun p => by
      show (((kept g p.val).card : NNReal) : ℝ) = ((kept g p.val).card : ℝ)
      rw [NNReal.coe_natCast])
    (fun _ => rfl) (fun _ _ _ h => h) S (available g S)

theorem told_apart (ret : Bool) (g : Ctx) :
    APFB02.ToldApart (K ret g) (fun (d : Dist g) (x : G) => d.val x) := by
  intro x y h
  have e : x = y := here_inj g x y (h (dMd g)) (h (dSd g))
  rw [e]

theorem every_combination_held (g : Ctx) :
    APFB02.EveryCombinationHeld (fun (d : Dist g) (x : G) => d.val x) := by
  cases g
  · intro S v
    refine ⟨(v (dMd Ctx.A), v (dSd Ctx.A)), fun e _ => ?_⟩
    obtain ⟨d, hd⟩ := e
    rcases hd with rfl | rfl
    · rfl
    · rfl
  · intro S v
    refine ⟨(!(v (dMd Ctx.B)), v (dSd Ctx.B)), fun e _ => ?_⟩
    obtain ⟨d, hd⟩ := e
    rcases hd with rfl | rfl
    · show (!(!(v (dMd Ctx.B)))) = v (dMd Ctx.B)
      rw [Bool.not_not]
    · rfl

end APFPaper5.Worlds.PassWorld
