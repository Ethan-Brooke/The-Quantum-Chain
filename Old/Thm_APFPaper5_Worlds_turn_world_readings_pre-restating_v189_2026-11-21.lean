/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_turn_world_readings
title: In the turn world the four record sentences, "told apart", B02's second sentence and the two hold readings are met, and an admitted word that keeps no record moves the occupant one opposition, to the opposite in two steps, and back in four
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_TurnWorld). The readings checked are: the other Claude seat's
 four sentences on records and bills as recorded in RULING_calls_2026-11-14 (session EthanBrooke-01WrrBvv),
 in the shapes of its Thm_APFPaper1_Cont_sum_keep_worlds and Thm_APFPaper1_familyCost_count; "told apart"
 (2026-11-14 03:12 HST); the two hold readings (RULING_hold_readings_2026-11-14); sentence IV as read at
 15:41 HST (RULING_moves_said_of_the_occupant_2026-11-14). FOUNDATION_INPUTS B02's second sentence is proved
 of the data.
consumes_inputs: none as hypotheses. Readings and one input sentence are PROVED of supplied data, which
 certifies nothing about the physical inputs.
statement: (sum_holds, keep_holds, after_holds, capacity_holds, empty_keeps_nothing) the bill of a word is
 the sum of the costs of the records it keeps; a step erases nothing; what a word keeps alone it keeps after
 another fragment; capacity does not shrink; the empty word keeps nothing. (available) every family has a
 protocol keeping exactly the records it needs. (cost_eq_card) so a family costs the number of records it
 needs. (told_apart) the two distinctions tell the states apart (different raw states have different
 profiles: profile_inj, a support lemma of the definition file). (every_combination_held) every combination of sides is held.
 (turn_admitted, turn_executes, turn_keeps_nothing) the one-fragment word of the turn is admitted at every
 state, takes each state to its quarter turn, and keeps no record. (nothing_drawn, still_held_after) the
 quarter turn meets both hold readings. (turn_moves_occupant_one_opposition, two_turns_reach_the_opposite,
 four_turns_return) at the occupant the turn changes dA and leaves dR; two turns change both; four turns
 return every state.
reading: a hold that moves does not clash with the record sentences: the turn keeps no record, so nothing is
 erased and the bill does not change.
not_claimed: that the turn is physically a hold; that a hold bills nothing in general. The eight declared
 forms on this data are in Thm_APFPaper5_Worlds_turn_world_eight.
-/
import Definitions.Def_APFPaper5_Worlds_TurnWorld
import Definitions.Def_APFB02_HoldOnDistinctions
import Definitions.Def_APFB02_ToldApart
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.Worlds.TurnWorld

theorem keptW_append {g h k : Unit} (w : Word Frag g h) (u : Word Frag h k) :
    keptW (w.append u) = keptW w ∪ keptW u := by
  induction w with
  | nil g =>
    show keptW u = ∅ ∪ keptW u
    rw [Finset.empty_union]
  | cons f w ih =>
    show fragRec f ∪ keptW (w.append u) = (fragRec f ∪ keptW w) ∪ keptW u
    rw [ih, Finset.union_assoc]

theorem sum_holds (g : Unit) (w : WordFrom Frag g) :
    calibration g (resource g w) = ∑ r ∈ kept g w, cost r := by
  show ((kept g w).card : NNReal) = ∑ _r ∈ kept g w, (1 : NNReal)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem keep_holds (g h k : Unit) (w : Word Frag g h) (f : Frag h k) :
    kept g ⟨h, w⟩ ⊆ kept g ⟨k, w.append (Word.single f)⟩ := by
  show keptW w ⊆ keptW (w.append (Word.single f))
  rw [keptW_append]
  exact Finset.subset_union_left

theorem after_holds (g h k : Unit) (f : Frag g h) (w : Word Frag h k) :
    kept h ⟨k, w⟩ ⊆ kept g ⟨k, Word.cons f w⟩ :=
  Finset.subset_union_right

theorem capacity_holds (g a : Unit) (_ : Word Frag g a) : C g ≤ C a := le_refl _

theorem empty_keeps_nothing (g : Unit) : kept g (nullWord g) = ∅ := rfl

theorem mem_kept_wBoth (r : Rec) : r ∈ kept () wBoth := by
  cases r <;> decide

theorem mem_kept_wA (r : Rec) : r ∈ kept () wA ↔ r = true := by
  cases r <;> decide

theorem mem_kept_wR (r : Rec) : r ∈ kept () wR ↔ r = false := by
  cases r <;> decide

theorem kept_wordOfSet (T : Finset Rec) : kept () (wordOfSet T) = T := by
  apply Finset.ext
  intro r
  unfold wordOfSet
  by_cases h1 : true ∈ T <;> by_cases h2 : false ∈ T
  · rw [if_pos h1, if_pos h2]
    exact ⟨fun _ => by cases r; exact h2; exact h1, fun _ => mem_kept_wBoth r⟩
  · rw [if_pos h1, if_neg h2, mem_kept_wA]
    exact ⟨fun e => e ▸ h1, fun h => by cases r; exact absurd h h2; rfl⟩
  · rw [if_neg h1, if_pos h2, mem_kept_wR]
    exact ⟨fun e => e ▸ h2, fun h => by cases r; rfl; exact absurd h h1⟩
  · rw [if_neg h1, if_neg h2]
    exact ⟨fun h => absurd h (Finset.notMem_empty r), fun h => by
      cases r; exact absurd h h2; exact absurd h h1⟩

theorem available (S : Finset Dist) :
    ∃ p : Proto (), kept () p.val = S.biUnion need ∧ ∀ d ∈ S, ∃ sigma : Set Rec,
      sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma := by
  refine ⟨⟨wordOfSet (S.biUnion need), Set.mem_univ _⟩, kept_wordOfSet _, fun d hd => ?_⟩
  refine ⟨maint () ⟨wordOfSet (S.biUnion need), Set.mem_univ _⟩, subset_rfl, ?_, trivial⟩
  show (↑(need d) : Set Rec) ⊆ (↑(kept () (wordOfSet (S.biUnion need))) : Set Rec)
  rw [kept_wordOfSet]
  exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem need hd)

theorem cost_eq_card (S : Finset Dist) :
    APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S
      = ((S.biUnion need).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes ()) (calibration ()) (maint ())
    (suff ()) (uses ()) (fun p : Proto () => kept () p.val) need
    (fun p => by
      show (((kept () p.val).card : NNReal) : ℝ) = ((kept () p.val).card : ℝ)
      rw [NNReal.coe_natCast])
    (fun _ => rfl) (fun _ _ _ h => h) S (available S)

theorem told_apart : APFB02.ToldApart (K ()) (fun (d : Dist) (x : St) => d.val x) := by
  intro x y h
  have e : x = y := Prod.ext (h dAd) (h dRd)
  rw [e]

theorem every_combination_held :
    APFB02.EveryCombinationHeld (fun (d : Dist) (x : St) => d.val x) := by
  intro S v
  refine ⟨(v dAd, v dRd), fun e _ => ?_⟩
  obtain ⟨d, hd⟩ := e
  rcases hd with rfl | rfl
  · rfl
  · rfl

theorem turn_executes (x y : St) : Executes step wTurn.2 x y ↔ y = quarter x := by
  have e : Executes step wTurn.2 x y ↔ runs Fr.t x ∧ y = act Fr.t x := executes_single Fr.t x y
  rw [e]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem turn_admitted (x : St) : K () x wTurn :=
  ⟨⟨quarter x, (turn_executes x (quarter x)).mpr rfl⟩, budget _ _⟩

theorem turn_keeps_nothing : kept () wTurn = ∅ := by decide

theorem nothing_drawn :
    APFB02.NothingDrawn (fun (d : Dist) (x : St) => d.val x) quarter := by
  intro d
  obtain ⟨d, hd⟩ := d
  rcases hd with rfl | rfl
  · refine ⟨dRd, true, fun x => ?_⟩
    show (!x.2) = xor true x.2
    rw [Bool.true_xor]
  · refine ⟨dAd, false, fun x => ?_⟩
    show x.1 = xor false x.1
    rw [Bool.false_xor]

theorem still_held_after :
    APFB02.StillHeldAfter (fun (d : Dist) (x : St) => d.val x) quarter := by
  intro S v
  refine ⟨(v dRd, !(v dAd)), fun e _ => ?_⟩
  obtain ⟨d, hd⟩ := e
  rcases hd with rfl | rfl
  · show (!(!(v dAd))) = v dAd
    rw [Bool.not_not]
  · rfl

theorem turn_moves_occupant_one_opposition :
    dA (quarter occ) ≠ dA occ ∧ dR (quarter occ) = dR occ := by decide

theorem two_turns_turn_both_over (x : St) : quarter (quarter x) = (!x.1, !x.2) := rfl

theorem two_turns_reach_the_opposite :
    dA (quarter (quarter occ)) = !(dA occ) ∧ dR (quarter (quarter occ)) = !(dR occ) := by decide

theorem four_turns_return (x : St) : quarter (quarter (quarter (quarter x))) = x := by
  obtain ⟨a, r⟩ := x
  cases a <;> cases r <;> rfl

end APFPaper5.Worlds.TurnWorld
