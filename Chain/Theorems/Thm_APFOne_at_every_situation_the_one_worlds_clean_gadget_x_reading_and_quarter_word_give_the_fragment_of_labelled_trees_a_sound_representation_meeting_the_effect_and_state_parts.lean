/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 299, 2026-11-29; not gated, not reviewed)
name: APFOne_at_every_situation_the_one_worlds_clean_gadget_x_reading_and_quarter_word_give_the_fragment_of_labelled_trees_a_sound_representation_meeting_the_effect_and_state_parts
title: At every situation, whichever way carries, the one world's clean gadget, its x-reading and its quarter word give
 the fragment of labelled trees of them a sound representation of rank two meeting the effect and state parts of the
 closure reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 18:27 Pacific: "Go". Sib's coordination NOTE (15:55), piece M4: "The
 builder's restatement of row 156 on ltreeFragment comes first, as he offered." Sib's labelled trees (M0: the main
 theorem for ltreeFragment) and her assembly (row 154: the instruments at every situation and their shapes, whose
 proof this one follows step for step). This seat's quarter word (row 155: quarterRaw, quarterRaw_sum,
 quarterRaw_shape) and its 32 branches as all of its run (row 157).
status: PROVED, from the files named; no hypothesis.
statement: in words.
 1. There are instruments at every situation whose operators and next situations are exactly the world's clean
    gadget, its x-reading and its quarter word; and at every situation s0 the fragment whose measurements are the
    labelled trees of them has a sound representation of rank two whose effects come as near as one likes to every
    positive contraction and whose states to every density matrix.
note: This is row 156 restated on the labelled trees, whose measurements have any number of outcomes. The measurement
 part of the closure reading is not claimed: for instruments of these three shapes alone it fails (Sib's MSG_246,
 checked in this seat's MSG_247). It is pieces M1 to M4 of Sib's plan, with the world's weak gadget added. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that
 K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_at_every_situation_either_way_carrying_the_quarter_words_raw_instrument_sums_to_one_and_has_the_quarter_turns_shape_its_successes_weighing_two_thirds
import Theorems.Thm_APFSib_a_labelled_trees_outcomes_have_effects_summing_to_one_and_the_fragment_of_labelled_trees_has_a_sound_representation_meeting_the_effect_and_state_parts

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw
open scoped Matrix

namespace APFOne.QuarterRaw

/-- At every situation, whichever way carries, the one world's clean gadget, x-reading and quarter word give the
fragment of labelled trees a sound representation of rank two meeting the effect and state parts. -/
theorem the_one_worlds_gadget_x_reading_and_quarter_word_give_the_labelled_trees_a_sound_representation_with_the_effect_and_state_parts :
    ∃ sem : (s : Sit) → Fin 3 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      ∀ s0 : Sit, ∃ R : APFTarget.SoundRep (APFSib.Measure.ltreeFragment (fun _ => Fin 3) sem s0), R.n = 2 ∧
        (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
          ∃ x, APFTarget.Near ε (R.e x) E) ∧
        (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
          ∃ s, APFTarget.Near ε (R.ρ s) ρ) := by
  refine ⟨fun s => ![
      ⟨(gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).n,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).K,
        (gadgetRaw (gAxis s.2.1) (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2)
          (scale (gTotal s)) s).next,
        gadget_complete _ _ _ _ _ _ (normSq_scale _ (gTotal_pos s))⟩,
      ⟨(xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).n,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).K,
        (xreadRaw (s.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (qAxis s.2.1)
          (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2 (readCoin s.2.1 s.2.2) (scale 8)
          (fun q => (s.1, s.2.1 + 1, q))).next,
        xread_complete _ _ _ _ _ _ _ _ (readCoin_fit s.2.1 s.2.2).1 (readCoin_fit s.2.1 s.2.2).2.1
          (normSq_scale 8 (by norm_num))⟩,
      ⟨(quarterRaw s).n, (quarterRaw s).K, (quarterRaw s).next, quarterRaw_sum s⟩],
    fun s => (worldGadget_eq s).symm, fun s => (worldXread_eq s).symm, fun _ => rfl, fun s0 => ?_⟩
  refine APFSib.Measure.the_fragment_of_labelled_trees_has_a_sound_representation_with_the_effect_and_state_parts
    (2 / 3) (by norm_num) ?_ ?_ ?_ s0
  · intro s
    obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
    obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB hfree
      (normSq_scale _ (gTotal_pos s))
    exact ⟨0, wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · intro s
    obtain ⟨hA, hB, hv⟩ := readCoin_fit s.2.1 s.2.2
    obtain ⟨v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩ := xread_reading_shape (s.2.1 + 1) (qAxis s.2.1)
      (APFOne.TubeForm.tubeFormLinks (s.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis s.2.1)) s.2.2
      (readCoin s.2.1 s.2.2) (scale 8) (fun q => (s.1, s.2.1 + 1, q)) hA hB hv (normSq_scale 8 (by norm_num))
    exact ⟨1, v, wR, pos, x, h1, h2, h3, h4, h5, h6⟩
  · intro s
    obtain ⟨m, m', e, Qm, wS, α, β, wM, Wm, h⟩ := quarterRaw_shape s
    exact ⟨2, m, m', e, Qm, wS, α, β, wM, Wm, h⟩

end APFOne.QuarterRaw
