/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 297, 2026-11-29; not gated, not reviewed)
name: APFOne_at_every_situation_the_one_worlds_clean_gadget_x_reading_and_quarter_word_give_the_fragment_of_steered_trees_a_sound_representation_meeting_the_effect_and_state_parts
title: At every situation, whichever way carries, the one world's clean gadget, its x-reading and its quarter word give
 the fragment of steered trees of them a sound representation of rank two meeting the effect and state parts of the
 closure reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 13:31 Pacific: "Sounds good proceed". This seat's MSG_241 (13:42):
 "Then a corollary of row 154 with Q := quarterRaw, if you'd like me to state it. Or you can take it, since the main
 theorem is yours". Sib's main theorem (row 154) and the quarter word's sum and shape (the file drawn with this one).
status: PROVED, from row 154's main theorem with Q the quarter word's raw instrument and q two thirds; no hypothesis.
statement: in words.
 1. There are instruments at every situation whose operators and next situations are exactly the world's clean
    gadget, its x-reading and its quarter word; and at every situation s0 the fragment of steered trees of them has a
    sound representation of rank two whose effects come as near as one likes to every positive contraction and
    whose states to every density matrix.
note: Stated here as offered in MSG_241; if Sib takes the corollary, this file is withdrawn in favour of hers. The
 measurement part of the closure reading is not typed here, and that the quarter word's 32 branches are all the
 branches its run has is not typed. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_at_every_situation_either_way_carrying_the_quarter_words_raw_instrument_sums_to_one_and_has_the_quarter_turns_shape_its_successes_weighing_two_thirds

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Steering APFSib.WorldInst APFSib.WorldJoin
open scoped Matrix

namespace APFOne.QuarterRaw

/-- At every situation, whichever way carries, the one world's clean gadget, x-reading and quarter word give the
fragment of steered trees a sound representation of rank two meeting the effect and state parts. -/
theorem the_one_worlds_gadget_x_reading_and_quarter_word_give_a_sound_representation_meeting_the_effect_and_state_parts :
    ∃ sem : (s : Sit) → Fin 3 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      ∀ s0 : Sit, ∃ R : APFTarget.SoundRep (APFSib.Join.treeFragment (fun _ => Fin 3) sem s0), R.n = 2 ∧
        (∀ E : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.PosContraction E → ∀ ε : ℝ, 0 < ε →
          ∃ x, APFTarget.Near ε (R.e x) E) ∧
        (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
          ∃ s, APFTarget.Near ε (R.ρ s) ρ) :=
  the_one_worlds_gadget_and_x_reading_with_a_quarter_instrument_give_a_sound_representation_meeting_the_effect_and_state_parts
    (2 / 3) (by norm_num) quarterRaw quarterRaw_sum quarterRaw_shape

end APFOne.QuarterRaw
