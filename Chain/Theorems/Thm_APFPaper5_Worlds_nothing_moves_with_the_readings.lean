/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_nothing_moves_with_the_readings
title: A supplied world on four raw states in which the eight declared forms, B02 as revised, "told apart" and both readings of a hold are met, and the admitted word moves nothing
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
revision_note: "the eight declared forms" (EightHoldOn4) means the Lean forms as they stood at FOUNDATION_INPUTS
 revision 2026-10-04.1. B02's added sentence (revision 2026-11-14.1) is proved of the world separately.
source: supplied data (Def_APFPaper5_Worlds_FourStateWords). The readings are those of
 RULING_hold_readings_2026-11-14 (Def_APFB02_HoldOnDistinctions).
consumes_inputs: none as hypotheses. Declared forms, named clauses and adopted readings are PROVED of supplied
 data, which certifies nothing about the physical inputs.
statement: (APFB02.nothing_drawn_id, APFB02.still_held_after_id) a map that leaves every state as it is draws
 nothing, and B02's second sentence holds after it if it held before. (world_I_*) with the letter true acting
 as the identity on the four raw states of World C: the eight declared forms hold; B02 holds as revised; the
 two distinctions tell the states apart; the word [true] is admitted and takes each state to itself; nothing
 is drawn; every combination is still held after; and no state is moved.
reading: sentence IV, "something moves", does not follow from the eight declared forms, B02's added sentence,
 "told apart" and the two adopted readings of a hold together. World Q
 (Thm_APFPaper5_Worlds_holds_on_four_states) meets the same list and moves. So IV is independent of that list.
not_claimed: that the world is a physical context; independence from the inputs as the author means them. A2
 and BW hold here with one admissible configuration.
-/
import Theorems.Thm_APFPaper5_Worlds_holds_on_four_states

set_option autoImplicit false

theorem APFB02.nothing_drawn_id {X D : Type*} (reads : D → X → Bool) :
    APFB02.NothingDrawn reads (fun x => x) := by
  intro d
  have key : ∀ b : Bool, b = xor false b := by decide
  exact ⟨d, false, fun x => key (reads d x)⟩

theorem APFB02.still_held_after_id {X D : Type*} (reads : D → X → Bool)
    (hcube : APFB02.EveryCombinationHeld reads) :
    APFB02.StillHeldAfter reads (fun x => x) :=
  hcube

namespace APFPaper5.Worlds

theorem world_I_eight_hold : EightHoldOn4 (contOf (fun x => x) swapMap) :=
  eight_hold_of_four_objects _
    (contOf_inj (fun x => x) swapMap [] [false] (by decide))
    (by show dA (run4 (fun x => x) swapMap 3 [true]) = true; decide)

theorem world_I_meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contOf (fun x => x) swapMap) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  four_states_meet_B02_r2 _ world_I_eight_hold

theorem world_I_readings_hold_and_nothing_moves :
    EightHoldOn4 (contOf (fun x => x) swapMap) ∧
    APFB02.ToldApart (contOf (fun x => x) swapMap) (fun (d : Dist4) (x : Fin 4) => d.val x) ∧
    (∀ (x : Fin 4) (w : List Bool),
      contOf (fun x => x) swapMap x w ↔ contOf (fun x => x) swapMap x ([true] ++ w)) ∧
    APFB02.NothingDrawn (fun (d : Dist4) (x : Fin 4) => d.val x) (fun x => x) ∧
    APFB02.StillHeldAfter (fun (d : Dist4) (x : Fin 4) => d.val x) (fun x => x) ∧
    (∀ x : Fin 4, opposed4 x x = 0) :=
  ⟨world_I_eight_hold, four_states_told_apart _, word_acts (fun x => x) swapMap,
    APFB02.nothing_drawn_id _, APFB02.still_held_after_id _ four_states_every_combination,
    by decide⟩

end APFPaper5.Worlds
