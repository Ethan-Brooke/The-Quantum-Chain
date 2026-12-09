/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_Worlds_occupant_detail
title: The eight declared forms hold in a world where the occupant's protocol is admitted once and not twice; and in World U the two objects are merged at a state the hold never brings back
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Thm_APFPaper5_Worlds_eight_hold. The author's question of 2026-11-13 ("Is what's missing a detail
 about the occupant?"). Project memo MEMO_first_pullbacks_2026-11-13 (sibling seat): the endpoint bridge of
 the occupant theorem does not follow from B01 and B06; Paper 1 Supplement v9.28:7101 and 1883 as cited
 there (not reopened by this seat).
consumes_inputs: none as hypotheses. The eight declared forms are proved of supplied data, which certifies
 nothing about the physical inputs.
statement: (world_once_only) there is a continuation relation on the supplied data for which all eight
 declared forms hold, the occupant's state admits the protocol word, and it does not admit the protocol
 word twice.
 (world_U_merged_state_never_returns) in World U no nonempty word brings the raw state false back to its
 own physical object.
 (world_U_kept_state_returns) and every word brings the raw state true back.
reading: the declared forms say the occupant's protocol is admitted once. They do not say it can be taken
 again. And the hold of World U that cannot be undone fails only at a state it does not bring back.
not_claimed: independence from the inputs as the author means them; any K.
-/
import Theorems.Thm_APFPaper5_Worlds_eight_hold

set_option autoImplicit false
namespace APFPaper5.Worlds

theorem world_once_only :
    ∃ Cont : Bool → List Bool → Prop,
      EightHoldOn Cont ∧ Cont true [true] ∧ ¬ Cont true [true, true] := by
  obtain ⟨Cont, hCont⟩ : ∃ Cont : Bool → List Bool → Prop,
      ∀ x w, Cont x w ↔ ((x = true ∧ w.length ≤ 1) ∨ w = []) :=
    ⟨fun x w => (x = true ∧ w.length ≤ 1) ∨ w = [], fun _ _ => Iff.rfl⟩
  have hstep : Cont true [true] := (hCont _ _).mpr (Or.inl ⟨rfl, by decide⟩)
  have hdiff : Cont true ≠ Cont false := by
    intro h
    have t : Cont false [true] := by
      rw [← h]
      exact hstep
    rcases (hCont _ _).mp t with ⟨h1, _⟩ | h2
    · exact Bool.false_ne_true h1
    · exact List.cons_ne_nil _ _ h2
  refine ⟨Cont, eight_hold_of_two_objects Cont hdiff hstep, hstep, ?_⟩
  intro h
  rcases (hCont _ _).mp h with ⟨_, h1⟩ | h2
  · exact absurd h1 (by decide)
  · exact List.cons_ne_nil _ _ h2

theorem world_U_merged_state_never_returns (u : List Bool) (hu : u ≠ []) :
    APFB01.physicalClass contU (afterU false u) ≠ APFB01.physicalClass contU false := by
  have e : afterU false u = true := if_neg hu
  rw [e]
  exact classes_differ contU contU_differ

theorem world_U_kept_state_returns (u : List Bool) : afterU true u = true := by
  by_cases hu : u = []
  · exact if_pos hu
  · exact if_neg hu

end APFPaper5.Worlds
