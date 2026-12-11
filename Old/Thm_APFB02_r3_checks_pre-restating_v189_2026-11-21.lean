/-
APF Foundation Ledger — theorem node DRAFT, PROPOSED (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not
 reviewed, not released)
name: APFB02_r3_checks
title: Which of this seat's supplied worlds meet the proposed form of B02 with its list complete: all but World T and World N
inputs_revision: 2026-11-14.1
proposed_for_inputs_revision: 2026-11-14.2 (NOT INSTALLED)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data of this seat's worlds. The proposed form Def_APF_B02_DeclaredInput_r3_proposed.
 FOUNDATION_INPUTS.json revision 2026-11-14.1, B02 (wording unchanged by the proposal). The author's
 direction of 2026-11-14 17:52 HST ("Proceed") to check that the supplied worlds still meet the fix.
consumes_inputs: none as hypotheses. A proposed declared form is PROVED or REFUTED of supplied data, which
 certifies nothing about the physical inputs.
statement: (world_C_meets_B02_r3, world_U_meets_B02_r3, world_S_meets_B02_r3, world_Q_meets_B02_r3,
 world_X_meets_B02_r3, world_M_meets_B02_r3, world_I_meets_B02_r3, turn_world_meets_B02_r3,
 pass_world_meets_B02_r3) Worlds C, U, S, Q, X, M and I, the turn world, and the pass world in both
 settings meet the proposed form. (world_N_fails_B02_r3) World N meets the form of revision 2026-11-14.1
 and fails the proposed one. (world_T_fails_B02_r3) World T fails both.
reading: the proposal is consistent with the other seven declared forms (each world named as meeting it
 also meets them; see the world's own file). What it excludes among these worlds is World N, the world
 built to show "told apart" was not derivable. Every independence result of passes 20 to 50 that rests on
 Worlds U, S, X, M, I and the pass world still stands under the proposed form.
not_claimed: anything about the other Claude seat's worlds (not checked here); World K (pass 45), which was
 never checked against B02's first sentence; that any world is a physical context.
-/
import Definitions.Def_APF_B02_DeclaredInput_r3_proposed
import Theorems.Thm_APFB02_told_apart_consistent
import Theorems.Thm_APFPaper5_Worlds_holds_on_four_states
import Theorems.Thm_APFPaper5_Worlds_nothing_moves_with_the_readings
import Theorems.Thm_APFPaper5_Worlds_turn_world_eight
import Theorems.Thm_APFPaper5_Worlds_pass_world_eight

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.Worlds

theorem two_object_worlds_told_apart (Cont : Bool → List Bool → Prop) :
    APFB02.ToldApart Cont (fun (d : Dist) (x : Bool) => d.val x) := by
  intro x y h
  have e : x = y := h ⟨id, rfl⟩
  rw [e]

theorem world_C_meets_B02_r3 :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contC) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  ⟨world_C_meets_B02_r2, fun _ => world_C_told_apart⟩

theorem world_U_meets_B02_r3 :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Bool) (Q := fun _ => List Bool)
      (P := fun _ => Proto) (Record := fun _ => Unit)
      (fun _ => contU) (fun _ d => d = id) maint suff uses :=
  ⟨world_U_meets_B02_r2, fun _ => two_object_worlds_told_apart contU⟩

theorem world_S_meets_B02_r3 :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Bool) (Q := fun _ => List Bool)
      (P := fun _ => Proto) (Record := fun _ => Unit)
      (fun _ => contS) (fun _ d => d = id) maint suff uses :=
  ⟨world_S_meets_B02_r2, fun _ => two_object_worlds_told_apart contS⟩

theorem four_states_meet_B02_r3 (Cont : Fin 4 → List Bool → Prop) (h8 : EightHoldOn4 Cont) :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => Cont) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  ⟨four_states_meet_B02_r2 Cont h8, fun _ => four_states_told_apart Cont⟩

theorem world_Q_meets_B02_r3 :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contOf quarterMap id) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  four_states_meet_B02_r3 _ world_Q_eight_hold

theorem world_X_meets_B02_r3 :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contOf mixMap swapMap) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  four_states_meet_B02_r3 _ world_X_eight_hold

theorem world_M_meets_B02_r3 :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contOf mergeMap swapMap) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  four_states_meet_B02_r3 _ world_M_eight_hold

theorem world_I_meets_B02_r3 :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contOf (fun x => x) swapMap) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  four_states_meet_B02_r3 _ world_I_eight_hold

theorem world_N_fails_B02_r3 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 3) (Q := fun _ => List Bool)
        (P := fun _ => Proto) (Record := fun _ => Unit)
        (fun _ => contT) (fun _ d => d = dLow) maint suffN usesN ∧
      ¬ APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Fin 3)
        (Q := fun _ => List Bool) (P := fun _ => Proto) (Record := fun _ => Unit)
        (fun _ => contT) (fun _ d => d = dLow) maint suffN usesN :=
  ⟨world_N_meets_B02_r2, fun h => world_N_not_told_apart (h.2 ())⟩

theorem world_T_fails_B02_r3 :
    ¬ APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => Fin 3) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contT) (fun _ d => d = dLow ∨ d = dHigh) maint3 suff3 uses3 := fun h =>
  world_T_fails_B02_r2 h.1

theorem turn_world_meets_B02_r3 :
    APFB02.B02SourceMeaning_r3 (Context := Unit) (X := fun _ => TurnWorld.St)
      (Q := fun g => WordFrom TurnWorld.Frag g) (P := TurnWorld.Proto)
      (Record := fun _ => TurnWorld.Rec)
      TurnWorld.K TurnWorld.Delta TurnWorld.maint TurnWorld.suff TurnWorld.uses :=
  ⟨TurnWorld.eight_hold.2.1, fun _ => TurnWorld.told_apart⟩

theorem pass_world_meets_B02_r3 (ret : Bool) :
    APFB02.B02SourceMeaning_r3 (Context := PassWorld.Ctx) (X := fun _ => PassWorld.G)
      (Q := fun g => WordFrom PassWorld.Frag g) (P := PassWorld.Proto)
      (Record := fun _ => PassWorld.Rec)
      (PassWorld.K ret) PassWorld.Delta PassWorld.maint PassWorld.suff PassWorld.uses :=
  ⟨(PassWorld.eight_hold ret PassWorld.Ctx.A).2.1, fun g => PassWorld.told_apart ret g⟩

end APFPaper5.Worlds
