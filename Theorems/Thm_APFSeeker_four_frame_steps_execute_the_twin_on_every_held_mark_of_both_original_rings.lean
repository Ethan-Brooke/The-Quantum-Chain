/-
APF Foundation Ledger — private research, Seeker 206
name: APFSeeker_four_frame_steps_execute_the_twin_on_every_held_mark_of_both_original_rings
title: Four frame steps execute the twin on all sixteen held gate readings with the same three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, Sib's E4 half turn and Builder pass 760 on the two hands.
statement: Four frame steps execute the twin on all sixteen held gate readings with the same three keys. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_supports_the_frame_and_both_endpoint_readings
import Definitions.Def_APFSib_TheRenamingOfE4sEightMarksThatExchangesItsTwoHalves

set_option autoImplicit false

namespace Seeker.Mass206

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)

theorem twinTable : ∀ (p : Fin 4) (i : Fin 8),
    eight (p+2) i = eight p (halfTurnRenaming i) := by decide +kernel

theorem gateAt {s : Room} {a : Pair} (h : paired s a) (k : Fin 2) (i : Fin 8) :
    Cells151.bit s (.inr (Timed150.j k i)) =
      eight (if k = 0 then a.1 else a.2) i := by
  have e : Domain089.context89 s.2 k =
      (Interface149.input (if k = 0 then a.1 else a.2),
      eight (if k = 0 then a.1 else a.2)) := by
    fin_cases k
    · exact h.1
    · exact h.2
  exact (Timed150.rawGate k i s).trans (congrFun (congrArg Prod.snd e) i)

theorem actualTwin {C : NNReal} {hr : Respects C} {b : Bool}
    {w : LocalWord} {s : Room} {a : Pair} (h : served C hr b w s a) :
    Complete C hr b (runFrame w 4) (mirror^[4] s) ∧
    (∀ (k : Fin 2) (i : Fin 8),
      Cells151.bit (mirror^[4] s) (.inr (Timed150.j k i)) =
      Cells151.bit s (.inr (Timed150.j k (halfTurnRenaming i)))) ∧
    (InClass C gTwo (launch b) ⟨gTwo,(runFrame w 4).append
      (Cells151.readCell (.inr (Timed150.j 0 3)))⟩ ↔
      ¬ InClass C gTwo (launch b) ⟨gTwo,w.append
      (Cells151.readCell (.inr (Timed150.j 0 3)))⟩) := by
  have z := (frameRun h 4).1
  have e : spin^[4] a = (a.1+2,a.2+2) :=
    (by decide +kernel : ∀ x : Pair, spin^[4] x = (x.1+2,x.2+2)) a
  rw [e] at z
  refine ⟨z.1,?_,?_⟩
  · intro k i
    rw [gateAt z.2.2,gateAt h.2.2]
    split <;> exact twinTable _ _
  · rw [(testSign z 0 3).1,(testSign h 0 3).1]
    exact (by decide +kernel : ∀ p : Fin 4, eight (p+2) 3 = true ↔ ¬ eight p 3 = true) a.1

end Seeker.Mass206
