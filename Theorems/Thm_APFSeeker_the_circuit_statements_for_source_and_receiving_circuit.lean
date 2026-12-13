/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_circuit_statements_for_source_and_receiving_circuit
title: Circuit in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Circuit152.lean and its original source and build records.
statement: Establishes circuit results for source and receiving circuit, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheCircuitForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFOne APFMark.Inside

open APFPaper1.Continuation

open Seeker.Dispatch (Room keys)

open Seeker.Identify150 (Source Gate eightWiring)

namespace Seeker.Circuit152

theorem lookup : ∀ i, address (slot i) = some i := by decide +kernel

theorem visibleSlot : ∀ i : Fin 8, slot ⟨i.val, by omega⟩ = Timed150.j 1 i := by decide +kernel

theorem drawnCell (s : Room) (j : Fin 18) :
    drawCell twoModulators.dims s.2 (cell j) = s.2.2 j :=
  a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 j

theorem outer (w : Fin 18 → Expr) (s : Room) :
    (act (native w) s).1 = s.1 ∧ (act (native w) s).2.1 = s.2.1 :=
  ⟨rfl,funext (a_listed_cell_drawn_is_that_cell twoModulators.dims s.2)⟩

theorem cheap (w : Fin 18 → Expr) :
    keptFrag gTwo gTwo gTwo (native w) ⊆ keys := Dispatch.wireCost _

theorem readTerm (s : Room) (a : Bool) (i : Fin 11) :
    value (drawCell twoModulators.dims s.2 (term a i)) = Hidden151.step a (state s) i := by
  have gate (j : Fin 11) : value (drawCell twoModulators.dims s.2 (output j)) = state s j :=
    congrArg value (drawnCell s (slot j))
  have inp : value (drawCell twoModulators.dims s.2 (constant a)) = a := by cases a <;> rfl
  have pair (x y : Expr) : value (drawCell twoModulators.dims s.2 (crossPair x y)) =
      nor2 (value (drawCell twoModulators.dims s.2 x)) (value (drawCell twoModulators.dims s.2 y)) := rfl
  fin_cases i <;> dsimp only [term] <;>
    first | exact (congrArg₂ nor2 inp (gate _)) | exact (congrArg₂ nor2 (gate _) (gate _))

theorem physicalUpdate (a : Bool) (s : Room) :
    state (act (pulse a) s) = Hidden151.step a (state s) := by
  funext i
  change value (drawCell _ s.2 ((address (slot i)).elim _ _)) = _
  rw [lookup]; exact readTerm s a i

theorem loaded (s : Room) (p : Prepare150.atPhase 0 s 0) :
    state (act load s) = Hidden151.held 0 := by
  have bit (i : Fin 8) : value (s.2.2 (Timed150.j 0 i)) = Interface149.eight 0 i :=
    (Timed150.rawGate 0 i s).trans (congrFun (congrArg Prod.snd p) i)
  have copy (j : Fin 18) : (act load s).2.2 j = s.2.2 (inlet j) :=
    drawnCell s (inlet j)
  funext i
  unfold state
  rw [copy]
  fin_cases i <;> first
    | exact bit 0 | exact bit 1 | exact bit 2 | exact bit 3
    | exact bit 4 | exact bit 5 | exact bit 6 | exact bit 7

end Seeker.Circuit152
