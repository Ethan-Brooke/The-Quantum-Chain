/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_the_held_signs_turn_before_the_write_and_the_spectator_memory_can_be_restored
title: Both rings settle and the selected reading turns before the field is focused
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: Both rings settle and the selected reading turns before the field is focused. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonRawTurnAndTheEarlierFieldControl

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

open APFMark.Inside (drawCell runWire)
open LawsOfForm

theorem constantForm (m : Memory) (a : Form) :
    drawCell twoModulators.dims m (embed a) = a := by
  induction a <;> simp_all [drawCell,embed]

theorem resetRun (s : Room) :
    Executes step reset s (s.1,named83) ∧ charge reset ⊆ keys := by
  have val : runWire twoModulators.dims resetWire s.2 = named83 :=
    Prod.ext (funext fun _ => constantForm s.2 _) (funext fun _ => constantForm s.2 _)
  refine ⟨⟨(s.1,named83),⟨trivial,Prod.ext rfl val.symm⟩,rfl⟩,?_⟩
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators resetWire)) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Dispatch.wireCost resetWire

end Seeker.Raw243
