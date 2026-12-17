/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_the_whole_traveling_field_depends_only_on_the_sum_of_the_two_command_counts_modulo_four
title: The full traveling field factors through the sum of the chosen turns modulo four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: The full traveling field factors through the sum of the chosen turns modulo four.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_three_ticks_carry_the_served_amplitude_outward_on_the_same_paid_trial

set_option autoImplicit false

namespace Seeker.Dual238

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)

theorem turnedGrid (j : Fin 2) (s : Room) (n : ℕ) :
    (adjust j true s n).1.2 = APFOne.turnField^[n] s.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    rfl

theorem carryGrid (j : Fin 2) (s : Room) (n : ℕ) :
    (sent (adjust j true s n)).1.2 = APFOne.turnField^[n] (sent s).1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    change tickSecond 0 (tickSecond 2 (tickSecond 1
      (APFOne.turnField (adjust j true s n).1.2))) = _
    rw [through,through,through]
    rfl

theorem fourGrid : APFOne.turnField^[4] = id := by
  funext F p q
  exact Prod.ext
    (congrFun APFSib.Links.iTurn_iterate_four (F p q).1)
    (congrFun APFSib.Links.iTurn_iterate_four (F p q).2)

theorem reduceGrid (m : ℕ) :
    APFOne.turnField^[m] = APFOne.turnField^[m % 4] := by
  conv_lhs => rw [← Nat.mod_add_div m 4]
  rw [Function.iterate_add,Function.iterate_mul,fourGrid,Function.iterate_id,Function.comp_id]

theorem finalGrid (k j : Fin 2) (s : Room) (a b : Signs) :
    (landed k j a b true s).1.2 =
      APFOne.turnField^[(clicks b + clicks a) % 4] (sent s).1.2 := by
  unfold landed tuned harbor
  rw [turnedGrid,tuned,carryGrid,← Function.iterate_add_apply,reduceGrid]

theorem reversedGrid (k j : Fin 2) (s : Room) (a b : Signs) :
    (landed k j a b true s).1.2 = (landed j k b a true s).1.2 := by
  rw [finalGrid,finalGrid,Nat.add_comm]

theorem sameIndex (a b : Signs) :
    (clicks b + clicks a) % 4 = clicks (unpack (result false a b)) := by
  rcases a with ⟨u,v⟩
  rcases b with ⟨r,t⟩
  cases u <;> cases v <;> cases r <;> cases t <;> decide

theorem equalField (k j k' j' : Fin 2) (s : Room) (a b c d : Signs)
    (h : result false a b = result false c d) :
    (landed k j a b true s).1.2 = (landed k' j' c d true s).1.2 := by
  rw [finalGrid,finalGrid,sameIndex,sameIndex,h]

end Seeker.Dual238
