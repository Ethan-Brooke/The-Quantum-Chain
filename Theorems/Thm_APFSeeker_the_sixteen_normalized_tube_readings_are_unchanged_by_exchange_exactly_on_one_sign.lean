/-
APF Foundation Ledger — private research, Seeker 267
name: APFSeeker_the_sixteen_normalized_tube_readings_are_unchanged_by_exchange_exactly_on_one_sign
title: The normalized R4 readings at fixed addresses are exchange invariant exactly for a definite sign
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, APFOne, Reference252, Home263 and Order264.
statement: The normalized R4 readings at fixed addresses are exchange invariant exactly for a definite sign. Supplied original world and source. The source and native timing choices are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_exchange_preserves_the_joint_ray_exactly_for_the_two_exchange_signs
import Definitions.Def_APFSeeker_ExchangeAtFixedAddressesInTheSixteenReadings

set_option autoImplicit false

namespace Seeker.Raw267

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open APFSib.Place (toC cpart)
open APFOne.TwoPlaces

theorem zero : toC zeroJ = 0 := by
  funext ⟨i,l⟩
  fin_cases i <;> fin_cases l <;> apply Complex.ext <;> simp [toC,cpart,zeroJ]

theorem table (p q : V3) (j : Joint2) : unchanged p q j ↔ definite j := by
  by_cases k : j = zeroJ
  · subst j
    have e : swapJ zeroJ = zeroJ := rfl
    exact iff_of_true (by unfold unchanged; dsimp only; rw [e]; intros; rfl) (Or.inl e)
  have x : toC j ≠ 0 := fun e => k (inject (e.trans zero.symm))
  have y : toC (swapJ j) ≠ 0 := by
    intro e
    have g := congrArg swapJ (inject (e.trans zero.symm))
    exact k g
  exact (under_the_tube_form_at_every_two_places_the_sixteen_record_weights_tell_held_joints_apart_exactly_up_to_a_complex_multiple
    p q j (swapJ j) x y).trans (ray j)

end Seeker.Raw267
