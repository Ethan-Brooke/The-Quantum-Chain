/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_the_mixed_second_way_slice_vanishes_exactly_when_the_original_slice_vanishes
title: The reflected combination keeps exactly the vanishing slices at every second clock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: The reflected combination keeps exactly the vanishing slices at every second clock. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheSecondWayReflectionWithAQuarterTurnAndThePermittedContacts

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)

theorem mirrorTwice (q : V3) : mirror (mirror q) = q := by
  simp [mirror]

theorem cancelBoth (a : Fin 3) (u v : Num4)
    (p : plusI u (spin a v) = ⟨0,0,0,0⟩)
    (q : plusI v (spin a u) = ⟨0,0,0,0⟩) :
    u = ⟨0,0,0,0⟩ := by
  fin_cases a <;> simp [plusI,spin] at p q <;> apply Num4.ext <;> dsimp <;> omega

theorem occupied (a : Fin 3) (f : V3 → Num4) :
    (∃ q, blend a f q ≠ ⟨0,0,0,0⟩) ↔ ∃ q, f q ≠ ⟨0,0,0,0⟩ := by
  constructor
  · rintro ⟨q,h⟩
    by_contra! hz
    apply h
    unfold blend reflectAt
    rw [hz q,hz (mirror q)]
    fin_cases a <;> rfl
  · rintro ⟨q,h⟩
    by_contra! hz
    apply h
    apply cancelBoth a _ (f (mirror q)) (hz q)
    have t := hz (mirror q)
    unfold blend reflectAt at t
    rw [mirrorTwice] at t
    exact t

theorem firstOpen (a : Fin 3) (F : JField) (p : V3) (s : Bool) :
    TwoWaysGrid.openFirstAt p s (mix a F) ↔ TwoWaysGrid.openFirstAt p s F := by
  cases s
  · exact occupied a (fun q => (F p q).2)
  · exact occupied a (fun q => (F p q).1)

end Seeker.Contact272
