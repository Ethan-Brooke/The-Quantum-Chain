/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_the_two_first_way_laps_return_the_localized_pair_to_home
title: The previously localized pair returns to the first home slice after a second lap
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: The previously localized pair returns to the first home slice after a second lap. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheComplementAtTheOriginalPairWrite

set_option autoImplicit false

namespace Seeker.Remainder269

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

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open Seeker.Source242 (transpose)
open Seeker.Home263 (lapOne)

theorem backSlice (j : Joint2) :
    lapOne (lapOne (onlyAtJ site site j)) site = onlyAtJ site site (joint (0,-4) j) site := by
  have mirror (F : JField) : transpose (lapOne F) = fly (transpose F) := rfl
  have flip : transpose (onlyAtJ site site j) = onlyAtJ site site (swapJ j) := by
    funext p q
    simp only [transpose,onlyAtJ,and_comm]
    split <;> rfl
  have off (k : Fin 3) (F : JField) (q : V3) (h : ∀ p, F p q = zeroJ) :
      ∀ p, tickFirst k F p q = zeroJ := by
    intro p
    simp [tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,h,zeroJ]
  funext q
  by_cases hq : q = site
  · subst q
    have h := congrFun (congrFun (mirror (lapOne (onlyAtJ site site j))) site) site
    conv at h => rhs; rw [mirror,flip]
    change swapJ (lapOne (lapOne (onlyAtJ site site j)) site site) = Raw267.echo (swapJ j) at h
    rw [Raw267.returnAll] at h
    have b := congrArg swapJ h
    rw [show onlyAtJ site site (joint (0,-4) j) site site = joint (0,-4) j by simp [onlyAtJ]]
    have s (k : Joint2) : swapJ (swapJ k) = k := rfl
    rw [s] at b
    exact b
  · have zero (p : V3) : onlyAtJ site site j p q = zeroJ := by simp [onlyAtJ,hq]
    have clear (F : JField) (h : ∀ p, F p q = zeroJ) : ∀ p, lapOne F p q = zeroJ :=
      off 0 _ _ (off 2 _ _ (off 1 _ _ h))
    rw [clear _ (clear _ zero)]
    simp [onlyAtJ,hq]

theorem lapField (x : Room) : (afterLap true x).1.2 = lapOne x.1.2 := rfl

theorem secondReturn (x : Room) (j : Joint2) (loc : x.1.2 = onlyAtJ site site j) :
    here (six (afterLap true (afterLap true x))) = joint (-16,0) j := by
  have eq : (afterLap true (afterLap true x)).1.2 site =
      onlyAtJ site site (joint (0,-4) j) site := by
    rw [lapField,lapField,loc,backSlice]
  rw [Raw267.atCut _ _ eq]
  apply Prod.ext <;> apply Num4.ext <;> simp [joint,num,cmul] <;> ring

end Seeker.Remainder269
