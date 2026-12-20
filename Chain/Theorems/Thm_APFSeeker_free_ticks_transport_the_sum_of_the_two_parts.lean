/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_free_ticks_transport_the_sum_of_the_two_parts
title: The field sum passes through every tick of the delayed route
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: The field sum passes through every tick of the delayed route. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_parts_account_for_every_field_entry_and_their_squared_weights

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

theorem firstAdd (k : Fin 3) (F G : JField) :
    tickFirst k (addField F G) = addField (tickFirst k F) (tickFirst k G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp only [tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,addField,jadd,nadd] <;> ring

theorem along (F : JField) :
    addField (late (kept F)) (late (rest F)) = late F := by
  have a (A B : JField) : late (addField A B) = addField (late A) (late B) := by
    simp only [late,Home263.lapOne,fly,firstAdd,Home100.additiveTick]
  rw [← a,splitField]

theorem lateAs (x : Room) :
    here (six (afterLap true x)) = late x.1.2 site site := by
  change fly (fly (Home263.lapOne x.1.2)) site site = _
  rfl

theorem lateEmpty (x : Room) (j : Joint2) (hj : x.1.2 = onlyAtJ site site j) :
    late x.1.2 site site = zeroJ :=
  (lateAs x).symm.trans (Balance268.emptyAfter x j hj)

theorem apart (x : Room) :
    late (kept x.1.2) site site = zeroJ ∧
    late (rest x.1.2) site site = here (six (afterLap true x)) := by
  have h : late (kept x.1.2) site site = zeroJ :=
    lateEmpty ((x.1.1,kept x.1.2),x.2) (gainPair false (here x)) rfl
  refine ⟨h,?_⟩
  have eq := congrFun (congrFun (along x.1.2) site) site
  change jadd (late (kept x.1.2) site site) (late (rest x.1.2) site site) = _ at eq
  rw [h] at eq
  have hz (j : Joint2) : jadd zeroJ j = j := by simp [jadd,zeroJ,nadd]
  rw [hz] at eq
  exact eq.trans (lateAs x).symm

end Seeker.Remainder269
