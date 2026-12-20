/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_original_field_at_both_service_entries_has_the_asymmetric_support
title: One occupied corner and all five empty images persist through to the incoming cut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: One occupied corner and all five empty images persist through to the incoming cut. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_second_lap_focuses_each_whole_row_at_the_second_home

set_option autoImplicit false

namespace Seeker.Persistence270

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

open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)

theorem seeSix (p : V3) (x : Room) (j : Joint2)
    (h : x.1.2 p = onlyAtJ site site j site) :
    (six x).1.2 p site = joint (0,-4) j := by
  have hop (k : Fin 3) (F G : JField) (e : F p = G site) :
      tickSecond k F p = tickSecond k G site := by
    funext q
    simp only [tickSecond,e]
  have go (F G : JField) (e : F p = G site) : fly F p = fly G site :=
    hop 0 _ _ (hop 2 _ _ (hop 1 _ _ e))
  have u := congrFun (go _ _ (go _ _ h)) site
  exact u.trans (Raw267.returnAll j)

theorem offCenter (i : Bool) : corner i ∉ images i := by
  cases i <;> decide

theorem hit (m : Memory) :
    let k := outside true (joint (8,0) (packetAt (gainFor m false) false))
    k ≠ zeroJ ∧ joint (0,-4) k ≠ zeroJ := by
  rw [(Arrival255.coefficients m).2]
  generalize headRead (entrance m true) = r
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem bothCuts (m : Memory) (i : Bool) :
    apart i (start m i false).1.2 ∧ apart i (incoming m i false).1.2 := by
  let k := joint (8,0) (packetAt (gainFor m false) false)
  have row (p : V3) (hp : p ∈ corner i :: images i) :
      (start m i false).1.2 p = onlyAtJ site site (outside (decide (p = corner i)) k) site := by
    funext q
    rw [firstFocus m i p hp]
    by_cases eq : q = site
    · simp [onlyAtJ,eq,k]
    · simp [onlyAtJ,eq,outside,zeroJ,num,cmul]
  have yes := row (corner i) (by simp)
  rw [show decide (corner i = corner i) = true by simp] at yes
  have no (p : V3) (hp : p ∈ images i) :
      (start m i false).1.2 p = onlyAtJ site site zeroJ site := by
    have ne : p ≠ corner i := fun e => offCenter i (e ▸ hp)
    rw [row p (List.mem_cons_of_mem _ hp)]
    simp [ne,outside]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [yes,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    exact (hit m).1
  · intro p hp
    rw [no p hp,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  · rw [incoming,seeSix _ _ _ yes]
    exact (hit m).2
  · intro p hp
    rw [incoming,seeSix _ _ _ (no p hp)]
    rfl

end Seeker.Persistence270
