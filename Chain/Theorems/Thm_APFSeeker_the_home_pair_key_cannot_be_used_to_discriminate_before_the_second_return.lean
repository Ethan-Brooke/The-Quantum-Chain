/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_home_pair_key_cannot_be_used_to_discriminate_before_the_second_return
title: The original home pair stays unavailable throughout the window for every word using no other grid key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: The original home pair stays unavailable throughout the window for every word using no other grid key. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_second_home_slice_is_empty_at_either_arrival

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

open APFPaper6.TwoWaysGrid (zeroJ)

theorem preserve {g h : Ctx} (f : Fr g h) {x : St g}
    (r : runs f x) (e : vacant x) (w : beforeReturn f)
    (u : homeOnly (keptFrag gTwo g h f)) : vacant (act f x) := by
  cases f with
  | marks => exact ⟨e.1,e.2⟩
  | knockBoth =>
    refine ⟨e.1,?_⟩
    intro k p
    change APFOne.turnJ (x.1.2 p site) = zeroJ
    rw [e.2 k p]
    rfl
  | @grid a a' b f =>
    have key (j : TiedGrid.Rc) (use : j ∈ TiedGrid.kf f) : j = Write259.key :=
      u j (Finset.mem_map.mpr ⟨j,use,rfl⟩)
    cases f with
    | rd side p s | mk side p s =>
      have bad := key (TiedGrid.wayRec side a p s) (Finset.mem_singleton_self _)
      cases bad
    | rdPair p s =>
      have lit : x.1.1 (TiedGrid.pairRec a p s) = true := r
      rw [e.1 _] at lit
      contradiction
    | mkPair p s =>
      have j := key (TiedGrid.pairRec a p s) (Finset.mem_singleton_self _)
      have ha : p = site ∧ a.2 = 0 ∧ s = false := by
        simp [Write259.key,TiedGrid.pairRec] at j
        exact ⟨j.1,j.2.2.1,j.2.2.2⟩
      obtain ⟨rfl,t,rfl⟩ := ha
      change TwoWaysGrid.gainPair false (x.1.2 site site) ≠ zeroJ at r
      rw [e.2 t site] at r
      exact (r rfl).elim
    | tick1 =>
      exact ⟨e.1,fun k => firstKeeps x.1.2 (a.1+1) (e.2 k)⟩
    | tick2 =>
      have ne : a.2 + 1 ≠ 0 := w
      exact ⟨e.1,fun k => (ne k).elim⟩

theorem across {g h : Ctx} (v : Word Fr g h) {x : St g} {y : St h}
    (e : vacant x) (w : window v) (u : homeOnly (charge v))
    (r : Executes step v x y) : vacant y := by
  induction v with
  | nil => cases r; exact e
  | cons f v ih =>
    obtain ⟨_,⟨ok,rfl⟩,next⟩ := r
    have a := preserve f ok e w.1 (fun j k => u j (Finset.mem_union_left _ k))
    exact ih a w.2 (fun j k => u j (Finset.mem_union_right _ k)) next

theorem oldKeys {g : Ctx} (C : NNReal) (m : Memory) (i j : Bool)
    (v : Word Fr gTwo g) (w : window v) (u : homeOnly (charge v))
    (a : Gate258.offered C m i v) :
    Gate258.offered C m j v ∧ ∀ k : TiedGrid.Rc, (Sum.inl k : Rec gTwo) ∉ charge v := by
  obtain ⟨z,r⟩ := ((Gate258.admission C m i v).mp a).1
  have b := (across v (atEither m i) w u r).1
  exact ⟨(Gate258.repeatOffer C m i j v a r b).1,Gate258.noGridKey v r b⟩

end Seeker.Order264
