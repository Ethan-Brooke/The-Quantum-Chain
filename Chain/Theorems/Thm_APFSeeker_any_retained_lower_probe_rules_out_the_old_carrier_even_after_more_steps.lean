/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_any_retained_lower_probe_rules_out_the_old_carrier_even_after_more_steps
title: A fourth record excludes the designated B01 carrier on every later aligned return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: A fourth record excludes the designated B01 carrier on every later aligned return. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_only_new_address_is_the_chosen_row_of_the_lower_first_way

set_option autoImplicit false

namespace Seeker.Probe262

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

theorem permanently (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {s t : Room} {w : W} (run : Executes step w s t)
    (i : Bool) (h : probeKey i ∈ charge w) :
    t.1.1 (address i) = true ∧ cls C t ≠ (alignTwo C hr site).carrier ∧
    ∀ v : W, ∀ z, Executes step v t z → cls C z ≠ (alignTwo C hr site).carrier := by
  have lit : t.1.1 (address i) = true :=
    (First224.bookLaw w run _).mpr (Or.inr h)
  refine ⟨lit,fun a => newKey i (Source241.noExtra C hc hr w run a h),?_⟩
  intro v z p e
  have q := (executes_append step w v s z).mpr ⟨t,run,p⟩
  have u := Source241.noExtra C hc hr (w.append v) q e
  rw [charge_append] at u
  exact newKey i (u (Finset.mem_union_left _ h))

theorem read (s t : Room) (i : Bool) :
    Executes step (ask i) s t ↔ s.1.1 (address i) = true ∧ t = s := by
  constructor
  · rintro ⟨q,⟨r,rfl⟩,h⟩
    exact ⟨r,Eq.symm h⟩
  · rintro ⟨r,rfl⟩
    exact ⟨_,⟨r,rfl⟩,rfl⟩

theorem oldSilent (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Room)
    (old : cls C s = (alignTwo C hr site).carrier) (i : Bool) :
    ¬ ∃ t, Executes step (ask i) s t := by
  rintro ⟨t,h⟩
  have e := (Source241.exactBook C hc hr old _).mp ((read _ _ _).mp h).1
  cases e

theorem oldKeyBound (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {w : W} (go : Executes step w x y)
    (old : cls C y = (alignTwo C hr site).carrier)
    (p : V3) (way side : Bool) (g : TiedGrid.Ctx) :
    (Sum.inl (TiedGrid.wayRec way g p side) : Rec gTwo) ∉ charge w := by
  intro h
  have u := Source241.noExtra C hc hr w go old h
  rw [keys,ServingMotion.original_records] at u
  simp [inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec] at u

end Seeker.Probe262
