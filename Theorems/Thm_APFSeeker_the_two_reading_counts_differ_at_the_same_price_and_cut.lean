/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_the_two_reading_counts_differ_at_the_same_price_and_cut
title: The same paid cut supports two distinct response counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The 188 exact count and the 68-state table on the expression alternative.
statement: Preparation and suffix admission use the original launch. Different requests name different actual words. Both counts use one final positive test.
-/
import Theorems.Thm_APFSeeker_the_alternative_first_sign_response_is_a_full_original_trial
import Theorems.Thm_APFSeeker_68_preparations_separate_on_the_wide_ring

set_option autoImplicit false

namespace Seeker.Sign189

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)


theorem altCount {T : Type} [Fintype T] (f : List (Fin 3) → T)
    (ok : ∀ u w, f u = f w → reply u = reply w) : 68 ≤ Fintype.card T := by
  obtain ⟨p,sep⟩ := lower68
  have inj : Function.Injective (fun i => f (p i)) := by
    intro i j h
    exact sep (ok _ _ h)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem exactPaid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) :
    (∃ code : List (Fin 3) → Fin 68, ∃ read : Fin 68 → List (Fin 3) → Bool,
      ∀ u v, read (code u) v = true ↔
        InClass C gTwo (launch b) ⟨gTwo,offer n u v⟩) ∧
    (∀ (T : Type) [Fintype T] (f : List (Fin 3) → T)
        (read : T → List (Fin 3) → Prop),
      (∀ u v, read (f u) v ↔ InClass C gTwo (launch b) ⟨gTwo,offer n u v⟩) →
        68 ≤ Fintype.card T) := by
  have q (u v : List (Fin 3)) := (trial C hc hr b n hp u v).2.2.2.2.2.2.1
  constructor
  · obtain ⟨code,read,ok⟩ := upper68
    refine ⟨code,read,fun u v => ?_⟩
    rw [ok,q]
  · intro T inst f read ok
    apply altCount f
    intro u w h
    funext v
    apply Bool.eq_iff_iff.mpr
    have check (z : List (Fin 3)) := (ok z v).trans (q z v)
    rw [← check u,← check w,h]


theorem compareSize (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0) :
    (∃ f : List (Fin 3) → Fin 68, ∃ read : Fin 68 → List (Fin 3) → Bool,
      ∀ u v, read (f u) v = true ↔ InClass C gTwo (launch b) ⟨gTwo,offer n u v⟩) ∧
    ¬ ∃ f : List (Fin 3) → Fin 128, ∃ read : Fin 128 → List (Fin 3) → Prop,
      ∀ u v, read (f u) v ↔ InClass C gTwo (launch b) ⟨gTwo,Origin188.probeAt n u v⟩ := by
  refine ⟨(exactPaid C hc hr b n hp).1,?_⟩
  rintro ⟨f,read,ok⟩
  have h := (Origin188.exactPaid C hc hr b n hp).2 _ f read ok
  rw [Fintype.card_fin] at h
  omega

end Seeker.Sign189
