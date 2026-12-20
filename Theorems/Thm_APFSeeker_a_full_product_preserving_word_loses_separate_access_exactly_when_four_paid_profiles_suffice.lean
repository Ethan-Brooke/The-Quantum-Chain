/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_a_full_product_preserving_word_loses_separate_access_exactly_when_four_paid_profiles_suffice
title: Four continuation profiles force loss of separate access whenever the joint product and full sector survive
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: Four continuation profiles force loss of separate access whenever the joint product and full sector survive. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFourPossibleContinuationProfilesAfterAProductPreservingClosingWord

set_option autoImplicit false

namespace Seeker.Product311
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

theorem reflects {C : NNReal} {hr : Respects C} {x base s t : Room} {u i j : Local}
    (cl : closing C hr x base u) (a : paid C hr x i s) (b : paid C hr x j t)
    (g : s.1 = base.1) (f : t.1 = base.1)
    (h : future C x (i.append u) = future C x (j.append u)) : reading s = reading t := by
  obtain ⟨z,p,gz,rz⟩ := cl i s a g
  obtain ⟨y,q,gy,ry⟩ := cl j t b f
  exact rz.symm.trans (((complete p q (gz.trans gy.symm)).mp h).1.trans ry)

theorem threshold {C : NNReal} {hr : Respects C} {x base : Room} {w u : Local}
    (p : paid C hr x w base) (cl : closing C hr x base u) :
    fourProfiles C hr x base u ↔ onlyProduct C hr x base u := by
  choose v t avail using allFour p
  constructor
  · rintro ⟨reps,cover⟩
    choose k matchK using fun a => cover (v a) (t a) (avail a).2.1 (avail a).1
    have inj : Function.Injective k := by
      intro a b e
      apply Keep233.injective
      have same := matchK a
      rw [e,← matchK b] at same
      have rt := reflects cl (avail a).2.1 (avail b).2.1 (avail a).1 (avail b).1 same
      exact (avail a).2.2.1.symm.trans (rt.trans (avail b).2.2.1)
    have onto := Finite.surjective_of_injective inj
    have assigned (i : Local) (s : Room) (a : paid C hr x i s) (g : s.1 = base.1) :
        future C x (i.append u) = future C x (reps (k (code s))) := by
      obtain ⟨j,e⟩ := cover i s a g
      obtain ⟨b,rfl⟩ := onto j
      have r := reflects cl a (avail b).2.1 g (avail b).1 (e.trans (matchK b).symm)
      have key : code s = b := Keep233.injective ((correct s).trans (r.trans (avail b).2.2.1))
      rw [key]
      exact e
    intro i j s z a b g f
    refine ⟨reflects cl a b g f,?_⟩
    intro h
    rw [assigned i s a g,assigned j z b f,(codes s z).mpr h]
  · intro h
    refine ⟨fun a => (v a).append u,?_⟩
    intro i s a g
    refine ⟨code s,(h i _ _ _ a (avail (code s)).2.1 g (avail (code s)).1).mpr ?_⟩
    exact (correct s).symm.trans (avail (code s)).2.2.1.symm

end Seeker.Product311
