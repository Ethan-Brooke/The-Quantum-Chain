/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_the_reflection_of_the_first_factor_survives_every_word_using_the_original_keys
title: The two reached fields remain reflected across any one word on the original keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The two reached fields remain reflected across any one word on the original keys. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTestFromTheWriterCutAndTheLocalizedOriginalStart

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

open Seeker.Before117 (spin mirror)
open APFPaper6.TwoWaysGrid (swapJ tickFirst tickSecond)

theorem inputFlip (i j : Bool) :
    reflect 0 (cross i j).1.2 = (cross (!i) j).1.2 := by
  change reflect 0 (onlyAtJ site site (factors i j)) =
    onlyAtJ site site (factors (!i) j)
  funext p q
  have mir : mirror p = site ↔ p = site := by simp [mirror,site,V3.ext_iff]
  by_cases h : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    cases i <;> cases j <;> decide +kernel
  · simp [reflect,mir,onlyAtJ,h,spin,swapJ,zeroJ]

theorem onceCharged {g h : GCtx} (b : MCtx) (f : TiedGrid.Fr g h)
    (pay : keptFrag gTwo (g,b) (h,b) (.grid b f) ⊆ keys)
    (r : TiedGrid.Rc) (hr : r ∈ TiedGrid.kf f) :
    r = TiedGrid.pairRec (0,0) site false := by
  have a : (Sum.inl r : Rec gTwo) ∈ keys := pay (Finset.mem_map.mpr ⟨r,hr,rfl⟩)
  rw [keys,ServingMotion.original_records] at a
  rcases Finset.mem_union.mp a with a | a
  · obtain ⟨s,hs,e⟩ := Finset.mem_map.mp a
    exact (Sum.inl.inj e.symm).trans (Finset.mem_singleton.mp hs)
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp a
    cases e

theorem carry {g h : Ctx} (w : Word Fr g h) (pay : charge w ⊆ keys)
    {x y : St g} {s t : St h} (rot : reflect g.1.1 x.1.2 = y.1.2)
    (ex : Executes step w x s) (ey : Executes step w y t) :
    reflect h.1.1 s.1.2 = t.1.2 := by
  induction w with
  | nil => cases ex; cases ey; exact rot
  | @cons g h k f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := ex
    obtain ⟨_,⟨_,rfl⟩,tail'⟩ := ey
    have cost : keptFrag gTwo g h f ⊆ keys := Finset.Subset.trans Finset.subset_union_left pay
    have rest : charge w ⊆ keys := Finset.Subset.trans Finset.subset_union_right pay
    refine ih rest ?_ tail tail'
    cases f with
    | marks => exact rot
    | knockBoth a => exact (knock a.1 x.1.2).symm.trans (congrArg turnField rot)
    | @grid c c' m f =>
      have q := onceCharged m f cost
      cases f with
      | rd | rdPair => exact rot
      | tick1 => exact (firstTick _ x.1.2).symm.trans (congrArg (tickFirst _) rot)
      | tick2 => exact (secondTick _ _ x.1.2).symm.trans (congrArg (tickSecond _) rot)
      | mk b p d =>
        have eq := q (TiedGrid.wayRec b c p d) (Finset.mem_singleton_self _)
        cases eq
      | mkPair p d =>
        obtain ⟨i,j⟩ := c
        have eq := q (TiedGrid.pairRec (i,j) p d) (Finset.mem_singleton_self _)
        simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
        exact (again x.1.2).symm.trans (congrArg (TwoWaysGrid.madePairF site false) rot)

end Seeker.Source241
