/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_even_different_words_from_a_common_grid_can_only_supply_one_ratio_at_the_inlet
title: All successful words from a common field and clocks must preserve the ratio required at the inlet
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: All successful words from a common field and clocks must preserve the ratio required at the inlet. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_arbitrary_grid_books_and_intermediate_filters_cannot_supply_a_new_relative_heading

set_option autoImplicit false

namespace Seeker.Loader244

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

theorem fixedRatio {g h : Ctx} (u : Word Fr g gTwo) (v : Word Fr h gTwo)
    {x : St g} {y : St h} {a b : Room} (clocks : g.1 = h.1) (same : x.1.2 = y.1.2)
    (e : Executes step u x a) (d : Executes step v y b)
    (ea : shape 0 0 a.1.2) (eb : shape 0 0 b.1.2) :
    relative (a.1.2 site site).1 (b.1.2 site site).1 := by
  obtain ⟨n,m,⟨p,_,f,_,_⟩,r⟩ := rigidity u e ea
  obtain ⟨s,t,⟨l,_,q,_,_⟩,r'⟩ := rigidity v d eb
  rw [same] at p f r
  rw [clocks,uniqueEdge p l,uniqueEdge f q] at r
  obtain ⟨i,j,_,eq⟩ := r
  obtain ⟨k,z,_,et⟩ := r'
  rw [eq,et]
  constructor <;> simp [field,joint,num,TwoWays.cmul] <;> ring

theorem eight (j : Joint2) (h : light j) : light (joint (8,0) j) := by
  simpa [light,bothColumns,SideOpen,joint,num,TwoWays.cmul] using h

theorem lapHere (u : Joint2) (x : Room) (e : x.1.2 = inlet u) :
    (FieldLap130.afterLap false x).1.2 = onlyAtJ site site (joint (8,0) u) := by
  change LoadedInlet.fly x.1.2 = _
  rw [e,inlet,deliver,CornerScalar.localized]

theorem oneInlet {g h : Ctx} (u : Word Fr g gTwo) (v : Word Fr h gTwo)
    {x : St g} {y : St h} {a b : Room} (clocks : g.1 = h.1) (same : x.1.2 = y.1.2)
    (e : Executes step u x a) (d : Executes step v y b)
    (p q : Joint2) (lp : light p) (lq : light q)
    (ea : a.1.2 = inlet p) (eb : b.1.2 = inlet q) : relative p.1 q.1 := by
  have ex := (executes_append step u (FieldLap130.lap false) x _).mpr
    ⟨a,e,FieldLap130.run false a⟩
  have ey := (executes_append step v (FieldLap130.lap false) y _).mpr
    ⟨b,d,FieldLap130.run false b⟩
  have i := lapHere p a ea
  have j := lapHere q b eb
  have h₁ : shape 0 0 (FieldLap130.afterLap false a).1.2 := by
    rw [i]; exact atHome _ (eight p lp)
  have h₂ : shape 0 0 (FieldLap130.afterLap false b).1.2 := by
    rw [j]; exact atHome _ (eight q lq)
  have z := fixedRatio _ _ clocks same ex ey h₁ h₂
  rw [i,j] at z
  simp [onlyAtJ,relative,joint,num,TwoWays.cmul] at z
  unfold relative
  constructor <;> apply mul_left_cancel₀ (show (64 : ℤ) ≠ 0 by decide)
  · linear_combination z.1
  · linear_combination z.2

end Seeker.Loader244
