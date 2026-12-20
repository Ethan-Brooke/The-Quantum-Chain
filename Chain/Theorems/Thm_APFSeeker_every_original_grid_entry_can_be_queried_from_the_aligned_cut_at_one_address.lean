/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_every_original_grid_entry_can_be_queried_from_the_aligned_cut_at_one_address
title: Each entry has a native reread from the aligned cut at one address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: Each entry has a native reread from the aligned cut at one address. The world and its designated carrier are supplied.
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

open APFMark.Inside (twoModulators)

theorem alignClocks (a b : Fin 3) :
    ∃ w : Word Fr gTwo ((a,b),twoModulators), charge w = ∅ ∧
      ∀ x : Room, ∃ y, Executes step w x y ∧ y.1.1 = x.1.1 := by
  have left : ∃ w : Word Fr gTwo ((a,0),twoModulators), charge w = ∅ ∧
      ∀ x : Room, ∃ y, Executes step w x y ∧ y.1.1 = x.1.1 := by
    fin_cases a
    · exact ⟨.nil _,rfl,fun x => ⟨x,rfl,rfl⟩⟩
    · exact ⟨.single (.grid _ (.tick1 (0,0))),rfl,
        fun x => ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,rfl⟩⟩
    · exact ⟨.cons (.grid _ (.tick1 (0,0))) (.single (.grid _ (.tick1 (1,0)))),rfl,
        fun x => ⟨_,⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,rfl⟩⟩
  have right : ∃ w : Word Fr ((a,0),twoModulators) ((a,b),twoModulators), charge w = ∅ ∧
      ∀ x, ∃ y, Executes step w x y ∧ y.1.1 = x.1.1 := by
    fin_cases b
    · exact ⟨.nil _,rfl,fun x => ⟨x,rfl,rfl⟩⟩
    · exact ⟨.single (.grid _ (.tick2 (a,0))),rfl,
        fun x => ⟨_,⟨_,⟨trivial,rfl⟩,rfl⟩,rfl⟩⟩
    · exact ⟨.cons (.grid _ (.tick2 (a,0))) (.single (.grid _ (.tick2 (a,1)))),rfl,
        fun x => ⟨_,⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,rfl⟩⟩
  obtain ⟨u,c,h⟩ := left
  obtain ⟨v,d,k⟩ := right
  refine ⟨u.append v,by rw [charge_append,c,d,Finset.union_empty],?_⟩
  intro x
  obtain ⟨y,e,b₁⟩ := h x
  obtain ⟨z,f,b₂⟩ := k y
  exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,e,f⟩,b₂.trans b₁⟩

theorem anyRead (r : TiedGrid.Rc) :
    ∃ (a b : Fin 3) (f : TiedGrid.Fr (a,b) (a,b)), TiedGrid.kf f = {r} ∧
    ∀ x, TiedGrid.runs f x ↔ x.1 r = true := by
  rcases r with ⟨w,p,i,s⟩ | ⟨p,i,j,s⟩
  · cases w
    · exact ⟨0,i,.rd (0,i) false p s,rfl,fun _ => Iff.rfl⟩
    · exact ⟨i,0,.rd (i,0) true p s,rfl,fun _ => Iff.rfl⟩
  · exact ⟨i,j,.rdPair (i,j) p s,rfl,fun _ => Iff.rfl⟩

theorem observe (C : NNReal) (hc : 1 ≤ C) (r : TiedGrid.Rc) :
    ∃ (g : Ctx) (w : Word Fr gTwo g), charge w = {Sum.inl r} ∧
      ∀ x : Room, InClass C gTwo x ⟨g,w⟩ ↔ x.1.1 r = true := by
  obtain ⟨a,b,f,cost,run⟩ := anyRead r
  obtain ⟨w,free,reach⟩ := alignClocks a b
  let v : Word Fr ((a,b),twoModulators) ((a,b),twoModulators) := .single (.grid _ f)
  have paid : charge (w.append v) = {Sum.inl r} := by
    rw [charge_append,free,Finset.empty_union]
    simp [v,Word.single,charge,keptByFragments,keptFrag,cost,inlE]
  refine ⟨_,w.append v,paid,?_⟩
  intro x
  have fit : calibration gTwo (charge (w.append v)) ≤ cap C gTwo := by
    rw [paid]
    exact le_trans (by simp [calibration]) (capacity C hc)
  obtain ⟨y,h,e⟩ := reach x
  constructor
  · rintro ⟨⟨z,j⟩,_⟩
    obtain ⟨u,a₁,a₂⟩ := (executes_append step _ _ _ _).mp j
    have eq := (Pair083.reached83 _ a₁).symm.trans (Pair083.reached83 _ h)
    subst u
    obtain ⟨_,⟨ok,_⟩,_⟩ := a₂
    rw [← e]
    exact (run _).mp ok
  · intro yes
    have ok : TiedGrid.runs f y.1 := (run _).mpr (by rw [e,yes])
    exact ⟨⟨_,(executes_append step _ _ _ _).mpr ⟨_,h,_,⟨ok,rfl⟩,rfl⟩⟩,fit⟩

end Seeker.Source241
