/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_the_designated_first_write_class_requires_opposite_entries_on_every_localized_served_field
title: The one key native query at the writer cut forces opposite entries in the designated class
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The one key native query at the writer cut forces opposite entries in the designated class. The world and its designated carrier are supplied.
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

theorem queryCost : charge query = {Sum.inl extra} := by
  rw [query,charge_append,(freeHops (flatFinish named83)).2.2.2.2.2,Finset.empty_union]
  simp [probe,hit,echo,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE,extra]

theorem queryRun (s : Room) :
    (∃ y, Executes step query s y) ↔ runs hit (joined s) := by
  rw [query]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨t,h₁,h₂⟩ := (executes_append step _ _ _ _).mp h
    have eq := (Pair083.reached83 _ h₁).symm.trans
      (Pair083.reached83 _ (freeHops s).2.2.2.2.1)
    subst t
    obtain ⟨_,h₃,_⟩ := h₂
    exact h₃.1
  · intro a
    exact ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(freeHops s).2.2.2.2.1,_,⟨a,rfl⟩,_,⟨echoOn (joined s),rfl⟩,rfl⟩⟩

theorem cutTest (C : NNReal) (hc : 1 ≤ C) (s : Room) (a b c d : ℤ)
    (h : s.1.2 = seed a b c d) :
    InClass C gTwo s ⟨both,query⟩ ↔ ¬ (c = -a ∧ d = -b) := by
  have price : calibration gTwo (charge query) ≤ cap C gTwo := by
    rw [queryCost]
    exact le_trans (by simp [calibration]) (capacity C hc)
  exact (and_iff_left price).trans ((queryRun s).trans
    (pairGate (joined s) a b c d (congrArg mix h)))

theorem sameCut (C : NNReal) (s t : Room) (eq : Return.cls C s = Return.cls C t) :
    InClass C gTwo s ⟨both,query⟩ ↔ InClass C gTwo t ⟨both,query⟩ := by
  let ask : APFB01.PhysicalState (InClass C gTwo) → Prop :=
    Quot.lift (fun x : Room => InClass C gTwo x ⟨both,query⟩)
      (by intro x y e; exact congrFun e _)
  exact iff_of_eq (congrArg ask eq)

theorem mustOppose (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : Room) (a b c d : ℤ) (h : s.1.2 = seed a b c d)
    (atTarget : Return.cls C s = (alignTwo C hr site).carrier) :
    c = -a ∧ d = -b := by
  have ref := (Homes223.original C hc hr true).2.2.2.2.2.2.1
  have test := sameCut C s (flatWrite named83) (atTarget.trans ref.symm)
  rw [cutTest C hc s a b c d h,cutTest C hc (flatWrite named83) 0 (-4) 0 4 (served named83)] at test
  exact Classical.byContradiction fun bad => (test.mp bad) (by decide)

end Seeker.Source241
