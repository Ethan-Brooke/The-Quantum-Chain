/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_only_the_matching_guarded_launch_runs_and_the_choice_of_pairing_can_be_reversed
title: The gate tests its own sign while either assignment of launches uses seven keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The gate tests its own sign while either assignment of launches uses seven keys. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_interference_settings_run_after_either_held_knock_at_the_same_whole_price

set_option autoImplicit false

namespace Seeker.Switch226

open LawsOfForm APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFMark.Inside (Wire runWire twoModulators)
open Seeker.Knock132 (after afterMem nativeWord)
open Seeker.Homes223 (base setup ready full)
open Seeker.Held094 (memory94)
open Seeker.Dispatch (keys Room)
open Seeker.Domain089 (context89)
open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Relative225 (prepare source get seven put move)

open Seeker.Relative225 (price commonStart link choose motion six common arrived fullPut
  fullMove free carried checkCost sevenCount setupCost detect offer)

open Seeker.Relative225 (port addr key eight eightCount sample rd newAddress)

theorem guarded (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (d a : Bool) :
    let x := start site b named83
    let s := observe (placed k) d
    let z := endOf s a
    let w := gated k d a
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ selected k = d ∧ 7 ≤ cap C gTwo) ∧
    (selected k = d → Executes step w x z ∧ full C hr s ∧ full C hr z ∧
      z.1.2 = arrived a ∧ charge w = seven ∧ (∀ ε, bill86 ε w = 7 * ε) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
        (∃ y, Executes step u z y) ∧ calibration gTwo (seven ∪ charge u) ≤ cap C gTwo) := by
  intro x s z w
  obtain ⟨p,t,f,c⟩ := atMark C hc hr b k
  by_cases eq : selected k = d
  · have run : Executes step (gate d) (placed k) s := (gateRun k d s).mpr ⟨eq,rfl⟩
    have ok : full C hr s := renewed t rfl (fun i => (sensed _ _ i).mpr ((sign k).2.trans eq))
    obtain ⟨r,g,v,h⟩ := driveRun s a ok f
    have paid : charge (gate d) ⊆ seven := Finset.Subset.trans (gateCost d) sub
    have e : Executes step w x z := link (link p run) r
    have pay : charge w = seven := by
      change charge (((primed k).append (gate d)).append (drive a)) = seven
      rw [charge_append,charge_append,c,Finset.union_eq_left.mpr paid,
        Finset.union_eq_left.mpr h]
    obtain ⟨amount,adm,future⟩ := price C x z w e seven pay 7 sevenCount
    exact ⟨adm.trans (and_iff_right eq).symm,fun _ => ⟨e,ok,g,v,pay,amount,future⟩⟩
  · refine ⟨⟨fun h => ?_,fun h => (eq h.1).elim⟩,fun h => (eq h).elim⟩
    obtain ⟨y,e⟩ := h.1
    obtain ⟨u,first,_⟩ := (executes_append step _ (drive a) _ _).mp e
    have subcost : InClass C gTwo x ⟨gTwo,(primed k).append (gate d)⟩ →
        selected k = d := by
      intro ad
      obtain ⟨⟨q,r⟩,_⟩ := (Close124.fitsAfter C (primed k) p (gate d)).mp ad
      exact ((gateRun k d q).mp r).1
    have cheaper : calibration gTwo (charge ((primed k).append (gate d))) ≤ cap C gTwo := by
      have m := h.2
      change calibration gTwo (charge (gated k d a)) ≤ _ at m
      rw [gated,charge_append] at m
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left)) m
    exact (eq (subcost ⟨⟨u,first⟩,cheaper⟩)).elim

theorem bothPairings (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (a : Bool) :
    let x := start site b named83
    (InClass C gTwo x ⟨gTwo,gated k a a⟩ ↔ selected k = a ∧ 7 ≤ cap C gTwo) ∧
    (InClass C gTwo x ⟨gTwo,gated k (!a) a⟩ ↔ selected k = (!a) ∧ 7 ≤ cap C gTwo) :=
  ⟨(guarded C hc hr b k a a).1,(guarded C hc hr b k (!a) a).1⟩

theorem paidRecord (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (a : Bool) :
    let x := start site b named83
    let s := endOf (observe (placed k) (selected k)) a
    let y := put (port a) a s
    let w := (gated k (selected k) a).append (offer a)
    s.1.1 (addr (port a) a) = false ∧ Executes step w x y ∧ full C hr y ∧
    y.1.1 (addr (port a) a) = true ∧ Executes step (Word.single (rd (port a) a)) y y ∧
    charge w = eight a ∧ (∀ ε, bill86 ε w = 8 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 8 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ z, Executes step u y z) ∧ calibration gTwo (eight a ∪ charge u) ≤ cap C gTwo := by
  intro x s y w
  obtain ⟨run,_,g,h,c,_,_⟩ := (guarded C hc hr b k (selected k) a).2 rfl
  have empty : x.1.1 (addr (port a) a) = false := rfl
  have fresh : s.1.1 (addr (port a) a) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have e := (First224.bookLaw _ run (addr (port a) a)).mp yes
    rw [c] at e
    exact e.elim (by rw [empty]; decide) (newAddress a)
  obtain ⟨r,on⟩ := sample s a h
  have e : Executes step w x y := link run r
  have pay : charge w = eight a := by
    rw [charge_append,c,offer,checkCost,Finset.union_comm,Finset.singleton_union]
    rfl
  exact ⟨fresh,e,fullPut g _ _,on,⟨y,⟨on,rfl⟩,rfl⟩,pay,
    price C x y w e (eight a) pay 8 (eightCount a)⟩

end Seeker.Switch226
