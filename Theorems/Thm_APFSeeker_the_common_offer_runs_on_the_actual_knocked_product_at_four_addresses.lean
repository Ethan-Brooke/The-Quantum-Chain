/-
APF Foundation Ledger — private research, Seeker 228
name: APFSeeker_the_common_offer_runs_on_the_actual_knocked_product_at_four_addresses
title: From an empty book through the full unprefixed task and either actual held knock to both charged offers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 563 target 1a, Tube038, Seeker 226 and 227.
statement: From an empty book through the full unprefixed task and either actual held knock to both charged offers. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_tube_products_execute_the_unchanged_service_sweep_and_ring_knock
import Theorems.Thm_APFSeeker_both_tube_products_retain_the_same_reference_and_relative_quarter_at_the_detector

set_option autoImplicit false

namespace Seeker.Return228

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)
open Seeker.Trial142 (clock tick served reached context flight)
open APFPaper6.TwoWays (firstOpen gainFirst)
open Seeker.Native142 (slice)
open Seeker.Tube226
open Seeker.Domain089 (afterService89 context89)
open APFPaper5.K1.SideAndRing (held)

open Seeker.Derivation (met family qJoint)
open Seeker.Return (satisfies)
open APFSib.Place (toC)
open Seeker.HeldGrid138 (ringValue)
open APFOne.TurnWriter (pairKey)

theorem markers (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    (∀ j, held (context89 (resting b).2 j)) ∧
    (∀ j, held (context89 (launched b k).2 j)) ∧
    ringValue k (launched b k) = Complex.I * ringValue k (resting b) ∧
    ringValue k (launched b k) ≠ ringValue k (resting b) ∧
    (∀ j : Fin 2, j ≠ k → ringValue j (launched b k) = ringValue j (resting b)) ∧
    satisfies C hr (resting b) ∧ satisfies C hr (launched b k) ∧
    charge (Knock132.wholeWord k) = keys := by
  have old : HeldGrid138.OriginalRun C hr b k := Knock132.named C hc hr b k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,task,h1,_,_,h2,i,d,stable,_,_,ok,_,paid,_⟩ := old
  exact ⟨h1,h2,i,d,stable,Link226.task C hr (afterService89 named83) (resting b) task rfl rfl,
    Link226.task C hr (served k) (launched b k) ok rfl rfl,paid⟩

theorem atLaunch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (b : Bool) (k : Fin 2) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    Tube038.serveT C hr hq T (start site b named83) ∧
    (cut b named83).1.1 (pairKey site) = false ∧
    (made b named83).1.1 (pairKey site) = true ∧
    (made b named83).1.2 site site = kept b ∧
    Executes stepQO sameWord.val.2 (init b) (seat T (keptEnd b named83)) ∧
    InClassQO C gTwo (init b) sameWord.val ∧
    Executes stepQO Load084.sweep84 (seat T (keptEnd b named83)) (seat T (resting b)) ∧
    Executes stepQO (Knock132.nativeWord k) (seat T (resting b)) (seat T (launched b k)) ∧
    Executes stepQO (Knock132.wholeWord k) (init b) (seat T (launched b k)) ∧
    satisfies C hr (launched b k) ∧ charge (Knock132.wholeWord k) = keys ∧
    (∀ ε, bill86 ε (Knock132.wholeWord k) = 3 * ε) ∧
    InClassQO C gTwo (init b) ⟨gTwo,Knock132.wholeWord k⟩ ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t),
      InClassQO C gTwo (init b) ⟨t,(Knock132.wholeWord k).append v⟩ ↔
      (∃ z, Executes stepQO v (seat T (launched b k)) z) ∧
      calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,_,ok,paid⟩ := markers C hc hr b k
  obtain ⟨empty,on,val⟩ := fresh b named83
  have old := (Return227.account C hc _ (direct b named83) Return227.charges.2.1).1
  refine ⟨Set.mem_singleton _,(Derivation.exactTask C hr).1,Return227.sameFamily C hr hq,
    (service C hc hr hq b named83).1,empty,on,val,direct b named83,old,sweep b,move b k,
    run b k,ok,paid,?_,Return227.account C hc _ (run b k) paid⟩
  intro ε
  change ε * calibration gTwo (charge (Knock132.wholeWord k)) = _
  rw [paid,show calibration gTwo keys = 3 from ServingMotion.exact_bill site,mul_comm]

theorem arrival (b : Bool) (k : Fin 2) (a : Bool) :
    (hit b k a).1.1.1 = Function.update (launched b k).1.1 (entry (loc a) a) true ∧
    (hit b k a).2 = (launched b k).2 := by
  have h := (travel 1 5 (selected b k a)).2.2
  exact ⟨h.1,h.2.1⟩

theorem path (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (a : Bool) :
    let s := hit b k a
    let w := route k a
    Executes stepQO (splitAt k) (init b) (fork b k) ∧ charge (splitAt k) = keys ∧
    Executes stepQO w (init b) s ∧ satisfies C hr (s.1.1,s.2) ∧
    (fork b k).1.1.1 (entry (loc a) a) = false ∧
    s.1.1.1 (entry (loc a) a) = true ∧
    toC (s.1.1.2 focus site) (0,0) = 4 ∧
    toC (s.1.1.2 focus site) (1,0) = (if a then 4 else -4 * Complex.I) ∧
    charge w = four a ∧ (∀ ε, bill86 ε w = 4 * ε) ∧
    (InClassQO C gTwo (init b) ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t), InClassQO C gTwo (init b) ⟨t,w.append u⟩ ↔
      (∃ y, Executes stepQO u s y) ∧ calibration gTwo (four a ∪ charge u) ≤ cap C gTwo := by
  intro s w
  obtain ⟨_,_,_,_,_,_,ok,old⟩ := markers C hc hr b k
  obtain ⟨c,r,_,_⟩ := charges k a old
  have e0 : Executes stepQO (splitAt k) (init b) (fork b k) :=
    join (run b k) (Trial142.flightRun 1 (seat T (launched b k)))
  have e : Executes stepQO w (init b) s := join (join e0 (first b k a).1) (travel 1 5 (selected b k a)).1
  have book := arrival b k a
  have task : satisfies C hr ((hit b k a).1.1,(hit b k a).2) := by
    refine Link226.task C hr (launched b k) ((hit b k a).1.1,(hit b k a).2) ok ?_ book.2
    change (hit b k a).1.1.1 (TiedGrid.pairRec (0,0) site false) = _
    rw [book.1,Function.update_of_ne (by simp [entry,TiedGrid.wayRec,TiedGrid.pairRec])]
  have on := (congrFun book.1 (entry (loc a) a)).trans (Function.update_self ..)
  exact ⟨e0,c,e,task,rfl,on,(actual b k a).1,(actual b k a).2,r,price C w e (four a) 4 r (totals a).1⟩

end Seeker.Return228
