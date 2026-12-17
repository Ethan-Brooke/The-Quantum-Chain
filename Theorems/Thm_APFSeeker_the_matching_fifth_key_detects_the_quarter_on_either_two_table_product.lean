/-
APF Foundation Ledger — private research, Seeker 228
name: APFSeeker_the_matching_fifth_key_detects_the_quarter_on_either_two_table_product
title: Both tube tables remain in force through the actual knock and the original two four-key choices and fifth-key test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 563 target 1a, Tube038, Seeker 226 and 227.
statement: Both tube tables remain in force through the actual knock and the original two four-key choices and fifth-key test. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_offer_runs_on_the_actual_knocked_product_at_four_addresses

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
open APFSib.Place (toC)

theorem translated (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (x : StQ gTwo) (ok : Return.satisfies C hr (x.1.1,x.2)) : met C hr hq x := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
  exact ok u hu

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (b : Bool) (k : Fin 2) (a d : Bool) :
    let x := init b
    let s := hit b k a
    let z := terminal d s
    let w := (route k a).append (ask d)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    Tube038.serveT C hr hq T (start site b named83) ∧
    Executes stepQO sameWord.val.2 x (seat T (keptEnd b named83)) ∧
    InClassQO C gTwo x sameWord.val ∧
    Executes stepQO (Knock132.wholeWord k) x (seat T (launched b k)) ∧
    InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    charge (Knock132.wholeWord k) = keys ∧
    (∀ ε, bill86 ε (Knock132.wholeWord k) = 3 * ε) ∧
    Executes stepQO (route k a) x s ∧ met C hr hq s ∧
    toC (s.1.1.2 focus site) (0,0) = 4 ∧
    toC (s.1.1.2 focus site) (1,0) = (if a then 4 else -4 * Complex.I) ∧
    (∀ ε, bill86 ε (route k a) = 4 * ε) ∧
    (InClassQO C gTwo x ⟨gTwo,route k a⟩ ↔ 4 ≤ cap C gTwo) ∧
    s.1.1.1 (entry pickup d) = false ∧ charge w = spent a d ∧
    (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ d = (!a) ∧ 5 ≤ cap C gTwo) ∧
    (d = (!a) → Executes stepQO w x z ∧ z.1.1.1 (entry pickup d) = true ∧
      z.2 = (launched b k).2 ∧ met C hr hq z ∧
      (∀ ε, bill86 ε w = 5 * ε) ∧ (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ 5 ≤ cap C gTwo) ∧
      ∀ {t : Ctx} (v : Word Fr gTwo t), InClassQO C gTwo x ⟨t,w.append v⟩ ↔
        (∃ y, Executes stepQO v z y) ∧ calibration gTwo (spent a d ∪ charge v) ≤ cap C gTwo) := by
  intro x s z w
  obtain ⟨mem,ordinary,linked,srv,_,_,_,orig,old,_,_,knock,_,keys3,cost3,in3,_⟩ :=
    atLaunch C hc hr hq b k
  obtain ⟨_,_,e,ok,_,_,ref,rel,pay,cost4,ad,next⟩ := path C hc hr b k a
  obtain ⟨u,_,total⟩ := chargeAsk a d
  have union : four a ∪ charge (ask d) = spent a d := by
    rw [u,Finset.union_comm,Finset.singleton_union]
    rfl
  have bill : charge w = spent a d := by rw [charge_append,pay,union]
  have iffTest : (∃ y, Executes stepQO (ask d) s y) ↔ d = (!a) :=
    ⟨fun ⟨y,h⟩ => ((portRun b k a d y).mp h).1,
     fun h => ⟨z,(portRun b k a d z).mpr ⟨h,rfl⟩⟩⟩
  refine ⟨mem,ordinary,linked,srv,orig,old,knock,in3,keys3,cost3,e,translated C hr hq s ok,
    ref,rel,cost4,ad,?_,bill,?_,?_⟩
  · have ne : entry pickup d ≠ entry (loc a) a := by cases a <;> cases d <;> decide
    change (hit b k a).1.1.1 (entry pickup d) = false
    rw [(arrival b k a).1,Function.update_of_ne ne]
    rfl
  · exact (next (ask d)).trans (and_congr iffTest (by rw [union,total]))
  · intro yes
    have ex : Executes stepQO w x z := join e ((portRun b k a d z).mpr ⟨yes,rfl⟩)
    obtain ⟨on,marks,kept⟩ := retention C hr d s ok
    exact ⟨ex,on,marks.trans (arrival b k a).2,translated C hr hq z kept,price C w ex _ 5 bill total⟩

end Seeker.Return228
