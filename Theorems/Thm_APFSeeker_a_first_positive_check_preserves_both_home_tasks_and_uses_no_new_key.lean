/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_a_first_positive_check_preserves_both_home_tasks_and_uses_no_new_key
title: The freshly registered home answers its own check before the second entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: The freshly registered home answers its own check before the second entry. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_registration_selects_the_unique_positive_read_at_five_keys

set_option autoImplicit false

namespace Seeker.First224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)

theorem stageRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool) (m : Memory) :
    Executes step (early a) (FirstPairRecord.start site b m) (cut a m) := by
  have flight : Executes step Split146.flight (TwoHomes145.closed m) (pre m) :=
    (executes_append step _ _ _ _).mpr ⟨_,FieldLap130.run true _,FieldLap130.run true _⟩
  have preRun : Executes step (TwoHomes145.checked.append Split146.flight)
      (FirstPairRecord.start site b m) (pre m) :=
    (executes_append step _ _ _ _).mpr ⟨_,(TwoHomes145.observed C hc hr b m).1,flight⟩
  exact (executes_append step (TwoHomes145.checked.append Split146.flight) (Split146.get a)
    (FirstPairRecord.start site b m) (cut a m)).mpr
    ⟨pre m,preRun,Split146.runGet (pre m) a (Split146.guardBoth m a).1⟩

theorem earlyProbe (C : NNReal) (a d : Bool) (m : Memory) (x : Room)
    (ran : Executes step (early a) x (cut a m)) :
    InClass C gTwo x ⟨gTwo,(early a).append (asked d)⟩ ↔ d = a ∧ 5 ≤ cap C gTwo := by
  rw [Close124.fitsAfter C _ ran,readIff,bit,(price a).1,readCost]
  by_cases e : d = a
  · subst d
    have reuse : five a ∪ {packetKey a} = five a :=
      Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
    rw [reuse,(price a).2]
  · simp [e]

theorem firstRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool) (m : Memory) :
    let x := FirstPairRecord.start site b m
    let s := cut a m
    Executes step (early a) x s ∧ Homes223.full C hr s ∧
    charge (early a) = five a ∧ (∀ ε, bill86 ε (early a) = 5 * ε) ∧
    (InClass C gTwo x ⟨gTwo,early a⟩ ↔ 5 ≤ cap C gTwo) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,(early a).append u⟩ ↔
      (∃ y, Executes step u s y) ∧ calibration gTwo (five a ∪ charge u) ≤ cap C gTwo) ∧
    (∀ d, InClass C gTwo x ⟨gTwo,(early a).append (asked d)⟩ ↔ d = a ∧ 5 ≤ cap C gTwo) ∧
    Executes step ((early a).append (asked a)) x s ∧
    (∀ ε, bill86 ε ((early a).append (asked a)) = 5 * ε) := by
  intro x s
  have ran : Executes step (early a) x s := stageRun C hc hr b a m
  obtain ⟨paid,n⟩ := price a
  have reuse : five a ∪ {packetKey a} = five a :=
    Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  refine ⟨ran,firstTask C hr a m,paid,?_,?_,?_,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (early a)) = _
    rw [paid,n,mul_comm]
  · change ((∃ y, Executes step (early a) x y) ∧ calibration gTwo (charge (early a)) ≤ _) ↔ _
    rw [paid,n,and_iff_right ⟨_,ran⟩]
  · intro t u
    rw [Close124.fitsAfter C _ ran,paid]
  · exact fun d => earlyProbe C a d m x ran
  · have single (v : Room) (h : v.1.1 (key a) = true) : Executes step (asked a) v v :=
      ⟨v,⟨h,rfl⟩,rfl⟩
    exact (executes_append step (early a) (asked a) x s).mpr ⟨s,ran,single s ((bit a a m).mpr rfl)⟩
  · intro ε
    change ε * calibration gTwo (charge ((early a).append (asked a))) = _
    rw [charge_append,paid,readCost,reuse,n,mul_comm]

end Seeker.First224
