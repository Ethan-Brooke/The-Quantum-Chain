/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_one_original_service_sustains_the_same_exclusive_pair_for_every_finite_number_of_cycles
title: Two local events and the same flight regenerate the operating condition for every finite cycle
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, Seeker 111A item 3, original APFOne fragments.
status: Original supplied world, two instrumented depths, fixed pair of positive actions.
statement: The unreset pair regenerates the same operating condition at its actual field gain. On every finite trace the first two actions have one enabled ordering. Their output supplies the next input.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheRepeatedReturnTrialAfterOneOriginalService
import Theorems.Thm_APFSeeker_the_named_original_service_supplies_both_unique_local_choices_and_keeps_the_full_continuation_bill
import Theorems.Thm_APFSeeker_a_scaled_reached_cut_preserves_the_original_word_and_whole_prefix_bill

set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord zeroGain flatFinish)
open Seeker.Service097 (LocalWord priced97)
open Seeker.Lineage091 (flightWord91 lapRuns91 move91)
open Seeker.Orbit101 (room101)
open Seeker.Order102 (previous102)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Offer115

theorem basePair {x y : Room} (run : Executes step sameWord.val.2 x y) (b : Bool) :
    atPair b y (first b y) := by
  have h := keeperArms run
  cases b
  · exact ⟨rfl,rfl,rfl,show (!(!(value (y.2.1 0)))) = true from by simp [h]⟩
  · exact ⟨rfl,rfl,rfl,show (!(!(!(value (y.2.1 0))))) = false from by simp [h]⟩

theorem gateGrid (a : Bool) {s t : Room} (e : s.1 = t.1) :
    (act (gate a) s).1 = (act (gate a) t).1 := by
  cases a
  · exact e
  · exact congrArg (fun g => (act (gate true) (g,s.2)).1) e

theorem strideGrid {s t : Room} (e : s.1 = t.1) :
    (advance s).1 = (advance t).1 :=
  congrArg (fun g => (move91 (g,s.2)).1) e

theorem localChoices {x y s : Room} {b : Bool} (run : Executes step sameWord.val.2 x y)
    (ready : atPair b y s) :
    (∀ a, runs (gate a) s ↔ a = b) ∧
    (∀ d, runs (gate d) (advance (act (gate b) s)) ↔ d = !b) := by
  constructor
  · intro a
    cases a
    · change value (s.2.1 0) = true ↔ false = b
      rw [ready.2.2.2]; cases b <;> decide
    · refine Iff.trans ?_ (firstOnly run b true)
      exact iff_of_eq (congrArg (fun g => runs (gate true) (g,s.2)) ready.1)
  · intro d
    cases d
    · have h : (act (gate b) s).2 = s.2 := by cases b <;> rfl
      change (!(value ((act (gate b) s).2.1 0))) = true ↔ false = !b
      rw [h,ready.2.2.2]; cases b <;> decide
    · refine Iff.trans ?_ (secondOnly run b true)
      exact iff_of_eq (congrArg (fun g => runs (gate true) (g,s.2))
        (strideGrid (gateGrid b ready.1)))

theorem pairExec {x y s : Room} {b : Bool} (run : Executes step sameWord.val.2 x y)
    (ready : atPair b y s) (a d : Bool) (t : Room) :
    Executes step (pairWord a d) s t ↔ a = b ∧ d = !b ∧ t = afterPair b (!b) s := by
  obtain ⟨one,two⟩ := localChoices run ready
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rest⟩
    have ha := (one a).1 h
    subst a
    obtain ⟨v,go,u,⟨ok,actEq⟩,stop⟩ := (executes_append step _ _ _ _).1 rest
    have hv := (Seeker.Pair083.reached83 _ go).symm.trans
      (Seeker.Pair083.reached83 _ (runStride (act (gate b) s)))
    subst v
    have hd := (two d).1 ok
    subst d
    exact ⟨rfl,rfl,(show u = t from stop).symm.trans actEq⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨act (gate a) s,⟨(one a).2 rfl,rfl⟩,(executes_append step _ _ _ _).2
      ⟨_,runStride _,afterPair a (!a) s,⟨(two (!a)).2 rfl,rfl⟩,rfl⟩⟩

/-- No fresh arming between pairs. The reference serving run is scaled only in the
proof. The next real state comes from the two actual actions and one more stride. -/
theorem regenerate {x y s : Room} {b : Bool} (run : Executes step sameWord.val.2 x y)
    (ready : atPair b y s) :
    Executes step sameWord.val.2 (state zeroGain x) (state zeroGain y) ∧
    atPair b (state zeroGain y) (advance (afterPair b (!b) s)) := by
  refine ⟨Seeker.Pair083.scale83 _ zeroGain (by decide) run,?_,?_,?_,?_⟩
  · have e : (afterPair b (!b) s).1 = (state zeroGain (room101 (previous102 b) y)).1 :=
      (gateGrid (!b) (strideGrid (gateGrid b ready.1))).trans (predecessor run b)
    refine (strideGrid e).trans ?_
    cases b
    · rfl
    · exact strideGrid (s:=state zeroGain (move91 y)) (t:=move91 (state zeroGain y))
        (scaledFlight y).symm
  · cases b <;> exact ready.2.1
  · cases b <;> exact ready.2.2.1
  · have h : value ((advance (afterPair b (!b) s)).2.1 0) = !(!(value (s.2.1 0))) := by
      cases b <;> rfl
    rw [h,Bool.not_not,ready.2.2.2]

/-- All successful finite traces before the final pair. The scaled references
are comparisons and never occur as extra operations of train. -/
theorem trainIff {x y s : Room} {b : Bool} (run : Executes step sameWord.val.2 x y)
    (ready : atPair b y s) (events : List (Bool × Bool)) :
    let n := events.length
    let scale : Room → Room := state zeroGain
    ((∃ t, Executes step (train events) s t) ↔ events = List.replicate n (b,!b)) ∧
    Executes step sameWord.val.2 (scale^[n] x) (scale^[n] y) ∧
    ∀ t, Executes step (train events) s t → atPair b (scale^[n] y) t := by
  induction events generalizing x y s with
  | nil =>
    refine ⟨iff_of_true ⟨s,rfl⟩ rfl,run,?_⟩
    intro t h
    obtain rfl := (show s = t from h)
    exact ready
  | cons e rest ih =>
    rcases e with ⟨a,d⟩
    obtain ⟨scaled,next⟩ := regenerate run ready
    obtain ⟨possible,ref,outputs⟩ := ih scaled next
    let u := afterPair b (!b) s
    have parse (t : Room) (h : Executes step (train ((a,d)::rest)) s t) :
        (a,d) = (b,!b) ∧ Executes step (train rest) (advance u) t := by
      obtain ⟨v,hv,tail⟩ := (executes_append step _ _ _ _).1 h
      obtain ⟨ha,hd,eq⟩ := (pairExec run ready a d v).1 hv
      subst v
      obtain ⟨v,p,q⟩ := (executes_append step _ _ _ _).1 tail
      have same := (Seeker.Pair083.reached83 _ p).symm.trans (Seeker.Pair083.reached83 _ (runStride u))
      exact ⟨Prod.ext ha hd,same ▸ q⟩
    dsimp only [List.length_cons]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,List.replicate_succ]
    refine ⟨⟨?_,?_⟩,ref,fun t h => outputs t (parse t h).2⟩
    · rintro ⟨t,h⟩
      obtain ⟨he,go⟩ := parse t h
      exact congrArg₂ List.cons he (possible.1 ⟨_,go⟩)
    · intro eq
      obtain ⟨he,tail⟩ := List.cons.inj eq
      obtain ⟨t,go⟩ := possible.2 tail
      obtain ⟨ha,hd⟩ := Prod.mk.inj he
      refine ⟨t,(executes_append step _ _ _ _).2 ⟨u,(pairExec run ready a d u).2 ⟨ha,hd,rfl⟩,?_⟩⟩
      exact (executes_append step _ _ _ _).2 ⟨_,runStride _,go⟩

end Seeker.Offer115
