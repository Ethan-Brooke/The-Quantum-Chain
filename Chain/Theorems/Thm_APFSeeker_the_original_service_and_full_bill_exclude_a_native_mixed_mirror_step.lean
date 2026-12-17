/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_the_original_service_and_full_bill_exclude_a_native_mixed_mirror_step
title: The original writer and full task pay three keys through the actual free round but no suffix makes the literal mixed step
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: The original writer and full task pay three keys through the actual free round but no suffix makes the literal mixed step. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_mixed_mirror_step_cannot_precede_or_follow_the_served_fields_round
import Theorems.Thm_APFSeeker_the_other_ways_closing_read_keeps_the_task_and_costs_one_more_address

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.TicksBeforePair (site)
open Complex (I)
noncomputable section

open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Trial150 (launch Complete)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)

theorem ground : served.1.2 = impulse := by
  change CornerScalar.field Seeker.Derivation.zeroGain (onlyAtJ site site TwoWays.singlet) = _
  rw [← CornerScalar.localized]
  rfl

theorem startForm : form 0 served.1.2 := by
  rw [ground]
  exact Or.inr (Or.inr (.pair 0 site site false origin))

theorem free : see (move91 served).1.2 = round initial := by
  change see (tickSecond 0 (tickSecond 2 (tickSecond 1 served.1.2))) = _
  rw [ground,tickReads,tickReads,tickReads]
  rfl

theorem continuation {t : Ctx} {z : St t} (w : Word Fr gTwo t)
    (e : Executes step w served z) (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    see z.1.2 ≠ mix c d initial ∧ see z.1.2 ≠ mix c d (round initial) ∧
    (t.1.2 = 0 → see z.1.2 ≠ round (mix c d initial)) := by
  have f := along w e startForm
  refine ⟨noSite f c d hc hd,noAfter f c d hc hd,fun eq => ?_⟩
  rw [eq] at f
  exact noBefore f c d hc hd

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    Complete C hr b Coupling.trial served ∧
    see served.1.2 = initial ∧
    Executes step flightWord91 served (move91 served) ∧ charge flightWord91 = ∅ ∧
    Complete C hr b (Coupling.trial.append flightWord91) (move91 served) ∧
    see (move91 served).1.2 = round initial ∧
    ∀ (w : Word Fr gTwo gTwo) (z : Room),
      Executes step (Coupling.trial.append w) (launch b) z →
      ∀ c d : ℂ, c ≠ 0 → d ≠ 0 →
        see z.1.2 ≠ mix c d initial ∧ see z.1.2 ≠ mix c d (round initial) ∧
        see z.1.2 ≠ round (mix c d initial) := by
  have base := (HeldGrid138.named C hc hr b 0).1
  obtain ⟨_,_,_,adm,run,_,_,_,met,_⟩ := base
  have key := Coupling.cost.2.1
  have whole : Complete C hr b Coupling.trial served := by
    refine ⟨run,adm,met,key,?_,?_⟩
    · intro ε
      unfold Price086.bill86
      rw [Coupling.cost.2.2,mul_comm]
    · intro t u
      rw [← key]
      exact Close124.fitsAfter C Coupling.trial run u
  obtain ⟨e,k⟩ := Lineage091.lapRuns91 served (move91 served)
  have fly := e.mpr rfl
  have full := (executes_append step Coupling.trial flightWord91 (launch b) (move91 served)).mpr
    ⟨served,whole.1,fly⟩
  have price : charge (Coupling.trial.append flightWord91) = charge Coupling.trial := by
    rw [charge_append,k,Finset.union_empty]
  refine ⟨(HeldGrid138.named C hc hr b 0).1,whole,congrArg see ground,fly,k,?_,free,?_⟩
  · refine ⟨full,?_,Home100.taskOnFlight C hr run 1,price.trans key,?_,?_⟩
    · exact (whole.2.2.2.2.2 flightWord91).mpr ⟨⟨_,fly⟩, by
        rw [k,Finset.union_empty,← key]; exact whole.2.1.2⟩
    · intro ε; unfold Price086.bill86; rw [price,Coupling.cost.2.2,mul_comm]
    · intro t u
      rw [← price.trans key]
      exact Close124.fitsAfter C _ full u
  intro w z work c d x y
  obtain ⟨r,h,g⟩ := (executes_append step _ _ _ _).mp work
  have eq : r = served := (Pair083.reached83 _ h).symm.trans (Pair083.reached83 _ whole.1)
  subst r
  obtain ⟨a,l,m⟩ := continuation w g c d x y
  exact ⟨a,l,m rfl⟩
end

end Seeker.Mirror209
