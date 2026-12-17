/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_the_original_service_round_and_remake_preserve_the_full_task_and_the_three_key_comparison
title: The original service, free round and actual remake preserve the three keys and the entire carried family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: The original service, free round and actual remake preserve the three keys and the entire carried family. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_opposed_write_separates_a_second_equal_mix_without_any_new_key
import Theorems.Thm_APFSeeker_the_free_round_and_the_signed_targets_separate_at_exactly_four_spent_keys

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open Seeker.Trial150 (Complete launch)
open Seeker.Return (satisfies)

theorem preservesTask (C : NNReal) (hr : Respects C) {x y : Room}
    (b : x.1.1 = y.1.1) (m : x.2 = y.2) (met : satisfies C hr x) : satisfies C hr y := by
  intro t ht
  have ok := met t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val x = true at ok
  change d.val y = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    change x.1.1 (pairKey site) = true at ok
    change y.1.1 (pairKey site) = true
    rw [← b]; exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    obtain ⟨⟨_,_⟩,z⟩ := x
    obtain ⟨⟨_,_⟩,v⟩ := y
    change z = v at m
    subst v
    change Fin 2 at i
    fin_cases i <;> exact ok

theorem actualRemake (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    Complete C hr b (Coupling.trial.append old) served := by
  have h := (Mirror209.named C hc hr b).2.1
  have eq : charge (Coupling.trial.append old) = keys := by
    rw [charge_append,h.2.2.2.1,Finset.union_eq_left.mpr oldPrice]
  have e := (executes_append step Coupling.trial old (launch b) served).mpr ⟨served,h.1,rewrite⟩
  refine ⟨e,?_,h.2.2.1,eq,?_,?_⟩
  · exact (h.2.2.2.2.2 old).mpr ⟨⟨_,rewrite⟩,by
      rw [Finset.union_eq_left.mpr oldPrice,← Coupling.cost.2.1]; exact h.2.1.2⟩
  · intro ε
    unfold Price086.bill86
    rw [eq,← Coupling.cost.2.1,Coupling.cost.2.2,mul_comm]
  · intro t w
    rw [← eq]
    exact Close124.fitsAfter C _ e w

theorem trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (c d : ℤ) (nc : c ≠ 0) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (Coupling.trial.append flightWord91) (move91 served) ∧
    Complete C hr b (Coupling.trial.append old) served ∧
    satisfies C hr (signed c d served) ∧ satisfies C hr (signed c d (move91 served)) ∧
    satisfies C hr (move91 (signed c d served)) ∧
    inView (signed c d served) served ∧
    inView (signed c d (move91 served)) (move91 served) ∧
    inView (move91 (signed c d served)) (move91 served) := by
  obtain ⟨a,w,_,_,_,f,_⟩ := Mirror209.named C hc hr b
  exact ⟨a,w,f,actualRemake C hc hr b,
    preservesTask C hr (x := served) rfl rfl w.2.2.1,
    preservesTask C hr (x := served) rfl rfl w.2.2.1,
    preservesTask C hr (x := served) rfl rfl w.2.2.1,compare c d nc⟩
end

end Seeker.Profile210
