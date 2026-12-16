/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_intervention_and_detector_retain_their_exact_keys_at_every_distance
title: Each selected distance adds one key for intervention and two for detection including all rereads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Each selected distance adds one key for intervention and two for detection including all rereads. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_pair_of_makes_detects_exactly_the_selected_nonzero_field_entry

set_option autoImplicit false
namespace Seeker.Relay212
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
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
open Complex
open Seeker.Relay211 (seed)
noncomputable section

theorem prices (k : ℕ) (s : Bool) :
    charge (runFiltered k s) = insert (filterKey k s) keys ∧
    charge (test k) = {rowKey k,probeKey k} ∧
    probeKey k ∉ keys ∧ rowKey k ∉ insert (probeKey k) keys ∧
    filterKey k s ∉ insert (rowKey k) (insert (probeKey k) keys) := by
  have e : keys = resource gTwo (pKeepTwo site).val := rfl
  refine ⟨?_,?_,?_⟩
  · have h : charge (Word.single (filterAt k s)) = {filterKey k s} := by
      simp [charge,Word.single,filterAt,filterKey,keptByFragments,keptFrag,TiedGrid.kf,inlE]
    rw [runFiltered,nextFront,filtered,charge_append,charge_append,charge_append,charge_append,
      Coupling.cost.2.1,lapCharge101,(Relay211.cut served).2.2.2.1,
      (Relay211.cut served).2.2.2.2,h,Finset.empty_union,Finset.union_empty,
      Finset.union_empty,Finset.union_singleton]
  · simp only [test,charge_append]
    simp [charge,Word.single,probe,rowProbe,probeKey,rowKey,keptByFragments,keptFrag,
      TiedGrid.kf,inlE]
    ext
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [e,ServingMotion.original_records]
  simp [rowKey,filterKey,probeKey,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,
    TwoWaysGrid.recAt,station,tip,eastAt,V3.ext_iff]

theorem four (k : ℕ) (s : Bool) : (insert (filterKey k s) keys).card = 4 := by
  have n : filterKey k s ∉ keys :=
    fun a => (prices k s).2.2.2.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem a))
  rw [Finset.card_insert_of_notMem n,Relay211.three]

theorem comparison (k : ℕ) (s : Bool) :
    charge ((nextFront (index k)).append (test k)) =
      insert (rowKey k) (insert (probeKey k) keys) ∧
    (insert (rowKey k) (insert (probeKey k) keys)).card = 5 ∧
    charge ((runFiltered k s).append (test k)) =
      insert (filterKey k s) (insert (rowKey k) (insert (probeKey k) keys)) ∧
    (insert (filterKey k s) (insert (rowKey k) (insert (probeKey k) keys))).card = 6 := by
  obtain ⟨w,t,p,r,f⟩ := prices k s
  simp only [nextFront,charge_append,Coupling.cost.2.1,lapCharge101,Finset.union_empty,t,w,
    Finset.card_insert_of_notMem f,Finset.card_insert_of_notMem r,Finset.card_insert_of_notMem p,
    Relay211.three]
  refine ⟨?_,trivial,?_,trivial⟩ <;> ext <;>
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] <;> tauto
end

end Seeker.Relay212
