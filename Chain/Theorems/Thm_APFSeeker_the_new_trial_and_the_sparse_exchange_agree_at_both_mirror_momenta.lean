/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_new_trial_and_the_sparse_exchange_agree_at_both_mirror_momenta
title: The exact complex reports at both moving momenta and the split of their weights agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: The exact complex reports at both moving momenta and the split of their weights agree. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_fields_differ_at_exactly_the_listed_positions_of_the_first_row
import Theorems.Thm_APFSeeker_the_two_slices_give_opposite_component_cancellations_at_matched_phases

set_option autoImplicit false

namespace Seeker.Next218
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

theorem rowIdentity :
    traceRow = actual true 2 + spot site (0,16) + sliceAt 2 (8*I) + sliceAt (-2) (-8*I) := by
  funext q
  have e : traceRow q = toC (rawAt q) := rfl
  have f : actual true 2 q = toC (flatAt q) := (atPoint true q).2
  have k : toC (rawAt q) = toC (flatAt q) + toC (listAt q) := by
    rw [← everywhere]
    apply Prod.ext <;> simp [toC,delta] <;> ring
  rw [e,k]
  simp only [Pi.add_apply,f,add_assoc]
  congr 1
  apply Prod.ext <;>
    simp [listAt,sliceAt,spot,dotAt,toC,add_mul,ite_mul,apply_ite Prod.fst,apply_ite Prod.snd] <;>
    ring

theorem atEither {n : ℕ} (hn : 3 ≤ n) (a : Momentum) (ha : a = mode ∨ a = shifted mode) :
    reading a traceRow = reading a (sparse n) := by
  have x := addSums a (sums a _ (actualSpace true 2).1) (oneSite a site (0,16))
  have u := oneSlice a 2 (8*I) _ (phases a ha true)
  have v := oneSlice a (-2) (-8*I) _ (phases a ha false)
  have y := addSums a (addSums a x u) v
  rw [rowIdentity,correction hn]
  apply Prod.ext
  · unfold reading
    rw [y.1.tsum_eq]
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,add_zero]
    rw [add_assoc _ (ph mode _ * _) _,← add_mul,lowPhase]
    simp [reading]
  · unfold reading
    rw [y.2.tsum_eq]
    simp [reading,show ph a site = 1 by simp [ph,site,phaseAt]]

theorem matchPair {n : ℕ} (hn : 3 ≤ n) :
    reportAt traceRow id mode = reportAt (sparse n) id mode ∧
    weight (reading (shifted mode) traceRow) - weight (reading mode traceRow) =
      1024 * Real.sqrt 3 := by
  have x := atEither hn mode (Or.inl rfl)
  have y := atEither hn (shifted mode) (Or.inr rfl)
  constructor
  · unfold reportAt readAt
    rw [x,y]
  rw [x,y]
  exact splitWeight hn

end

end Seeker.Next218
