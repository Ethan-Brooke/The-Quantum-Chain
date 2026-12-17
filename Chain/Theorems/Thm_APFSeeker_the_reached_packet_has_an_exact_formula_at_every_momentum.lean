/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_the_reached_packet_has_an_exact_formula_at_every_momentum
title: An all momentum formula and the local difference at home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: An all momentum formula and the local difference at home. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_second_flight_changes_exactly_three_sites_in_the_first_row

set_option autoImplicit false

namespace Seeker.Link217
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

theorem single (a : Momentum) (p : V3) (x : C2) :
    HasSum (fun q => ph a q * (spot p x q).1) (ph a p * x.1) ∧
    HasSum (fun q => ph a q * (spot p x q).2) (ph a p * x.2) := by
  have h : bounded (spot p x) := ⟨{p},fun q n => by simpa [spot] using
    (show (if q = p then x else (0 : C2)) = 0 from if_neg (by simpa using n))⟩
  have t : reading a (spot p x) = (ph a p * x.1,ph a p * x.2) := by
    unfold reading
    rw [tsum_eq_single p (fun q n => by simp [spot,n]),
        tsum_eq_single p (fun q n => by simp [spot,n])]
    simp [spot]
  have e := sums a _ h
  rwa [t] at e

theorem formula (b : Bool) (a : Momentum) :
    reading a (packet b) = reading a (actual true 2) +
      (ph a (highOut b) * (-16*I*polarity b),
        (ph a (lowOut true) + ph a (lowOut false)) * (-16)) := by
  obtain ⟨r,s⟩ := sums a _ (actualSpace true 2).1
  have e := single a (highOut b) (-16*I*polarity b,0)
  have f := single a (lowOut true) (0,-16)
  have g := single a (lowOut false) (0,-16)
  apply Prod.ext
  · have t := ((r.add e.1).add f.1).add g.1
    simp only [mul_zero,add_zero] at t
    apply HasSum.tsum_eq
    apply t.congr_fun
    intro q
    simp [decompose,mul_add]
  · have t := ((s.add e.2).add f.2).add g.2
    simp only [mul_zero,add_zero,add_assoc] at t
    simp only [Prod.snd_add,add_mul]
    apply HasSum.tsum_eq
    apply t.congr_fun
    intro q
    simp [decompose,mul_add,add_assoc]

theorem distinct (b : Bool) (L : ℕ) :
    packet b site = (0,-16) ∧ sparse L site = (-16*I,0) ∧ packet b ≠ sparse L := by
  have e : packet b site = (0,-16) := by
    rw [away b _ (by cases b <;> decide) (by decide) (by decide)]
    exact congrArg Prod.fst homeTwo
  have f : sparse L site = (-16*I,0) := congrArg Prod.fst (hit L)
  refine ⟨e,f,fun t => ?_⟩
  have z := congrArg Prod.snd (congrFun t site)
  rw [e,f] at z
  norm_num at z

end

end Seeker.Link217
