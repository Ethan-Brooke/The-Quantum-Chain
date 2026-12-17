/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_anchored_cubic_knock_first_reaches_a_live_site_on_the_second_round
title: For any lattice spacing at least three the first round misses and the second round changes just the home value
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: For any lattice spacing at least three the first round misses and the second round changes just the home value. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_second_way_stays_in_a_box_with_radius_one_per_complete_flight
import Theorems.Thm_APFSeeker_the_site_sign_and_the_knock_after_the_third_map_can_be_read_without_the_site_address

set_option autoImplicit false

namespace Seeker.Mark216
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
noncomputable section

open Seeker.Coupling (height neighbors)
open APFPaper6.MarkGrid (ahead behind)

theorem atMask (n : ℕ) (mask : V3 → Bool) (p q : V3) :
    see (placedKnock mask (endpoint n).1.2) p q =
    if mask q then Mirror209.mix 0 1 (flight n) p q else flight n p q := by
  cases b : mask q <;> simp [placedKnock,see,b,exactKnock,Mirror209.mix,flight,endpoint]

theorem unchanged (n : ℕ) (mask : V3 → Bool) (p q : V3) (h : flight n p q = 0) :
    see (placedKnock mask (endpoint n).1.2) p q = flight n p q := by
  rw [atMask]
  simp [Mirror209.mix,h,spin]

theorem maskStays (n : ℕ) (mask : V3 → Bool) :
    stays (see (placedKnock mask (endpoint n).1.2)) := by
  intro p q ne
  have h := heldHere n p q ne
  exact (unchanged n mask p q h).trans h

theorem cubeOff {L n : ℕ} (h : 3 ≤ L) (r : n ≤ 2) (q : V3) (ne : q ≠ site) :
    see (placedKnock (cube L) (endpoint n).1.2) site q = flight n site q := by
  by_cases b : cube L q = true
  · apply unchanged
    by_contra e
    exact ne (onlyHome h r (inBox n q e) b)
  rw [atMask,if_neg b]

theorem miss {L : ℕ} (h : 3 ≤ L) :
    see (placedKnock (cube L) (endpoint 1).1.2) = flight 1 := by
  funext p q
  by_cases e : p = site
  · subst p
    by_cases d : q = site
    · subst q
      apply unchanged
      exact Prod.ext ((actualSpace true 1).2 site (by norm_num [height,site]))
        ((actualSpace false 1).2 site (by norm_num [height,site]))
    exact cubeOff h (by decide) q d
  exact unchanged _ _ _ _ (heldHere _ p q e)

theorem homeTwo : flight 2 site site = ((0,-16),(16,0)) := by
  change see (fly (fly served.1.2)) site site = _
  rw [ground]
  unfold see
  rw [Profile210.twoAtHome]
  norm_num [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,origin,toC]

theorem hit (L : ℕ) :
    see (placedKnock (cube L) (endpoint 2).1.2) site site = ((-16*I,0),(0,16*I)) := by
  rw [atMask,if_pos (by simp [cube,site]),Mirror209.mix,homeTwo]
  norm_num [spin,signAt,height,site,mul_comm]

end

end Seeker.Mark216
