/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_the_first_clock_restricts_all_first_way_support_to_one_parity
title: The first clock fixes the parity of every active first-way position and excludes an entire class of links
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: The first clock fixes the parity of every active first-way position and excludes an entire class of links. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoLinksAndOneCommonDetectorAfterOriginalService

set_option autoImplicit false

namespace Seeker.Link226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)

open APFPaper6.MarkGrid APFSib.Links

theorem previous (i : Fin 3) (p : V3) (h : ¬ aligned (i+1) p) :
    ¬ aligned i (behind (i+1) p) ∧ ¬ aligned i (ahead (i+1) p) := by
  fin_cases i
  · change ¬ aligned 1 p at h
    change ¬ aligned 0 (behind 1 p) ∧ ¬ aligned 0 (ahead 1 p)
    change (p.y-p.z)%2 ≠ 1 at h
    change (p.y-1-p.z)%2 ≠ 0 ∧ (p.y+1-p.z)%2 ≠ 0
    omega
  · change ¬ aligned 2 p at h
    change ¬ aligned 1 (behind 2 p) ∧ ¬ aligned 1 (ahead 2 p)
    change (p.y-p.z)%2 ≠ 0 at h
    change (p.y-(p.z-1))%2 ≠ 1 ∧ (p.y-(p.z+1))%2 ≠ 1
    omega
  · change ¬ aligned 0 p at h
    exact ⟨h,h⟩

theorem advance (i : Fin 3) (F : JField) (L : LinksQ) (h : supported i F) :
    supported (i+1) (tickFirstThrough (i+1) (L (i+1)) F) := by
  intro p q hp
  obtain ⟨a,b⟩ := previous i p hp
  change Native142.combine (L (i+1) (behind (i+1) p)) (-L (i+1) p)
    (F (behind (i+1) p) q) (F (ahead (i+1) p) q) = zeroJ
  rw [h _ _ a,h _ _ b,Native142.zeroCombine]

theorem combineLeft (a b c : ZMod 4) (x : TwoWays.Joint2) :
    Native142.combine a c zeroJ x = Native142.combine b c zeroJ x := by
  simp [Native142.combine,zeroJ,TwoWaysGrid.swapJ,APFPaper6.MarkWorld.relay,iPow_zero_num]

theorem combineRight (a b c : ZMod 4) (x : TwoWays.Joint2) :
    Native142.combine c a x zeroJ = Native142.combine c b x zeroJ := by
  simp [Native142.combine,zeroJ,TwoWaysGrid.swapJ,APFPaper6.MarkWorld.relay,iPow_zero_num]

theorem linkStep {L R : LinksQ} (e : agrees L R) (i : Fin 3) (F : JField)
    (h : supported i F) :
    tickFirstThrough (i+1) (L (i+1)) F = tickFirstThrough (i+1) (R (i+1)) F := by
  funext p q
  let j := i+1
  change Native142.combine (L j (behind j p)) (-L j p)
      (F (behind j p) q) (F (ahead j p) q) =
    Native142.combine (R j (behind j p)) (-R j p)
      (F (behind j p) q) (F (ahead j p) q)
  have parity (u : V3) (hu : aligned i u) (hj : j = 0) : (u.y-u.z)%2 = 0 := by
    have ne : i ≠ 1 := by intro bad; subst i; exact (by decide : (1:Fin 3)+1 ≠ 0) hj
    simpa [aligned,ne] using hu
  trans Native142.combine (R j (behind j p)) (-L j p) (F (behind j p) q) (F (ahead j p) q)
  · by_cases ok : aligned i (behind j p)
    · rw [e _ _ (parity _ ok)]
    · rw [h _ _ ok,combineLeft (L j (behind j p)) (R j (behind j p))]
  · by_cases ok : aligned i (ahead j p)
    · have t : L j p = R j p := by
        apply e
        intro hj
        have f := parity _ ok hj
        rw [hj] at f
        exact f
      rw [t]
    · rw [h _ _ ok,combineRight (-L j p) (-R j p)]

theorem echoAgrees : agrees tubeFormLinks (nudgedTube 0 echo) := by
  intro i p h
  unfold nudgedTube
  rw [if_neg,add_zero]
  rintro ⟨a,_,b,c⟩
  have e := h a
  rw [b,c] at e
  exact (by decide : ((echo.y - echo.z) % 2) ≠ 0) e

end Seeker.Link226
