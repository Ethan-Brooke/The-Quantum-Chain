/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_on_undoing_one_tick_the_highest_disagreement_moves_out_and_its_lower_entry_cannot_disappear
title: A change of the lower entry at the highest differing place is still visible in the unique previous tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: A change of the lower entry at the highest differing place is still visible in the unique previous tick. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheAgreementAboveAPlaceAndTheCubicSetOfKnocks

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

theorem localEq (X Y : Wave) (k : Fin 3) (p v : V3)
    (a : move k X p (ahead k v) = move k Y p (ahead k v))
    (b : move k X p (behind k v) = move k Y p (behind k v)) :
    X p v = Y p v := by
  have e : ∀ (x y : C2), x.1 + I*x.2 = y.1 + I*y.2 → x.1 - I*x.2 = y.1 - I*y.2 → x = y := by
    intro x y s t
    apply Prod.ext
    · linear_combination (s+t)/2
    · apply mul_left_cancel₀ I_ne_zero
      linear_combination (s-t)/2
  apply Prod.ext
  · apply e
    · simpa only [move,cTick,cRelay,Mirror209.back] using congrArg (fun z => z.1.1) a
    · simpa only [move,cTick,cRelay,forth] using congrArg (fun z => z.1.2) b
  · apply e
    · simpa only [move,cTick,cRelay,Mirror209.back] using congrArg (fun z => z.2.1) a
    · simpa only [move,cTick,cRelay,forth] using congrArg (fun z => z.2.2) b

theorem backStays {X : Wave} {k : Fin 3} (h : stays (move k X)) : stays X := by
  intro p q n
  have a : stays (move k 0) := staysMove (by intro _ _ _; rfl) _
  exact localEq X 0 k p q ((h _ _ n).trans (a _ _ n).symm) ((h _ _ n).trans (a _ _ n).symm)

theorem backAbove {X Y : Wave} {k : Fin 3} {p : V3}
    (h : above p (move k X) (move k Y)) :
    above (ahead k p) X Y ∧
      ((X site (ahead k p)).2.2 = (Y site (ahead k p)).2.2 →
       (move k X site p).2.2 = (move k Y site p).2.2) := by
  have hi (v : V3) (e : height (ahead k p) ≤ height v) :
      move k X site (ahead k v) = move k Y site (ahead k v) := by
    have lt : height p < height (ahead k v) := by
      rw [(neighbors p k).2] at e
      rw [(neighbors v k).2]
      omega
    exact h _ lt.le (fun eq => (ne_of_lt lt) (congrArg height eq.symm))
  constructor
  · intro v a n
    apply localEq X Y k site v (hi _ a)
    apply h
    · rw [(neighbors v k).1]
      rw [(neighbors p k).2] at a
      omega
    · exact fun t => n ((forth k v).symm.trans (congrArg (ahead k) t))
  · intro r
    have eq := congrArg (fun z => z.2.1) (hi _ le_rfl)
    simp only [move,cTick,cRelay,Mirror209.back] at eq
    simp only [move,cTick,cRelay]
    linear_combination eq - 2*I*r

end

end Seeker.Mark216
