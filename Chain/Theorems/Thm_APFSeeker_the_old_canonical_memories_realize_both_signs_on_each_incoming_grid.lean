/-
APF Foundation Ledger — private research, Seeker 247
name: APFSeeker_the_old_canonical_memories_realize_both_signs_on_each_incoming_grid
title: Both sign choices are realized by original held ring states on the same supplied grid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Past245 and Read246.
statement: Both sign choices are realized by original held ring states on the same supplied grid. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoHeldSamplesAndAChoiceMadeByTheMarks
import Theorems.Thm_APFSeeker_the_original_relative_heading_requires_one_wait_modulo_four

set_option autoImplicit false

namespace Seeker.Timing247

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.RingTest (state stateFacts)
open Seeker.Five097 (canonical97)
open APFPaper5.K1.SideAndRing (held)

theorem onHeld (xs : List (Fin 8)) (z : GateOrder.RingState) (h : held z) :
    GateOrder.run xs z = z := by
  induction xs with
  | nil => rfl
  | cons i _ ih =>
    have f : GateOrder.refresh i z = z := by
      refine Prod.ext rfl ?_
      funext j
      change (if j = i then eightStep z.1 z.2 j else z.2 j) = z.2 j
      unfold held at h
      rw [h,ite_self]
    rw [GateOrder.run,f,ih]

theorem atStart (s : Room) (x y : D) (a : Return.L s = state x)
    (b : Return.R s = state y) : tag s = (x.1 == y.1) := by
  obtain ⟨_,_,_,l,r⟩ := Return.pairRun Return.order s
  have p : Return.L (Return.settled s) = state x :=
    l.trans ((congrArg (GateOrder.run Return.order) a).trans (onHeld _ _ (stateFacts x).1))
  have q : Return.R (Return.settled s) = state y :=
    r.trans ((congrArg (GateOrder.run Return.order) b).trans (onHeld _ _ (stateFacts y).1))
  change ((readD (Return.L (Return.settled s))).1 == (readD (Return.R (Return.settled s))).1) = _
  rw [p,q,(stateFacts x).2.1,(stateFacts y).2.1]

theorem canonicalTag (p : Joint2) (x y : D) :
    tag (source (canonical97 x y) p) = (x.1 == y.1) := by
  obtain ⟨a,b⟩ := Held094.decode94 (state x) (state y)
  exact atStart _ x y a b

theorem bothSigns (p : Joint2) (x : D) (b : Bool) :
    tag (source (canonical97 (aim x b) x) p) = b := by
  rw [canonicalTag]
  exact (commonTurn x b).2

end Seeker.Timing247
