/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_TheSpectralWeightOfOneTravelingRow
title: The sum of the two squared moduli in one momentum reading of the first row
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: The sum of the two squared moduli in one momentum reading of the first row. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_reads_the_registered_sign_but_no_continuation_gives_the_whole_sparse_report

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

def weight (v : C2) : ℝ := Complex.normSq v.1 + Complex.normSq v.2

def traveling (F : JField) : Packet := fun q => (see F site q).1

def realFreq (a : Momentum) : Prop :=
  a.1.im = 0 ∧ a.2.1.im = 0 ∧ a.2.2.im = 0

end

end Seeker.Mark216
