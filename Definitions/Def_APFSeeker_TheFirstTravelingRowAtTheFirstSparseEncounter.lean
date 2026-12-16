/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_TheFirstTravelingRowAtTheFirstSparseEncounter
title: The first row of the anchored sparse calculation and its real momentum reports under arbitrary labels on the other hand
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: The first row of the anchored sparse calculation and its real momentum reports under arbitrary labels on the other hand. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_single_row_of_the_sparse_second_field_cannot_be_delivered_even_up_to_scale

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

def sparse (L : ℕ) : Packet :=
  fun q => (see (placedKnock (cube L) (endpoint 2).1.2) site q).1

def matchesAll (F G : Packet) (d : ℂ) (left right : Hand → Hand) : Prop :=
  ∀ p : ℝ × ℝ × ℝ, reportAt F left (kC 1 p) = d • reportAt G right (kC 1 p)

end

end Seeker.Mark216
