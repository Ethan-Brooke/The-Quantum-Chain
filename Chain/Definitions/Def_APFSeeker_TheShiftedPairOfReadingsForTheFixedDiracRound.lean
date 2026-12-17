/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_TheShiftedPairOfReadingsForTheFixedDiracRound
title: Two readings of one field with fixed input and output registrations tested against the master Dirac round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: Two readings of one field with fixed input and output registrations tested against the master Dirac round. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_service_has_both_mirror_modes_and_excludes_the_exact_mass_insertion_at_every_cut

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

abbrev Hand := Fin 2 → ℂ

def oneNode : Momentum := shifted 0
def twoNode : Momentum := shifted oneNode
def threeNode : Momentum := shifted twoNode

def readAt (F : Packet) (a : Momentum) : Hand := toVec (reading a F)

def reportAt (F : Packet) (label : Hand → Hand) (a : Momentum) : Fin 2 ⊕ Fin 2 → ℂ :=
  Sum.elim (readAt F a) (label (readAt F (shifted a)))

def fits (F G : Packet) (source dest : Hand → Hand) (gain : ℂ) (μ s : ℝ)
    (p : ℝ × ℝ × ℝ) : Prop :=
  reportAt G dest (kC s p) =
    gain • (diracRound μ p s *ᵥ reportAt F source (kC s p))

def sample (s : ℝ) (j : ℕ) : ℝ × ℝ × ℝ :=
  let x := (j:ℝ) * Real.pi / (2*s)
  (x,x,x)

open APFOne.OccupiedFlight

def endpoint (n : ℕ) := room101 n served

def request (q : V3) (side : Bool) : Word Fr gTwo gTwo :=
  Word.single (.grid gTwo.2 (.mk (0,0) false q side))

def newKey (q : V3) (side : Bool) : Rec gTwo :=
  .inl (TiedGrid.wayRec false (0,0) q side)

def extent (q : V3) (side : Bool) : Prop :=
  charge (request q side) = {newKey q side} ∧ newKey q side ∉ keys ∧
  ∀ l : Word Fr gTwo gTwo, charge l = keys →
    charge (l.append (request q side)) = insert (newKey q side) keys ∧
    calibration gTwo (charge (l.append (request q side))) = 4 ∧
    ∀ ε, Price086.bill86 ε (l.append (request q side)) = 4*ε
end

end Seeker.Scope214
