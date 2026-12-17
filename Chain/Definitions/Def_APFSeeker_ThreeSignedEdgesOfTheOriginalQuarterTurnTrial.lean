/-
APF Foundation Ledger — private research, Seeker 217
name: APFSeeker_ThreeSignedEdgesOfTheOriginalQuarterTurnTrial
title: A fixed second way link table on three edges and the unchanged native service followed by its six tick motion
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 and 216, Sib 523.
statement: A fixed second way link table on three edges and the unchanged native service followed by its six tick motion. Link data are supplied at launch. The two interpretations of the word are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_actual_three_key_sign_read_and_one_mirror_pair_settle_the_sparse_application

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

def highOut (plus : Bool) : V3 := ⟨2,if plus then 2 else -2,0⟩
def lowOut (plus : Bool) : V3 := ⟨-2,0,if plus then 2 else -2⟩
def flag (b : Bool) (q : V3) : Prop :=
  q = behind 0 (highOut b) ∨ q = lowOut true ∨ q = lowOut false
instance (b : Bool) (q : V3) : Decidable (flag b q) := by unfold flag; infer_instance

def links (b : Bool) : LinksQ := fun k q => if k = 0 ∧ flag b q then 2 else 0
def endField (b : Bool) := twiceQ (links b) impulse
def unwrapped (b : Bool) : Room := cutQ (links b) served
def packet (b : Bool) : Packet := sampleRow (unwrapped b)
def linkedStart (b f : Bool) := put (links b) (launch f)
def linkedEnd (b : Bool) := put (links b) (unwrapped b)
def totalWord := trial.append motion
def polarity (b : Bool) : ℂ := if b then 1 else -1
def kick (b : Bool) : C2 := (-16 * I * polarity b,16)
def spot (p : V3) (v : C2) : Packet := fun q => if q = p then v else 0

end

end Seeker.Link217
