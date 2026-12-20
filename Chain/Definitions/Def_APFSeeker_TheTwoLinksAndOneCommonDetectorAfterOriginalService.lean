/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_TheTwoLinksAndOneCommonDetectorAfterOriginalService
title: Two single-link changes and a first-way make and read at the sixth tick
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Two single-link changes and a first-way make and read at the sixth tick. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_trial_statements_for_link_geometry_and_receiver_execution
import Definitions.Def_APFSib_TheEchoBrokenASeedAtTheOriginTheTubeFormWithOneLinkNudgedByAQuarterTurnAndTheCountAroundASquare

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

def echo : V3 := ⟨1,0,1⟩
def near : V3 := ⟨0,1,1⟩
def port : V3 := ⟨0,2,0⟩
def table (a : Bool) : LinksQ := if a then nudgedTube 0 near else tubeFormLinks
def bit := TiedGrid.wayRec true (0,0) port false
def addr : Rec gTwo := Sum.inl bit
noncomputable def paid := insert addr keys
def mk : Fr gTwo gTwo := .grid _ (.mk _ true port false)
def rd : Fr gTwo gTwo := .grid _ (.rd _ true port false)
def check : Word Fr gTwo gTwo := .cons mk (.single rd)
def runTo (k : Fin 2) : Word Fr gTwo gTwo := (Knock132.wholeWord k).append (flight 6)
def readAt (k : Fin 2) := (runTo k).append check
noncomputable def arrive (a : Bool) (k : Fin 2) : StQ gTwo :=
  reached 6 (liftRoom (table a) (served k))
noncomputable def finish (a : Bool) (k : Fin 2) := actQO mk (arrive a k)

def aligned (i : Fin 3) (p : V3) : Prop :=
  (p.y - p.z) % 2 = (if i = 1 then 1 else 0)

def supported (i : Fin 3) (F : JField) : Prop :=
  ∀ p q, ¬ aligned i p → F p q = zeroJ

def safe {g : Ctx} (x : StQ g) : Prop := supported g.1.1 x.1.1.2

def agrees (L R : LinksQ) : Prop :=
  ∀ i p, (i = 0 → (p.y - p.z) % 2 = 0) → L i p = R i p

end Seeker.Link226
