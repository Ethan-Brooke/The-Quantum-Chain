/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_TheTwoIntermediateSitesTheRemoteReturnAndTheRepeatedOriginalWord
title: Two fourth-tick sites, the sixth-tick exchange and the twelve-tick return to the original receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: Two fourth-tick sites, the sixth-tick exchange and the twelve-tick return to the original receiver. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_service_round_and_remake_preserve_the_full_task_and_the_three_key_comparison

set_option autoImplicit false
namespace Seeker.Relay211
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

def east : V3 := ⟨1,0,1⟩
def west : V3 := ⟨-1,0,1⟩
def far : V3 := ⟨0,0,2⟩

def localMix (v : Num4) : Num4 := ⟨v.y-v.x,v.r+v.z,v.r-v.z,v.x+v.y⟩
def partner (v : Num4) : Num4 := ⟨-v.x,v.r,v.z,-v.y⟩
def swapScale (v : Num4) : Num4 := ⟨-2*v.z,2*v.y,-2*v.x,2*v.r⟩
def returnScale (v : Num4) : Num4 := ⟨2*v.z,-2*v.y,2*v.x,-2*v.r⟩
def rowsOf (L : Num4 → Num4) (J : Joint2) : Joint2 := (L J.1,L J.2)

def fourth (F : JField) := tickSecond 1 (fly F)
def onward (F : JField) := tickSecond 0 (tickSecond 2 F)
def six (F : JField) := fly (fly F)
def twelve (F : JField) := six (six F)
def seed (J : Joint2) := onlyAtJ site site J
def isolate (F : JField) := onlyAtJ site far (F site far)
def rest (F : JField) : JField := fun p q =>
  if p = site ∧ q = far then zeroJ else F p q

def outbound : Word Fr gTwo gTwo := laps101 2
def cycleWord : Word Fr gTwo gTwo := outbound.append (outbound.append Profile210.old)
def repeatWord : ℕ → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => (repeatWord n).append cycleWord
def held (n : ℕ) : Room := CornerScalar.state ((4 : ℤ)^n,0) served
def block (n : ℕ) := Coupling.trial.append (repeatWord n)

def stopSide (s : Bool) : Fr gTwo gTwo := .grid _ (.mk (0,0) false far s)
def stopKey (s : Bool) : Rec gTwo := .inl (TiedGrid.wayRec false (0,0) far s)
def inspectSide (s : Bool) : Fr gTwo gTwo := .grid _ (.rd (0,0) false far s)
def keepSide (s : Bool) := (Word.single (stopSide s)).append (Word.single (inspectSide s))
def picked (s : Bool) := act (stopSide s) (room101 2 served)
def remade (s : Bool) := act (writer site) (room101 2 (picked s))
def withSide (s : Bool) := ((Coupling.trial.append outbound).append (keepSide s)).append
    (outbound.append Profile210.old)
end

end Seeker.Relay211
