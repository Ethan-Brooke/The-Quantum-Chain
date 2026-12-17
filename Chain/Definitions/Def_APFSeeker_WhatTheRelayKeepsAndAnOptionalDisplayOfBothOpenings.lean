/-
APF Foundation Ledger — private research, Seeker 198
name: APFSeeker_WhatTheRelayKeepsAndAnOptionalDisplayOfBothOpenings
title: Native mark keys, syntactic openings and a separate readable display on one original receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 501, Seeker 197, the native B06 kept fragment, E4 wires and typed execution.
statement: Native mark keys, syntactic openings and a separate readable display on one original receiver. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_passes_the_relay_to_both_rings_at_the_same_three_keys

set_option autoImplicit false

namespace Seeker.Kept198

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Drive197
open Seeker.Relay196 (send tap storeWord recoverWord)
open Seeker.Cells151 (residual readCell bit)

abbrev W := Wire twoModulators.dims

def word (f : W) : LocalWord := .single (.marks (0,0) (.wire twoModulators f))

def applyWire (f : W) (s : Room) : Room :=
  (s.1,runWire twoModulators.dims f s.2)

noncomputable def contacts : Finset (Rec gTwo) :=
  Finset.univ.map (inrE gTwo)

/-- A mathematical examination of syntax, outside the operations of the mark reader. -/
def extract : Form → Form
  | .cross (.beside (.cross (.beside _ (.cross y))) _) => y
  | _ => .blank

def terms (s : Room) : Bool × Bool :=
  (value (extract (s.2.2 0)),value (extract (s.2.2 9)))

def openings (s : Room) : Bool × Bool :=
  (lit true (famSum (members s)),lit false (famSum (members s)))

def compose (f g : W) : W := APFMark.Inside.thenWire twoModulators.dims f g

def pairTicks (k : Fin 2) : W := compose (Split150.ringWire k) (Split150.ringWire k)

def fourTicks (k : Fin 2) : W := compose (pairTicks k) (pairTicks k)

/-- The expression for the response in a single parallel update. -/
def compiled : W := compose (compose loadWire (fourTicks 0)) (fourTicks 1)

/-- A separate optional word. Read the old openings beside the computed result
by temporarily using the complementary gates of the first ring. -/
def showWire : W :=
  (compiled.1,fun j => if j.val = 3 then gate true else if j.val = 7 then gate false
    else compiled.2 j)

def displayed (s : Room) := applyWire showWire s

def repair : W :=
  (fun i => .var i.val,fun j =>
    if j.val = 3 then .cross (.var 6) else if j.val = 7 then .cross (.var 10)
    else .var (2+j.val))

def repaired (s : Room) := applyWire repair (displayed s)

def both (s : Room) : Bool × Bool := (bit s (.inr 3),bit s (.inr 7))

def ask (v : LocalWord) (s : Room) (C : NNReal) (hr : Respects C) (b : Bool)
    (j : Fin 18) (answer : Bool) : Prop :=
  let p := v.append (readCell (.inr j))
  (InClass C gTwo (launch b) ⟨gTwo,p⟩ ↔ answer = true) ∧
  (answer = true → Complete C hr b p s) ∧ charge p = keys

end Seeker.Kept198
