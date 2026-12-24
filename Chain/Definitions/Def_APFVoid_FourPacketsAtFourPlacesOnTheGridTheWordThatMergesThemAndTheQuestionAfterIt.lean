/-
name: APFVoid_FourPacketsAtFourPlacesOnTheGridTheWordThatMergesThemAndTheQuestionAfterIt
title: Four packets at four places on the grid, the word that merges them, and the question after it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the four-port merge, Closet void/four-port-merge-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 port, packet, load, inputs, total, inRoom: the four places, a packet, a list of them set beside the reference, and their sum. column, encode, supported, flown, saved: what arrives at home after some laps, and the room
 left. takeCol, checkBack, merge, checkWord: the mark that merges, and the question.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Definitions.Def_APFVoid_TheLapsAfterTheServiceOf096TheirFieldsTheTerminalWordAndTheTwoSelections
import Theorems.Thm_APFVoid_one_launch_of_096_gives_every_net_count_by_waiting_two_selections_split_it_on_both_sides_and_one_shared_step_makes_two_histories_one

set_option autoImplicit false

noncomputable section

namespace Astra.FourPortMerge

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open APFPaper6.TwoWays (Joint2 gainSecond singlet jadd)

open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madeSecondF)

open APFOne.TicksBeforePair (site)

open APFOne.LoadedInlet (fly)

open APFOne.WriterBoundary (addField)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room)

open Seeker.Lineage091 (lapRuns91 move91 flightWord91)

def port : Fin 4 → V3 := ![⟨2,-2,0⟩,⟨2,0,-2⟩,⟨2,0,2⟩,⟨2,2,0⟩]

def packet (i : Fin 4) (z : GaussianInt) : JField :=
  CornerScalar.field (z.re,z.im) (onlyAtJ site (port i) singlet)

abbrev Entry := Fin 4 × GaussianInt

def load : List Entry → JField
  | [] => Seeker.Coupling.source false
  | (i,z)::L => addField (packet i z) (load L)

def total (L : List Entry) : GaussianInt := (L.map Prod.snd).sum

def inputs (a b c d : GaussianInt) : List Entry := [(0,a),(1,b),(2,c),(3,d)]

def inRoom (L : List Entry) : Room := ((fun _ => false,load L),Seeker.Pair083.named83)

def column (n : ℕ) (F : JField) := gainSecond true ((fly^[n] F) site site)

def encode (z : GaussianInt) : Joint2 :=
  (⟨4,0,0,0⟩,⟨-4 - 4*z.re,-4*z.im,0,0⟩)

def supported (F : JField) := ∀ p, p ≠ site → ∀ q, F p q = zeroJ

def flown (L : List Entry) : Room := move91^[4] (inRoom L)

def takeCol : Fr gTwo gTwo := .grid _ (.mk (0,0) false site true)

def checkBack : Fr gTwo gTwo := .grid _ (.mk (0,0) true site false)

def merge := (Astra.EmissionMultiplicity.run 4).append (.single takeCol)

def checkWord := merge.append (.single checkBack)

def saved (s : GaussianInt) : Room :=
  ((Function.update (fun _ => false) (TiedGrid.wayRec false (0,0) site true) true,
    onlyAtJ site site (encode s)),Seeker.Pair083.named83)

end Astra.FourPortMerge
