/-
APF Foundation Ledger — definition candidate, 2026-12-10
name: APFSeeker_TheRetainedInteriorAndRepeatedService
title: The native eighteen-cell store and consecutive executions of the same serving word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 325, item five. Paper 1 Supplement v9.28, original occupancy and complete resource account. Seeker 098 in the original two-ring world.
statement: The data are stored once. Each successor runs the same native word from the preceding complete room.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheWordsOfTheCompact097Certificate
import Definitions.Def_APFSeeker_SharedWordsFromServiceLocal92

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.OccupiedFlight APFMark.Inside LawsOfForm
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Service097 (LocalWord)
open Seeker.Dispatch (Room)
open Seeker.Derivation (sameWord zeroGain flatFinish)

namespace Seeker.Memory098

abbrev Interior98 := Fin 18 → Form
def memory98 (v : Interior98) : Memory := (fun _ => marked, v)
def storeWire98 (v : Interior98) : Wire twoModulators.dims :=
  (fun _ => eMarked, fun j => embed (v j))
def store98 (v : Interior98) : LocalWord :=
  Word.single (.marks (0,0) (.wire twoModulators (storeWire98 v)))
def storeServe98 (v : Interior98) : LocalWord := (store98 v).append sameWord.val.2
def boolStore98 (bits : Fin 18 → Bool) : Interior98 := fun j => normal (bits j)

end Seeker.Memory098

namespace Seeker.Repeat098

def stepGain325 (z : ℤ × ℤ) : ℤ × ℤ := (4*z.2, -4*z.1)
def gain98 : ℕ → ℤ × ℤ
  | 0 => zeroGain
  | n+1 => stepGain325 (gain98 n)
def seed98 := TwoWaysGrid.onlyAtJ site site TwoWays.singlet
def end98 : ℕ → Memory → Room
  | 0, m => flatFinish m
  | n+1, m => Seeker.Lineage092.normal92 (end98 n m) (CornerScalar.joint (gain98 (n+1)) TwoWays.singlet)
def repeatWord98 : ℕ → LocalWord
  | 0 => sameWord.val.2
  | n+1 => (repeatWord98 n).append sameWord.val.2

end Seeker.Repeat098
