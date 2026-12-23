/-
name: APFVoid_TheSixteenEntryBankTheChosenMeetingThePanelOfFourFlagsAndTheTableOfLitFlags
title: The sixteen-entry bank, the chosen meeting, the panel of four flags, and the table of lit flags
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, Closet 4bef26e9a, void/raw-crossed-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Bank, taps, drawBank, bits: sixteen entries, two ways by two ways by two signs by two signs; how they are read, drawn and shown.
 2. sourceWire, seed: an entry is marked when its two source signs agree; for the control, one lower way is taken from the knocked taps.
 3. meeting, interaction: each member's own quarter turn on its lower way, and a sign change where both are lower.
 4. signal, panel, shown: the flag of a sum or a difference on one member with a coordinate on the other.
 5. prepared, screened, lamp: the states after the meeting and after the panel, and the table that the flags should show.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_serving_trial_retains_both_signed_ports_and_distinguishes_the_two_controls
import Theorems.Thm_APFSeeker_the_cells_statements_for_matched_circuit_tests

set_option autoImplicit false

namespace Astra.RawCrossed316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Lead Local see tap layout runAt wireAt applyWire weaken)

open APFMark.Inside (twoModulators)

open Seeker.Reuse116 (remaining)

-- Two ways for each member. Each entry retains its full two-by-two raw sign block.

abbrev Block (T : Type) := Bool → Bool → T

abbrev Bank (T : Type) := Bool → Bool → Block T

def ix (b : Bool) : Fin 2 := if b then 1 else 0

def limb (u v : Bool) := u.toNat + 2*v.toNat

def taps : Bank Expr := fun i j u v => tap (limb u v) (ix i) (ix j)

def drawBank (f : Bank Expr) : Lead :=
  layout (fun n i j => f (decide (i = 1)) (decide (j = 1)) (decide (n % 2 = 1)) (decide (n / 2 = 1)))

def bits (s : Room) : Bank Bool := fun i j u v => see s (taps i j u v)

def sourceWire (k : Bool) : Lead := drawBank fun i _ u v =>
  eqSign (Seeker.Meet317.leftTap (k && i) (ix u)) (Seeker.Meet317.rightTap false (ix v))

def flip {T : Type} (neg : T → T) (k : Bool) (x : T) := if k then neg x else x

def quarter {T : Type} (neg : T → T) (right : Bool) (b : Block T) : Block T :=
  fun u v => if right then flip neg (!v) (b u (!v)) else flip neg (!u) (b (!u) v)

/-- Use each member's own quarter turn and a sign change at the common
    lower corner. There is no identification of the two turns. -/
def meeting {T : Type} (neg : T → T) (b : Bank T) : Bank T := fun i j =>
  let first := if i then quarter neg false (b i j) else b i j
  let second := if j then quarter neg true first else first
  fun u v => flip neg (i && j) (second u v)

def interaction (on : Bool) : Lead := drawBank (if on then meeting Expr.cross taps else taps)

-- Nonzero raw sum at the phase port means that at least one corresponding
-- pair of signed entries agrees. For the other port reverse the second sign.

def signal {T : Type} (neg : T → T) (same join : T → T → T)
    (b : Bank T) (right a coord : Bool) : T :=
  let slice := fun k => if right then b coord k else b k coord
  let turned := quarter neg right (slice true)
  let matchAt := fun u v => same (slice false u v) (flip neg a (turned u v))
  join (join (matchAt false false) (matchAt false true))
       (join (matchAt true false) (matchAt true true))

def panel (right : Bool) : Lead := drawBank fun a b _ _ =>
  signal Expr.cross eqSign Expr.beside taps right a b

def shown (s : Room) (a b : Bool) := bits s a b false false

def component (b : Bool) (p : Signs) := if b then p.2 else p.1

def seed (k : Bool) (p q : Signs) : Bank Bool := fun i _ u v =>
  decide (component u (if k && i then spin p else p) = component v q)

def prepared (s : Room) (k on : Bool) := runAt (interaction on) (runAt (sourceWire k) s)

def screened (s : Room) (k on right : Bool) := runAt (panel right) (prepared s k on)

def lamp (k on right a b : Bool) (p q : Signs) :=
  let seedBank := seed k p q
  signal Bool.not (fun x y => decide (x = y)) Bool.or
    (if on then meeting Bool.not seedBank else seedBank) right a b

end Astra.RawCrossed316
