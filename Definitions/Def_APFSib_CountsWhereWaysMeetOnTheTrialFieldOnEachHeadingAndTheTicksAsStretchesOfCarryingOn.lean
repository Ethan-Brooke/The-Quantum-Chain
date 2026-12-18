/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_CountsWhereWaysMeetOnTheTrialFieldOnEachHeadingAndTheTicksAsStretchesOfCarryingOn
title: Counts where ways meet on the trial field, on each heading, and the ticks as stretches of carrying on
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 11:53: "msg first then yes", the yes answering this seat's question of 11:4x:
 "I can type both as theorems of P9 plus the count's definition, so their records can be marked as consequences
 rather than rulings. ... Do you want me to type that?" The two rulings are the author's of 2026-11-20 14:04 HST (a
 way's number is exactly what a count can read of it where it meets other ways, now or after it has been carried on
 further, and nothing more) and 14:11 HST (what a count reads of a way now fixes everything a later count will read
 of it), as typed in passes 115 and 116 (hexactL and hnow). Pass 115's own not_claimed: "nothing here is typed on the
 grid world's own data". The grid world here is APFPaper6.MarkGrid (MarksOnTheGrid), where P9 is charged (diff
 version 6, P9: "charged on the supplied relay and tick field").
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs here.
statement: in words.
 1. The sum of two numbers, part by part.
 2. What a number counts on one heading: the two squares of its two parts there. The first heading is the parts r
    and x (the heading with the axis, which tickField brings from the place behind); the second is y and z (the
    heading against it, brought from the place ahead). Under D0 each is one whole Gaussian number.
 3. What two fields count together at a place on a heading, beyond what each counts alone. Ways meet only at one
    place with one heading (pass 115's note), so a count is read at a place, on a heading.
 4. A stretch of carrying on: a list of axes, run as the trial's own tickField, one after another. On the trial a
    tick keeps no record (kf of a tick is empty) and leaves the book as it is.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false

namespace APFSib.TwentyNovember

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- The sum of two numbers, part by part. -/
def addN (a b : Num4) : Num4 := ⟨a.r + b.r, a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- What a number counts on a heading: the two squares of its two parts there. `true` is the heading with the
axis (parts r and x), `false` the heading against it (parts y and z). -/
def wOn : Bool → Num4 → ℤ
  | true, q => q.r ^ 2 + q.x ^ 2
  | false, q => q.y ^ 2 + q.z ^ 2

/-- What two fields count together at place `p` on heading `h`, beyond what each counts alone. -/
def countAt (p : V3) (h : Bool) (ψ e : V3 → Num4) : ℤ :=
  wOn h (addN (ψ p) (e p)) - wOn h (ψ p) - wOn h (e p)

/-- A stretch of carrying on: the trial's ticks onto the listed axes, one after another. -/
def ticks : List (Fin 3) → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | k :: t, ψ => ticks t (tickField k ψ)

end APFSib.TwentyNovember
