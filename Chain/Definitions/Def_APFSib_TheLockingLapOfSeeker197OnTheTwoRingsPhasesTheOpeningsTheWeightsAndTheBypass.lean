/-
APF Foundation Ledger — definition node (Sib, 2026-12-15; not gated, not reviewed)
name: APFSib_TheLockingLapOfSeeker197OnTheTwoRingsPhasesTheOpeningsTheWeightsAndTheBypass
title: The locking lap of Seeker 197 on the two rings' phases: the openings, the weights and the bypass
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 05:44 Pacific: "See msgs". Seeker 197 (Closet 05b93dd, 15 December): the
 relay's display drives both rings; for each heading a fixed wire tests whether it is open (its weight not
 nought), and flips that ring's input when it is; after two laps the relative phase locks and every later display
 has weights (8, 0); the bypass (pass 196's plain recovery, the same eight ticks) also serves; the bill stays 3
 epsilon for every finite run. The lap is written here as his replay (seeker/197/checks/replay197.py) asserts it:
 from held phases (x, y), final = (x + open1, y + 1 + open2) and bypass = (x, y + 1), where the weights are (8, 0),
 (0, 8) or (4, 4) as y + 1 - x is 0, 2, or odd. Checked against all sixteen rows of his REPLAY.json.
status: SUPPLIED definitions; no claim.
statement: in words. A held pair is the two rings' phases, each modulo four.
 1. relPhase s: y + 1 - x, the relative phase the display sees (after pass 196's first knock of the second ring).
 2. weightsOf s: the weights of the family's two headings: (8, 0) at relative phase 0, (0, 8) at 2, (4, 4) otherwise.
 3. openOne s, openTwo s: whether each heading is open (its weight not nought).
 4. lap s: one lap with the feedback: the first ring one step further when the first heading is open; the second
    ring one step for pass 196's first knock and one further when the second heading is open.
 5. bypassLap s: the same lap with pass 196's plain recovery: the second ring's first knock only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace APFSib.Locking

/-- 1. The relative phase the display sees. -/
def relPhase (s : ZMod 4 × ZMod 4) : ZMod 4 := s.2 + 1 - s.1

/-- 2. The weights of the family's two headings. -/
def weightsOf (s : ZMod 4 × ZMod 4) : ℕ × ℕ :=
  if relPhase s = 0 then (8, 0) else if relPhase s = 2 then (0, 8) else (4, 4)

/-- 3. Whether the first heading is open. -/
def openOne (s : ZMod 4 × ZMod 4) : Bool := decide ((weightsOf s).1 ≠ 0)

/-- 3. Whether the second heading is open. -/
def openTwo (s : ZMod 4 × ZMod 4) : Bool := decide ((weightsOf s).2 ≠ 0)

/-- 4. One lap with the feedback. -/
def lap (s : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (s.1 + (if openOne s then 1 else 0), s.2 + 1 + (if openTwo s then 1 else 0))

/-- 5. The same lap with the plain recovery. -/
def bypassLap (s : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 := (s.1, s.2 + 1)

end APFSib.Locking
