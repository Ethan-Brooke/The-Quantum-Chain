/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_AHopOfAWaysFieldARunOfHopsItsFieldWhereItReachesWhatItCarriesItsDrawingAndTicksAlongAListOfAxes
title: A hop of a way's field; a run of hops, its field, where it reaches, what it carries and its drawing; ticks
 along a list of axes
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 19:35: "Proceed as advised on the open items above" (this seat's next step:
 the field after ticks as a sum over runs). Used: the grid world (APFPaper6.MarkGrid: tickField, ahead, behind,
 onlyAt); the relay and the side kept (APFPaper6.MarkWorld.relay, partOn); drawings and oriented multiplicity
 (APFOriented.Drawing). Basis line: built against master 76b2c9b, BASIS 58; no counted end imports it.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: hop (a hop along an axis on a side: relay, keep the side, move one place), runField (a run of hops done in
 order), ticks (ticks along a list of axes), runsAlong (every run of hops along a list of axes, each axis on either
 side), reach (where a run takes a place), carried (what a run makes of a number held at one place), hopDrawing (how
 often a run makes each hop), revHop (the same axis, the other side).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFPaper6_AWaysNumberAsAMemberOfARing
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence

set_option autoImplicit false

namespace APFSib.MobiusOccupant.SumOverRuns

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. A hop of a way's field along an axis, on a side: at each place the number is relayed and that side kept,
and it moves one place, ahead on the side with the axis (true) and behind on the side against it (false). -/
def hop (k : Fin 3) (s : Bool) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay (ψ (if s then behind k p else ahead k p)))

/-- 2. The field of a run of hops: the hops done in order, the first first. -/
def runField : List (Fin 3 × Bool) → (V3 → Num4) → (V3 → Num4)
  | [], ψ => ψ
  | h :: r, ψ => runField r (hop h.1 h.2 ψ)

/-- 3. Ticks along a list of axes, the first first. -/
def ticks : List (Fin 3) → (V3 → Num4) → (V3 → Num4)
  | [], ψ => ψ
  | k :: ks, ψ => ticks ks (tickField k ψ)

/-- 4. The runs of hops along a list of axes: each axis taken on either side. -/
def runsAlong : List (Fin 3) → List (List (Fin 3 × Bool))
  | [] => [[]]
  | k :: ks => (runsAlong ks).map (fun r => (k, true) :: r) ++ (runsAlong ks).map (fun r => (k, false) :: r)

/-- 5. Where a run of hops takes a place: one place ahead for each hop on the side with its axis, one behind for
each hop against it. -/
def reach : List (Fin 3 × Bool) → V3 → V3
  | [], c => c
  | h :: r, c => reach r (if h.2 then ahead h.1 c else behind h.1 c)

/-- 6. What a run of hops makes of a number held at one place: at each hop, relayed and its side kept. -/
def carried : List (Fin 3 × Bool) → Num4 → Num4
  | [], q => q
  | h :: r, q => carried r (APFPaper6.MarkWorld.partOn h.2 (APFPaper6.MarkWorld.relay q))

/-- 7. The drawing of a run of hops: how often it makes each hop. -/
def hopDrawing (r : List (Fin 3 × Bool)) : APFOriented.Drawing (Fin 3 × Bool) := fun h => (r.count h : ℤ)

/-- 8. The reverse of a hop: the same axis, the other side. -/
def revHop (h : Fin 3 × Bool) : Fin 3 × Bool := (h.1, !h.2)

end APFSib.MobiusOccupant.SumOverRuns
