/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_an_address_kept_by_a_native_grid_fragment_is_on_in_the_reached_book
title: Every charged grid key of an executed word is drawn in the actual final book
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: Every charged grid key of an executed word is drawn in the actual final book. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheShiftedPairOfReadingsForTheFixedDiracRound

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

open APFOne.OccupiedFlight

theorem entered {g h : Ctx} (f : Fr g h) (x : St g) (y : St h) (hs : step g h f x y)
    (r : TiedGrid.Rc) (k : Sum.inl r ∈ keptFrag gTwo g h f) : y.1.1 r = true := by
  obtain ⟨run,rfl⟩ := hs
  cases f with
  | marks => simp [keptFrag,inrE] at k
  | knockBoth => simp [keptFrag,inrE] at k
  | grid a f =>
    cases f <;> simp [keptFrag,TiedGrid.kf,inlE] at k <;> subst r
    · exact run
    · exact run
    · simp [act,TiedGrid.act,TiedGrid.made]
    · simp [act,TiedGrid.act,TiedGrid.madePair]

theorem keptOn {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h) (hw : Executes step w x y)
    (r : TiedGrid.Rc) (k : Sum.inl r ∈ charge w) : y.1.1 r = true := by
  induction w with
  | nil => simp [charge,keptByFragments] at k
  | cons f u ih =>
    obtain ⟨z,hz,tail⟩ := hw
    rcases Finset.mem_union.mp k with left|right
    · exact GridRecordsThm.grid_records_stay_drawn_along_words u z y tail r
        (entered f x z hz r left)
    exact ih z y tail right
end

end Seeker.Scope214
