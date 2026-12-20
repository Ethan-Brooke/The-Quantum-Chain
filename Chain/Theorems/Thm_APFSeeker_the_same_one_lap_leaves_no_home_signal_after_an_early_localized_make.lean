/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_the_same_one_lap_leaves_no_home_signal_after_an_early_localized_make
title: A first flight following localization removes every entry at home before the six ticks of the original writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: A first flight following localization removes every entry at home before the six ticks of the original writer. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoOpposedWeightsAtTheOriginalServiceEntry
import Theorems.Thm_APFSeeker_the_full_home_pair_returns_before_any_projection_by_the_writer

set_option autoImplicit false

namespace Seeker.Balance268

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

theorem vacant (j : Joint2) (q : V3) :
    Home263.lapOne (onlyAtJ site site j) site q = zeroJ := by
  rfl

theorem emptyAfter (x : Room) (j : Joint2) (hx : x.1.2 = onlyAtJ site site j) :
    here (six (afterLap true x)) = zeroJ := by
  have slice : (afterLap true x).1.2 site = onlyAtJ site site zeroJ site := by
    change Home263.lapOne x.1.2 site = _
    rw [hx]
    funext q
    rw [vacant]
    simp [onlyAtJ]
  rw [Raw267.atCut _ zeroJ slice]
  rfl

theorem needs {x y : Room} (ex : Executes step Coupling.trial x y) :
    gainPair false (here (six x)) ≠ zeroJ := by
  have tail := (Start256.splitAfter (Run128.sixRun x) (TurnWriter.writeServe site) y).mp ex
  obtain ⟨z,go,_⟩ := tail
  exact ((WriterBoundary.writer_rule site _ z).mp go).1

theorem blocked (x : Room) (j : Joint2) (hx : x.1.2 = onlyAtJ site site j) :
    ¬ ∃ y, Executes step ((lap true).append Coupling.trial) x y := by
  rintro ⟨y,e⟩
  have nz := needs ((Start256.splitAfter (FieldLap130.run true x) Coupling.trial y).mp e)
  rw [emptyAfter x j hx] at nz
  exact nz rfl

end Seeker.Balance268
