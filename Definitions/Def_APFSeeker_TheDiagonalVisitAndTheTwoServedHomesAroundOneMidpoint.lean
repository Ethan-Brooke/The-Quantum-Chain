/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_TheDiagonalVisitAndTheTwoServedHomesAroundOneMidpoint
title: A diagonal visit and the service of two home sites on the two sides of one y midpoint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: A diagonal visit and the service of two home sites on the two sides of one y midpoint. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_incoming_sites_feed_the_same_writer_but_cannot_hold_their_own_original_pair_records
import Theorems.Thm_APFSeeker_the_same_three_key_word_accepts_a_supplied_book_but_does_not_create_the_flank_entries
import Theorems.Thm_APFSeeker_waiting_until_a_later_cut_cannot_supply_the_second_adjacent_fresh_home

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (gainPair madePairF)

def hub : V3 := ⟨1,1,1⟩
def north : V3 := ⟨0,2,0⟩
def middle : V3 := ⟨0,1,0⟩
def src (p : V3) := p = site ∨ p = north ∨ p = hub

def first : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick1 (0,0))) (.cons (.grid _ (.tick1 (1,0)))
    (.cons (.grid _ (.tick1 (2,0))) (.nil _)))
def nine := (Coupling.three.append Coupling.three).append Coupling.three
def hop := first.append nine
def visit (p : V3) := hop.append (writeServe p)
def path := ((Coupling.trial.append (visit hub)).append (visit north)).append (visit hub)
def checkAt (p : V3) : Word Fr gTwo gTwo := .single (.grid _ (.rdPair (0,0) p false))
def pairReads := (checkAt site).append (checkAt north)
def untilCut := (path.append nine).append pairReads
def allDone := untilCut.append Coupling.three

def left (F : JField) := tickFirst 0 (tickFirst 2 (tickFirst 1 F))
def right (F : JField) := tickSecond 0 (tickSecond 2 (tickSecond 1 F))
def fly (F : JField) := right (right (right F))
def carry (s : Room) (F : JField) : Room := ((s.1.1,F),s.2)
def stop (p : V3) (s : Room) :=
  ServingMotion.finish (act (writer p) (carry s (fly (left s.1.2))))
noncomputable def s0 := flatFinish named83
noncomputable def s1 := stop hub s0
noncomputable def s2 := stop north s1
noncomputable def s3 := stop hub s2
noncomputable def cut := carry s3 (fly s3.1.2)
noncomputable def close := carry cut (right cut.1.2)
def afterOne : Ctx := ((0,1),APFMark.Inside.twoModulators)
noncomputable def nextRoom : St afterOne := ((cut.1.1,tickSecond 1 cut.1.2),cut.2)
def valueAt (p : V3) (J : Joint2) : JField := fun _ q => if q = p then J else zeroJ
def extra (p : V3) : Rec gTwo := Sum.inl (pairKey p)
noncomputable def fiveKeys := insert (extra hub) (insert (extra north) keys)

end Seeker.Clock200
