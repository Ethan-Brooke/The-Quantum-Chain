/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_the_original_receiver_uses_the_relay_at_three_keys
title: On the served trial both rings advance exactly on the open headings of the stored sum
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: On the served trial both rings advance exactly on the open headings of the stored sum. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_displayed_members_drive_the_open_headings_of_their_sum
import Theorems.Thm_APFSeeker_four_ordinary_ticks_settle_each_loaded_ring

set_option autoImplicit false

namespace Seeker.Drive197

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

theorem runResponse (s : Room) : Executes step respond s (response s) := by
  apply (executes_append step _ _ _ _).mpr
  exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,loadRuns s,runFour 0 _⟩,runFour 1 _⟩

theorem responseData (s : Room) : (response s).1 = s.1 ∧ (response s).2.1 = s.2.1 := by
  exact ⟨rfl,by rw [response,sameListed,sameListed,loadListed]⟩

theorem follows (s : Room) (p r : Fin 4) (h : paired (reopened s) (p,r)) :
    let q := famSum (members s)
    paired (response s) (next p (lit true q), next r (lit false q)) := by
  have l : context89 (reopened s).2 0 = (input p,eight p) := h.1
  have y : context89 (reopened s).2 1 = (input r,eight r) := h.2
  constructor
  · unfold Prepare150.atPhase response
    rw [untouched 1 0 (by decide)]
    apply stepAt
    rw [inputs,l]
    rfl
  · apply stepAt
    rw [untouched 0 1 (by decide),inputs,y]
    rfl

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem paid (h : Complete C hr b w s) (on : ∀ i, value (s.2.1 i) = true) :
    Complete C hr b (w.append loadWord) (loaded s) ∧
    Complete C hr b ((w.append loadWord).append (four 0)) (advance 0 (loaded s)) ∧
    Complete C hr b (w.append respond) (response s) := by
  have onL : ∀ i, value ((loaded s).2.1 i) = true := by
    rw [loadListed]
    exact on
  have onA : ∀ i, value ((advance 0 (loaded s)).2.1 i) = true := by
    rw [sameListed]
    exact onL
  have l := addRun C hr b _ _ _ _ h (loadRuns s) loadCost
    (Series150.keepsTask C hr s (loaded s) rfl onL h.2.2.1)
  have f := advancePaid l onL 0
  refine ⟨l,f,?_⟩
  simpa only [Word.append_assoc,respond,response] using advancePaid f onA 1

theorem law (h : served C hr b w s a) :
    served C hr b (w.append lap) (endRoom s) (cycle a) := by
  have bankPaid := (Relay196.presentPaid h).2
  have settled := (Relay196.restorePaid h bankPaid).1
  have on : ∀ i, value ((bank s).2.1 i) = true := (Frame194.secondPaid h).2.1
  have phase := follows (bank s) a.1 (a.2+1) settled.2.2
  dsimp only at phase
  rw [(Relay196.relayFamily h).2.1,Frame194.readAt s a h.2.2] at phase
  refine ⟨?_,?_,phase⟩
  · simpa only [lap,Word.append_assoc,endRoom] using (paid bankPaid on).2.2
  · rw [endRoom,(responseData _).2]
    exact on

theorem changes (a : Pair) :
    ((cycle a).1 ≠ a.1 ↔ SideOpen true (relay (vector a))) ∧
    ((cycle a).2 ≠ a.2+1 ↔ SideOpen false (relay (vector a))) := by
  have alt (p : Fin 4) (d : Bool) : next p d ≠ p ↔ d = true := by
    fin_cases p <;> cases d <;> decide
  exact ⟨(alt _ _).trans (litIff true _),(alt _ _).trans (litIff false _)⟩

theorem witness (h : served C hr b w s a) :
    Executes step lap s (endRoom s) ∧
    served C hr b (w.append lap) (endRoom s) (cycle a) ∧
    (endRoom s).1 = s.1 ∧ (endRoom s).2.1 = s.2.1 ∧
    ((cycle a).1 ≠ a.1 ↔ SideOpen true (famSum (members (bank s)))) ∧
    ((cycle a).2 ≠ a.2+1 ↔ SideOpen false (famSum (members (bank s)))) := by
  have run := (executes_append step present respond s (endRoom s)).mpr
    ⟨bank s,Relay196.presentRuns s,runResponse _⟩
  refine ⟨run,law h,(responseData _).1.trans (Knock132.gridFixed 1 s),
    (responseData _).2.trans (Prepare150.ownAfter 1 s),?_⟩
  rw [(Relay196.relayFamily h).2.1,Frame194.readAt s a h.2.2]
  exact changes a

end Seeker.Drive197
