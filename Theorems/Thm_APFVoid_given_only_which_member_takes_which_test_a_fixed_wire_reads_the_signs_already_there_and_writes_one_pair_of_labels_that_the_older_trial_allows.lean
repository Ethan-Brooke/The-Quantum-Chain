/-
name: APFVoid_given_only_which_member_takes_which_test_a_fixed_wire_reads_the_signs_already_there_and_writes_one_pair_of_labels_that_the_older_trial_allows
title: Given only which member takes which test, a fixed wire reads the signs already there and writes one pair of labels that the older trial allows
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 with only the setting supplied, Closet 0d064b7f0, void/setting-only-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the sixteen-entry bank of one served receiver. The only thing chosen is which member takes the sum or difference; the other takes the coordinate.
 1. pointer: the wire writes one label for each member, on two marks that read opposite, and the labels are those of the table.
 2. supported: on every bank of sixteen entries whatever, the pair written is one that row 4175's panel shows lit.
 3. readFamily, families: on held rings the pair is a function of the starting signs. After the chosen meeting it is a pair of opposites, and with no
    meeting, or with one lower way knocked, it is as the table says.
note: Void: the choice of component and of wiring is part of the detector's design. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheAgreementBitTheLabelOfTheLiveSumOrDifferenceTheWireThatWritesThePairAndTheTableOfPairs
import Theorems.Thm_APFVoid_each_open_pair_of_labels_is_latched_and_read_back_twice_inside_the_original_whole_bill_and_every_weighting_of_the_open_pairs_scores_two
import Definitions.Def_APFVoid_TheWordOfTheTrialTheTwoLabelsPutOnTheTwoBanksAndTheSignedSumOfFourWeights

set_option autoImplicit false

namespace Astra.SettingOnly316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.RawCrossed316

private theorem seeMux (s : Room) (k y n : Expr) :
    see s (mux k y n) = if see s k then see s y else see s n := by
  change (see s (Seeker.Test231.allOf k y) || see s (Seeker.Test231.allOf (.cross k) n)) = _
  rw [Seeker.Meet317.both,Seeker.Meet317.both,Seeker.Meet317.invert]
  cases see s k <;> simp

private theorem seeC (s : Room) (r : Bool) :
    see s (whichCoord r) = (answer (bits s) r).2 := Seeker.Meet317.eqSignBit _ _ _

private theorem seeA (s : Room) (r : Bool) :
    see s (whichPhase r) = (answer (bits s) r).1 := by
  rw [whichPhase,seeMux,seeC]
  unfold answer
  cases h : coord sameBit (bits s) r <;> cases r <;>
    exact Seeker.Meet317.eqSignBit _ _ _

theorem pointer (s : Room) (r m b : Bool) :
    value ((record s r).2.2 (pin m b)) = true ↔ b = memberBit r m (answer (bits s) r) := by
  have yesA := seeA s r
  have yesC := seeC s r
  cases m <;> cases b <;> cases r <;>
    first
      | (change see s (.cross (whichPhase _)) = true ↔ false = (answer _ _).1
         rw [Seeker.Meet317.invert,seeA]; cases (answer (bits s) _).1 <;> decide)
      | (change see s (.cross (whichCoord _)) = true ↔ false = (answer _ _).2
         rw [Seeker.Meet317.invert,seeC]; cases (answer (bits s) _).2 <;> decide)
      | (change see s (whichPhase _) = true ↔ true = (answer _ _).1
         rw [seeA]; exact eq_comm)
      | (change see s (whichCoord _) = true ↔ true = (answer _ _).2
         rw [seeC]; exact eq_comm)

/-- Any raw input bank, including outside the named trials: the selected phase
    and coordinate pass the *previous* 316 support test. -/
theorem supported (f : Bank Bool) (r : Bool) :
    let ab := answer f r
    signal Bool.not sameBit Bool.or f r ab.1 ab.2 = true := by
  intro ab
  let b := coord sameBit f r
  change signal Bool.not sameBit Bool.or f r (phase sameBit f r b) b = true
  cases r
  · cases h : f false b false false <;> cases k : f true b true false <;>
      simp [signal,quarter,RawCrossed316.flip,phase,sameBit,h,k]
  · cases h : f b false false false <;> cases k : f b true false true <;>
      simp [signal,quarter,RawCrossed316.flip,phase,sameBit,h,k]

theorem readFamily (s : Room) (h : ∀ j, APFPaper5.K1.SideAndRing.held (Seeker.Domain089.context89 s.2 j))
    (k on r : Bool) : answer (bits (prepared s k on)) r =
    family (signAt s 0) (signAt s 1) k on r := by
  rw [prepared,metBits,seedBits s h]
  rfl

theorem families (p q : Signs) (r : Bool) :
    let cp := sameBit p.1 p.2
    let cq := sameBit q.1 q.2
    let b := if r then cp else cq
    family p q false true r = (!b,b) ∧
    family p q false false r = (if r then (cq,b) else (cp,b)) ∧
    family p q true false r = (if r then (cq,b) else (true,b)) := by
  revert p q r
  decide

end Astra.SettingOnly316
