/-
name: APFVoid_From_one_load_the_same_four_guarded_trials_can_be_made_again_any_finite_number_of_times_each_pair_met_once_a_round_and_the_whole_history_still_pays_for_three_records
title: From one load the same four guarded trials can be made again any finite number of times, each pair met once a round, and the whole history still pays for three records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 three, four, empty, number, each, append, more, live, again, done, scope, repeatCost: the load is not renewed and nothing is cleared between.
note: So three paid records do not say when to stop. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheFourTrialsOfOneRoundAnyNumberOfRoundsAndWhereTheyLead
import Theorems.Thm_APFVoid_If_the_answer_is_not_nought_the_three_cancellations_hold_and_the_reference_is_never_found_as_far_as_place_thirty_four_then_each_pair_is_met_just_once
import Definitions.Def_APFVoid_AListOfPairsWithEmptyTurnsAndWhereItsReferenceIsFound

set_option autoImplicit false

noncomputable section

namespace Astra.LiveRounds096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (source W)

open FourChecks096 (a b c d Trace)

open Complete096 (input)

open Selected096 (tape)

open JointReading096 (Family finalRoom)

open Diagonal096 (slots line finished stage)

theorem three : cap 1 gTwo = 3 := by
  change (1 : NNReal) + ((1+1 : ℕ) : NNReal) = 3
  norm_num

theorem four : cap 2 gTwo = 4 := by
  change (2 : NNReal) + ((1+1 : ℕ) : NNReal) = 4
  norm_num

theorem empty : resource gTwo (nullWord gTwo : WordFrom Fr gTwo)=∅ ∧
    InClass 1 gTwo source (nullWord gTwo : WordFrom Fr gTwo) := by
  exact ⟨rfl,⟨_,rfl⟩,by change calibration gTwo ∅ ≤ _; simp [calibration]⟩

theorem number (n : ℕ) : (visits n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [visits,List.length_append,ih]; change 4+4*n=_; omega

theorem each (n : ℕ) (i : FourChecks096.Site) : (visits n).count i=n := by
  have one : block.count i=1 := by
    rcases i with ⟨x,y⟩
    cases x <;> cases y <;> decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => rw [visits,List.count_append,one,ih,Nat.add_comm]

theorem append (t : Line096.Line) (p q : Trace) :
    tape t (p++q)=(tape t q).append (tape t p) := by
  induction p with
  | nil => simp [tape,Word.append_nil]
  | cons i p ih => simp only [List.cons_append,tape,ih,Word.append_assoc]

theorem more (l r : Family) (n : ℕ) :
    atRound l r (n+1)=(atRound l r n).append (round l r) := by
  simp only [atRound,line,visits,append,round,Word.append_assoc]

theorem live (l r : Family) (n : ℕ) :
    Executes step (atRound l r n) source (whereAt l r n) ∧
    charge (atRound l r n)=keys ∧
    InClass 1 gTwo source ⟨gTwo,atRound l r n⟩ ∧
    Selected096.Cut (whereAt l r n) (input l r) (slots (visits n) l r) := by
  have k := Diagonal096.prefixAt l r (visits n)
  exact ⟨k.1,k.2.1,(Banks096.price k.2.1 _).mpr ⟨⟨_,k.1⟩,three.ge⟩,k.2.2⟩

/-- The very same four trials remain possible at every saturated live cut.
    The load is neither renewed nor erased. -/
theorem again (l r : Family) (n : ℕ) :
    Executes step (round l r) (whereAt l r n) (whereAt l r (n+1)) ∧
    charge (round l r) ⊆ keys ∧
    charge ((atRound l r n).append (round l r))=keys ∧
    InClass 1 gTwo source ⟨gTwo,(atRound l r n).append (round l r)⟩ := by
  have k := live l r (n+1)
  rw [more] at k
  obtain ⟨z,h,w⟩ := (executes_append step _ _ _ _).mp k.1
  rw [(Seeker.Pair083.reached83 _ h).symm.trans (Seeker.Pair083.reached83 _ (live l r n).1)] at w
  have e := k.2.1
  rw [charge_append] at e
  refine ⟨w,?_,k.2.1,k.2.2.1⟩
  intro j a
  have p : j ∈ charge (atRound l r n) ∪ charge (round l r) := Finset.mem_union_right _ a
  rwa [e] at p

theorem done (l r : Family) (n : ℕ) :
    InClass 1 gTwo source ⟨gTwo,finished (visits n) l r⟩ ∧
    charge (finished (visits n) l r)=keys ∧
    calibration gTwo keys=cap 1 gTwo :=
  ⟨(Diagonal096.paid _ _ _ _).mpr three.ge,(Diagonal096.completes _ _ _).2,Written096.three.trans three.symm⟩

theorem scope {w : W} {s : Room} (go : Executes step w source s)
    (paid : charge w=keys) (C : NNReal) (lo : 3≤cap C gTwo) (hi : cap C gTwo < 4)
    {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,w.append u⟩ ↔
    (∃ z, Executes step u s z) ∧ charge u ⊆ keys := by
  rw [Written096.suffix go paid,← Seeker.Before117.paidKeys w u paid]
  apply and_congr_right; intro _
  change ((↑(keys ∪ charge u).card : NNReal) ≤ _) ↔ _
  rw [charge_append,paid]
  constructor
  · intro h
    have p : (keys ∪ charge u).card < 4 := by exact_mod_cast (lt_of_le_of_lt h hi)
    omega
  · intro h
    exact le_trans (by exact_mod_cast h : ((keys ∪ charge u).card : NNReal) ≤ 3) lo

theorem repeatCost (l r : Family) (n : ℕ) (i : FourChecks096.Site) :
    (visits n).count i=n ∧
    InClass 1 gTwo source ⟨gTwo,finished (visits n) l r⟩ :=
  ⟨each n i,(done l r n).1⟩

end Astra.LiveRounds096
