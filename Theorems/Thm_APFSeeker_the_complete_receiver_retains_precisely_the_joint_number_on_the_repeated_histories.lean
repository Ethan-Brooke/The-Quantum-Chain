/-
APF Foundation Ledger — private research, Seeker 202
name: APFSeeker_the_complete_receiver_retains_precisely_the_joint_number_on_the_repeated_histories
title: In this family the complete final room determines the joint number and conversely but cannot identify either member
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 200 and 201, original tied grid, pair writers and Sib's two-member relay.
statement: In this family the complete final room determines the joint number and conversely but cannot identify either member. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_repetition_executes_on_the_original_receiver_and_multiplies_the_field_by_four

set_option autoImplicit false

namespace Seeker.Shared202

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
open Seeker.Clock200 Seeker.Flanks201

open APFSib.Undoing (splitA splitB famSum famPlus)
open APFOne.CornerScalar (joint num)

theorem exactSum (n : ℕ) (b : Bool) :
    value n b = (⟨0,-128*4^n,128*4^n,0⟩,⟨0,0,0,0⟩) := by
  change joint (gain n) ((meet b).1.2 hub middle) = _
  rw [(sum b).1]
  simp [joint,num,TwoWays.cmul,gain]
  ring

theorem actualMembers (n : ℕ) :
    pairOf n true = (⟨0,-64*4^n,64*4^n,0⟩,⟨0,-64*4^n,64*4^n,0⟩) ∧
    pairOf n false = (⟨0,0,0,0⟩,⟨0,-128*4^n,128*4^n,0⟩) := by
  unfold pairOf members
  simp only [CornerScalar.field,rowsA.1,rowsA.2,rowsB.1,rowsB.2]
  simp [joint,num,TwoWays.cmul,gain,APFSib.Links.trueFrom,splitA,splitB]
  ring_nf
  simp

theorem number (n : ℕ) (b : Bool) :
    (value n b).1 = famSum [(pairOf n b).1,(pairOf n b).2] := by
  rw [exactSum]
  cases b
  · rw [(actualMembers n).2]; simp [famSum,famPlus]
  · rw [(actualMembers n).1]; simp [famSum,famPlus]
    ring_nf
    simp

theorem disjointMembers (n : ℕ) :
    ∀ u, (u = (pairOf n true).1 ∨ u = (pairOf n true).2) →
         ¬ (u = (pairOf n false).1 ∨ u = (pairOf n false).2) := by
  rw [(actualMembers n).1,(actualMembers n).2]
  have h : 0 < (4 : ℤ)^n := by positivity
  rintro u (rfl|rfl) (e|e) <;> have q := congrArg Num4.x e <;> dsimp at q <;> omega

theorem noMember (n : ℕ) (decode : Room → Num4) :
    ¬ ∀ b, decode (finalRoom n) = (pairOf n b).1 ∨ decode (finalRoom n) = (pairOf n b).2 :=
  fun h => disjointMembers n _ (h true) (h false)

theorem stored (n : ℕ) :
    (((finalRoom n).1.2 hub ⟨1,1,-1⟩).1).r = 256 * (4 : ℤ)^n := by
  have k : tickSecond 0 gathered hub ⟨1,1,-1⟩ = (⟨256,0,0,0⟩,⟨0,0,0,0⟩) := by decide +kernel
  change (joint (gain n) (tickSecond 0 gathered hub ⟨1,1,-1⟩)).1.r = _
  rw [k]
  simp [joint,num,TwoWays.cmul,gain,mul_comm]

theorem wholeIff (n m : ℕ) (b d : Bool) :
    finalRoom n = finalRoom m ↔ value n b = value m d := by
  rw [exactSum,exactSum]
  constructor
  · intro h
    have u := stored n
    rw [h,stored] at u
    have k : (4 : ℤ)^n = 4^m := by omega
    rw [k]
  · intro h
    have u := congrArg (fun t : Joint2 => t.1.y) h
    dsimp at u
    have k : (4 : ℤ)^n = 4^m := by omega
    unfold finalRoom gain
    rw [k]

theorem nonconstant : finalRoom 0 ≠ finalRoom 1 := by
  rw [Ne,wholeIff 0 1 true true,exactSum,exactSum]
  decide

end Seeker.Shared202
