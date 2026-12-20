/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_the_extra_sign_is_symmetric_in_the_members_and_each_code_has_disjoint_presentations
title: The extra sign is an unordered joint relation with disjoint companions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: The extra sign is an unordered joint relation with disjoint companions. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_APairedSignFromTheTwoActualMembersBeforeTheOriginalWrite
import Theorems.Thm_APFSeeker_disjoint_members_in_one_joint_class_leave_only_two_possible_companions

set_option autoImplicit false

namespace Seeker.Persistence308
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)

theorem unordered {f g : List (Vec 2)} (h : f.Perm g) : moment f = moment g :=
  (h.map _).sum_eq

theorem signLaw (x y : D) (h : group97 x = false) :
    (moment (numbers (family97 x y))).re = (if extra x y then -4 else 4) := by
  rw [members97]
  exact (by decide +kernel : ∀ x y : D, group97 x = false →
    (moment [entry97 x y false,entry97 x y true]).re = (if extra x y then -4 else 4)) x y h

theorem jointOfRelation (x y u v : D) (h : relationCode x y = relationCode u v) :
    joint97 x y = joint97 u v := by
  apply (phaseClass97 ..).mpr
  exact (by decide +kernel : ∀ x y u v : D, relationCode x y = relationCode u v →
    group97 x = group97 u ∧ (group97 x = false ∨ y = v)) x y u v h

theorem signLoss : companions relationCode := by
  intro x y
  cases h : group97 x
  · refine ⟨x,rev y,?_,?_⟩
    · exact (by decide +kernel : ∀ i j : D, group97 i = false →
        relationCode i j = relationCode i (rev j)) x y h
    · intro r hr t ht k eq
      rw [members97] at hr ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ht
      have det : ∀ i j : D, group97 i = false → ∀ p q : Bool,
          entry97 i j p 0 * entry97 i (rev j) q 1 ≠
          entry97 i (rev j) q 0 * entry97 i j p 1 := by decide +kernel
      have zero : r 0 * t 1 = t 0 * r 1 := by
        rw [←eq]
        change r 0 * (k * r 1) = k * r 0 * r 1
        ring
      rcases hr with rfl | rfl <;> rcases ht with rfl | rfl
      · exact det x y h false false zero
      · exact det x y h false true zero
      · exact det x y h true false zero
      · exact det x y h true true zero
  · exact ⟨rev x,y,(by decide +kernel : ∀ i j : D, group97 i = true →
      relationCode i j = relationCode (rev i) j) x y h,(companions97 x y).2.2⟩

theorem wholeSignLoss :
    companions (fun x y => (flatWrite (relationMemory x y),flatFinish (relationMemory x y))) := by
  intro x y
  obtain ⟨u,v,h,diff⟩ := signLoss x y
  have eq : relationMemory x y = relationMemory u v := congrArg raw97 h
  exact ⟨u,v,Prod.ext (congrArg flatWrite eq) (congrArg flatFinish eq),diff⟩

end Seeker.Persistence308
