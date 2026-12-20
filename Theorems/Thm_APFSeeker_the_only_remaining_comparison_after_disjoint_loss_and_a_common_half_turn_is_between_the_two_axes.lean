/-
APF Foundation Ledger — private research, Seeker 308
name: APFSeeker_the_only_remaining_comparison_after_disjoint_loss_and_a_common_half_turn_is_between_the_two_axes
title: Under explicit loss and half-turn conditions one comparison decides descent
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097.
statement: Under explicit loss and half-turn conditions one comparison decides descent. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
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

variable {α : Type} {F : D → D → α}

theorem swapFirst (recover : ∀ x y u v, F x y = F u v → joint97 x y = joint97 u v)
    (loss : companions F) (turn : opposite F) (x y : D) :
    F x y = F (rev x) y := by
  obtain ⟨u,v,h,disj⟩ := loss x y
  rcases companionChoice x y u v (recover x y u v h) disj with ⟨rfl,rfl⟩ | ⟨g,rfl,rfl⟩
  · exact h
  · have inv : rev (rev y) = y := (by decide +kernel : ∀ t : D, rev (rev t) = t) y
    exact h.trans (by simpa only [inv] using turn u (rev y) g)

theorem literalIff :
    (∀ x y u v, sum97 x y = sum97 u v → F x y = F u v) ↔
    (∀ x y, F x y = F (rev x) y) := by
  have total (x y u v : D) : sum97 x y = sum97 u v ↔ group97 x = group97 u ∧ y = v := by
    rw [←total97,←total97,exactClass97]
  constructor
  · intro h x y
    apply h
    simpa only [total97] using (companions97 x y).2.1
  · intro h x y u v eq
    obtain ⟨g,rfl⟩ := (total _ _ _ _).mp eq
    have split : ∀ p q : D, group97 p = group97 q → p = q ∨ rev p = q := by decide +kernel
    rcases split x u g with rfl|rfl
    · rfl
    · exact h x y

theorem axisBound (recover : ∀ x y u v, F x y = F u v → joint97 x y = joint97 u v)
    (loss : companions F) (turn : opposite F) :
    ∀ x y u v, code x y = code u v → F x y = F u v := by
  have reduce (x y : D) : F x y = F (if group97 x then a else b) y := by
    have s : ∀ p : D, (if group97 p then a else b) = p ∨
        (if group97 p then a else b) = rev p := by decide +kernel
    rcases s x with h|h
    · rw [h]
    · rw [h]; exact swapFirst recover loss turn _ _
  have pair : ∀ x y u v : D, code x y = code u v →
      group97 x = group97 u ∧ (y = v ∨ (group97 x = false ∧ v = rev y)) := by decide +kernel
  intro x y u v e
  obtain ⟨g,t⟩ := pair x y u v e
  rw [reduce x y,reduce u v,←g]
  rcases t with rfl|⟨h,rfl⟩
  · rfl
  · rw [h]
    exact (turn b y rfl).trans (swapFirst recover loss turn b (rev y)).symm

theorem lastComparison (recover : ∀ x y u v, F x y = F u v → joint97 x y = joint97 u v)
    (loss : companions F) (turn : opposite F) :
    descends F ↔ F b a = F b b := by
  have bound := axisBound recover loss turn
  constructor
  · exact fun h => h b a b b ((phaseClass97 _ _ _ _).mpr ⟨rfl,Or.inl rfl⟩)
  · intro test x y u v j
    have both (p q : D) (h : group97 p = false) : F p q = F b b := by
      have choices : ∀ r s : D, group97 r = false →
          code r s = code b a ∨ code r s = code b b := by decide +kernel
      rcases choices p q h with e|e
      · exact (bound _ _ _ _ e).trans test
      · exact bound _ _ _ _ e
    obtain ⟨g,h|rfl⟩ := (phaseClass97 _ _ _ _).mp j
    · exact (both x y h).trans (both u v (g.symm.trans h)).symm
    · apply bound
      simp only [code,bits97,g]

end Seeker.Persistence308
