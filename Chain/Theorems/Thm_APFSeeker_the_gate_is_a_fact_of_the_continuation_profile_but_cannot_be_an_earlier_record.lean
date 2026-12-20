/-
APF Foundation Ledger — private research, Seeker 300
name: APFSeeker_the_gate_is_a_fact_of_the_continuation_profile_but_cannot_be_an_earlier_record
title: The gate is a fact of the continuation profile but cannot be an earlier record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master f8615fb0 and Seeker 299.
statement: B01 descent by a genuine physical question and exclusion under B06 narrow even with a different list and sufficiency relation on these words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_positive_read_returns_the_whole_room_and_then_the_answer_can_disappear

set_option autoImplicit false

namespace Seeker.Record300
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

variable {C : NNReal} {n : Fin 4}

/-- Even away from the two chosen cuts this is a genuine question
    about the B01 physical state at the available capacity. -/
theorem physicalGate (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i : Fin 8) :
    ∃ F : APFB01.PhysicalState (InClass C gTwo) → Bool,
      ∀ x : Room, F (APFB01.physicalClass (InClass C gTwo) x) =
          value (x.2.2 (Timed150.j 0 i)) ∧
        (InClass C gTwo x ⟨gTwo,Cells151.readCell (.inr (Timed150.j 0 i))⟩ ↔
          F (APFB01.physicalClass (InClass C gTwo) x) = true) := by
  let a : Cells151.Cell := .inr (Timed150.j 0 i)
  let w := Cells151.readCell a
  obtain ⟨n,_,run⟩ := Timing299.start C hc hr
  have fit := Profile186.budget C hr false _ _ (run false).2
  have read : ∀ x : Room, InClass C gTwo x ⟨gTwo,w⟩ ↔
      value (x.2.2 (Timed150.j 0 i)) = true := by
    intro x
    constructor
    · rintro ⟨⟨z,hz⟩,_⟩
      exact ((Cells151.readIff a x z).mp hz).1
    · intro hx
      exact ⟨⟨x,(Cells151.readIff a x x).mpr ⟨hx,rfl⟩⟩,
        le_trans (Nat.cast_le.mpr (Finset.card_le_card (Cells151.cost a))) fit⟩
  have desc : ∀ x y : Room, InClass C gTwo x = InClass C gTwo y →
      value (x.2.2 (Timed150.j 0 i)) = value (y.2.2 (Timed150.j 0 i)) := by
    intro x y e
    exact Bool.eq_iff_iff.mpr ((read x).symm.trans
      ((iff_of_eq (congrFun e ⟨gTwo,w⟩)).trans (read y)))
  exact ⟨APFB06.onPhysical (InClass C gTwo)
    (fun x => value (x.2.2 (Timed150.j 0 i))) desc,fun x => ⟨rfl,read x⟩⟩

/-- It is not enough to enlarge the list and attach an earlier key.
    Keep the actual words, outcomes and charges. Even an arbitrary
    proposed task list and sufficiency table obeying the narrow rule
    cannot make this changing answer an earlier recorded side. -/
theorem noEarlier (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (D : (g : Ctx) → Set (APFB01.PhysicalState (InClass C g) → Bool))
    (sufficient : (g : Ctx) → Pr g → Set (Rec g) → APFB06.Task (InClass C g) (D g) → Prop)
    (law : APFB06.SentenceElevenNarrow (Record := Rec) step resource calibration
      (cap C) D protocols keptFrag sufficient)
    (t : APFB06.Task (InClass C gTwo) (D gTwo))
    (fits : ∀ k : ℕ, k = 3 ∨ k = 4 →
      t.val (APFB01.physicalClass (InClass C gTwo) (room n (returning k))) =
        value ((room n (returning k)).2.2 (Timed150.j 0 1))) :
    ¬ APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
        D protocols sufficient gTwo keys t := by
  intro seen
  obtain ⟨_,q,_,z,go,_⟩ := twice hc hr b h
  have back := q.2.2.2.1
  rw [← back] at seen
  have stable := law gTwo _ _ _ _ _ q.1 z go t seen
  obtain ⟨hi,lo⟩ := gateOne hc hr b h
  have on := (fits 3 (Or.inl rfl)).trans hi
  have off := (fits 4 (Or.inr rfl)).trans lo
  exact Bool.false_ne_true (off.symm.trans (stable.trans on))

theorem noListed (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    ¬ ∃ d : APFOne.Dist gTwo, ∀ k : ℕ, k = 3 ∨ k = 4 →
      d.val (room n (returning k)) = value ((room n (returning k)).2.2 (Timed150.j 0 1)) := by
  rintro ⟨d,fit⟩
  obtain ⟨hi,lo⟩ := gateOne hc hr b h
  have same := congrFun (compareCuts hc hr b h (returning 3) (returning 4)).2 d
  have e : true = false := ((fit 3 (Or.inl rfl)).trans hi).symm.trans
    (same.trans ((fit 4 (Or.inr rfl)).trans lo))
  contradiction

end Seeker.Record300
