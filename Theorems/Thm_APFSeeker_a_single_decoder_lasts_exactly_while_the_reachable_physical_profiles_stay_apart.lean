/-
APF Foundation Ledger — private research, Seeker 301
name: APFSeeker_a_single_decoder_lasts_exactly_while_the_reachable_physical_profiles_stay_apart
title: When one physical reading can recover a past distinction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 300.
statement: Over completed local continuations, one fixed decoder exists exactly when no true history and false history end in the same physical class. The constructed receiver supplies paid probes on the protected domain.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_transient_reading_can_set_a_durable_sign_but_creates_no_new_listed_record

set_option autoImplicit false

namespace Seeker.Latch301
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

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

variable {C : NNReal} {n : Fin 4}

/-- The decoder sees only the present physical class. It gets neither the
past word nor its length. The abstract reverse implication supplies a
function, with no general assumption of physical acquisition. -/
theorem lastingIff (hr : Respects C) (b : Bool) (p : Bool → LocalWord)
    (allowed : LocalWord → Prop) :
    (∃ F : APFB01.PhysicalState (InClass C gTwo) → Bool,
      ∀ v w z, allowed w → Complete C hr b ((p v).append w) z →
        F (APFB01.physicalClass (InClass C gTwo) z) = v) ↔
    ∀ u w x y, allowed u → allowed w →
      Complete C hr b ((p true).append u) x →
      Complete C hr b ((p false).append w) y →
      InClass C gTwo x ≠ InClass C gTwo y := by
  classical
  constructor
  · rintro ⟨F,seen⟩ u w x y hu hw hx hy eq
    have same : APFB01.physicalClass (InClass C gTwo) x =
        APFB01.physicalClass (InClass C gTwo) y := Quot.sound eq
    exact Bool.false_ne_true ((seen false w y hw hy).symm.trans
      ((congrArg F same.symm).trans (seen true u x hu hx)))
  · intro apart
    let yes : Room → Prop := fun z => ∃ u x, allowed u ∧
      Complete C hr b ((p true).append u) x ∧ InClass C gTwo x = InClass C gTwo z
    let test := fun z => decide (yes z)
    have desc : ∀ x y, InClass C gTwo x = InClass C gTwo y → test x = test y := by
      intro x y e
      simp only [test,yes,e]
    refine ⟨APFB06.onPhysical (InClass C gTwo) test desc,?_⟩
    intro v w z hw hz
    change decide (yes z) = v
    cases v
    · apply decide_eq_false
      rintro ⟨u,x,hu,hx,e⟩
      exact apart u w x z hu hw hx hz e
    · exact decide_eq_true ⟨w,z,hw,hz,rfl⟩

/-- One and the same gate works even when the two allowed command lists
differ. Its paid, repeatable implementation is protectedRead. -/
theorem protectedDecoder (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) :
    ∃ F : APFB01.PhysicalState (InClass C gTwo) → Bool,
      ∀ v w z, (∃ cs, w = sequenceWord cs) →
        Complete C hr b ((historyTo n v k m).append w) z →
        F (APFB01.physicalClass (InClass C gTwo) z) = v := by
  obtain ⟨F,law⟩ := physicalGate C hc hr 3
  refine ⟨F,?_⟩
  rintro v w z ⟨cs,rfl⟩ done
  obtain ⟨actualRun,p,_⟩ := protectedRead hc hr b h v k m hk cs
  have same := Trial150.sameEnd done.1 actualRun.1
  rw [same,(law _).1,Timed150.rawGate]
  exact (congrFun (congrArg Prod.snd (show _ = fieldAt (pole v) from p)) 3).trans
    (signs v).2.2.2.1

theorem protectedApart (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) (u w : List Bool) :
    InClass C gTwo (progress (stopped n true k m) u) ≠
      InClass C gTwo (progress (stopped n false k m) w) :=
  (lastingIff hr b (fun v => historyTo n v k m)
    (fun z => ∃ cs, z = sequenceWord cs)).mp (protectedDecoder hc hr b h k m hk)
      _ _ _ _ ⟨u,rfl⟩ ⟨w,rfl⟩ (protectedRead hc hr b h true k m hk u).1
        (protectedRead hc hr b h false k m hk w).1

theorem unprotected (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) :
    ¬ ∃ F : APFB01.PhysicalState (InClass C gTwo) → Bool,
      ∀ v w z, Complete C hr b ((historyTo n v k m).append w) z →
        F (APFB01.physicalClass (InClass C gTwo) z) = v := by
  rintro ⟨F,read⟩
  have resetBoth := erasure hc hr b h k m hk
  exact lostBit hc hr b h k m hk ⟨F,fun v => read v _ _ (resetBoth.1 v).1⟩

end Seeker.Latch301
