/-
APF Foundation Ledger — private research, Seeker 301
name: APFSeeker_a_transient_reading_can_set_a_durable_sign_but_creates_no_new_listed_record
title: What makes the recovered distinction last
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 300.
statement: An actual transfer separates held phases on the same three keys. All listed readings agree. Another admitted word leaves no decoder even on the whole physical profile.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_different_admitted_intervention_can_merge_the_two_held_signs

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

theorem sameList (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) :
    SignInputs.listed (stopped n true k m) = SignInputs.listed (stopped n false k m) := by
  obtain ⟨_,_,_,a,_,g,_,_⟩ := actual hc hr b h true (storeBit k m)
  obtain ⟨_,_,_,d,_,q,_,_⟩ := actual hc hr b h false (storeBit k m)
  funext e
  obtain ⟨f,⟨i,rfl⟩|⟨i,rfl⟩⟩ := e
  · exact congrArg (APFPaper6.TiedGrid.readSide gTwo.1 i) (g.trans q.symm)
  · change APFMark.Inside.sideAt _ _ i (stopped n true k m).2 =
      APFMark.Inside.sideAt _ _ i (stopped n false k m).2
    unfold stopped
    simp only [APFMark.Inside.sideAt,a i,d i,Bool.true_or]

theorem savedBit (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) :
    ∃ F : APFB01.PhysicalState (InClass C gTwo) → Bool,
      (∀ v, F (APFB01.physicalClass (InClass C gTwo) (stopped n v k m)) = v) ∧
      F ∉ Retarget.domain C hr gTwo := by
  obtain ⟨F,law⟩ := physicalGate C hc hr 3
  have bit : ∀ v, F (APFB01.physicalClass (InClass C gTwo) (stopped n v k m)) = v := by
    intro v
    obtain ⟨_,_,_,_,_,_,_,_,t,_⟩ := capture hc hr b h v k m hk
    exact (law _).1.trans t
  refine ⟨F,bit,?_⟩
  intro listed
  let t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo) := ⟨F,listed⟩
  have eq : F (APFB01.physicalClass (InClass C gTwo) (stopped n true k m)) =
      F (APFB01.physicalClass (InClass C gTwo) (stopped n false k m)) :=
    congrFun (sameList hc hr b h k m) (Retarget.tasks C hr gTwo t)
  exact Bool.false_ne_true ((bit false).symm.trans (eq.symm.trans (bit true)))

theorem lostBit (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) :
    let u : Script := clearSigns ++ [1,2,0,0,0,2]
    ¬ ∃ F : APFB01.PhysicalState (InClass C gTwo) → Bool,
      ∀ v, F (APFB01.physicalClass (InClass C gTwo) (result (stopped n v k m) u)) = v := by
  intro u
  rintro ⟨F,t⟩
  have eq : APFB01.physicalClass (InClass C gTwo) (result (stopped n true k m) u) =
      APFB01.physicalClass (InClass C gTwo) (result (stopped n false k m) u) :=
    Quot.sound (erasure hc hr b h k m hk).2.1
  exact Bool.false_ne_true ((t false).symm.trans ((congrArg F eq.symm).trans (t true)))

/-- The calibration precedes both served starts and both timing alternatives.
The same capture word and the same possible eraser work on both alternatives. -/
theorem named301 (C : NNReal) (hc : 1 ≤ C) :
    ∃ (hr : Respects C) (n : Fin 4), ready n ∧ ∀ b,
      HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) (reached 0 n.val home) ∧
      ∀ k m : Nat, 2 ≤ k →
      let z := fun v => stopped n v k m
      let p := fun v => historyTo n v k m
      let u : Script := clearSigns ++ [1,2,0,0,0,2]
      let y := fun v => result (z v) u
      let q := fun v => (p v).append (commands u)
      (∀ v, Complete C hr b (p v) (z v) ∧ held (context89 (z v).2 0) ∧
        value ((z v).2.2 (Timed150.j 0 3)) = v ∧
        ∀ cs : List Bool,
          let x := progress (z v) cs
          let w := (p v).append (sequenceWord cs)
          Complete C hr b w x ∧ atPhase 0 x (pole v) ∧
          (∀ e, InClass C gTwo (launch b) ⟨gTwo,w.append (readingWord n 3 e)⟩ ↔ v = e) ∧
          ∀ a, Complete C hr b (w.append (repetitions (readingWord n 3 v) a)) x) ∧
      (∃ F : APFB01.PhysicalState (InClass C gTwo) → Bool,
        (∀ v, F (APFB01.physicalClass (InClass C gTwo) (z v)) = v) ∧
        F ∉ Retarget.domain C hr gTwo) ∧
      (∀ v (t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo)),
        APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
          (Retarget.domain C hr) protocols
          (fun g w s d => suff g w s (Retarget.tasks C hr g d)) gTwo (charge (p v)) t ↔
          t ∈ (alignTwo C hr TicksBeforePair.site).carried) ∧
      (∀ v, Complete C hr b (q v) (y v) ∧ held (context89 (y v).2 0)) ∧
      InClass C gTwo (y true) = InClass C gTwo (y false) ∧
      ∀ {g : Ctx} (w : Word Fr gTwo g),
        InClass C gTwo (launch b) ⟨g,(q true).append w⟩ ↔
        InClass C gTwo (launch b) ⟨g,(q false).append w⟩ := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨n,h,original⟩ := Timing299.start C hc hr
  refine ⟨hr,n,h,?_⟩
  intro b
  refine ⟨(original b).1,(original b).2,?_⟩
  intro k m hk z p u y q
  refine ⟨?_,savedBit hc hr b h k m hk,?_,erasure hc hr b h k m hk⟩
  · intro v
    obtain ⟨_,_,done,_,_,fixed,_,_,a,_⟩ := capture hc hr b h v k m hk
    exact ⟨done,fixed,a,protectedRead hc hr b h v k m hk⟩
  · intro v
    exact receipt C hr b (p v) (z v) (capture hc hr b h v k m hk).2.2.1

/-- Another raw state witnesses a possible change of the first place. The
resource definition counts that key even when the listed mark is already on. -/
theorem exchangeKey : keptFrag gTwo gTwo gTwo (pulse true) = {inrE gTwo 0} := by
  have key : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators interior) = {0} := by
    ext i
    rw [APFMark.Words.what_a_wire_keeps,Finset.mem_singleton]
    fin_cases i
    · refine ⟨fun _ => rfl,fun _ => ?_⟩
      refine ⟨(fun _ => Form.blank,fun j => if j.val = 2 then Form.cross Form.blank else Form.blank),?_⟩
      decide +kernel
    · refine ⟨fun h => ?_,fun h => absurd h (by decide)⟩
      obtain ⟨z,hz⟩ := h
      exact absurd rfl hz
  change (APFMark.Words.keptFrag _ _ _ (.wire _ interior)).map (inrE gTwo) = _
  rw [key,Finset.map_singleton]

theorem sequenceCost (cs : List Bool) :
    charge (sequenceWord cs) = if true ∈ cs then {inrE gTwo 0} else ∅ := by
  induction cs with
  | nil =>
    rw [if_neg (by simp : ¬ true ∈ ([] : List Bool))]
    rfl
  | cons c cs ih =>
    rw [sequenceWord,charge_append,ih]
    change (keptFrag gTwo gTwo gTwo (pulse c) ∪ ∅) ∪ _ = _
    rw [Finset.union_empty]
    cases c
    · rw [pulse,Split150.keptTick,Finset.empty_union]
      simp
    · rw [exchangeKey]
      by_cases h : true ∈ cs <;> simp [h]

theorem captureKey (k m : Nat) :
    charge (sequenceWord (storeBit k m)) = {inrE gTwo 0} := by
  rw [sequenceCost]
  simp [storeBit,transfer]

theorem nativeThreshold (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k : Nat) :
    (∀ v m, Complete C hr b (historyTo n v k m) (stopped n v k m) ∧
      atPhase 0 (stopped n v k m) (pole v)) ↔ 2 ≤ k := by
  rw [← threshold]
  constructor
  · intro a v m
    have e := (actual hc hr b h v (storeBit k m)).2.2.2.2.1
    exact e.symm.trans (a v m).2
  · intro a v m
    obtain ⟨_,_,d,_,e,_⟩ := actual hc hr b h v (storeBit k m)
    exact ⟨d,e.trans (a v m)⟩

end Seeker.Latch301
