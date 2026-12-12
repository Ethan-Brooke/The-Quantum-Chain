/-
APF research tree candidate, 2026-12-11
name: APFSeeker_both_held_readings_are_reached_on_the_original_trial_and_do_not_determine_its_joint
title: The original receiver reaches two held ring readings with the same book and different joint rays
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original 089 ring context and 091 native settling word, signed finish 128, the three-tick field operations of 130, Paper 1 Supplement v9.28 and Paper 5 Supplement v7.33.
statement: On each original signed trial the native sweep establishes held states for both modulator rings and preserves its complete field, actual task and four-address history. Equal retained marks and books support different joint rays. Either subsequent field lap preserves both held readings.
-/
import Theorems.Thm_APFSeeker_the_original_served_joint_admits_both_local_field_laps_and_requires_two_product_terms

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Match128 (finished prepared word key)
open Seeker.Return (settled satisfies)
open Seeker.Pair083 (named83)
open APFSib.Place (toC cpart Ix)
open APFPaper5.K1.SideAndRing (held)

namespace Seeker.HeldReadings131

private theorem settleMemory (l : List (Fin 8)) {s t : Room} (h : s.2 = t.2) :
    (Return.settle l s).2 = (Return.settle l t).2 := by
  induction l generalizing s t with
  | nil => exact h
  | cons i l ih => exact ih (congrArg (APFMark.Inside.runWire _ (Return.pairWire i)) h)

theorem sameKept (m : Memory) :
    Lineage091.keptData91 (settled (finished false m)) =
    Lineage091.keptData91 (settled (finished true m)) := by
  have grid (b : Bool) : (settled (finished b m)).1 = (finished b m).1 :=
    (Return.pairRun Return.order (finished b m)).2.2.1
  apply Prod.ext
  · change (settled (finished false m)).1.1 = (settled (finished true m)).1.1
    have book (b : Bool) : (finished b m).1.1 =
        Function.update (Function.update (fun _ => false) Match128.entry true) (pairKey site) true := rfl
    exact ((congrArg Prod.fst (grid false)).trans (book false)).trans
      ((congrArg Prod.fst (grid true)).trans (book true)).symm
  · change (settled (finished false m)).2 = (settled (finished true m)).2
    have mem (b : Bool) : (finished b m).2 =
        APFMark.Inside.runWire APFMark.Inside.twoModulators.dims
          (APFMark.Inside.prWire APFMark.Inside.twoModulators.dims
            (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)) m := rfl
    exact settleMemory Return.order ((mem false).trans (mem true).symm)

theorem heldOnField (b : Bool) (m : Memory) :
    let y := finished b m
    let s := settled y
    s.1 = y.1 ∧ (∀ i, held (Domain089.context89 s.2 i)) ∧
      (∀ side, Domain089.family89 (FieldLap130.afterLap side s).2 = Domain089.family89 s.2) := by
  intro y s
  obtain ⟨hl,hr,_,_⟩ := Return.bothSettled y
  refine ⟨(Return.pairRun Return.order y).2.2.1,?_,?_⟩
  · intro i
    fin_cases i
    · exact hl
    · exact hr
  · intro side
    cases side <;> rfl

private theorem settleTask (C : NNReal) (hr : Respects C) (xs : List (Fin 8))
    (s : Room) (good : satisfies C hr s) : satisfies C hr (Return.settle xs s) := by
  induction xs generalizing s with
  | nil => exact good
  | cons i rest ih =>
    apply ih (Return.update i s)
    intro t ht
    have ok := good t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    rcases Finset.mem_insert.mp hd with h | h
    · subst d
      exact ok
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      change Fin 2 at k
      fin_cases k <;> fin_cases i <;> exact ok

theorem distinctRays (m : Memory) :
    let F := (settled (finished false m)).1.2 site site
    let G := (settled (finished true m)).1.2 site site
    ¬ ∃ k : ℂ, toC G = k • toC F := by
  intro F G
  rintro ⟨k,h⟩
  have e := congrFun h (0,1)
  have f := congrFun h (1,0)
  dsimp only [F,G] at e f
  rw [(heldOnField true m).1,(heldOnField false m).1,Match128.finishedField128,
    Match128.finishedField128,TwoWaysGrid.onlyAtJ,if_pos ⟨rfl,rfl⟩] at e f
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  have c := congrArg Complex.re f
  norm_num [toC,cpart,TwoWaysGrid.onlyAtJ,Complex.mul_re,Complex.mul_im] at a b c
  linarith

theorem noHeldDecoder (m : Memory) :
    ¬ ∃ read : ((TiedGrid.Rc → Bool) × Memory) → (Ix → ℂ),
      ∀ b : Bool, ∃ k : ℂ, k ≠ 0 ∧
        toC ((settled (finished b m)).1.2 site site) = k • read (Lineage091.keptData91 (settled (finished b m))) := by
  rintro ⟨read,h⟩
  obtain ⟨a,ha,ea⟩ := h false
  obtain ⟨b,_,eb⟩ := h true
  apply distinctRays m
  refine ⟨b/a,?_⟩
  rw [ea,eb,sameKept,smul_smul,div_mul_cancel₀ b ha]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := finished b named83
    let z := settled y
    let w := word.append Load084.sweep84
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared b named83) y ∧ InClass C gTwo (prepared b named83) Derivation.sameWord.val ∧
    Executes step Load084.sweep84 y z ∧ Executes step w x z ∧ satisfies C hr z ∧
    (∀ i, held (Domain089.context89 z.2 i)) ∧ z.1 = y.1 ∧ charge w = insert key keys ∧
    (∀ ε, Price086.bill86 ε w = 4*ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y z w
  obtain ⟨owner,member,_,service,ad,_,met,ran,_,paid,_,_,_⟩ :=
    Run128.served C hc hr b named83 (Match128.firstOpen128 b named83) (Match128.pairOpen128 b named83)
  obtain ⟨sw,free,grid,_,_⟩ := Return.pairRun Return.order y
  have whole : Executes step w x z := (executes_append step _ _ _ _).2 ⟨_,ran,sw⟩
  have costW : charge w = insert key keys := by
    change charge (word.append (Return.pass Return.order)) = _
    rw [charge_append,free,Finset.union_empty,paid]
  have size : calibration gTwo (charge w) = 4 := by rw [costW,← Run128.chargeAll]; exact Run128.sizeAll
  refine ⟨owner,member,service,ad,sw,whole,settleTask C hr _ _ met,(heldOnField b named83).2.1,grid,costW,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,whole⟩
  · intro j u
    rw [← costW]
    exact Close124.fitsAfter C w whole u

private theorem lapGrid (side : Bool) {r s : Room} (h : r.1 = s.1) :
    (FieldLap130.afterLap side r).1 = (FieldLap130.afterLap side s).1 := by
  rcases r with ⟨g,m⟩
  rcases s with ⟨j,n⟩
  change g = j at h
  subst j
  cases side <;> rfl

/-- Settling followed by the chosen lap is one executed history. Both rings are still held at its end. -/
theorem namedMove (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b side : Bool) :
    let x := FirstPairRecord.start site b named83
    let y := finished b named83
    let s := settled y
    let z := FieldLap130.afterLap side s
    let w := (word.append Load084.sweep84).append (FieldLap130.lap side)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared b named83) y ∧ InClass C gTwo (prepared b named83) Derivation.sameWord.val ∧
    Executes step Load084.sweep84 y s ∧ Executes step (FieldLap130.lap side) s z ∧
    Executes step w x z ∧ satisfies C hr z ∧ (∀ i, held (Domain089.context89 z.2 i)) ∧
    z.1 = (FieldLap130.afterLap side y).1 ∧ charge w = insert key keys ∧
    (∀ ε, Price086.bill86 ε w = 4*ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ t, Executes step u z t) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y s z w
  obtain ⟨owner,member,service,ad,sw,first,good,both,grid,paid,_,_,_⟩ := named C hc hr b
  have lapRan := FieldLap130.run side s
  have whole : Executes step w x z := (executes_append step _ _ _ _).2 ⟨_,first,lapRan⟩
  have kept : z.2 = s.2 := (Prod.ext_iff.mp (FieldLap130.kept side s)).2
  have bothEnd (i : Fin 2) : held (Domain089.context89 z.2 i) := kept.symm ▸ both i
  have costW : charge w = insert key keys := by
    change charge ((word.append Load084.sweep84).append (FieldLap130.lap side)) = _
    rw [charge_append,FieldLap130.cost,Finset.union_empty,paid]
  have size : calibration gTwo (charge w) = 4 := by rw [costW,← Run128.chargeAll]; exact Run128.sizeAll
  refine ⟨owner,member,service,ad,sw,lapRan,whole,FieldLap130.task C hr side s good,bothEnd,
    lapGrid side grid,costW,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,whole⟩
  · intro j u
    rw [← costW]
    exact Close124.fitsAfter C w whole u

end Seeker.HeldReadings131
