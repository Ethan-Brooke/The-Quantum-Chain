/-
name: APFSeeker_Two_loaded_preparations_with_as_many_references_are_the_same_physical_class_exactly_when_they_have_the_same_ordered_list_of_members
title: Two loaded preparations with as many references are the same physical class exactly when they have the same ordered list of members
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 frameEq, placed, info, inputs, exactList, single: with one member the list is the number.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheLoadedRoomOfAListOfMembers
import Theorems.Thm_APFSeeker_The_raw_classes_of_the_rebuilt_occupant_are_one_whole_copy_of_the_lists_of_relative_signs_with_no_record_kept_and_each_list_is_reached_from_the_seat_with_nothing_drawn
import Definitions.Def_APFSeeker_ThePhysicalClassesOneForOneWithSignsAndKeptRecords

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

theorem frameEq (L K : Members n) (h : L.map Prod.snd = K.map Prod.snd) :
    frame L = frame K := by
  induction L generalizing K with
  | nil => cases K with
    | nil => rfl
    | cons b K => simp at h
  | cons a L ih =>
    cases K with
    | nil => simp at h
    | cons b K =>
      simp only [List.map_cons,List.cons.injEq] at h
      let prepend (v : Outs n) (q : Σ k : ℕ, Outs (rings n k)) : Σ k : ℕ, Outs (rings n k) :=
        ⟨q.1+1, beside v q.2⟩
      exact congrArg₂ prepend h.1 (ih K h.2)

theorem placed (L : Members n) :
    let s := Classical.choose (preparation L)
    Executes (stepM ofMarks) (lay (width L) (start L)) (seatM ofMarks (width L)) s ∧
      raw δ C ofMarks hC s ∧ visible ofMarks s = start L := by
  obtain ⟨a,b,c⟩ := Classical.choose_spec (preparation L)
  exact ⟨a,(rawIff δ C hC ofMarks _).mpr b,c⟩

include hC in
theorem info (L K : Members n) :
    room δ C L = room δ C K ↔ L.map Prod.snd = K.map Prod.snd := by
  let decodeList (z : Σ k : ℕ, PhysicalState (CtM ofMarks δ C (rings n k))) :=
    blocks n z.1 (listed δ C hC _ z.2)
  have inv (A : Members n) : decodeList (room δ C A) = A.map Prod.snd := by
    change blocks n A.length (visible ofMarks (Classical.choose (preparation A))) = _
    rw [(placed δ C hC A).2.2,unpack]
  let encode (z : Σ k : ℕ, Outs (rings n k)) :
      Σ k : ℕ, PhysicalState (CtM ofMarks δ C (rings n k)) :=
    ⟨z.1,(carrier δ C ofMarks hC _).symm (⟨phases z.2,z.2,rfl⟩,∅)⟩
  have fwd (A : Members n) : room δ C A = encode (frame A) := by
    have ok := placed δ C hC A
    have eq := (onRaw δ C hC ofMarks _).mp ok.2.1
    rw [ok.2.2] at eq
    exact congrArg (fun p => Sigma.mk A.length p)
      ((carrier δ C ofMarks hC _).eq_symm_apply.mpr eq)
  exact ⟨fun h => by rw [← inv L,← inv K,h],fun h => by rw [fwd L,fwd K,frameEq L K h]⟩

theorem inputs (j : Rd n) (p : RawBatch n) (i : Rd n) :
    (experiment j p i).map Prod.snd = (readList p).1 ++ List.replicate p.2.val (high n) := by
  simp [experiment,group,Find372.signal,reference,testBatch,membersOf,Function.comp_def,readList]
  change List.map Prod.snd
    (List.flatMap (fun o => List.replicate p.2.val (holdsOf [] ++ ordinary o, high n))
      [oneMatch j]) = _
  simp

include hC in
theorem exactList (j : Rd n) (p q : RawBatch n) (i k : Rd n) (hk : p.2 = q.2) :
    room δ C (experiment j p i) = room δ C (experiment j q k) ↔ (readList p).1 = (readList q).1 := by
  rw [info δ C hC,inputs,inputs,hk]
  exact ⟨List.append_cancel_right,fun h => by rw [h]⟩

include hd hC in
theorem single (j i k : Rd n) (x y : ofMarks.X n) :
    let p : RawBatch n := ([x],⟨1,by decide⟩)
    let q : RawBatch n := ([y],⟨1,by decide⟩)
    room δ C (experiment j p i) = room δ C (experiment j q k) ↔
      number δ C j p = number δ C j q := by
  intro p q
  rw [exactList δ C hC j p q i k rfl,number,number,
    at_price ofMarks δ C hC hd,at_price ofMarks δ C hC hd]
  simp [readList,p,q,famNum]
  exact ⟨fun e => congrArg phases e,phases_tell_all⟩

end Seeker.Raw375
