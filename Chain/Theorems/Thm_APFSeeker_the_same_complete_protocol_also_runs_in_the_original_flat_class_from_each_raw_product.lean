/-
APF Foundation Ledger — private research, Seeker 229
name: APFSeeker_the_same_complete_protocol_also_runs_in_the_original_flat_class_from_each_raw_product
title: One and the same complete protocol is admitted at both original flat product inputs as well
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 564 section 3, Derivation.sameWord, SignRequirement.all_families and Seeker 227.
statement: One and the same complete protocol is admitted at both original flat product inputs as well. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_whole_prepared_return_is_itself_an_original_joint_protocol_on_the_two_table_trial

set_option autoImplicit false

namespace Seeker.Return229

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)
open APFOne.TurnWriter (pairKey)
open APFMark.Inside (twoModulators)
open Seeker.Return227
open Seeker.Derivation (met family qJoint qt carry)

open APFPaper6.TwoWaysGrid (tickFirst tickSecond)

theorem control (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory) :
    let x := start site b m
    let r := CornerScalar.state (-16,0) (g := gTwo) (target site m)
    let y := ServingMotion.finish r
    Executes step whole x y ∧ InClass C gTwo x ⟨gTwo,whole⟩ ∧
    Return.satisfies C hr y ∧ Return.cls C r = Return.cls C (target site m) ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g), InClass C gTwo x ⟨g,whole.append v⟩ ↔
      (∃ z, Executes step v y z) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  intro x r y
  let a := fun F => tickFirst 0 (tickFirst 2 (tickFirst 1 F))
  let d := fun F => tickSecond 0 (tickSecond 2 (tickSecond 1 F))
  let F := a (a (tiedAt site))
  let mid := CornerScalar.joint (0,-4) singlet
  have row : ∀ q, F site q = onlyAtJ site site mid site q := by
    intro q
    by_cases h : q = site
    · subst q
      unfold F a mid
      decide +kernel
    have start0 : ∀ p, tiedAt site p q = zeroJ := by
      intro p
      simp [tiedAt,onlyAtJ,h]
    have z (G : JField) (e : ∀ p, G p q = zeroJ) (i : Fin 3) :
        ∀ p, tickFirst i G p q = zeroJ := by
      intro p
      simp only [tickFirst,MarkGrid.tickField,e]
      rfl
    have off (G : JField) (e : ∀ p, G p q = zeroJ) : ∀ p, a G p q = zeroJ :=
      z _ (z _ (z G e 1) 2) 0
    rw [show F site q = zeroJ from off _ (off _ start0) site]
    simp [onlyAtJ,h]
  have second (G H : JField) (e : ∀ q, G site q = H site q) (i : Fin 3) :
      ∀ q, tickSecond i G site q = tickSecond i H site q := by
    intro q
    simp only [tickSecond,e]
  have triple (G H : JField) (e : ∀ q, G site q = H site q) :
      ∀ q, d G site q = d H site q :=
    second _ _ (second _ _ (second _ _ e 1) 2) 0
  have home : gainPair false (d (d F) site site) = CornerScalar.joint (-16,0) singlet := by
    rw [triple _ _ (triple _ _ row) site]
    unfold d mid
    decide +kernel
  let precut := Dispatch.shiftGrid (target site m) (d (d F))
  have firstStep : step gTwo gTwo (writer site) x (target site m) := by
    have e := early b m
    exact ⟨e.1,congrArg (forgetQ (g := gTwo)) e.2⟩
  have flight1 (s : Room) : Executes step firstThree s (Dispatch.shiftGrid s (a s.1.2)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have flight2 (s : Room) : Executes step motion s (Dispatch.shiftGrid s (d (d s.1.2))) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have pre : Executes step prepare x (Dispatch.shiftGrid (target site m) F) :=
    ⟨_,firstStep,(executes_append step firstThree firstThree _ _).mpr
      ⟨_,flight1 (target site m),flight1 _⟩⟩
  have ok : gainPair false (precut.1.2 site site) ≠ zeroJ := by
    change gainPair false (d (d F) site site) ≠ zeroJ
    rw [home]
    decide
  have eq : act (writer site) precut = r := by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change Function.update (target site m).1.1 (pairKey site) true = (target site m).1.1
      funext k
      by_cases e : k = pairKey site
      · subst k; rw [Function.update_self]; change true = decide (pairKey site = pairKey site); simp
      · exact Function.update_of_ne e ..
    · change onlyAtJ site site (gainPair false (d (d F) site site)) =
        CornerScalar.field (-16,0) (onlyAtJ site site singlet)
      rw [home,CornerScalar.localized]
  have srv := (FullLinkedService.service_iff C hc hr precut).mpr ok
  rw [eq] at srv
  have e : Executes step whole x y := (executes_append step prepare sameWord.val.2 x y).mpr
    ⟨_,pre,(executes_append step motion (writeServe site) _ _).mpr
      ⟨precut,flight2 _,srv.2.2.1⟩⟩
  refine ⟨e,⟨⟨_,e⟩,?_⟩,srv.2.2.2.2.2.1,CornerScalar.physical C (-16,0)
    (by decide) (g := gTwo) (target site m),?_⟩
  · change calibration gTwo (charge whole) ≤ _
    rw [charges.2.2]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · intro g v
    have det {g h : Ctx} (w : Word Fr g h) {p : St g} {q t : St h}
        (u : Executes step w p q) (l : Executes step w p t) : q = t := by
      induction w with
      | nil => exact u.symm.trans l
      | cons f w ih =>
        obtain ⟨_,⟨_,rfl⟩,u⟩ := u
        obtain ⟨_,⟨_,rfl⟩,l⟩ := l
        exact ih u l
    change ((∃ z, Executes step (whole.append v) x z) ∧
      calibration gTwo (charge (whole.append v)) ≤ _) ↔ _
    have paid : charge (whole.append v) = keys ∪ charge v :=
      (charge_append whole v).trans (congrArg (fun u => u ∪ charge v) charges.2.2)
    rw [paid]
    refine and_congr ?_ Iff.rfl
    constructor
    · rintro ⟨z,a1⟩
      obtain ⟨u,ea,eb⟩ := (executes_append step whole v x z).mp a1
      exact ⟨z,det whole ea e ▸ eb⟩
    · rintro ⟨z,tail⟩
      exact ⟨z,(executes_append step whole v x z).mpr ⟨_,e,tail⟩⟩

end Seeker.Return229
