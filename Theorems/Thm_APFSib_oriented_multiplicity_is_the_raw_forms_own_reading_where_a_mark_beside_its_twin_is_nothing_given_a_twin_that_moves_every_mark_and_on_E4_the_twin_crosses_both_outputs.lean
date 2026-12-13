/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_oriented_multiplicity_is_the_raw_forms_own_reading_where_a_mark_beside_its_twin_is_nothing_given_a_twin_that_moves_every_mark_and_on_E4_the_twin_crosses_both_outputs
title: Oriented multiplicity is the raw form's own reading: a reading reads only oriented multiplicity exactly when
 it reads only the raw form, where a mark beside its twin is nothing, given a twin that moves every mark; and on
 E4's held states the twin crosses both outputs
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 19:28 Pacific (a direction; not a ruling): a research push merging the Möbius
 reading with the definition of the occupant. Used: the master's Drawing, once, omult and
 ReadsOnlyOrientedMultiplicity (the installed sentence on oriented multiplicity, typed); eightStep; this packet's
 pairDrawing, RawEq and IsSheet; halfTurnRenaming, carried byte for byte from Closet a9622e3.
status: PROVED (standard axioms). No definitions.
statement: in words. tw is the twin (a mark's reverse), with tw (tw x) = x.
 1. A mark drawn beside its twin has no oriented multiplicity.
 2. Two drawings one in the raw form have one oriented multiplicity.
 3. Given a sheet of the twin on finitely many marks, two drawings of one oriented multiplicity are one in the raw
    form.
 4. So, given a sheet: raw equality is exactly equality of oriented multiplicity.
 5. So, given a sheet: a reading reads only oriented multiplicity (the installed sentence's predicate) exactly when
    it reads only the raw form, where a mark beside its twin is nothing.
 6. Where the twin moves no mark x0, they part: one mark x0 has the oriented multiplicity of nothing, yet it is not
    nothing in the raw form.
 7. A twin that moves every mark has a sheet, on any ordered marks.
 8. On every held state of E4, the twin renaming crosses both outputs (marks 3 and 7): the reverse of a way, the way
    crossed on both outputs, is its twin.
 9. E4's twin renaming moves every mark and is its own undoing.
note: What it shows. The installed sentence on oriented multiplicity says two things of a record of a family that
 keeps no record of its members: marks side by side add, and a mark beside its reverse leaves nothing. With drawings
 counted in whole numbers (the calculus's space with calling set aside), the sentence's predicate is exactly "reads
 only the raw form, where a mark beside its twin is nothing" (statement 5). It needs the twin to move every mark
 (statement 6), which is what a two-sheeted cover's exchange does and what the twin renaming of E4 does
 (statement 9). Not shown: that a record of a raw family reads only its raw form; that is the reading the sentence
 would be traded for. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheRawFormAMarkDrawnBesideItsTwinRawEqualityAndASheetOfTheTwin
import Definitions.Def_APFSib_TheRenamingOfE4sEightMarksThatExchangesItsTwoHalves
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.MobiusOccupant

open APFOriented LawsOfForm APFSib.TwoModulators

variable {X : Type*}

/-- 1. A mark beside its twin has no oriented multiplicity. -/
theorem a_mark_beside_its_twin_has_no_oriented_multiplicity [DecidableEq X] (tw : X → X)
    (htw : ∀ x, tw (tw x) = x) (y : X) : omult tw (pairDrawing tw y) = 0 := by
  funext x
  have h1 : (tw x = y) ↔ (x = tw y) := ⟨fun h => by rw [← h, htw], fun h => by rw [h, htw]⟩
  have h2 : (tw x = tw y) ↔ (x = y) :=
    ⟨fun h => by have := congrArg tw h; rwa [htw, htw] at this, fun h => by rw [h]⟩
  simp only [omult, pairDrawing, once, Pi.add_apply, Pi.zero_apply, h1, h2]
  ring

/-- 2. Two drawings one in the raw form have one oriented multiplicity. -/
theorem raw_equal_drawings_have_one_oriented_multiplicity [DecidableEq X] (tw : X → X)
    (htw : ∀ x, tw (tw x) = x) (c c' : Drawing X) (h : RawEq tw c c') : omult tw c = omult tw c' := by
  let S : AddSubgroup (Drawing X) :=
    { carrier := {d | ∀ x, d x = d (tw x)}
      add_mem' := fun {a b} ha hb x => by simp only [Pi.add_apply, ha x, hb x]
      zero_mem' := fun _ => rfl
      neg_mem' := fun {a} ha x => by simp only [Pi.neg_apply, ha x] }
  have hle : AddSubgroup.closure (Set.range (pairDrawing tw)) ≤ S := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨y, rfl⟩
    intro x
    have := congrFun (a_mark_beside_its_twin_has_no_oriented_multiplicity tw htw y) x
    simp only [omult, Pi.zero_apply] at this
    linarith
  have hd : ∀ x, (c' - c) x = (c' - c) (tw x) := hle h
  funext x
  have := hd x
  simp only [omult, Pi.sub_apply] at this ⊢
  linarith

/-- 3. Given a sheet, two drawings of one oriented multiplicity are one in the raw form. -/
theorem drawings_of_one_oriented_multiplicity_are_raw_equal [DecidableEq X] [Fintype X] (tw : X → X)
    (htw : ∀ x, tw (tw x) = x) (pos : X → Prop) [DecidablePred pos] (hs : IsSheet tw pos)
    (c c' : Drawing X) (h : omult tw c = omult tw c') : RawEq tw c c' := by
  have hdx : ∀ x, (c' - c) x = (c' - c) (tw x) := by
    intro x
    have := congrFun h x
    simp only [omult] at this
    simp only [Pi.sub_apply]
    linarith
  have hsum : c' - c = ∑ x ∈ Finset.univ.filter pos, (c' - c) x • pairDrawing tw x := by
    funext y
    rw [Finset.sum_apply]
    have hty : ∀ x, (y = tw x) ↔ (tw y = x) :=
      fun x => ⟨fun h => by rw [h, htw], fun h => by rw [← h, htw]⟩
    simp only [Pi.smul_apply, pairDrawing, once, Pi.add_apply, smul_eq_mul, mul_add, mul_ite, mul_one,
      mul_zero, Finset.sum_add_distrib, hty, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hy : pos y
    · have : ¬ pos (tw y) := (hs y).1 hy
      simp [hy, this]
    · have : pos (tw y) := by
        have := (hs (tw y)).1
        rw [htw] at this
        by_contra hn
        exact hy (by_contra fun hy' => hn ((hs (tw y)).2 (by rwa [htw])))
      simp [hy, this, ← hdx y]
  unfold RawEq
  rw [hsum]
  exact sum_mem fun x _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self x)) _

/-- 4. Given a sheet, raw equality is equality of oriented multiplicity. -/
theorem raw_equality_is_equality_of_oriented_multiplicity [DecidableEq X] [Fintype X] (tw : X → X)
    (htw : ∀ x, tw (tw x) = x) (pos : X → Prop) [DecidablePred pos] (hs : IsSheet tw pos)
    (c c' : Drawing X) : RawEq tw c c' ↔ omult tw c = omult tw c' :=
  ⟨raw_equal_drawings_have_one_oriented_multiplicity tw htw c c',
    drawings_of_one_oriented_multiplicity_are_raw_equal tw htw pos hs c c'⟩

/-- 5. A reading reads only oriented multiplicity exactly when it reads only the raw form. -/
theorem a_reading_reads_only_oriented_multiplicity_exactly_when_it_reads_only_the_raw_form [DecidableEq X]
    [Fintype X] (tw : X → X) (htw : ∀ x, tw (tw x) = x) (pos : X → Prop) [DecidablePred pos]
    (hs : IsSheet tw pos) {β : Type*} (r : Drawing X → β) :
    ReadsOnlyOrientedMultiplicity tw r ↔ ∀ c c', RawEq tw c c' → r c = r c' :=
  ⟨fun h c c' hr => h c c' (raw_equal_drawings_have_one_oriented_multiplicity tw htw c c' hr),
    fun h c c' ho => h c c' (drawings_of_one_oriented_multiplicity_are_raw_equal tw htw pos hs c c' ho)⟩

/-- 6. Where the twin moves no mark, they part. -/
theorem where_the_twin_moves_no_mark_one_mark_has_no_oriented_multiplicity_yet_is_not_nothing_raw
    [DecidableEq X] (tw : X → X) (htw : ∀ x, tw (tw x) = x) (x0 : X) (hfix : tw x0 = x0) :
    omult tw (once x0) = omult tw 0 ∧ ¬ RawEq tw (once x0) 0 := by
  refine ⟨?_, ?_⟩
  · funext y
    have hy : (tw y = x0) ↔ (y = x0) :=
      ⟨fun h => by rw [← hfix, ← h, htw], fun h => by rw [h, hfix]⟩
    simp only [omult, once, Pi.zero_apply, hy, sub_self]
  · intro h
    let E : AddSubgroup (Drawing X) :=
      { carrier := {d | Even (d x0)}
        add_mem' := fun ha hb => Even.add ha hb
        zero_mem' := ⟨0, rfl⟩
        neg_mem' := fun ha => Even.neg ha }
    have hle : AddSubgroup.closure (Set.range (pairDrawing tw)) ≤ E := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨y, rfl⟩
      show Even (pairDrawing tw y x0)
      by_cases hyx : x0 = y
      · have hty : x0 = tw y := by rw [← hyx, hfix]
        simp only [pairDrawing, once, Pi.add_apply, hyx, ← hty, if_true]
        exact ⟨1, rfl⟩
      · have hne : ¬ x0 = tw y := fun h' => hyx (by
          have := congrArg tw h'
          rw [htw, hfix] at this
          exact this)
        simp only [pairDrawing, once, Pi.add_apply, hyx, hne, if_false]
        exact ⟨0, rfl⟩
    have he : Even ((0 - once x0) x0) := hle h
    simp only [once, Pi.sub_apply, Pi.zero_apply, if_true, zero_sub] at he
    obtain ⟨k, hk⟩ := he
    omega

/-- 7. A twin that moves every mark has a sheet, on ordered marks. -/
theorem a_twin_that_moves_every_mark_has_a_sheet [LinearOrder X] (tw : X → X) (htw : ∀ x, tw (tw x) = x)
    (hfree : ∀ x, tw x ≠ x) : IsSheet tw (fun x => x < tw x) := by
  intro x
  show x < tw x ↔ ¬ (tw x < tw (tw x))
  rw [htw, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hfree x).symm⟩

/-- 8. On E4's held states the twin renaming crosses both outputs. -/
theorem on_held_states_of_E4_the_twin_renaming_crosses_both_outputs :
    ∀ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s →
      (s ∘ halfTurnRenaming) 3 = !s 3 ∧ (s ∘ halfTurnRenaming) 7 = !s 7 := by
  decide +kernel

/-- 9. E4's twin renaming moves every mark and is its own undoing. -/
theorem E4s_twin_renaming_moves_every_mark_and_is_its_own_undoing :
    (∀ i : Fin 8, halfTurnRenaming i ≠ i) ∧ (∀ i : Fin 8, halfTurnRenaming (halfTurnRenaming i) = i) := by
  decide

end APFSib.MobiusOccupant
