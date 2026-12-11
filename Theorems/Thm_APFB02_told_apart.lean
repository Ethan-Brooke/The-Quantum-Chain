/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_told_apart
title: "A region's distinctions tell its states apart": its equivalent form, what it gives on physical objects, and a supplied world in which the eight declared forms and the cube hold and it fails
inputs_revision: 2026-11-14.1
revision_note: the clause is named on the author's statement of 2026-11-14 03:12 HST and is NOT in FOUNDATION_INPUTS at
 revision 2026-11-14.1. World N meets B02 as revised (world_N_meets_B02_r2, Thm_APFB02_r2_checks), so the
 clause does not follow from the revised inputs either.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-14 03:12 HST ("This is next - region's distinctions tell its states
 apart. It's true."). Def_APFB02_ToldApart. Def_APFPaper5_Worlds_OneDistinction.
 Thm_APFPaper5_Worlds_eight_hold (the proofs for the two-object worlds, carried to three raw states).
 Def_APFB02_EachTakesBothSides (EveryCombinationHeld).
consumes_inputs: none as hypotheses. In the world theorems the eight declared forms are PROVED of supplied
 data, which certifies nothing about the physical inputs. A2's formal fidelity is not certified by this.
statement: (APFB02.toldApart_iff_differences_marked) the clause holds exactly when every difference of
 continuation profile between two raw states is marked by some distinction.
 (APFB02.physical_objects_told_apart) under the clause, with each distinction constant on physical objects
 (B02's first clause), two physical objects that every distinction reads alike are the same object.
 (APFPaper5.Worlds.costN_eq_one, eight_hold_one_distinction, world_N_eight_hold) World N: three raw states,
 each its own physical object, one distinction; the eight declared forms hold.
 (world_N_cube) every combination of sides of every finite family is held in World N.
 (world_N_not_separated, world_N_not_told_apart) raw states 1 and 2 are read alike by the one distinction and
 are different physical objects; the clause fails.
reading: the clause does not follow from the eight declared forms, nor from the eight with the cube added.
 What they lack is its own statement: a difference of continuation profile that no distinction marks does not
 occur.
not_claimed: that World N is a physical context; that the inputs as the author means them allow it.
-/
import Definitions.Def_APFB02_ToldApart
import Definitions.Def_APFB02_EachTakesBothSides
import Definitions.Def_APFPaper5_Worlds_OneDistinction
import Theorems.Thm_APFPaper5_Worlds_tied_pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

theorem APFB02.toldApart_iff_differences_marked {X Q D : Type*} (Cont : X → Q → Prop)
    (reads : D → X → Bool) :
    APFB02.ToldApart Cont reads ↔
      ∀ x y : X, Cont x ≠ Cont y → ∃ d : D, reads d x ≠ reads d y := by
  constructor
  · intro h x y hne
    by_contra hno
    exact hne (h x y (fun d => by
      by_contra hd
      exact hno ⟨d, hd⟩))
  · intro h x y hall
    by_contra hne
    obtain ⟨d, hd⟩ := h x y hne
    exact hd (hall d)

theorem APFB02.physical_objects_told_apart {X Q D : Type*} (Cont : X → Q → Prop)
    (reads : D → X → Bool)
    (hresp : ∀ (d : D) (x y : X), Cont x = Cont y → reads d x = reads d y)
    (h : APFB02.ToldApart Cont reads) (s t : APFB01.PhysicalState Cont)
    (hst : ∀ d : D, Quot.lift (reads d) (hresp d) s = Quot.lift (reads d) (hresp d) t) :
    s = t := by
  induction s using Quot.ind with
  | _ x =>
    induction t using Quot.ind with
    | _ y => exact Quot.sound (h x y (fun d => hst d))

namespace APFPaper5.Worlds

theorem costN_eq_one (S : Finset DistN) :
    APFPaper1.Source.familyCost (wholeRes ()) (calib ()) (maint ()) (suffN ()) (usesN ()) S = 1 := by
  have hset : {c : ℝ | ∃ p : Proto,
      (∀ d ∈ S, ∃ sigma : Set Unit, sigma ⊆ maint () p ∧ suffN () p sigma d ∧ usesN () p d sigma) ∧
      ((calib () (wholeRes () p) : NNReal) : ℝ) = c} = ({1} : Set ℝ) := by
    ext c
    constructor
    · rintro ⟨p, _, h⟩
      rw [← h]
      exact NNReal.coe_one
    · intro h
      rw [Set.mem_singleton_iff] at h
      exact ⟨proto0, fun d _ => ⟨Set.univ, fun r _ => Set.mem_univ r, trivial, trivial⟩,
        by rw [h]; exact NNReal.coe_one⟩
  have e : APFPaper1.Source.familyCost (wholeRes ()) (calib ()) (maint ()) (suffN ()) (usesN ()) S =
      sInf ({1} : Set ℝ) := congrArg sInf hset
  rw [e, csInf_singleton]

theorem eight_hold_one_distinction (Cont : Fin 3 → List Bool → Prop)
    (hinj : ∀ a b : Fin 3, Cont a = Cont b → a = b) (hstep : Cont 2 [true]) :
    EightHoldOnN Cont := by
  have hdesc : ∀ f : APFB01.PhysicalState Cont → Prop,
      APFB01.Descends Cont (fun x : Fin 3 => f (APFB01.physicalClass Cont x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨?_, ?_, proto0, fun _ => True, fun _ _ => trivial, trivial, trivial⟩
    · intro x y h
      show d x = d y
      rw [hinj x y h]
    · refine ⟨(0 : Fin 3), (2 : Fin 3), ?_⟩
      show d 0 ≠ d 2
      rw [hd]
      decide
  · rintro ⟨⟩ d
    show 0 < APFPaper1.Source.familyCost (wholeRes ()) (calib ()) (maint ()) (suffN ()) (usesN ()) {d}
    rw [costN_eq_one]
    norm_num
  · intro g
    show (0 : ℝ) ≤ 2
    norm_num
  · rintro ⟨⟩
    refine ⟨by norm_num, fun S d _ _ _ hnov => ?_⟩
    exfalso
    obtain ⟨eta, heta, h⟩ := hnov
    refine h proto0 (fun e _ => ⟨Set.univ, fun r _ => Set.mem_univ r, trivial, trivial⟩) ?_
      ⟨Set.univ, fun r _ => Set.mem_univ r, trivial⟩
    rw [costN_eq_one]
    show ((1 : NNReal) : ℝ) ≤ 1 + eta
    rw [NNReal.coe_one]
    linarith
  · let dq : APFB01.PhysicalState Cont → Bool :=
      Quot.lift (fun x : Fin 3 => dLow x) (fun a b h => by rw [hinj a b h])
    refine ⟨fun _ => {dq}, Set.univ, ?_⟩
    refine ⟨⟨(), ⟨APFB01.physicalClass Cont 2, {⟨dq, rfl⟩}, ?_⟩⟩, Set.mem_univ _,
      Finset.singleton_nonempty _, ?_, proto0, Set.mem_univ _, (2 : Fin 3), hstep⟩
    · intro d hd
      rw [Finset.mem_singleton.mp hd]
      rfl
    · refine le_trans (sInf_le ⟨proto0, Set.mem_univ _, rfl⟩) ?_
      show ((1 : NNReal) : ENNReal) ≤ ((2 : NNReal) : ENNReal)
      exact ENNReal.coe_le_coe.mpr one_le_two
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass Cont 2, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

theorem world_N_eight_hold : EightHoldOnN contT :=
  eight_hold_one_distinction contT contT_inj contT_step

theorem world_N_cube :
    APFB02.EveryCombinationHeld (fun (d : DistN) (x : Fin 3) => d.val x) := by
  intro S v
  refine ⟨if v ⟨dLow, rfl⟩ then (2 : Fin 3) else 0, fun e he => ?_⟩
  have he' : e = ⟨dLow, rfl⟩ := Subtype.ext e.2
  rw [he']
  show dLow (if v ⟨dLow, rfl⟩ then (2 : Fin 3) else 0) = v ⟨dLow, rfl⟩
  cases v ⟨dLow, rfl⟩ <;> decide

theorem world_N_not_separated :
    (∀ d : DistN, d.val 1 = d.val 2) ∧
      APFB01.physicalClass contT 1 ≠ APFB01.physicalClass contT 2 := by
  refine ⟨fun d => ?_, fun h => ?_⟩
  · rw [d.2]
    decide
  · exact absurd (contT_inj 1 2
      (congrArg (Quot.lift (fun x : Fin 3 => contT x) (fun _ _ e => e)) h)) (by decide)

theorem world_N_not_told_apart :
    ¬ APFB02.ToldApart contT (fun (d : DistN) (x : Fin 3) => d.val x) := by
  intro h
  exact absurd (contT_inj 1 2 (h 1 2 world_N_not_separated.1)) (by decide)

end APFPaper5.Worlds
