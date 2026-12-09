/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_Worlds_eight_hold
title: The eight declared forms hold together on a small supplied world; in one such world a process sends two different physical objects to the same one, and in another no process changes anything
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the eight declared-input definition nodes, unchanged. Def_APFPaper5_Worlds_TwoObjects. The author's
 direction of 2026-11-13 ("Proceed") on NOTE_derivation_pass_19.
consumes_inputs: none as hypotheses. The eight declared forms are PROVED of supplied data. This certifies
 nothing about the physical inputs: every one of the eight nodes says a supplied instance does not.
statement: (cost_eq_one) on the supplied data every family costs 1.
 (eight_hold_of_two_objects) if the two raw states have different continuation relations and true admits
 the word [true], all eight declared forms hold on the supplied data.
 (contU_derivative, contS_derivative) in each world the state after an admitted word admits exactly the
 words that the state admitted after that word. So "after" is the continuation structure itself, not an
 extra choice.
 (world_U_eight_hold, world_U_hold_not_undone) World U meets all eight, and the admitted word [true]
 sends the two different physical objects to the same physical object.
 (world_S_eight_hold, world_S_nothing_moves) World S meets all eight, has two different physical objects,
 and every word leaves every state as it is.
reading: the eight declared forms do not decide whether a hold can be undone, or whether anything moves.
not_claimed: independence from the physical inputs as the author means them; that either world is a
 physical context; anything about the two-component model; any K.
-/
import Definitions.Def_APFPaper5_Worlds_TwoObjects
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.Worlds

theorem cost_eq_one (S : Finset Dist) :
    APFPaper1.Source.familyCost (wholeRes ()) (calib ()) (maint ()) (suff ()) (uses ()) S = 1 := by
  have hset : {c : ℝ | ∃ p : Proto,
      (∀ d ∈ S, ∃ sigma : Set Unit, sigma ⊆ maint () p ∧ suff () p sigma d ∧ uses () p d sigma) ∧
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
  have e : APFPaper1.Source.familyCost (wholeRes ()) (calib ()) (maint ()) (suff ()) (uses ()) S =
      sInf ({1} : Set ℝ) := congrArg sInf hset
  rw [e, csInf_singleton]

theorem eight_hold_of_two_objects (Cont : Bool → List Bool → Prop)
    (hdiff : Cont true ≠ Cont false) (hstep : Cont true [true]) : EightHoldOn Cont := by
  have hresp : ∀ a b : Bool, Cont a = Cont b → a = b := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact absurd h.symm hdiff
    · exact absurd h hdiff
    · rfl
  have hdesc : ∀ f : APFB01.PhysicalState Cont → Prop,
      APFB01.Descends Cont (fun x : Bool => f (APFB01.physicalClass Cont x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨?_, ?_, proto0, fun _ => True, fun _ _ => trivial, trivial, trivial⟩
    · intro x y h
      show d x = d y
      rw [hresp x y h]
    · refine ⟨true, false, ?_⟩
      show d true ≠ d false
      rw [hd]
      decide
  · rintro ⟨⟩ d
    show 0 < APFPaper1.Source.familyCost (wholeRes ()) (calib ()) (maint ()) (suff ()) (uses ()) {d}
    rw [cost_eq_one]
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
    rw [cost_eq_one]
    show ((1 : NNReal) : ℝ) ≤ 1 + eta
    rw [NNReal.coe_one]
    linarith
  · let dq : APFB01.PhysicalState Cont → Bool := Quot.lift (fun x : Bool => x) hresp
    refine ⟨fun _ => {dq}, Set.univ, ?_⟩
    refine ⟨⟨(), ⟨APFB01.physicalClass Cont true, {⟨dq, rfl⟩}, ?_⟩⟩, Set.mem_univ _,
      Finset.singleton_nonempty _, ?_, proto0, Set.mem_univ _, true, hstep⟩
    · intro d hd
      rw [Finset.mem_singleton.mp hd]
      rfl
    · refine le_trans (sInf_le ⟨proto0, Set.mem_univ _, rfl⟩) ?_
      show ((1 : NNReal) : ENNReal) ≤ ((2 : NNReal) : ENNReal)
      exact ENNReal.coe_le_coe.mpr one_le_two
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass Cont true, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

theorem classes_differ (Cont : Bool → List Bool → Prop) (hdiff : Cont true ≠ Cont false) :
    APFB01.physicalClass Cont true ≠ APFB01.physicalClass Cont false := fun h =>
  hdiff (congrArg (Quot.lift (fun x : Bool => Cont x) (fun _ _ e => e)) h)

theorem contU_differ : contU true ≠ contU false := by
  intro h
  have t : contU false [false] := by
    rw [← h]
    exact Or.inl rfl
  rcases t with t | t
  · exact Bool.false_ne_true t
  · exact t rfl

theorem contU_derivative (x : Bool) (u w : List Bool) (hu : contU x u) :
    contU (afterU x u) w ↔ contU x (u ++ w) := by
  by_cases hnil : u = []
  · subst hnil
    show contU (if ([] : List Bool) = [] then x else true) w ↔ contU x ([] ++ w)
    rw [if_pos rfl, List.nil_append]
  · have e : afterU x u = true := if_neg hnil
    rw [e]
    constructor
    · intro _
      rcases hu with hx | hh
      · exact Or.inl hx
      · exact Or.inr (by rw [List.head?_append_of_ne_nil _ hnil]; exact hh)
    · intro _
      exact Or.inl rfl

theorem world_U_eight_hold : EightHoldOn contU :=
  eight_hold_of_two_objects contU contU_differ (Or.inl rfl)

theorem world_U_hold_not_undone :
    contU true [true] ∧ contU false [true] ∧
      APFB01.physicalClass contU true ≠ APFB01.physicalClass contU false ∧
      APFB01.physicalClass contU (afterU true [true]) =
        APFB01.physicalClass contU (afterU false [true]) :=
  ⟨Or.inl rfl, Or.inr (by decide), classes_differ contU contU_differ, rfl⟩

theorem contS_differ : contS true ≠ contS false := by
  intro h
  have t : contS false [true] := by
    rw [← h]
    exact Or.inl rfl
  rcases t with t | t
  · exact Bool.false_ne_true t
  · exact List.cons_ne_nil _ _ t

theorem contS_derivative (x : Bool) (u w : List Bool) (hu : contS x u) :
    contS (afterS x u) w ↔ contS x (u ++ w) := by
  show contS x w ↔ contS x (u ++ w)
  rcases hu with hx | hnil
  · exact ⟨fun _ => Or.inl hx, fun _ => Or.inl hx⟩
  · rw [hnil, List.nil_append]

theorem world_S_eight_hold : EightHoldOn contS :=
  eight_hold_of_two_objects contS contS_differ (Or.inl rfl)

theorem world_S_nothing_moves :
    APFB01.physicalClass contS true ≠ APFB01.physicalClass contS false ∧
      ∀ (x : Bool) (u : List Bool),
        APFB01.physicalClass contS (afterS x u) = APFB01.physicalClass contS x :=
  ⟨classes_differ contS contS_differ, fun _ _ => rfl⟩

end APFPaper5.Worlds
