/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_a_tree_with_its_answers_exchanged_has_one_less_its_effect_its_weight_on_a_number_is_its_effects_form_and_the_one_world_with_its_two_ways_exchanged_runs_as_the_one_world
title: Two pieces for the join. A steered tree with its yes and no exchanged has one less the tree's effect, and the
 weight a tree gives a carrier's number is the real part of its effect's form there, which is the trace of the
 number's projector times the effect. And the one world with its two ways exchanged runs as the one world: each way's
 tick, the pair's mark, each way's makings and words, on the joint with its ways exchanged, are the other way's,
 exchanged; the pair of two fields exchanged is the pair the other way round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:09 Pacific: "Proceed". This seat's MSG_235 (11:51), offering to draw
 the join. This seat's fragment (APFSib.Fragment), its definitions of compl and treeWeight (filed with this file), and
 its lemmas on the form (APFSib.Steering); the far end's trace (APFTarget.tr) and the bridge's projector (APFBridge.ket);
 the joint's ticks through links (APFSib.Links), the pair's mark and the makings (APFPaper6.TwoWaysGrid), and each way's
 words on the joint (APFOne.TubeJoint.runFirst, runSecond).
status: Theorems about the fragment's trees and two by two complex matrices, and about the joint as filed, through any
 links. Nothing is derived from the inputs.
statement: in words.
 1. (eff_compl) The effect of a tree with its answers exchanged is one less the tree's effect.
 2. (treeWeight_eq, treeWeight_compl) The weight a tree gives a number is the real part of its effect's form on the
    number; with its answers exchanged the two weights sum to the number's squared length.
 3. (form_eq_trace) The form of a matrix on a vector is the trace of the vector's projector times the matrix.
 4. (swapJ_swapJ', swapJ_zeroJ, gainPair_swapJ, gainFirst_swapJ, gainSecond_swapJ) Exchanging the ways twice does
    nothing and leaves nought nought; the pair's mark commutes with the exchange, and each way's making becomes the
    other's.
 5. (tickFirst_swap, tickSecond_swap, madePair_swap, madeFirst_swap, madeSecond_swap, runFirst_swap, runSecond_swap,
    pairF_swap) On the joint with its ways exchanged at every pair of places, the first way's tick is the second way's
    tick exchanged, and the other way round; so are the pair's mark, each way's makings, and each way's words through
    any links; and the pair of two fields exchanged is the pair of the same fields the other way round.
note: With 5, every instrument with the second way carrying runs as the same instrument with the first way carrying,
 the joint exchanged, so its branches and their operators are the same. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFragmentsTreesWithTheirAnswersExchangedAndTheWeightATreeGivesACarriersNumber
import Theorems.Thm_APFSib_the_fragment_steered_trees_of_instruments_whose_branches_have_the_shapes_of_a_turn_a_reading_and_a_quarter_turn_meet_the_step_laws_so_every_positive_contraction_is_near_an_effect
import Theorems.Thm_APFSib_the_x_reading_every_branch_through_any_links_rank_one_with_its_post_vector_a_quarter_coin_at_every_class_from_every_context_and_each_branch_reads_along_one_axis
set_option autoImplicit false
open Matrix APFSib.Steering APFPaper6.TurnRule3

namespace APFSib.Fragment

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S}

/-! ## 1. A tree with its answers exchanged -/

/-- The tree with yes and no exchanged has one less the tree's effect. -/
theorem eff_compl : ∀ {s : S} (t : Tree A sem s), eff (compl t) = 1 - eff t := by
  intro s t
  induction t with
  | yes s => simp [compl, eff]
  | no s => simp [compl, eff]
  | step s a child ih =>
    simp only [compl, eff, ih, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib,
      (sem s a).sum_one]

/-- The weight a tree gives a carrier's number is the real part of its effect's form on the number. -/
theorem treeWeight_eq : ∀ {s : S} (t : Tree A sem s) (x : Fin 2 → ℂ), treeWeight t x = (form (eff t) x).re := by
  intro s t
  induction t with
  | yes s => intro x; simp only [treeWeight, eff, form_one, Complex.ofReal_re]
  | no s => intro x; simp only [treeWeight, eff, form_zero, Complex.zero_re]
  | step s a child ih =>
    intro x
    simp only [treeWeight, eff, form_sum_conj, Complex.re_sum, ih]

/-- A tree's weight and its answers-exchanged tree's weight sum to the number's squared length. -/
theorem treeWeight_compl {s : S} (t : Tree A sem s) (x : Fin 2 → ℂ) :
    treeWeight t x + treeWeight (compl t) x = nsq x := by
  rw [treeWeight_eq, treeWeight_eq, eff_compl, form_sub, form_one, Complex.sub_re, Complex.ofReal_re]
  ring

/-- The form of a matrix on a vector is the trace of the vector's projector times the matrix. -/
theorem form_eq_trace (E : M2) (x : Fin 2 → ℂ) : form E x = APFTarget.tr (APFBridge.ket x * E) := by
  simp only [form, APFTarget.tr, APFBridge.ket, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end APFSib.Fragment

namespace APFSib.WaysExchanged
open APFSib.Links

/-! ## 2. The one world with its two ways exchanged -/

theorem swapJ_swapJ' (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.swapJ J) = J := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  rfl

theorem swapJ_zeroJ : APFPaper6.TwoWaysGrid.swapJ APFPaper6.TwoWaysGrid.zeroJ = APFPaper6.TwoWaysGrid.zeroJ := rfl

theorem gainPair_swapJ (u : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWaysGrid.gainPair u (APFPaper6.TwoWaysGrid.swapJ J) =
      APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.gainPair u J) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  cases u <;> rfl

theorem gainFirst_swapJ (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.gainFirst s (APFPaper6.TwoWaysGrid.swapJ J) =
      APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWays.gainSecond s J) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  cases s <;> rfl

theorem gainSecond_swapJ (s : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFPaper6.TwoWays.gainSecond s (APFPaper6.TwoWaysGrid.swapJ J) =
      APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWays.gainFirst s J) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := J
  cases s <;> rfl

theorem tickFirst_swap (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickFirstThrough k lnk (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
      fun p q => APFPaper6.TwoWaysGrid.swapJ (tickSecondThrough k lnk Ψ q p) := by
  funext p q
  simp only [tickFirstThrough, tickSecondThrough, swapJ_swapJ']

theorem tickSecond_swap (k : Fin 3) (lnk : V3 → ZMod 4) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    tickSecondThrough k lnk (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
      fun p q => APFPaper6.TwoWaysGrid.swapJ (tickFirstThrough k lnk Ψ q p) := by
  funext p q
  simp only [tickFirstThrough, tickSecondThrough, swapJ_swapJ']

theorem madePair_swap (c : V3) (u : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madePairF c u (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
      fun p q => APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.madePairF c u Ψ q p) := by
  funext p q
  simp only [APFPaper6.TwoWaysGrid.madePairF, APFPaper6.TwoWaysGrid.onlyAtJ]
  by_cases h : p = c ∧ q = c
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, if_true, gainPair_swapJ]
  · have h2 : ¬ (q = c ∧ p = c) := fun e => h ⟨e.2, e.1⟩
    rw [if_neg h, if_neg h2, swapJ_zeroJ]

theorem madeFirst_swap (c : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeFirstF c s (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
      fun p q => APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.madeSecondF c s Ψ q p) := by
  funext p q
  simp only [APFPaper6.TwoWaysGrid.madeFirstF, APFPaper6.TwoWaysGrid.madeSecondF]
  split_ifs with h
  · rw [gainFirst_swapJ]
  · rfl

theorem madeSecond_swap (c : V3) (s : Bool) (Ψ : APFPaper6.TwoWaysGrid.JField) :
    APFPaper6.TwoWaysGrid.madeSecondF c s (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
      fun p q => APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.madeFirstF c s Ψ q p) := by
  funext p q
  simp only [APFPaper6.TwoWaysGrid.madeFirstF, APFPaper6.TwoWaysGrid.madeSecondF]
  split_ifs with h
  · rw [gainSecond_swapJ]
  · rfl

/-- A word of the first way on the joint with its ways exchanged is the second way's word, exchanged. -/
theorem runFirst_swap (L : APFOne.Quarter.LinksQ) :
    ∀ (l : List APFOne.Mirror.OneStep) (Ψ : APFPaper6.TwoWaysGrid.JField),
      APFOne.TubeJoint.runFirst L l (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
        fun p q => APFPaper6.TwoWaysGrid.swapJ (APFOne.TubeJoint.runSecond L l Ψ q p)
  | [], _ => rfl
  | .tick k :: l, Ψ => by
    show APFOne.TubeJoint.runFirst L l (tickFirstThrough k (L k) (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p))) = _
    rw [tickFirst_swap]
    exact runFirst_swap L l _
  | .make c s :: l, Ψ => by
    show APFOne.TubeJoint.runFirst L l
      (APFPaper6.TwoWaysGrid.madeFirstF c s (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p))) = _
    rw [madeFirst_swap]
    exact runFirst_swap L l _
  | .knock :: l, Ψ => by
    have e : turnFirstAtEach (fun _ => 1) (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
        fun p q => APFPaper6.TwoWaysGrid.swapJ (turnSecondAtEach (fun _ => 1) Ψ q p) := by
      funext p q
      simp only [turnFirstAtEach, turnSecondAtEach, swapJ_swapJ']
    show APFOne.TubeJoint.runFirst L l (turnFirstAtEach (fun _ => 1) (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p))) = _
    rw [e]
    exact runFirst_swap L l _

/-- And a word of the second way is the first way's word, exchanged. -/
theorem runSecond_swap (L : APFOne.Quarter.LinksQ) :
    ∀ (l : List APFOne.Mirror.OneStep) (Ψ : APFPaper6.TwoWaysGrid.JField),
      APFOne.TubeJoint.runSecond L l (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
        fun p q => APFPaper6.TwoWaysGrid.swapJ (APFOne.TubeJoint.runFirst L l Ψ q p)
  | [], _ => rfl
  | .tick k :: l, Ψ => by
    show APFOne.TubeJoint.runSecond L l (tickSecondThrough k (L k) (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p))) = _
    rw [tickSecond_swap]
    exact runSecond_swap L l _
  | .make c s :: l, Ψ => by
    show APFOne.TubeJoint.runSecond L l
      (APFPaper6.TwoWaysGrid.madeSecondF c s (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p))) = _
    rw [madeSecond_swap]
    exact runSecond_swap L l _
  | .knock :: l, Ψ => by
    have e : turnSecondAtEach (fun _ => 1) (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p)) =
        fun p q => APFPaper6.TwoWaysGrid.swapJ (turnFirstAtEach (fun _ => 1) Ψ q p) := by
      funext p q
      simp only [turnFirstAtEach, turnSecondAtEach, swapJ_swapJ']
    show APFOne.TubeJoint.runSecond L l (turnSecondAtEach (fun _ => 1) (fun p q => APFPaper6.TwoWaysGrid.swapJ (Ψ q p))) = _
    rw [e]
    exact runSecond_swap L l _

/-- The pair of two fields, with its ways exchanged, is the pair the other way round. -/
theorem pairF_swap (ψ φ : V3 → Num4) :
    (fun p q => APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.pairF ψ φ q p)) = APFPaper6.TwoWaysGrid.pairF φ ψ := by
  funext p q
  simp only [APFPaper6.TwoWaysGrid.pairF, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, APFPaper6.TwoWaysGrid.swapJ]
  congr 1 <;> ext <;> simp only <;> ring

end APFSib.WaysExchanged
