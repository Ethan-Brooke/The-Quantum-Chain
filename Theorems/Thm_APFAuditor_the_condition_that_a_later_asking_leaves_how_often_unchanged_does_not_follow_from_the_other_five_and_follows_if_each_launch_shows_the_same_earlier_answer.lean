/-
name: APFAuditor_the_condition_that_a_later_asking_leaves_how_often_unchanged_does_not_follow_from_the_other_five_and_follows_if_each_launch_shows_the_same_earlier_answer
title: The condition that a later asking leaves how often unchanged does not follow from the other five, and follows if each launch shows the same earlier answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 294, controls on the rule of Sib 664 and on row 4404, Closet fd794310d, auditor/294/check294, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. possible, witness, independent: there are marks for every trial that meet the other conditions of `RunByMarks`, and by which an answer of share one in nine comes one time in three.
    So `stays` does not follow from them.
 2. aligned: if on every counted launch the first part of the later answer is the earlier answer itself, then `stays` holds for them.
 3. forced: marks that meet all the conditions give each answer its share.
note: A control on the conditions as they are written. No physical occupant is offered that runs so. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheConditionsOnTrialsRunByMarksWithoutTheOneOnLaterAskings
import Theorems.Thm_APFSib_if_finitely_many_marks_run_each_trial_and_how_often_meets_five_conditions_then_how_often_an_answer_comes_is_its_share_and_such_marks_can_be_had
import Definitions.Def_APFSib_ALoopOfCrossesWithOnePlaceDrawnAndWhatIsAskedWhenTrialsAreRunByMarks

set_option autoImplicit false

namespace APFAuditor.X294

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

open scoped Classical

include heps hT in
theorem forced (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k)
    (h : RunByMarks eps heps T hT run) :
    ∀ k g P M o, (run k g P M).howOften o = M.of eps (T g) P o := by
  have c : ChancesOfRuns eps heps T hT fun k g P M o => (run k g P M).howOften o :=
    ⟨fun k g P P' M M' t => funext (h.whole k g P P' M M' t), h.stays, fun k g m P Q M => funext (h.beside k g m P Q M), h.names,
      fun k g P M o e => (run k g P M).howOften_never o (h.noRun k g P M o e), fun k g P M => (run k g P M).every_answer_has_a_how_often.2.2.1⟩
  exact (the_chance_is_the_share_of_runs eps heps T hT _).1 c

include heps hT in
theorem possible :
    ∃ run, Other eps heps T hT run ∧
      ∀ k g P M o, (run k g P M).howOften o = changeLaw (M.of eps (T g) P) o := by
  obtain ⟨base,hb⟩ := every_trial_can_be_run_by_marks eps heps T hT
  have ex (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) :
      ∃ m : Marks k, (∀ o, m.howOften o = changeLaw (M.of eps (T g) P) o) ∧
        ∀ o, M.S o = [] → ∀ t, m.comes t ≠ o := by
    by_cases h : ∀ i, M.of eps (T g) P i ≠ 0
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero (by
        intro e
        subst k
        have z := M.all (alone P)
        simp at z)
      refine ⟨loop k hk id, fun o => ?_, fun o em => ?_⟩
      · have one : (Finset.univ.filter fun x : Fin k => id x = o) = {o} := by ext u; simp
        rw [loop_howOften,one,changeLaw,if_pos h]; simp
      · exfalso
        apply h o
        rw [of_vec eps heps (T g) (hT g), em]
        simp [does,runNum]
    · exact ⟨base k g P M,fun o => by rw [forced eps heps T hT base hb,changeLaw,if_neg h],
        hb.noRun k g P M⟩
  choose run hr using ex
  have e := fun k g P M => (hr k g P M).1
  have w := the_shares_are_chances_of_records eps heps T hT
  refine ⟨run,⟨?_,?_,?_,fun k g P M => (hr k g P M).2⟩,e⟩
  · intro k g P Q M N f o
    rw [e,e,w.whole k g P Q M N f]
  · intro k g m P Q M o
    rw [e,e,w.beside k g m P Q M]
  · intro k g P M s o
    have eq : (∀ i, M.of eps (T g) P (s i) ≠ 0) ↔ ∀ i, M.of eps (T g) P i ≠ 0 :=
      by constructor
         · intro h i; obtain ⟨l,rfl⟩ := s.surjective i; exact h l
         · exact fun h i => h (s i)
    simp only [e,changeLaw,w.names k g P M s,eq]

include heps hT in
theorem witness (P : Prep 2) : ∃ M : Full eps (T 2) 3,
    (∀ i, M.of eps (T 2) P i ≠ 0) ∧ M.of eps (T 2) P 2 = 1/9 := by
  have a (F : Kept 2) :
      share eps (T 2) 1 3 [reference 2 1] F.1 = 1/9 := by
    have mul : backOf 1 3 [reference 2 1] = ((1/9 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      norm_num [backOf, reference_num]
    rw [(the_share_is_a_trace eps heps (T 2) (hT 2) _ _ le_rfl (by decide) _ F).1, mul,
      mul_smul_comm, mul_one, trace_smul, rho_trace F, smul_eq_mul, mul_one, Complex.ofReal_re]
  have b (F : Kept 2) :
      share eps (T 2) 1 3 [reference 2 2] F.1 = 4/9 := by
    have mul : backOf 1 3 [reference 2 2] = ((4/9 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      norm_num [backOf, reference_num, smul_mul_smul_comm, smul_smul]
      ext i j
      simp [Matrix.smul_apply,smul_eq_mul,Complex.real_smul,Matrix.one_apply]
      split <;> norm_num
    rw [(the_share_is_a_trace eps heps (T 2) (hT 2) _ _ le_rfl (by decide) _ F).1, mul,
      mul_smul_comm, mul_one, trace_smul, rho_trace F, smul_eq_mul, mul_one, Complex.ofReal_re]
  let S : Fin 3 → Branch 2 := ![reference 2 2,reference 2 2,reference 2 1]
  have tot : ∀ F : Kept 2, ∑ i, share eps (T 2) 1 3 [S i] F.1 = 1 := by
    intro F
    norm_num [Fin.sum_univ_succ,S,a F,b F]
  refine ⟨⟨3,S,by decide,tot⟩,?_,a (alone P)⟩
  intro i
  fin_cases i <;> norm_num [Full.of,S,a (alone P),b (alone P)]

include heps hT in
theorem independent : ∃ run, Other eps heps T hT run ∧ ¬ RunByMarks eps heps T hT run := by
  obtain ⟨run,other,e⟩ := possible eps heps T hT
  refine ⟨run,other,fun h => ?_⟩
  let P := ones 2 (by decide)
  obtain ⟨M,pos,z⟩ := witness eps heps T hT P
  have a := e 3 2 P M 2
  rw [forced eps heps T hT run h,changeLaw,if_pos pos,z] at a
  norm_num at a

/-- If the earlier answer is literally the projection of the later
answer on each counted launch, the marginal identity follows. -/
theorem aligned (m : Marks k) (b : Marks (k*j))
    (h : ∀ t, (finProdFinEquiv.symm (b.comes t) : Fin k × Fin j).1 = m.comes t)
    (o : Fin k) :
    m.howOften o = ∑ x : Fin j, b.howOften (finProdFinEquiv (o,x)) := by
  have eq (N : ℕ) : comings m.comes o N =
      ∑ x : Fin j, comings b.comes (finProdFinEquiv (o,x)) N := by
    induction N with
    | zero => simp [comings]
    | succ N ih =>
      simp only [comings_succ, Finset.sum_add_distrib, ih]
      congr 1
      have ee (x : Fin j) : b.comes N = finProdFinEquiv (o,x) ↔
          m.comes N = o ∧ (finProdFinEquiv.symm (b.comes N) : Fin k × Fin j).2 = x := by
        rw [← Equiv.symm_apply_eq,Prod.ext_iff,h]
      by_cases hv : m.comes N = o <;> simp [ee,hv]
  have q := tendsto_finsetSum Finset.univ (fun (x : Fin j) _ =>
    b.every_answer_has_a_how_often.1 (finProdFinEquiv (o,x)))
  have left := m.every_answer_has_a_how_often.1 o
  simp only [eq,Nat.cast_sum,Finset.sum_div] at left
  exact tendsto_nhds_unique left q

end APFAuditor.X294
