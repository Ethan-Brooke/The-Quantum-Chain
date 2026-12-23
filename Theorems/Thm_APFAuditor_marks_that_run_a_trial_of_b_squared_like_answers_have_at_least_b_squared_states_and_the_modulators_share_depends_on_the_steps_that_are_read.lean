/-
name: APFAuditor_marks_that_run_a_trial_of_b_squared_like_answers_have_at_least_b_squared_states_and_the_modulators_share_depends_on_the_steps_that_are_read
title: Marks that run a trial of b squared like answers have at least b squared states, and the modulator's share depends on the steps that are read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 294, controls on the rule of Sib 664 and on row 4404, Closet fd794310d, auditor/294/check294, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. stateBound: marks by which k answers each come some of the time have k states or more.
 2. many: on two rings there is an asking with b squared answers, each of share one over b squared.
 3. budget: so if trials are run by marks, that asking takes marks with b squared states or more.
 4. clocks: on the modulator knocked by a loop of five crosses, one answer comes 9 times in 20 over all steps, and 2 times in 4 at the settled moments.
note: 1 to 3 are bounds on the marks that are offered to run a trial. How many such answers a given drawing holds is not said. Set in the tree without its raised step limit, which the
 proof does not need. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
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

theorem stateBound (m : Marks k) (live : ∀ o, m.howOften o ≠ 0) :
    let _ := m.fin
    k ≤ 2 ^ Fintype.card m.ι := by
  let _ := m.fin
  let _ := m.dec
  have onto : Function.Surjective m.answer := by
    intro o
    by_contra hn
    apply live o
    exact m.howOften_never o (fun t e => hn ⟨m.drawnAt t,e⟩)
  have u := Fintype.card_le_of_surjective m.answer onto
  simpa [Fintype.card_fun] using u

include heps hT in
theorem many (b : ℕ) (hb : 1 ≤ b) :
    ∃ M : Full eps (T 2) (b*b), ∀ F : Kept 2, ∀ i,
      share eps (T 2) 1 M.L [M.S i] F.1 = (1:ℝ) / (b:ℝ)^2 := by
  have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have a (F : Kept 2) :
      share eps (T 2) 1 b [reference 2 1] F.1 = (1:ℝ) / (b:ℝ)^2 := by
    have mul : backOf 1 b [reference 2 1] =
        ((1/(b:ℝ)^2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [backOf,reference_num]
    rw [(the_share_is_a_trace eps heps (T 2) (hT 2) _ _ le_rfl hb _ F).1, mul,
      mul_smul_comm, mul_one, trace_smul, rho_trace F, smul_eq_mul, mul_one, Complex.ofReal_re]
  refine ⟨⟨b,fun _ => reference 2 1,hb,?_⟩,fun F _ => a F⟩
  intro F
  simp only [a F,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  field_simp

include heps hT in
theorem budget (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k)
    (h : RunByMarks eps heps T hT run) (b : ℕ) (hb : 1 ≤ b) (P : Prep 2) :
    ∃ M : Full eps (T 2) (b*b),
      let m := run (b*b) 2 P M
      let _ := m.fin
      b*b ≤ 2 ^ Fintype.card m.ι := by
  obtain ⟨M,a⟩ := many eps heps T hT b hb
  refine ⟨M,stateBound _ (fun o => ?_)⟩
  have left := (run (b*b) 2 P M).every_answer_has_a_how_often.1 o
  have right := how_often_is_the_share eps heps T hT run h (b*b) 2 P M o
  rw [tendsto_nhds_unique left right,
      ← (the_share_is_a_trace eps heps (T 2) (hT 2) 1 M.L le_rfl M.hL _ (alone P)).1,
      a]
  positivity

theorem clocks : theModulator.howOften 1 = 9/20 ∧
    comings (fun q => theModulator.comes (5*q)) 1 4 = 2 := by
  let bit := fun t : ℕ => theModulator.answer (round20 ⟨t % 20, Nat.mod_lt _ (by decide)⟩)
  have f : theModulator.comes = bit := funext fun t =>
    congrArg theModulator.answer (drawn_on_the_round t)
  have period : ∀ t : ℕ, 0 ≤ t → theModulator.comes (t+20) = theModulator.comes t := by
    intro t _
    simp [f,bit]
  have at20 : comings bit 1 20 = 9 := by decide +kernel
  rw [theModulator.howOften_eq 0 20 (by decide) period,f]
  constructor
  · norm_num [at20,show comings bit 1 0 = 0 from rfl]
  · decide +kernel

end APFAuditor.X294
