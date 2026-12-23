/-
name: APFAuditor_marks_that_meet_all_the_conditions_can_show_any_answer_first_to_which_a_run_leads_even_one_of_share_nought_and_not_once_they_come_round
title: Marks that meet all the conditions can show any answer first to which a run leads, even one of share nought, and not once they come round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 294, controls on the rule of Sib 664 and on row 4404, Closet fd794310d, auditor/294/check294, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. firstOnly: one more mark, clear at the start and drawn from then on, can change the first answer alone. How often is unchanged.
 2. allowedFirst: so marks that meet `RunByMarks` can be had with any answer first to which some run leads.
 3. startup, exampleZero: so the first answer can be one of share nought.
 4. after: once the marks have come round, an answer whose how often is nought does not come.
note: A limit on what how often tells: it says nothing of the first answer. No physical trial is offered in which an answer of share nought comes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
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

/-- One additional mark, initially clear and then always on, can alter just
the very first decoded answer. This is a control on the proposed type. -/
theorem firstOnly (m : Marks k) (i : Fin k) :
    ∃ b : Marks k, (∀ o, b.howOften o = m.howOften o) ∧
      b.comes 0 = i ∧ ∀ t : ℕ, 0 < t → b.comes t = m.comes t := by
  let := m.fin
  let := m.dec
  let b : Marks k := ⟨Option m.ι, inferInstance, inferInstance,
    fun x => match x with | none => [] | some j => (m.reads j).map some,
    fun x => match x with | none => false | some j => m.start j,
    fun s => if s none then m.answer (fun j => s (some j)) else i⟩
  have next (m : Marks k) (t : ℕ) : m.drawnAt (t+1) = m.next (m.drawnAt t) := Function.iterate_succ_apply' _ _ _
  have val (t : ℕ) : (fun j => b.drawnAt t (some j)) = m.drawnAt t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [next]
      rw [← ih]
      funext j
      change (!((m.reads j).map some).any (b.drawnAt t)) = _
      rw [List.any_map]
      rfl
  have same (t : ℕ) (ht : 0 < t) : b.comes t = m.comes t := by
    have on : b.drawnAt t none = true := by
      cases t with
      | zero => omega
      | succ t => rw [next]; rfl
    change (if b.drawnAt t none then m.answer (fun j => b.drawnAt t (some j)) else i) = _
    rw [on, if_pos rfl, val]
    rfl
  refine ⟨b, ?_, rfl, same⟩
  obtain ⟨a,p,hp,h⟩ := m.come_round
  have per (t : ℕ) (ht : a + 1 ≤ t) : m.comes (t+p) = m.comes t :=
    congrArg m.answer (h t (by omega))
  have per' (t : ℕ) (ht : a + 1 ≤ t) : b.comes (t+p) = b.comes t := by
    rw [same _ (by omega), same _ (by omega), per t ht]
  intro o
  rw [b.howOften_eq _ _ hp per',m.howOften_eq _ _ hp per]
  have add (q : ℕ) : comings b.comes o (a+1+q) + comings m.comes o (a+1) =
      comings m.comes o (a+1+q) + comings b.comes o (a+1) := by
    induction q with
    | zero => exact Nat.add_comm _ _
    | succ q iq =>
      rw [← Nat.add_assoc, comings_succ, comings_succ m.comes o (a+1+q), same _ (by omega)]
      omega
  have := add p
  rw [show comings b.comes o (a+1+p) - comings b.comes o (a+1) =
    comings m.comes o (a+1+p) - comings m.comes o (a+1) by omega]

include heps hT in
theorem allowedFirst (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k)
    (h : RunByMarks eps heps T hT run)
    (pick : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k)
    (ok : ∀ k g P (M : Full eps (T g) k), M.S (pick k g P M) ≠ []) :
    ∃ alt, RunByMarks eps heps T hT alt ∧
      ∀ k g P M, (alt k g P M).comes 0 = pick k g P M := by
  choose alt e using fun k g P M => firstOnly (run k g P M) (pick k g P M)
  have eq := fun k g P M => (e k g P M).1
  refine ⟨alt, ⟨?_, ?_, ?_, ?_, ?_⟩, fun k g P M => (e k g P M).2.1⟩
  · intro k g P Q M N t o
    rw [eq,eq,h.whole k g P Q M N t o]
  · intro k j g P M R o
    simp only [eq]
    exact h.stays k j g P M R o
  · intro k g m P Q M o
    rw [eq,eq,h.beside k g m P Q M o]
  · intro k g P M s o
    rw [eq,eq,h.names k g P M s o]
  · intro k g P M o empty t
    cases t with
    | zero =>
      rw [(e k g P M).2.1]
      exact fun hv => ok k g P M (hv.symm ▸ empty)
    | succ t =>
      rw [(e k g P M).2.2 _ (by omega)]
      exact h.noRun k g P M o empty _

include heps hT in
theorem startup :
    ∃ run, RunByMarks eps heps T hT run ∧
      ∀ k g P (M : Full eps (T g) k),
      (∃ i, M.S i ≠ [] ∧ M.of eps (T g) P i = 0) →
      M.of eps (T g) P ((run k g P M).comes 0) = 0 := by
  classical
  obtain ⟨run,h⟩ := every_trial_can_be_run_by_marks eps heps T hT
  have ex (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) :
      ∃ i, M.S i ≠ [] ∧ ((∃ j, M.S j ≠ [] ∧ M.of eps (T g) P j = 0) →
        M.of eps (T g) P i = 0) := by
    by_cases q : ∃ j, M.S j ≠ [] ∧ M.of eps (T g) P j = 0
    · obtain ⟨j,u,v⟩ := q
      exact ⟨j,u,fun _ => v⟩
    · exact ⟨(run k g P M).comes 0,fun em => h.noRun k g P M _ em 0 rfl,fun p => (q p).elim⟩
  choose pick hp using ex
  obtain ⟨alt,ha,e⟩ := allowedFirst eps heps T hT run h pick fun k g P M => (hp k g P M).1
  refine ⟨alt,ha,fun k g P M exi => ?_⟩
  rw [e]
  exact (hp k g P M).2 exi

include heps hT in
theorem exampleZero : ∃ run, RunByMarks eps heps T hT run ∧
    ∃ M : Full eps (T 2) 2, ∃ P : Prep 2,
      let i := (run 2 2 P M).comes 0
      M.S i ≠ [] ∧ M.of eps (T 2) P i = 0 := by
  obtain ⟨r,hr,q⟩ := startup eps heps T hT
  obtain ⟨w,hw⟩ := the_turn_right_round_is_a_run (n := 2)
  let S : Fin 2 → Branch 2 := ![[[]],[[],w]]
  have e : ract ([] : List (RMove 2)) = 1 := rfl
  have all : ∀ F : Kept 2, ∑ i, share eps (T 2) 1 1 [S i] F.1 = 1 := by
    rw [all_iff eps heps (T 2) (hT 2) 1 le_rfl S]
    simp [Fin.sum_univ_two,S,does,runNum,hw,e]
  let M : Full eps (T 2) 2 := ⟨1,S,le_rfl,all⟩
  let P := ones 2 (by decide)
  refine ⟨r,hr,M,P,fun h0 => hr.noRun 2 2 P M _ h0 0 rfl,q 2 2 P M ⟨1,by simp [M,S],?_⟩⟩
  rw [of_vec eps heps (T 2) (hT 2)]
  simp [M,S,does,runNum,hw,e]

/-- Zero limits do exclude answers on the periodic tail. In particular a
cycle starting at the first sample has no transient exception. -/
theorem after (m : Marks k) (o : Fin k) (hz : m.howOften o = 0)
    (a p : ℕ) (hp : 1 ≤ p) (h : ∀ t, a ≤ t → m.comes (t + p) = m.comes t)
    (t : ℕ) (ht : a ≤ t) : m.comes t ≠ o := by
  intro ho
  rw [m.howOften_eq t p hp (fun u hu => h u (by omega))] at hz
  have mono : comings m.comes o (t+1) ≤ comings m.comes o (t+p) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
  rw [comings_succ,if_pos ho] at mono
  have pos : 0 < comings m.comes o (t+p) - comings m.comes o t := by omega
  exact (ne_of_gt (by positivity : (0:ℝ) < ((comings m.comes o (t+p) - comings m.comes o t : ℕ) : ℝ)/p)) hz

end APFAuditor.X294
