/-
name: APFAuditor_K1_as_Paper_5_asks_it_on_the_original_records_of_any_occupant_of_B06_from_its_sentences_1_to_4_7_and_9_and_a_test_for_a_proposed_merge
title: K1 as Paper 5 asks it on the original records of any occupant of B06, from its sentences 1 to 4, 7 and 9, and a test for a proposed merge
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 278, Closet auditor/278-db1621ef, 22 December 2026, on MSG builder 612; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For any occupant that B06 speaks of, any whole protocol that draws its family, and any list of its own distinctions: the completed score on all
    the records the protocol keeps meets K1 as Paper 5 asks it. The bill is epsilon times the number of records kept, and is inside the capacity.
 2. Where every full reading is met, a proposed merge reads as the sum of two classes to every completed test just when its number is their sum.
 3. No one full reading is the sum of two.
 4. On lists of classes there is a score that adds in each role, agrees on single members, and meets K1.
note: The Auditor: statement 4 does not identify a physical family operation with putting lists together, and statement 1 does not settle a calibration or a full rank. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AScoreOfListsOfClassesThatAddsInEachRole
import Theorems.Thm_APFAuditor_the_completed_score_on_any_kept_records_at_one_positive_cost_meets_K1_as_Paper_5_asks_it_with_nothing_asked_of_holds_or_of_which_readings_are_met

set_option autoImplicit false

namespace APFAuditor.Paid278

open APFBuilder.K1Closed

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFAuditor.Home275

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

theorem onOriginal
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) → Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop) (epsilon : Context → ℝ)
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p)
    [DecidableEq (Task (Cont step resource calibration C o.1) (D o.1))] (n : ℕ)
    (out : Fin n × Bool → Task (Cont step resource calibration C o.1) (D o.1)) (s : Fin n × Bool → Bool)
    (members : ∀ i, out i ∈ o.2.carried) :
    Sentences1To4 step resource calibration C D protocols J actualJoint o p ∧
    Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p ∧
    (∀ i, (out i).1 o.2.carrier = true) ∧
    (∃ x y, Executes step p.val.2 x y) ∧
    let K := keptByFragments keptFrag o.1 p.val.2
    (calibration o.1 (resource o.1 p.val) : ℝ) = epsilon o.1 * K.card ∧
    epsilon o.1 * K.card ≤ (C o.1 : ℝ) ∧
    K1Holds (completedScore (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
      (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1)
      K (epsilon o.1)) := by
  obtain ⟨x, ⟨y, hy⟩, cap⟩ := h14.2.2.2.2
  have bill := (h7 o.1).2 p.val
  refine ⟨h14, h9, fun i => o.2.active _ (members i), ⟨x, y, hy⟩, bill, ?_, exact612 _ _ _ _ _ _ _ (h7 o.1).1⟩
  rw [← bill]
  exact_mod_cast cap

end Form

section Operation

variable {Q : Type*} {n : ℕ}

/-- A criterion for identifying a proposed physical merge. All completed tests must see the sum
if and only if the proposed output vector is the sum. No total merge is postulated. -/
theorem sumCriterion (read : Q → Outs n) (onto : Function.Surjective read)
    (F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ) (b : IsBilinear F) (nd : IsNondegenerate F)
    (x y z : Fin n → ℂ) :
    (∀ q, F (phases (read q)) z = F (phases (read q)) x + F (phases (read q)) y) ↔ z = x + y := by
  constructor
  · intro h
    let B := asMap F b
    have h0 : Submodule.span ℝ (Set.range (phases : Outs n → Fin n → ℂ)) ≤
        LinearMap.ker (B.flip (z - (x + y))) := by
      rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      obtain ⟨q, rfl⟩ := onto v
      change B (phases (read q)) (z - (x + y)) = 0
      rw [map_sub, map_add]
      exact sub_eq_zero.mpr (h q)
    exact sub_eq_zero.mp (nd.2 _ fun w => h0 (by rw [full_readings_span]; trivial))
  · rintro rfl q
    exact b.2.2.1 _ _ _

theorem notOnePhase (a b c d e f : Bool) : ph a b ≠ ph c d + ph e f := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first | (norm_num [ph] at h1; done) | norm_num [ph] at h2

/-- This rules out a single full class as the sum of two. Families may have non-unit readings. -/
theorem notOneClass (r : Fin n) (read : Q → Outs n) (onto : Function.Surjective read)
    (F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ) (b : IsBilinear F) (nd : IsNondegenerate F)
    (x y z : Q) :
    ¬ ∀ q, F (phases (read q)) (phases (read z)) =
      F (phases (read q)) (phases (read x)) + F (phases (read q)) (phases (read y)) := by
  intro h
  have e := (sumCriterion read onto F b nd _ _ _).mp h
  exact notOnePhase _ _ _ _ _ _ (congrFun e r)

section Families

variable {W : Type*} [Fintype W]

theorem families {eps : ℝ} (pos : 0 < eps) (v : Q → W → ℝ) :
    K1Holds (collection eps v) ∧
    (∀ e p, collection eps v [e] [p] = ∑ a, eps * (v e a * v p a)) ∧
    ∀ L M R, collection eps v (L ++ M) R = collection eps v L R + collection eps v M R ∧
      collection eps v R (L ++ M) = collection eps v R L + collection eps v R M := by
  refine ⟨paid (fun L : List Q => (L.map v).sum) pos, ?_, ?_⟩
  · intro e p
    simp [collection]
  · intro L M R
    simp [collection, add_mul, mul_add, Finset.sum_add_distrib]

end Families

end Operation

end APFAuditor.Paid278
