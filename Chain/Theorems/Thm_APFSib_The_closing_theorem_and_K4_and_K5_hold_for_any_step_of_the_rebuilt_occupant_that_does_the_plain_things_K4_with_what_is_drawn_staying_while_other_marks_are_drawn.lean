/-
name: APFSib_The_closing_theorem_and_K4_and_K5_hold_for_any_step_of_the_rebuilt_occupant_that_does_the_plain_things_K4_with_what_is_drawn_staying_while_other_marks_are_drawn
title: The closing theorem and K4 and K5 hold for any step of the rebuilt occupant that does the plain things, K4 with what is drawn staying while other marks are drawn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the kept record tested (Closet sib/Research/The_kept_record_tested_2026-12-23), 23 December 2026, 19:20. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 what_is_kept_is_what_was_drawn, the_closing_theorem_for_any_step, K5_for_any_step, K4_for_any_step.
note: The proofs go through the step of the tree. The sentence on a kept record stays in the count (BASIS 74). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_On_the_rebuilt_occupant_a_completed_test_runs_by_any_step_that_does_the_plain_things_exactly_where_it_runs_on_the_tree_whatever_a_hold_does_once_a_record_is_kept
import Definitions.Def_APFSib_AnyStepOnTheRebuiltOccupantThatDoesThePlainThings
import Theorems.Thm_APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Theorems.Thm_APFSib_K4_on_the_rebuilt_occupant_its_four_clauses_together_for_two_members_of_one_context_of_held_rings_read_against_ring_0

set_option autoImplicit false

namespace APFSib.AnyStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

/-- For K4 alone: if what is drawn is kept beside what was drawn before it, then after a completed test the records are just those drawn. -/
theorem what_is_kept_is_what_was_drawn {M : Made} (s : Steps M)
    (among : ∀ {g} (o : Rd g) (x y : StM M g), s.R g g (Fr.draw o) x y → y.2 = insert o x.2) {n : ℕ} (l : List (Hold n)) (S : Finset (Rd n))
    (x : StM M n) (hx : x.2 = ∅) (h : ∃ y, Executes s.R (testWord l S) x y) : ∃ y, Executes s.R (testWord l S) x y ∧ y.2 = S := by
  classical
  have key : ∀ (L : List (Rd n)) (x y : StM M n), Executes s.R (drawAll L) x y → y.2 = L.toFinset ∪ x.2 := by
    intro L
    induction L with
    | nil => intro x y h; cases h; simp
    | cons o L ih =>
      rintro x y ⟨z, r, t⟩
      rw [ih z y t, among o x z r]
      ext a; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, List.mem_cons]; tauto
  obtain ⟨y, hy⟩ := h
  refine ⟨y, hy, ?_⟩
  have := key _ _ _ ((after_holds s l _ x y hx).1 hy)
  simpa using this

end APFSib.AnyStep

namespace APFSib.AnyStep

section

open APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker TensorProduct

variable {m n k : ℕ}

theorem the_closing_theorem_for_any_step (M : Made) (e : NNReal) (he : (0 : ℝ) < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (s : Steps M) :
    -- every run that the fragment's bills count is there, allowed from the reading it starts at, and pays its own whole bill
    (∀ (n : ℕ) (p o : Outs n) (w : List (RMove n)), let l := holdsOf w ++ T n o; let D := marked (doneTo l p)
      (∃ x : StM M n, x.2 = ∅ ∧ readAgainst (M.outs n x.1) = p) ∧ ∀ x : StM M n, x.2 = ∅ → readAgainst (M.outs n x.1) = p →
        CtOf s e C n x ⟨n, testWord l D⟩ ∧ calibration e n (resource n ⟨n, testWord l D⟩) = e * D.card) ∧
    -- the readout algebra: the closed runs' formal sums, two of them one when no context tells them apart, are the complex matrices
    (∀ n : ℕ, Function.Surjective (mat n) ∧ ∀ X, mat n X = 0 ↔ X ∈ nullCont (e : ℝ) (T n)) ∧
    -- items (i) to (iv) on it: questions are positive contractions, states densities, questions asked together sum to the unit,
    -- and the share of whole bills is the trace rule
    (∀ n : ℕ, APFTarget.ComplexSoundTarget (fragment (n := n) (e : ℝ) he (T n) (hT n)) (Matrix (Fin n) (Fin n) ℂ)) ∧
    -- item (v): two members of one context compose by the whole tensor product, and on a state of each the shares multiply
    (∀ m n : ℕ, (∃ R : APFTarget.CompositeRep (together (e : ℝ) he T hT m n), APFTarget.KTensor R) ∧
      ∀ (q : Question (n := m) (e : ℝ) (T m)) (q' : Question (n := n) (e : ℝ) (T n)) (F : Kept m) (G : Kept n),
        share (e : ℝ) (T (m * n)) (q.N * q'.N) (q.L * q'.L) (eventOfBoth q.E q'.E) (pairsKept F.1 G.1) =
          share (e : ℝ) (T m) q.N q.L q.E F.1 * share (e : ℝ) (T n) q'.N q'.L q'.E G.1) ∧
    -- item (vi): every question's event is completely positive and makes no trace grow, and every change is a channel; and, as
    -- the author ruled the far end, every positive contraction, density and finite measurement, and every unitary turn, is
    -- approached as near as asked
    (∀ n : ℕ, (∀ q : Question (n := n) (e : ℝ) (T n), CompletelyPositive (actOf q.N q.L q.E) ∧
        ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf q.N q.L q.E Z).trace.re ≤ Z.trace.re) ∧
      APFTarget.ProcessRep (sound (n := n) (e : ℝ) he (T n) (hT n)) (changes (e : ℝ) he (T n) (hT n)) ∧
      APFTarget.StrongTargetAsRuled (fragment (n := n) (e : ℝ) he (T n) (hT n)) (changes (e : ℝ) he (T n) (hT n))) ∧
    -- and every channel is approached by changes, on every state at once
    (∀ (n r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ ε : ℝ, 0 < ε → ∃ p : Change (n := n) (e : ℝ) (T n),
      ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε) := by
  obtain ⟨h1, rest⟩ := the_closing_theorem M e he C hC T hT
  exact ⟨fun n p o w => ⟨(h1 n p o w).1, fun x hx hp => ⟨(and_can_follow_where_it_did s e C _ _ x hx).2 ((h1 n p o w).2 x hx hp).1, ((h1 n p o w).2 x hx hp).2⟩⟩, rest⟩

end

end APFSib.AnyStep

namespace APFSib.AnyStep

section

open APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K3OnTheOccupant

open scoped TensorProduct ComplexOrder Kronecker

variable {m n k : ℕ}

theorem K5_for_any_step (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (hn : 2 ≤ n)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (stp : Steps M) :
    -- the reference: a member of any size `k`, the same size among them, held beside this one in a context of the occupant's own
    -- rings, made from the seat by a run of its own, its steps and this member's going in either order
    (∀ k : ℕ, (∀ (a : Outs k) (b : Outs n), (∃ x : StM M (k * n), x.2 = ∅ ∧ readAgainst (M.outs (k * n) x.1) = across a b) ∧
        ∃ (v : List (RMove k)) (v' : List (RMove n)),
          doneTo (holdsOf (firstRun n v)) (doneTo (holdsOf (secondRun k v')) (fun _ => true)) = across a b) ∧
      ∀ (h : Hold k) (h' : Hold n) (q : Outs (k * n)), (firsts n h).act ((seconds k h').act q) = (seconds k h').act ((firsts n h).act q)) ∧
    -- 29. the same-type corner is the whole tensor product, and tells maps apart, every joint readout being one map's; and one
    -- joint preparation of the context decides, for any map of the member, whether it is positive with every reference
    ((∃ F : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin (n * n)) (Fin (n * n)) ℂ,
        ∀ X Y, F (X ⊗ₜ Y) = inFirst n X * inSecond n Y) ∧ Function.Injective (choi (n := n)) ∧ Function.Surjective (choi (n := n)) ∧
      ∃ D : Prep (n * n), ∀ Φ : Maps n, (withReference n Φ (density D)).PosSemidef ↔ CompletelyPositive Φ) ∧
    -- 30. local identity extension: the event's own runs, done on the member at every ring of the reference, have the member's
    -- map extended by leaving the reference as it is, and that extension is the only one; if the event returns exactly what was
    -- there, every question of the reference reads as before
    (∀ k : ℕ, actOf N L (besideReference k E) = withReference k (actOf N L E) ∧
      (∀ X Y, withReference k (actOf N L E) (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (actOf N L E Y)) ∧
      (∀ Ψ : Maps (k * n), (∀ X Y, Ψ (inFirst n X * inSecond k Y) = inFirst n X * inSecond k (actOf N L E Y)) →
        Ψ = withReference k (actOf N L E)) ∧
      (backOf N L E = 1 → ∀ Z X, (withReference k (actOf N L E) Z * inFirst n X).trace = (Z * inFirst n X).trace)) ∧
    -- and those runs are allowed runs of the context, whatever it holds, closed by any test, at the test's own bill
    (∀ (k : ℕ) (q : Outs (k * n)), ∀ S ∈ E, ∀ s ∈ S, ∀ t : List (Hold (k * n)), ∀ x : StM M (k * n), x.2 = ∅ →
      readAgainst (M.outs (k * n) x.1) = q → let l := holdsOf (secondRun k s) ++ t; let D := marked (doneTo l q)
        CtOf stp e C (k * n) x ⟨k * n, testWord l D⟩ ∧ calibration e (k * n) (resource (k * n) ⟨k * n, testWord l D⟩) = e * D.card) ∧
    -- 31. joint positivity: every positive joint readout stays positive, with every reference; the map is a sum of conjugations
    ((∀ (k : ℕ) (Z : Matrix (Fin (k * n)) (Fin (k * n)) ℂ), Z.PosSemidef → (withReference k (actOf N L E) Z).PosSemidef) ∧
      IsSumOfConjugations (actOf N L E)) ∧
    -- 32. normalization: what the event returns, in whole bills, is the trace of what it makes of the state; it is never more than
    -- was there exactly when the trace never grows, and always just what was there exactly when every trace is kept; and beside a
    -- reference the account is the same
    ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = (actOf N L E (density P)).trace.re) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 ≤ 1) →
        (∀ Z : Matrix (Fin n) (Fin n) ℂ, Z.PosSemidef → (actOf N L E Z).trace.re ≤ Z.trace.re) ∧
        ∀ (k : ℕ) (P : Prep (k * n)), returnedBy (e : ℝ) (T (k * n)) N L (besideReference k E) P.1 ≤ 1) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = 1) ↔ ∀ Z, (actOf N L E Z).trace = Z.trace) ∧
      ((∀ P : Prep n, returnedBy (e : ℝ) (T n) N L E P.1 = 1) →
        ∀ (k : ℕ) (P : Prep (k * n)), returnedBy (e : ℝ) (T (k * n)) N L (besideReference k E) P.1 = 1)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := K5_on_the_rebuilt_occupant M e he C hC hn T hT N L hN hL E
  exact ⟨h1, h2, h3, fun k q S hS s' hs' t x hx hq => ⟨(and_can_follow_where_it_did stp e C _ _ x hx).2 (h4 k q S hS s' hs' t x hx hq).1,
    (h4 k q S hS s' hs' t x hx hq).2⟩, h5⟩

end

end APFSib.AnyStep

namespace APFSib.AnyStep

section

open APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K3OnTheOccupant

variable {m n k : ℕ}

theorem K4_for_any_step (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o) (T₂ : Outs n → List (Hold n))
    (h₂ : ∀ o, Tests (T₂ o) o) (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o) (s : Steps M)
    (among : ∀ {g} (o : Rd g) (x y : StM M g), s.R g g (Fr.draw o) x y → y.2 = insert o x.2) :
    -- the embeddings are of runs: a member's run, done on the context, has the embedded matrix; and they pass to the merged
    -- classes, so that what is null for a member is null in the context and nothing else is
    ((∀ w : List (RMove m), ract (firstRun n w) = inFirst n (ract w)) ∧ (∀ w : List (RMove n), ract (secondRun m w) = inSecond m (ract w)) ∧
      (∀ X : Formal m, X ∈ nullCont (e : ℝ) T₁ ↔ liftFirst n X ∈ nullCont (e : ℝ) T) ∧
      ∀ X : Formal n, X ∈ nullCont (e : ℝ) T₂ ↔ liftSecond m X ∈ nullCont (e : ℝ) T) ∧
    -- they are one to one, and keep walking back
    (Function.Injective (inFirst (m := m) n) ∧ Function.Injective (inSecond (n := n) m) ∧
      (∀ X : Matrix (Fin m) (Fin m) ℂ, inFirst n Xᴴ = (inFirst n X)ᴴ) ∧ ∀ Y : Matrix (Fin n) (Fin n) ℂ, inSecond m Yᴴ = (inSecond m Y)ᴴ) ∧
    -- 25. commuting: the readouts, and the steps themselves on everything the context holds
    ((∀ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ), Commute (inFirst n X) (inSecond m Y)) ∧
      ∀ (h : Hold m) (h' : Hold n) (q : Outs (m * n)), (firsts n h).act ((seconds m h').act q) = (seconds m h').act ((firsts n h).act q)) ∧
    -- 26. unital: doing nothing to a member is doing nothing
    (inFirst (m := m) n 1 = 1 ∧ inSecond (n := n) m 1 = 1 ∧ firstRun (m := m) n [] = [] ∧ secondRun (n := n) m [] = []) ∧
    -- 27. orientation-synchronized: one knock of all of either member's rings is one knock of all the context's rings
    ((inFirst n (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) = Complex.I • 1 ∧ inSecond m (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.I • 1) ∧
      firsts n (everyRing m) = everyRing (m * n) ∧ seconds m (everyRing n) = everyRing (m * n)) ∧
    -- 28. generating: as a real algebra, and by actual families of runs, each a run of one member and a run of the other
    (Algebra.adjoin ℝ (Set.range (inFirst (m := m) n) ∪ Set.range (inSecond (n := n) m)) = ⊤ ∧
      ∀ Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt, ∃ S : List (List (RMove (m * n))),
        (∀ s ∈ S, ∃ w w', s = firstRun n w ++ secondRun m w') ∧ runNum S = (4 : ℤ) • Z.map GaussianInt.toComplex) ∧
    -- the runs are allowed, in either order, with the same records and the same bill
    (∀ (a : Outs m) (b : Outs n) (w : List (RMove m)) (w' : List (RMove n)) (t : List (Hold (m * n))),
      let l := holdsOf (firstRun n w) ++ (holdsOf (secondRun m w') ++ t)
      let l' := holdsOf (secondRun m w') ++ (holdsOf (firstRun n w) ++ t)
      let S := marked (doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)))
      ∃ x : StM M (m * n), x.2 = ∅ ∧ readAgainst (M.outs (m * n) x.1) = across a b ∧
        (∃ y : StM M (m * n), Executes s.R (testWord l S) x y ∧ y.2 = S) ∧ CtOf s e C (m * n) x ⟨m * n, testWord l S⟩ ∧
        (∃ y : StM M (m * n), Executes s.R (testWord l' S) x y ∧ y.2 = S) ∧ CtOf s e C (m * n) x ⟨m * n, testWord l' S⟩ ∧
        resource (m * n) ⟨m * n, testWord l S⟩ = resource (m * n) ⟨m * n, testWord l' S⟩ ∧
        calibration e (m * n) (resource (m * n) ⟨m * n, testWord l S⟩) = e * S.card) ∧
    -- a member's question, asked of a pair, is answered as if it were alone
    ((∀ (L : ℕ) (F : List (Outs m)) (G : List (Outs n)), famNum G ≠ 0 → ∀ S : List (List (RMove m)),
        shareAt (e : ℝ) T L (pairs F G) (S.map (firstRun n)) = shareAt (e : ℝ) T₁ L F S) ∧
      ∀ (L : ℕ) (F : List (Outs m)) (G : List (Outs n)), famNum F ≠ 0 → ∀ S : List (List (RMove n)),
        shareAt (e : ℝ) T L (pairs F G) (S.map (secondRun m)) = shareAt (e : ℝ) T₂ L G S) ∧
    -- and nothing done to the other member changes any answer, on whatever the context holds
    ((∀ (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove m))) (w' : List (RMove n)),
        shareAt (e : ℝ) T L (Q.map (doneTo (holdsOf (secondRun m w')))) (S.map (firstRun n)) = shareAt (e : ℝ) T L Q (S.map (firstRun n))) ∧
      ∀ (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove n))) (w : List (RMove m)),
        shareAt (e : ℝ) T L (Q.map (doneTo (holdsOf (firstRun n w)))) (S.map (secondRun m)) = shareAt (e : ℝ) T L Q (S.map (secondRun m))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, rest⟩ := K4_on_the_rebuilt_occupant M e he C hC hm hn T₁ h₁ T₂ h₂ T hT
  refine ⟨h1, h2, h3, h4, h5, h6, fun a b w w' t => ?_, rest⟩
  obtain ⟨x, hx, hr, -, c1, -, c2, r1, r2⟩ := h7 a b w w' t
  have d1 := (and_can_follow_where_it_did s e C _ _ x hx).2 c1
  have d2 := (and_can_follow_where_it_did s e C _ _ x hx).2 c2
  exact ⟨x, hx, hr, what_is_kept_is_what_was_drawn s among _ _ x hx d1.1, d1, what_is_kept_is_what_was_drawn s among _ _ x hx d2.1, d2, r1, r2⟩

end

end APFSib.AnyStep
