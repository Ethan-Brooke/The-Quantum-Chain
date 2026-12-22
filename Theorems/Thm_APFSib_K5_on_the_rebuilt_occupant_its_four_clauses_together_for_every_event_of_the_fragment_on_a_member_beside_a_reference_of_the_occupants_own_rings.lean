/-
name: APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
title: K5 on the rebuilt occupant: its four clauses together, for every event of the fragment on a member beside a reference of the occupant's own rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K5 on the rebuilt occupant, Closet 092e29669, 22 December 2026, on the author's word to him of 14:51, "Yes, let's close K5 next.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. K5_on_the_rebuilt_occupant: for every made occupant with capacity for each context's whole drawing, every member of n rings, n at least 2, and every event
    on it. The reference is a member of any size in the same context, made from the seat by a run of its own. The same-type corner is the whole tensor
    product, faithful and full (29). The event's own runs beside the reference are the one extension that leaves it as it is, and if the event returns just
    what was there every question of the reference reads as before (30). Those runs are allowed at each test's own bill. Every positive joint readout
    stays positive (31). What the event returns is the trace of what it makes, and the account beside a reference is the member's own (32).
 2. one_event_after_another; every_question_is_an_event_with_its_complement, for the questions of K2; every_loop_is_such_an_event, for the loops of K3.
 3. what_K5_takes_is_met: what it takes is met together.
note: Offered for the Auditor's test. Sib: if the reference must be a second occupant, this rests on P10 as an input, once. No premise on two occupants at one
 place is used. K5 is not marked discharged by this row. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFSib_OneEventAfterAnother
import Theorems.Thm_APFSib_every_event_made_of_merged_closed_runs_of_a_member_is_positive_beside_every_reference_and_what_it_returns_in_whole_bills_is_the_trace_of_what_it_makes
import Definitions.Def_APFSib_BranchesOfMergedRunsEventsOfBranchesKeptApartTheirMapsAndWhatTheyReturnInWholeBills

set_option autoImplicit false

namespace APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K3OnTheOccupant

open scoped TensorProduct ComplexOrder Kronecker

variable {k n : ℕ}

/-- **13. One event after another is an event,** and its map is the one map after the other. -/
theorem one_event_after_another (N L N' L' : ℕ) (E E' : Event n) :
    actOf (N' * N) (L' * L) (after E' E) = (actOf N' L' E') ∘ₗ (actOf N L E) := by
  have one : ∀ S' S : Branch n, runNum (through S' S [[]]) = runNum S' * runNum S := fun S' S => by
    rw [runNum_through]; simp [runNum, ract]
  have row : ∀ (S' : Branch n) (E : Event n) X, ((E.map fun S => through S' S [[]]).map fun S => runNum S * X * (runNum S)ᴴ).sum =
      runNum S' * (E.map fun S => runNum S * X * (runNum S)ᴴ).sum * (runNum S')ᴴ := by
    intro S' E X
    induction E with
    | nil => simp
    | cons S E ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, one, List.map_cons, List.sum_cons, mul_add, add_mul, conjTranspose_mul]
        simp only [mul_assoc]
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, actOf_apply N L, map_smul, actOf_apply, actOf_apply, smul_smul, ← Complex.ofReal_mul]
  have c : (1 / ((N : ℝ) * L ^ 2)) * (1 / ((N' : ℝ) * L' ^ 2)) = 1 / (((N' * N : ℕ) : ℝ) * ((L' * L : ℕ) : ℝ) ^ 2) := by
    push_cast; rw [div_mul_div_comm, one_mul]; congr 1; ring
  rw [c]
  congr 1
  induction E' with
  | nil => simp [after]
  | cons S' E' ih =>
      rw [show after (S' :: E') E = (E.map fun S => through S' S [[]]) ++ after E' E from rfl, List.map_append, List.sum_append, row, ih,
        List.map_cons, List.sum_cons]

theorem backOf_append (N L : ℕ) (E E' : Event n) : backOf N L (E ++ E') = backOf N L E + backOf N L E' := by
  rw [backOf, backOf, backOf, List.map_append, List.sum_append, smul_add]

/-- **14. Every question of K2 is an event, with its complement.** Ask the family `S` against `L` runs that do nothing, `S`
no longer than `L`. There are two events, measured against `L` branches of two runs. The first returns what the question
returns. The second returns the rest. Kept together, they return exactly what was there. -/
theorem every_question_is_an_event_with_its_complement (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (L : ℕ) (hL : 1 ≤ L) (S : List (List (RMove n))) (hS : S.length ≤ L) : ∃ yes no : Event n,
    backOf L 2 yes = effectAt L S ∧ backOf L 2 no = 1 - effectAt L S ∧ backOf L 2 (yes ++ no) = 1 ∧
      ∀ P : Prep n, returnedBy eps T L 2 yes P.1 = shareAt eps T L P.1 S ∧ returnedBy eps T L 2 no P.1 = 1 - shareAt eps T L P.1 S := by
  obtain ⟨t, ht⟩ := the_turn_right_round_is_a_run (n := n)
  let rest : Event n := List.replicate (2 * (L - S.length)) [[]]
  have hrest : (rest.map fun S => (runNum S)ᴴ * runNum S).sum = ((2 * (L - S.length) : ℕ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [rest, List.map_replicate, List.sum_replicate]
    rw [show runNum ([[]] : Branch n) = 1 by simp [runNum, ract], conjTranspose_one, one_mul, ← Nat.cast_smul_eq_nsmul ℝ]
  have two : ∀ (s : List (RMove n)), runNum [[], s] = 1 + ract s ∧ runNum [[], t ++ s] = 1 - ract s := fun s => by
    constructor
    · simp [runNum, ract]
    · simp [runNum, ract, ract_app, ht, sub_eq_add_neg]
  have sq : ∀ s : List (RMove n), (1 + ract s)ᴴ * (1 + ract s) = (2 : ℝ) • 1 + (ract s + (ract s)ᴴ) ∧
      (1 - ract s)ᴴ * (1 - ract s) = (2 : ℝ) • 1 - (ract s + (ract s)ᴴ) := fun s => by
    have h := ract_unitary s
    constructor
    · rw [conjTranspose_add, conjTranspose_one, add_mul, mul_add, mul_add, h, one_mul, one_mul, mul_one]; module
    · rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, mul_sub, h, one_mul, one_mul, mul_one]; module
  have c : ∀ (w : List (RMove n)) S, runNum (w :: S) = ract w + runNum S := fun _ _ => rfl
  have ys : ∀ S : List (List (RMove n)), ((S.map fun s => ([[], s] : Branch n)).map fun S => (runNum S)ᴴ * runNum S).sum =
      (2 * S.length : ℝ) • 1 + (runNum S + (runNum S)ᴴ) := by
    intro S
    induction S with
    | nil => simp [runNum]
    | cons s S ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, (two s).1, (sq s).1, c, conjTranspose_add]
        push_cast [List.length_cons]; module
  have nos : ∀ S : List (List (RMove n)), ((S.map fun s => ([[], t ++ s] : Branch n)).map fun S => (runNum S)ᴴ * runNum S).sum =
      (2 * S.length : ℝ) • 1 - (runNum S + (runNum S)ᴴ) := by
    intro S
    induction S with
    | nil => simp [runNum]
    | cons s S ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, (two s).2, (sq s).2, c, conjTranspose_add]
        push_cast [List.length_cons]; module
  have l0 : (L : ℝ) ≠ 0 := by positivity
  have cast : ((2 * (L - S.length) : ℕ) : ℝ) = 2 * L - 2 * S.length := by push_cast [Nat.cast_sub hS]; ring
  have hy : backOf L 2 ((S.map fun s => ([[], s] : Branch n)) ++ rest) = effectAt L S := by
    rw [backOf, List.map_append, List.sum_append, ys, hrest, cast, Complex.coe_smul, effectAt]
    have a : (2 * (S.length : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℂ) + (runNum S + (runNum S)ᴴ) + (2 * (L : ℝ) - 2 * S.length) • 1 =
        (2 * (L : ℝ)) • 1 + (runNum S + (runNum S)ᴴ) := by module
    rw [a, smul_add, smul_smul]
    congr 2
    · push_cast; field_simp
    · push_cast; congr 1; ring
  have hn' : backOf L 2 ((S.map fun s => ([[], t ++ s] : Branch n)) ++ rest) = 1 - effectAt L S := by
    rw [backOf, List.map_append, List.sum_append, nos, hrest, cast, Complex.coe_smul, effectAt]
    have a : (2 * (S.length : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - (runNum S + (runNum S)ᴴ) + (2 * (L : ℝ) - 2 * S.length) • 1 =
        (2 * (L : ℝ)) • 1 - (runNum S + (runNum S)ᴴ) := by module
    have q1 : (1 / ((L : ℝ) * ((2 : ℕ) : ℝ) ^ 2)) * (2 * L) = 1 / 2 := by push_cast; field_simp
    have q2 : (1 / ((L : ℝ) * ((2 : ℕ) : ℝ) ^ 2)) = 1 / (4 * L) := by push_cast; congr 1; ring
    rw [a, smul_sub, smul_smul, q1, q2]; module
  refine ⟨_, _, hy, hn', by rw [backOf_append, hy, hn']; abel, fun P => ⟨?_, ?_⟩⟩
  · rw [(what_an_event_returns eps heps T hT L 2 hL (by norm_num) _ P).2, hy, (a_question_is_the_states_reading eps heps T hT L hL P S).2]
  · rw [(what_an_event_returns eps heps T hT L 2 hL (by norm_num) _ P).2, hn', (a_question_is_the_states_reading eps heps T hT L hL P S).2, map_sub]
    congr 1
    rw [stateOf, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ (size_pos P).ne']

/-- **18. K3's loops are events that return exactly what was there.** A loop of runs, measured against as many runs that do
nothing as it counts, is one branch. Its map is the conjugation by the loop's own turn, and it keeps every trace. -/
theorem every_loop_is_such_an_event (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) :
    actOf 1 L [S] = conjBy (turnOf L S) ∧ backOf 1 L [S] = 1 := by
  obtain ⟨l, h⟩ := h
  have l0 : (L : ℝ) ≠ 0 := by positivity
  constructor
  · refine LinearMap.ext fun X => ?_
    rw [actOf_apply, conjBy_apply, turnOf, conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.coe_smul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, star_trivial]
    congr 1; push_cast; field_simp
  · rw [backOf, Complex.coe_smul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [h, smul_smul]
    have : (1 / (((1 : ℕ) : ℝ) * (L : ℝ) ^ 2)) * ((L : ℝ) * L) = 1 := by push_cast; field_simp
    rw [this, one_smul]

theorem inSecond_keeps_positive {B : Matrix (Fin n) (Fin n) ℂ} (h : B.PosSemidef) : (inSecond k B).PosSemidef := by
  obtain ⟨v, hv⟩ := a_positive_matrix_is_a_sum_of_outer_products h
  have e : B = (of fun r α => v α r) * (of fun r α => v α r)ᴴ := by
    rw [hv]; ext r s
    rw [Matrix.sum_apply, mul_apply]; rfl
  rw [e, map_mul, ← star_eq_conjTranspose, map_star, star_eq_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _

/-- **15. Beside a reference the account is the member's own.** The effect of the event done beside a reference is the
member's effect, the reference left out of it. So it never returns more than was there on any joint preparation if it never
does on the member's, and it returns exactly what was there if it does so on the member's. -/
theorem the_account_beside_a_reference (N L : ℕ) (E : Event n) :
    backOf N L (besideReference k E) = inSecond k (backOf N L E) ∧
      ((1 - backOf N L E).PosSemidef → (1 - backOf N L (besideReference k E)).PosSemidef) ∧
      (backOf N L E = 1 → backOf N L (besideReference k E) = 1) := by
  have b : backOf N L (besideReference k E) = inSecond k (backOf N L E) := by
    rw [backOf, backOf, map_smul]
    congr 1
    induction E with
    | nil => simp [besideReference]
    | cons S E ih =>
        rw [show besideReference k (S :: E) = S.map (secondRun k) :: besideReference k E from rfl, List.map_cons, List.sum_cons, ih,
          List.map_cons, List.sum_cons, map_add, (runNum_lift (m := k) [] S).2, map_mul, ← star_eq_conjTranspose (runNum S), map_star,
          star_eq_conjTranspose]
  refine ⟨b, fun h => ?_, fun h => by rw [b, h, map_one]⟩
  rw [b, ← map_one (inSecond (n := n) k), ← map_sub]
  exact inSecond_keeps_positive h

/-- **16. The reference is left as it was.** Let the member's map keep every trace, as an event does when it returns exactly
what was there. Then every question of the reference reads, on whatever joint the context held, what it read before. -/
theorem the_reference_is_left_as_it_was (Φ : Maps n) (h : ∀ Y, (Φ Y).trace = Y.trace) (Z : Matrix (Fin (k * n)) (Fin (k * n)) ℂ)
    (X : Matrix (Fin k) (Fin k) ℂ) : (withReference k Φ Z * inFirst n X).trace = (Z * inFirst n X).trace := by
  have tr : ∀ (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin n) (Fin n) ℂ), (inFirst n A * inSecond k B).trace = A.trace * B.trace := by
    intro A B
    rw [both_together, ← trace_kronecker, trace, trace]
    exact Equiv.sum_comp (ringAt (m := k) (n := n)).symm fun p => (A ⊗ₖ B) p p
  obtain ⟨F, hF⟩ := the_composite_is_the_tensor_product (m := k) (n := n)
  obtain ⟨t, rfl⟩ := F.surjective Z
  induction t with
  | zero => simp
  | tmul A B =>
      have mv : ∀ B, inFirst n A * inSecond k B * inFirst n X = inFirst n (A * X) * inSecond k B := fun B => by
        rw [mul_assoc, ← (clause_25_they_commute X B).eq, ← mul_assoc, ← map_mul]
      rw [hF, the_extension_leaves_the_reference, mv, mv, tr, tr, h]
  | add a b ha hb => rw [map_add, map_add, add_mul, add_mul, trace_add, trace_add, ha, hb]

/-- **17. The runs are the context's own.** For a made occupant with capacity for each context's whole drawing: whatever
reading the context of `k * n` rings has, there is a state with it and no record kept; and from any such state, each run of
a branch, done at every ring of the reference and closed by any test, is allowed, and draws and pays as that test does. -/
theorem the_runs_are_the_contexts_own (M : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (q : Outs (k * n))
    (s : List (RMove n)) (t : List (Hold (k * n))) :
    let l := holdsOf (secondRun k s) ++ t
    let D := marked (doneTo l q)
    (∃ x : StM M (k * n), x.2 = ∅ ∧ readAgainst (M.outs (k * n) x.1) = q) ∧
      ∀ x : StM M (k * n), x.2 = ∅ → readAgainst (M.outs (k * n) x.1) = q →
        (∃ y : StM M (k * n), Executes (stepM M) (testWord l D) x y ∧ y.2 = D) ∧ CtM M e C (k * n) x ⟨k * n, testWord l D⟩ ∧
          calibration e (k * n) (resource (k * n) ⟨k * n, testWord l D⟩) = e * D.card := by
  intro l D
  refine ⟨?_, fun x hx hr => ?_⟩
  · obtain ⟨x, hx⟩ := M.every (k * n) (place q)
    exact ⟨(x, ∅), rfl, by rw [hx, every_combination_is_held]⟩
  · have h1 := the_completed_run M e C hC l x hx
    rw [hr] at h1
    obtain ⟨⟨_, y, _, _, y1, y2, _⟩, c1, b1⟩ := h1
    exact ⟨⟨y, y1, y2⟩, c1, b1⟩

/-- **K5 on the rebuilt occupant.** For any made occupant `M`, floor `e` and capacity that covers each context's whole
drawing, any member of `n ≥ 2` rings, and any event `E` of the fragment on it, measured against `N` branches of `L` runs that
do nothing. -/
theorem K5_on_the_rebuilt_occupant (M : Made) (e : NNReal) (he : 0 < e) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (hn : 2 ≤ n)
    (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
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
        CtM M e C (k * n) x ⟨k * n, testWord l D⟩ ∧ calibration e (k * n) (resource (k * n) ⟨k * n, testWord l D⟩) = e * D.card) ∧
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
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have acc := the_bills_keep_the_account (e : ℝ) he' (T n) (hT n) N L hN hL E
  have accJ := fun k => the_bills_keep_the_account (e : ℝ) he' (T (k * n)) (hT (k * n)) N L hN hL (besideReference k E)
  refine ⟨fun k => ⟨fun a b => ⟨(the_runs_are_the_contexts_own M e C hC (across a b) [] []).1, every_pair_is_made_from_the_seat a b⟩,
      the_two_members_steps_go_in_either_order⟩,
    ⟨the_composite_is_the_tensor_product, (the_corner_is_faithful_and_full).1, (the_corner_is_faithful_and_full).2,
      one_joint_preparation_decides (by omega)⟩,
    fun k => ⟨the_event_beside_a_reference N L E, the_extension_leaves_the_reference _, the_extension_is_the_only_one _,
      fun h => the_reference_is_left_as_it_was _ (acc.2.2.2.1 h)⟩,
    fun k q S _ s _ t x hx hr => ((the_runs_are_the_contexts_own M e C hC q s t).2 x hx hr).2,
    ⟨fun k => (every_event_is_completely_positive N L E).2 k, (every_event_is_completely_positive N L E).1⟩,
    fun P => (what_an_event_returns (e : ℝ) he' (T n) (hT n) N L hN hL E P).1,
    fun h => ⟨acc.2.1 (acc.1.1 h), fun k => (accJ k).1.2 ((the_account_beside_a_reference N L E).2.1 (acc.1.1 h))⟩,
    acc.2.2.1.trans acc.2.2.2,
    fun h k => (accJ k).2.2.1.2 ((the_account_beside_a_reference N L E).2.2 (acc.2.2.1.1 h))⟩

/-- **What it takes is met together.** -/
theorem what_K5_takes_is_met : ∃ (_ : Made) (e : NNReal) (C : ℕ → NNReal) (T : ∀ g : ℕ, Outs g → List (Hold g)),
    0 < e ∧ (∀ g, e * (2 * g : ℕ) ≤ C g) ∧ ∀ g o, Tests (T g o) o := by
  obtain ⟨M, e, C, _, _, he, hC, _⟩ := what_it_takes_is_met (n := 2)
  exact ⟨M, e, C, fun _ o => [toSeat o], he, hC, fun _ => every_reading_has_a_test⟩

end APFSib.K5OnTheOccupant
