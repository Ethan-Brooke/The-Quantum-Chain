/-
name: APFSib_A_hop_that_can_be_hopped_back_is_a_hold_and_some_hold_carries_across_from_a_set_of_rings_to_the_rest_exactly_when_some_question_tells_how_the_two_stand
title: A hop that can be hopped back is a hold and some hold carries across from a set of rings to the rest exactly when some question tells how the two stand
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 It stands on record 279, a meaning and not an install.
 Proved here: a_hop_is_a_hold, what_comes_back_is_what_one_place_held, the_places_it_could_hop_to_are_in_one_piece, a_context_of_the_places_it_could_hop_to, numbers_knocked_on, families_knocked_on, number_by_itself, on_two_rings, joined_exactly_when_told, in_any_context, unjoined_exactly_when_nothing_tells, no_question_tells_a_side_alone.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AHopFromOnePlaceToAnotherAndWhatItIsForAQuestionToTellHowASetOfRingsStands
import Theorems.Thm_APFSib_In_a_context_built_of_forms_each_with_a_line_of_its_own_every_form_is_a_bare_mark_or_a_ring_and_the_ends_hold_on_each_piece_that_is_of_rings
import Definitions.Def_APFSib_AContextBuiltOfFormsSideBySideEachWithALineOfItsOwnAndItsPieces

set_option autoImplicit false

namespace APFSib.Joined

open APFSib.EveryContext APFSib.FewerMoves APFSib.FromMarks APFSib.FromForms APFSib.RingsFromTheKnock

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFBuilder.AddedUp

section Hops

variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] {C : Forms S J}

omit [Fintype S] [DecidableEq S] [DecidableEq J] in
/-- **A hop that can be hopped back is a hold.** -/
theorem a_hop_is_a_hold {p q : S} (h : Hop C p q) : Hold' C h.go := by
  refine ⟨fun P P' => ⟨h.parts P P', fun e => ?_⟩, h.goes⟩
  have r : ∀ P : List C.X, ((P.map (C.run h.go)).map (C.run h.back)).map C.reads = P.map C.reads := fun P => by
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun x _ => h.undone x
  have := h.parts_back _ _ e
  intro i; have := this i; rwa [r, r] at this

omit [DecidableEq J] in
/-- **What a hop does to the whole list is a rearrangement,** each mark turned over or not. So what comes back to the place it left is what one place held, and not a mixture. -/
theorem what_comes_back_is_what_one_place_held {p q : S} (h : Hop C p q) (r : S) : ∃ (r' : S) (s : Bool), ∀ x, C.reads (C.run h.go x) r = xor (C.reads x r') s := by
  obtain ⟨ρ, t, hρ⟩ := every_hold_rearranges_the_list C.toMarks (a_hop_is_a_hold h).neither
  exact ⟨ρ r, t r, fun x => by rw [hρ]; rfl⟩

omit [Fintype S] [DecidableEq S] [DecidableEq J] in
/-- **The places that hops lead to are in one piece.** -/
theorem the_places_it_could_hop_to_are_in_one_piece {p q : S} (h : Relation.ReflTransGen (fun a b => Nonempty (Hop C a b)) p q) : Brings C p q := by
  induction h with
  | refl => exact brings_self p
  | tail _ hop ih => obtain ⟨h⟩ := hop; exact brings_on ih ⟨h.go, a_hop_is_a_hold h, h.carries⟩

/-- **A context whose rings are the places the occupant could hop to.** Built of forms, each with a line of its own; `p` a mark of a ring; and every form of it one that hops lead to
from `p`, one after another. Then every mark is of a ring and in `p`'s piece, so what holds on a piece holds on the whole of it. -/
theorem a_context_of_the_places_it_could_hop_to (h : OwnLines C) (p : S) (hp : OfARing C p)
    (all : ∀ j, (∃ q, C.of q = j) → ∃ q, C.of q = j ∧ Relation.ReflTransGen (fun a b => Nonempty (Hop C a b)) p q) (q : S) : Brings C p q ∧ OfARing C q := by
  obtain ⟨q', e, hq'⟩ := all (C.of q) ⟨q, rfl⟩
  have b := the_places_it_could_hop_to_are_in_one_piece hq'
  have ring' : OfARing C q' := fun x => by rw [← every_line_twice h]; exact of_rings_throughout h hp b x
  -- the form's other mark is had by its own crossing
  have its : Brings C q' q := by
    by_cases same : q = q'
    · exact same ▸ brings_self q
    rcases a_form_is_a_bare_mark_or_a_ring h q with ⟨only, _⟩ | ⟨q2, _, _, two, ⟨s, hs⟩, _⟩
    · exact absurd (only q' e).symm same
    · have : q' = q2 := (two q' e).resolve_left fun c => same c.symm
      subst this; exact ⟨C.cross (C.of q), own_crossing_is_a_hold h _, s, hs⟩
  have b' := brings_on b its
  exact ⟨b', fun x => by rw [← every_line_twice h]; exact of_rings_throughout h hp b' x⟩

end Hops

variable {n : ℕ}

theorem numbers_knocked_on (P : Fin n → Prop) [DecidablePred P] (k : ℕ) (o : Outs n) : phases (knockedOn P k o) = diagonal (fun r => if P r then Complex.I ^ k else 1) *ᵥ phases o := by
  funext r
  rw [mulVec_diagonal]
  by_cases c : P r
  · have a : phases (knockedOn P k o) r = phases (doneTo (holdsOf (round n k)) o) r := by simp [phases, knockedOn, c]
    rw [a, a_run_does_what_its_matrix_does, round_num, smul_mulVec, one_mulVec]; simp [c]
  · simp [phases, knockedOn, c]

theorem families_knocked_on (P : Fin n → Prop) [DecidablePred P] (k : ℕ) (Q : List (Outs n)) :
    famNum (Q.map (knockedOn P k)) = diagonal (fun r => if P r then Complex.I ^ k else 1) *ᵥ famNum Q := by
  induction Q with
  | nil => simp [famNum]
  | cons o Q ih =>
    have c : ∀ (o : Outs n) Q, famNum (o :: Q) = phases o + famNum Q := fun o Q => by simp [famNum]
    rw [List.map_cons, c, c, ih, numbers_knocked_on, mulVec_add]

theorem number_by_itself (r : Fin n) (x y : Bool) : famNum (byItself r x y) = Pi.single r (2 * ph x y) := by
  have neg : ph (!x) (!y) = - ph x y := by cases x <;> cases y <;> simp [ph]
  funext a
  by_cases c : a = r
  · subst c; simp [famNum, byItself, phases]; ring
  · simp [famNum, byItself, phases, c, neg]

theorem on_two_rings (W : Matrix (Fin n) (Fin n) ℂ) {a b : Fin n} (u v : ℂ) : twoEnded (Pi.single a u + Pi.single b v) (Pi.single a u + Pi.single b v) W =
    (star u * W a a * u + star u * W a b * v + star v * W b a * u + star v * W b b * v).re := by
  show (star (Pi.single a u + Pi.single b v) ⬝ᵥ W *ᵥ (Pi.single a u + Pi.single b v)).re = _
  congr 1
  rw [star_add, ← Pi.single_star, ← Pi.single_star, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [single_dotProduct, mulVec_single, MulOpposite.smul_eq_mul_unop, Pi.smul_apply, Matrix.col_apply, MulOpposite.unop_op]
  ring

/-- **2. Joined exactly when told.** Any runs that the common knock is among, and that may be done one after another. Some of them carries across between a set of rings and the rest
exactly when some question made of them can tell how the set stands to the rest. -/
theorem joined_exactly_when_told {A : Set (List (RMove n))} (knock : round n 1 ∈ A) (app : ∀ w ∈ A, ∀ w' ∈ A, w ++ w' ∈ A) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n))
    (hT : ∀ o, Tests (T o) o) (P : Fin n → Prop) [DecidablePred P] : Across A P ↔ Tells A eps T P := by
  constructor
  · rintro ⟨w, hw, a, b, ne, cross⟩
    by_contra no
    -- if nothing tells, a half turn of the set changes nothing that single runs pay
    have same : ∀ w' ∈ A, ∀ x y, twoEnded (famNum ((byItself a x y ++ byItself b false false).map (knockedOn P 2))) (famNum ((byItself a x y ++ byItself b false false).map (knockedOn P 2))) (ract w') =
        twoEnded (famNum (byItself a x y ++ byItself b false false)) (famNum (byItself a x y ++ byItself b false false)) (ract w') := fun w' hw' x y => by
      by_contra d
      refine no ⟨[w'], 0, 2, byItself a x y ++ byItself b false false, fun s hs => by rw [List.mem_singleton] at hs; exact hs ▸ hw', fun e => d ?_⟩
      rw [paidAt_eq eps T hT, paidAt_eq eps T hT] at e
      have := mul_left_cancel₀ heps.ne' e
      simpa [runNum] using this
    have val : ∀ w' ∈ A, ∀ x y, (star (ph x y) * ract w' a b + ract w' b a * ph x y).re = 0 := fun w' hw' x y => by
      have e := same w' hw' x y
      have app' : ∀ Q Q' : List (Outs n), famNum (Q ++ Q') = famNum Q + famNum Q' := fun Q Q' => by simp [famNum]
      rw [families_knocked_on, app', number_by_itself, number_by_itself, mulVec_add, diagonal_mulVec_single, diagonal_mulVec_single, on_two_rings, on_two_rings] at e
      have pf : ph false false = 1 := rfl
      rw [pf] at e
      by_cases pa : P a <;> by_cases pb : P b
      · exact absurd (iff_of_true pa pb) cross
      · simp only [pa, pb, if_true, if_false, Complex.I_sq] at e
        simp [Complex.mul_re, Complex.mul_im] at e ⊢; linarith
      · simp only [pa, pb, if_true, if_false, Complex.I_sq] at e
        simp [Complex.mul_re, Complex.mul_im] at e ⊢; linarith
      · exact absurd (iff_of_false pa pb) cross
    have v1 := val w hw false false; have v2 := val w hw true false
    have v3 := val _ (app _ knock _ hw) false false; have v4 := val _ (app _ knock _ hw) true false
    rw [ract_app, round_num, pow_one, Matrix.smul_mul, Matrix.one_mul] at v3 v4
    simp [ph, Complex.mul_re, Complex.mul_im] at v1 v2 v3 v4
    exact ne (Complex.ext (by simp; linarith) (by simp; linarith))
  · rintro ⟨S, L, k, Q, hS, ne⟩
    by_contra no
    refine ne ?_
    set D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun r => if P r then Complex.I ^ k else 1) with hD
    have uni : Dᴴ * D = 1 := by
      rw [hD, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext r
      by_cases c : P r
      · simp only [c, if_true, Pi.star_apply]
        rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I]; simp
      · simp [c]
    have com : ∀ w ∈ A, ract w * D = D * ract w := fun w hw => by
      ext a b
      rw [hD, mul_diagonal, diagonal_mul]
      by_cases z : ract w a b = 0
      · simp [z]
      · have : P a ↔ P b := by by_contra c; exact no ⟨w, hw, a, b, z, c⟩
        simp only [this]; ring
    have comS : runNum S * D = D * runNum S := by
      clear ne
      induction S with
      | nil => simp [runNum]
      | cons w S ih =>
        have c : runNum (w :: S) = ract w + runNum S := by simp [runNum]
        rw [c, Matrix.add_mul, Matrix.mul_add, com w (hS w (by simp)), ih fun s hs => hS s (List.mem_cons_of_mem _ hs)]
    have still : ∀ X : Matrix (Fin n) (Fin n) ℂ, X * D = D * X → twoEnded (D *ᵥ famNum Q) (D *ᵥ famNum Q) X = twoEnded (famNum Q) (famNum Q) X := fun X hX => by
      have := twoEnded_context (famNum Q) (famNum Q) Dᴴ X D
      rw [conjTranspose_conjTranspose] at this
      rw [← this, Matrix.mul_assoc, hX, ← Matrix.mul_assoc, uni, Matrix.one_mul]
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, families_knocked_on, still _ (by rw [Matrix.one_mul, Matrix.mul_one]), still _ comS]

/-- the same of any context at all whose common knock is one of its holds -/
theorem in_any_context (F : Context n) (knock : round n 1 ∈ holdsIn F) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P : Fin n → Prop)
    [DecidablePred P] : Across (holdsIn F) P ↔ Tells (holdsIn F) eps T P :=
  joined_exactly_when_told knock (fun _ h _ h' => one_after_another F h h') eps heps T hT P

/-- **So where nothing tells how a set stands to the rest, no hold joins them,** and the other way about -/
theorem unjoined_exactly_when_nothing_tells (F : Context n) (knock : round n 1 ∈ holdsIn F) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (P : Fin n → Prop) [DecidablePred P] : (∀ S L k Q, There (holdsIn F) S → paidAt eps T L (Q.map (knockedOn P k)) S = paidAt eps T L Q S) ↔ ¬ Across (holdsIn F) P := by
  rw [in_any_context F knock eps heps T hT P]
  unfold Tells; push Not
  exact ⟨fun h S L k Q hS => h S L k Q hS, fun h S L k Q hS => h S L k Q hS⟩

/-- **No such question tells how one ring stands by itself.** Knock every ring alike, and each pays as it did. So whatever it tells of rings is of how they stand to one another. -/
theorem no_question_tells_a_side_alone (F : Context n) (knock : round n 1 ∈ holdsIn F) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)
    (S : List (List (RMove n))) (hS : There (holdsIn F) S) (L k : ℕ) (Q : List (Outs n)) : paidAt eps T L (Q.map (knockedOn (fun _ => True) k)) S = paidAt eps T L Q S :=
  (unjoined_exactly_when_nothing_tells F knock eps heps T hT fun _ => True).2 (fun ⟨_, _, _, _, _, c⟩ => c Iff.rfl) S L k Q hS

end APFSib.Joined
