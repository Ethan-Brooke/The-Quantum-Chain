/-
name: APFBuilder_With_each_mark_by_a_side_of_its_own_and_sides_unnamed_two_families_are_one_form_exactly_when_all_questions_are_paid_alike_so_one_drawing_one_number_and_the_grid_follow
title: With each mark by a side of its own and sides unnamed, two families are one form exactly when all questions are paid alike, so one drawing, one number and the grid follow
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, B01 for merged families, for K1 and for K3 (Closet builder/667), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. its_own_reverse_exactly_when, the_senses_add, the_senses_of_a_family.
 2. its_own_reverse_exactly_when_paid_alike, one_form_exactly_when_every_question_is_paid_alike, one_form_is_an_equivalence.
 3. one_drawing_one_form, one_number_one_form, one_place_exactly_when_one_count, the_places_are_the_grid.
 the_row_reads, mem_marksIn, two_finite_sets_of_sides_of_one_size, shut_crossed, drawn_is_shut, laid_out_is_shut, families_of_one_number_are_one_form, one_form_has_one_reading: for these.
note: That the sides have no names, and that the one is set against the other turned over, is how one form is said of families. It is said of questions that may be asked on held rings. B01 stays installed, and in the count until the Auditor and the author say otherwise. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ARowWithEachThingBesideASideOfItsOwnWhenItIsItsOwnReverseAndTwoFamiliesAsOneForm

set_option autoImplicit false

namespace APFBuilder.FamiliesAsForms

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings APFSib.NoRepeats APFBuilder.Derived661 APFBuilder.Derived662 APFBuilder.StatesAsForms LawsOfForm

variable {n : ℕ}

theorem the_row_reads (r : ℕ → Bool) (l : List Expr) (k : ℕ) (h : ∀ f ∈ l, Shut f) :
    eval r (rowFrom k l) = true ↔ ∃ i, ∃ q : i < l.length, r (k + i) = true ∧ valueOf l[i] = true := by
  induction l generalizing k with
  | nil => simp [rowFrom, eval]
  | cons f l ih =>
    have hf := h f List.mem_cons_self
    rw [rowFrom, eval, Bool.or_eq_true, ih (k + 1) fun g hg => h g (List.mem_cons_of_mem _ hg), all_of_reads]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, eval, hf r]
    constructor
    · rintro (⟨a, b⟩ | ⟨i, q, a, b⟩)
      · exact ⟨0, by simp, by simpa using a, by simpa using b⟩
      · exact ⟨i + 1, by simpa using q, by rwa [show k + (i + 1) = k + 1 + i by ring], by simpa using b⟩
    · rintro ⟨i, q, a, b⟩
      cases i with
      | zero => exact Or.inl ⟨by simpa using a, by simpa using b⟩
      | succ i => exact Or.inr ⟨i, by simpa using q, by rwa [show k + 1 + i = k + (i + 1) by ring], by simpa using b⟩

theorem mem_marksIn (l : List Expr) (i : ℕ) : i ∈ marksIn l ↔ ∃ q : i < l.length, valueOf l[i] = true := by
  simp only [marksIn, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨q, h⟩; exact ⟨q, by simpa [List.getD, List.getElem?_eq_getElem q] using h⟩
  · rintro ⟨q, h⟩; exact ⟨q, by simpa [List.getD, List.getElem?_eq_getElem q] using h⟩

theorem two_finite_sets_of_sides_of_one_size (A B : Finset ℕ) (h : A.card = B.card) : ∃ q : Equiv.Perm ℕ, ∀ i, i ∈ A ↔ q i ∈ B := by
  classical
  have e : A ≃ B := Fintype.equivOfCardEq (by simpa using h)
  have : Infinite {i // i ∉ A} := Set.Infinite.to_subtype (A.finite_toSet.infinite_compl)
  have : Infinite {i // i ∉ B} := Set.Infinite.to_subtype (B.finite_toSet.infinite_compl)
  obtain ⟨f⟩ : Nonempty ({i // i ∉ A} ≃ {i // i ∉ B}) := nonempty_equiv_of_countable
  refine ⟨Equiv.subtypeCongr e f, fun i => ?_⟩
  by_cases k : i ∈ A
  · simp [Equiv.subtypeCongr, k]
  · simp [Equiv.subtypeCongr, k, (f ⟨i, k⟩).2]

theorem shut_crossed {f : Expr} (h : Shut f) : Shut (.cross f) ∧ valueOf (.cross f) = !valueOf f :=
  ⟨fun r => by simp only [eval, valueOf, h r], rfl⟩

/-- **1. A row of closed forms is its own reverse exactly when as many of them are marked as not.** The sides have no names, so all that is left to agree is that one set of
sides can be carried onto the other. -/
theorem its_own_reverse_exactly_when (l : List Expr) (h : ∀ f ∈ l, Shut f) : ItsOwnReverse l ↔ (marksIn l).card = (marksIn (l.map .cross)).card := by
  have h' : ∀ f ∈ l.map Expr.cross, Shut f := fun f hf => by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact (shut_crossed (h g hg)).1
  have R : ∀ (q : Equiv.Perm ℕ) (r : ℕ → Bool), eval r (subst (fun k => .var (q k)) (rowFrom 0 l)) = true ↔ ∃ i ∈ marksIn l, r (q i) = true := fun q r => by
    rw [LawsOfForm.Proof.eval_subst]
    simp only [eval]
    rw [the_row_reads _ l 0 h]
    simp only [mem_marksIn, zero_add]
    exact ⟨fun ⟨i, k, a, b⟩ => ⟨i, ⟨k, b⟩, a⟩, fun ⟨i, ⟨k, b⟩, a⟩ => ⟨i, k, a, b⟩⟩
  have R' : ∀ r : ℕ → Bool, eval r (rowFrom 0 (l.map .cross)) = true ↔ ∃ i ∈ marksIn (l.map .cross), r i = true := fun r => by
    rw [the_row_reads _ _ 0 h']
    simp only [mem_marksIn, zero_add]
    exact ⟨fun ⟨i, k, a, b⟩ => ⟨i, ⟨k, b⟩, a⟩, fun ⟨i, ⟨k, b⟩, a⟩ => ⟨i, k, a, b⟩⟩
  constructor
  · rintro ⟨q, a⟩
    have v := LawsOfForm.Proof.sound a
    have : (marksIn l).map q.toEmbedding = marksIn (l.map .cross) := by
      ext j
      have w := Bool.eq_iff_iff.1 (v fun i => decide (i = j))
      rw [R, R'] at w
      have w' : (∃ i ∈ marksIn l, q i = j) ↔ j ∈ marksIn (l.map .cross) := by simpa only [decide_eq_true_eq, exists_eq_right] using w
      exact Finset.mem_map.trans w'
    rw [← this, Finset.card_map]
  · intro c
    obtain ⟨q, hq⟩ := two_finite_sets_of_sides_of_one_size _ _ c
    refine ⟨q, LawsOfForm.Proof.complete fun r => Bool.eq_iff_iff.2 ?_⟩
    rw [R, R']
    constructor
    · rintro ⟨i, hi, a⟩; exact ⟨q i, (hq i).1 hi, a⟩
    · rintro ⟨j, hj, a⟩; exact ⟨q.symm j, (hq _).2 (by simpa using hj), by simpa using a⟩

theorem the_senses_add (l : List Expr) : (l.map sense).sum = ((marksIn l).card : ℤ) - (marksIn (l.map .cross)).card := by
  have c : ∀ l : List Expr, (marksIn l).card = l.countP fun f => valueOf f := fun l => by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l f ih =>
      have e : marksIn (l ++ [f]) = if valueOf f then insert l.length (marksIn l) else marksIn l := by
        ext i
        have a : i ∈ marksIn (l ++ [f]) ↔ i ∈ marksIn l ∨ (i = l.length ∧ valueOf f = true) := by
          simp only [mem_marksIn, List.length_append, List.length_singleton]
          constructor
          · rintro ⟨q, v⟩
            by_cases k : i < l.length
            · exact Or.inl ⟨k, by rwa [List.getElem_append_left k] at v⟩
            · have : i = l.length := by omega
              subst this; exact Or.inr ⟨rfl, by simpa using v⟩
          · rintro (⟨q, v⟩ | ⟨rfl, v⟩)
            · exact ⟨by omega, by rwa [List.getElem_append_left q]⟩
            · exact ⟨by omega, by simpa using v⟩
        rw [a]; split_ifs with v <;> simp [v, or_comm]
      have ni : l.length ∉ marksIn l := fun h => by obtain ⟨q, _⟩ := (mem_marksIn _ _).1 h; omega
      rw [e, List.countP_append, List.countP_singleton]
      split_ifs with v
      · rw [Finset.card_insert_of_notMem ni, ih]
      · rw [ih, add_zero]
  rw [c, c, List.countP_map]
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons]
    have : valueOf (.cross f) = !valueOf f := rfl
    simp only [Function.comp, this, sense]
    cases valueOf f <;> simp <;> ring

theorem drawn_is_shut (b : Bool) : Shut (asDrawn b) ∧ valueOf (asDrawn b) = b :=
  ⟨fun r => by rw [as_drawn_reads, valueOf, as_drawn_reads], as_drawn_reads _ b⟩

theorem laid_out_is_shut (L : List (Outs n)) : ∀ f ∈ laidOut L, Shut f := fun f hf => by
  obtain ⟨o, _, h⟩ := List.mem_flatMap.1 hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
  exact (drawn_is_shut _).1

/-- the senses of what a family lays out add to its oriented multiplicity over all its outputs -/
theorem the_senses_of_a_family (L : List (Outs n)) : ((laidOut L).map sense).sum = ∑ i, oriented L i := by
  have all : ∀ g : Rd n → ℤ, ((listed n).map g).sum = ∑ i, g i := fun g => by
    have go : ∀ l : List (Fin n), ((l.flatMap fun r => [(r, false), (r, true)]).map g).sum = (l.map fun r => ∑ b, g (r, b)).sum := fun l => by
      induction l with
      | nil => rfl
      | cons r l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp [add_comm]
    rw [listed, go, Fintype.sum_prod_type, Fin.sum_univ_def]
  induction L with
  | nil => simp [laidOut, oriented]
  | cons o L ih =>
    have e : laidOut (o :: L) = ((listed n).map fun i => asDrawn (o i)) ++ laidOut L := by simp [laidOut]
    rw [e, List.map_append, List.sum_append, ih, List.map_map, all, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp, sense, (drawn_is_shut _).2, oriented, List.map_cons, List.sum_cons]

/-- **2. The one with the other turned over is its own reverse exactly when the two are paid alike.** What is paid is half of `e` for each mark left once each mark drawn
beside its reverse is gone. The left side has no number in it. -/
theorem its_own_reverse_exactly_when_paid_alike (e : ℝ) (he : e ≠ 0) (A B : List (Outs n)) :
    ItsOwnReverse (oneWithTheOtherTurnedOver A B) ↔ familyReading e A = familyReading e B := by
  have shut : ∀ f ∈ oneWithTheOtherTurnedOver A B, Shut f := fun f hf => by
    rcases List.mem_append.1 hf with h | h
    · exact laid_out_is_shut A f h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h; exact (shut_crossed (laid_out_is_shut B g hg)).1
  have s := the_senses_add (oneWithTheOtherTurnedOver A B)
  have t : ((oneWithTheOtherTurnedOver A B).map sense).sum = ∑ i, oriented A i - ∑ i, oriented B i := by
    rw [oneWithTheOtherTurnedOver, List.map_append, List.sum_append, the_senses_of_a_family, List.map_map]
    have : ∀ l : List Expr, (l.map (sense ∘ Expr.cross)).sum = -(l.map sense).sum := fun l => by
      induction l with
      | nil => rfl
      | cons f l ih =>
        have v : valueOf (.cross f) = !valueOf f := rfl
        simp only [List.map_cons, List.sum_cons, ih, Function.comp, sense, v]
        cases valueOf f <;> simp <;> ring
    rw [this, the_senses_of_a_family]; ring
  rw [t] at s
  have f : ∀ L : List (Outs n), familyReading e L = e / 2 * ((∑ i, oriented L i : ℤ) : ℝ) := fun L => by rw [familyReading]; push_cast; ring
  rw [its_own_reverse_exactly_when _ shut, f, f, mul_right_inj' (div_ne_zero he two_ne_zero), Int.cast_inj]
  constructor <;> intro h <;> omega

/-- so two families are one form exactly when every question that may be asked is paid alike -/
theorem one_form_exactly_when_every_question_is_paid_alike (e : ℝ) (he : e ≠ 0) (T : Outs n → List (Hold n)) (P P' : List (Outs n)) :
    OneForm T P P' ↔ ∀ x : MayBeAsked n, paidAt e T x.1.2.1 (endsAfter x.1.1 P) x.1.2.2 = paidAt e T x.1.2.1 (endsAfter x.1.1 P') x.1.2.2 :=
  forall_congr' fun _ => its_own_reverse_exactly_when_paid_alike e he _ _

theorem one_form_is_an_equivalence (T : Outs n → List (Hold n)) : Equivalence (OneForm T) := by
  have h := one_form_exactly_when_every_question_is_paid_alike (1 : ℝ) one_ne_zero T
  exact ⟨fun P => (h P P).2 fun _ => rfl, fun a => (h _ _).2 fun x => ((h _ _).1 a x).symm, fun a b => (h _ _).2 fun x => ((h _ _).1 a x).trans ((h _ _).1 b x)⟩

theorem families_of_one_number_are_one_form (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n)) (h : famNum P = famNum P') : OneForm T P P' :=
  (one_form_exactly_when_every_question_is_paid_alike 1 one_ne_zero T P P').2 fun x => by
    rw [paidAt_eq 1 T hT, paidAt_eq 1 T hT, endsAfter_num, endsAfter_num, h]

theorem one_form_has_one_reading (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n)) (h : OneForm T P P')
    (A : Matrix (Fin n) (Fin n) GaussianInt) (hA : Aᴴ = A) :
    twoEnded (famNum P) (famNum P) (A.map GaussianInt.toComplex) = twoEnded (famNum P') (famNum P') (A.map GaussianInt.toComplex) := by
  have h' := (one_form_exactly_when_every_question_is_paid_alike 1 one_ne_zero T P P').1 h
  have one : APFSib.K2OnTheOccupant.runNum ([[]] : Branch n) = 1 := by simp [APFSib.K2OnTheOccupant.runNum, ract]
  have read : ∀ S, twoEnded (famNum P) (famNum P) (APFSib.K2OnTheOccupant.runNum S) = twoEnded (famNum P') (famNum P') (APFSib.K2OnTheOccupant.runNum S) := fun S => by
    have a := h' ⟨([[]], S.length + 1, S), by simp⟩
    have b := h' ⟨([[]], S.length + 2, S), by simp⟩
    simp only [paidAt_eq 1 T hT, endsAfter_num, one, Matrix.one_mulVec, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_mul] at a b
    linear_combination ((S.length : ℝ) + 2) * a - ((S.length : ℝ) + 1) * b
  obtain ⟨L, S, hL, -, hS⟩ := which_effects_are_asked.2.2 A hA
  have back : ∀ (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ), twoEnded x x Mᴴ = twoEnded x x M := fun x M => by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dotProduct_mulVec, ← star_mulVec, Matrix.star_dotProduct]
    exact Complex.conj_re _
  have l0 : (L : ℝ) ≠ 0 := by positivity
  have eq : A.map GaussianInt.toComplex = (1 / 4 : ℝ) • (APFSib.K2OnTheOccupant.runNum S + (APFSib.K2OnTheOccupant.runNum S)ᴴ) := by
    rw [effectAt, add_right_inj] at hS
    have q := congrArg (fun M => (L : ℝ) • M) hS
    simp only [smul_smul] at q
    rw [show (L : ℝ) * (1 / L) = 1 by field_simp, show (L : ℝ) * (1 / (4 * L)) = 1 / 4 by field_simp, one_smul] at q
    exact q.symm
  rw [eq, map_smul, map_smul, map_add, map_add, back, back, read S]

/-- **3. One drawing, one form.** -/
theorem one_drawing_one_form (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) (h : setDrawing F = setDrawing F') :
    OneForm T (together F) (together F') :=
  families_of_one_number_are_one_form T hT _ _ (one_number_there F F' (by rw [h]))

/-- **4. One number, one form;** and one form has one number, up to a phase over all of it: every reading of the one is the other's. -/
theorem one_number_one_form (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) :
    (numN (setDrawing F) = numN (setDrawing F') → OneForm T (together F) (together F')) ∧
    (OneForm T (together F) (together F') → ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A →
      twoEnded (famNum (together F)) (famNum (together F)) (A.map GaussianInt.toComplex) =
        twoEnded (famNum (together F')) (famNum (together F')) (A.map GaussianInt.toComplex)) :=
  ⟨fun h => families_of_one_number_are_one_form T hT _ _ (one_number_there F F' h), fun h A hA => one_form_has_one_reading T hT _ _ h A hA⟩

variable {d : ℕ}

/-- **5. One place exactly when one count along every axis.** -/
theorem one_place_exactly_when_one_count (T : Outs (d + 1) → List (Hold (d + 1))) (hT : ∀ o, Tests (T o) o) (w w' : List (Fin d × Bool)) :
    placeOf T w = placeOf T w' ↔ steps w = steps w' := by
  rw [placeOf, placeOf, (one_form_is_an_equivalence T).quot_mk_eq_iff]
  constructor
  · intro h
    funext j
    have q := one_form_has_one_reading T hT _ _ h (Matrix.single 0 j.succ 1 + Matrix.single j.succ 0 1)
      (by rw [conjTranspose_add, conjTranspose_single, conjTranspose_single, star_one]; exact add_comm _ _)
    have r : ∀ v : List (Fin d × Bool), twoEnded (famNum (marksOf v)) (famNum (marksOf v))
        ((Matrix.single 0 j.succ 1 + Matrix.single j.succ 0 1 : Matrix (Fin (d + 1)) (Fin (d + 1)) GaussianInt).map GaussianInt.toComplex) = 8 * (steps v j : ℝ) := fun v => by
      rw [Matrix.map_add _ (map_add _), twoEnded, LinearMap.coe_mk, AddHom.coe_mk, add_mulVec, dotProduct_add]
      have one : ∀ a b : Fin (d + 1), star (famNum (marksOf v)) ⬝ᵥ ((Matrix.single a b (1 : GaussianInt)).map GaussianInt.toComplex *ᵥ famNum (marksOf v)) =
          star (famNum (marksOf v) a) * famNum (marksOf v) b := fun a b => by
        rw [show (Matrix.single a b (1 : GaussianInt)).map GaussianInt.toComplex = Matrix.single a b 1 by
          ext i k; simp only [Matrix.map_apply, Matrix.single_apply]; split_ifs <;> simp]
        simp [Matrix.single_mulVec, dotProduct, Function.update_apply, mul_ite]
      rw [one, one, (number_of_a_run v).1, (number_of_a_run v).2 j]
      simp; ring
    rw [r, r] at q
    exact_mod_cast (mul_left_cancel₀ (by norm_num) q : (steps w j : ℝ) = steps w' j)
  · intro h
    refine families_of_one_number_are_one_form T hT _ _ (funext fun k => ?_)
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [(number_of_a_run w).1, (number_of_a_run w').1]
    · rw [(number_of_a_run w).2 j, (number_of_a_run w').2 j, h]

/-- **6. The places are the grid.** The places that the runs which can be made reach sit one to one in the grid: the start at nought, a hop one step along its axis. What is
supposed is of which runs can be made: that the empty one can, and that a run that can be made can be made less its last hop. It is said of the marks that a run leaves
on held rings, a ring for each axis and one that no hop touches. -/
theorem the_places_are_the_grid (T : Outs (d + 1) → List (Hold (d + 1))) (hT : ∀ o, Tests (T o) o)
    (Made : List (Fin d × Bool) → Prop) (hM0 : Made []) (hMt : ∀ h w, Made (h :: w) → Made w) :
    (∀ h w w', placeOf T w = placeOf T w' → placeOf T (h :: w) = placeOf T (h :: w')) ∧
    ∃ E : {p : Quot (OneForm T) // ∃ w, Made w ∧ placeOf T w = p} → (Fin d → ℤ), Function.Injective E ∧
      E ⟨placeOf T [], [], hM0, rfl⟩ = 0 ∧
      (∀ w (hw : Made w), E ⟨placeOf T w, w, hw, rfl⟩ = steps w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)),
        E ⟨placeOf T (h :: w), h :: w, hw, rfl⟩ =
          (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + E ⟨placeOf T w, w, hMt h w hw, rfl⟩) ∧
      ∀ v, (∃ p, E p = v) ↔ ∃ w, Made w ∧ steps w = v := by
  classical
  have one := one_place_exactly_when_one_count (d := d) T hT
  refine ⟨fun h w w' q => by rw [one, steps, steps, (one _ _).1 q], ?_⟩
  have E : ∀ w (p : {p : Quot (OneForm T) // ∃ w, Made w ∧ placeOf T w = p}), placeOf T w = p.1 → steps p.2.choose = steps w := fun w p h =>
    (one _ _).1 (p.2.choose_spec.2.trans h.symm)
  refine ⟨fun p => steps p.2.choose, fun p q h => ?_, E [] _ rfl, fun w _ => E w _ rfl, fun h w hw => ?_, fun v => ⟨?_, ?_⟩⟩
  · exact Subtype.ext (p.2.choose_spec.2.symm.trans (((one _ _).2 h).trans q.2.choose_spec.2))
  · show steps _ = _ + steps _
    rw [E (h :: w) _ rfl, E w _ rfl, steps]
  · rintro ⟨p, rfl⟩; exact ⟨p.2.choose, p.2.choose_spec.1, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨placeOf T w, w, hw, rfl⟩, E w _ rfl⟩

end APFBuilder.FamiliesAsForms
