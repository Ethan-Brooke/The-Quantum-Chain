/-
name: APFBuilder_With_an_object_what_can_follow_it_objects_no_record_tells_apart_are_one_families_of_one_number_are_one_and_the_places_runs_of_hops_reach_on_held_rings_are_the_grid
title: With an object what can follow it, objects no record tells apart are one, families of one number are one, and the places runs of hops reach on held rings are the grid
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, call 7 derived on held rings (Closet builder/661), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. objects_no_record_tells_apart_are_one, fixed_by_the_number, it_tells_every_reading.
 2. a_record_reads_only_oriented_multiplicity, families_of_one_drawing_are_one_on_held_rings, families_of_one_number_are_one_on_held_rings.
 3. number_of_a_run, one_place_exactly_when_one_count, the_places_are_the_grid_on_held_rings.
note: A record is any that a later question could leave, not only one kept already. A place is read as what can follow the marks a run of hops leaves on held rings, a ring for each axis and one that no hop touches. That the places of the physical grid are such is not shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatCanFollowAFamilyOfReadingsAndARecordOfItAndTheMarksThatARunOfHopsLeavesOnHeldRingsAndThePlaceItReaches

set_option autoImplicit false

namespace APFBuilder.Derived661

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFOriented APFOccupant.AnyRings APFSib.NoRepeats

variable {n : ℕ}

/-- **1. Objects no record tells apart are one.** With the object what can follow it, and a record any that a later question could leave, call 7's sentence is a
theorem. -/
theorem objects_no_record_tells_apart_are_one (o o' : Later n → ℝ) (h : ∀ k, tells k o = tells k o') : o = o' := by
  classical
  funext x
  have q := h (x, o' x)
  simp only [tells, decide_eq_decide] at q
  simpa using q

/-- **2. What can follow is fixed by the number.** Families of one number are paid alike by every question, after every merged run. -/
theorem fixed_by_the_number (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n)) (h : famNum P = famNum P') :
    whatFollows e T P = whatFollows e T P' := by
  funext x
  rw [whatFollows, whatFollows, paidAt_eq e T hT, paidAt_eq e T hT, endsAfter_num, endsAfter_num, h]

/-- **3. And it tells the number, up to one phase over all of it:** where two families have one object, every reading of the one between two ends is the other's. -/
theorem it_tells_every_reading (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (P P' : List (Outs n))
    (h : whatFollows e T P = whatFollows e T P') (A : Matrix (Fin n) (Fin n) GaussianInt) (hA : Aᴴ = A) :
    twoEnded (famNum P) (famNum P) (A.map GaussianInt.toComplex) = twoEnded (famNum P') (famNum P') (A.map GaussianInt.toComplex) := by
  have pay : ∀ L S, paidAt e T L P S = paidAt e T L P' S := fun L S => by
    have q := congrFun h ([[]], L, S)
    simp only [whatFollows] at q
    rw [paidAt_eq e T hT, paidAt_eq e T hT, endsAfter_num, endsAfter_num] at q
    have one : APFSib.K2OnTheOccupant.runNum ([[]] : Branch n) = 1 := by simp [APFSib.K2OnTheOccupant.runNum, ract]
    rw [one, Matrix.one_mulVec, Matrix.one_mulVec, ← paidAt_eq e T hT, ← paidAt_eq e T hT] at q
    exact q
  have read : ∀ S, twoEnded (famNum P) (famNum P) (APFSib.K2OnTheOccupant.runNum S) = twoEnded (famNum P') (famNum P') (APFSib.K2OnTheOccupant.runNum S) := fun S => by
    have q := pay 0 S
    rw [paidAt_eq e T hT, paidAt_eq e T hT] at q
    simpa using mul_left_cancel₀ he.ne' q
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

theorem number_of_a_context (c : CtxN n) (k : Fin n) : ((numN (waysN c) k : GaussianInt) : ℂ) = (1 + Complex.I) * phases (outsOf c) k := by
  have : numN (waysN c) k = ⟨APFMark.Inside.signZ ((c k).2 3), APFMark.Inside.signZ ((c k).2 7)⟩ := by
    simp only [numN, waysN, Fintype.sum_prod_type, Fintype.sum_bool]
    cases (c k).2 3 <;> cases (c k).2 7 <;> simp
  have two : ∀ a b : Bool, (((⟨APFMark.Inside.signZ a, APFMark.Inside.signZ b⟩ : GaussianInt)) : ℂ) = (1 + Complex.I) * ph a b := fun a b => by
    cases a <;> cases b <;> apply Complex.ext <;> simp [ph, APFMark.Inside.signZ, GaussianInt.toComplex_def']
  rw [this]
  exact two _ _

/-- **4. The number of a family of contexts,** its members side by side, is the older ends' number of its drawing, up to the one factor they write it with. -/
theorem number_of_a_family (F : SetFamily n) (k : Fin n) :
    ((numN (setDrawing F) k : GaussianInt) : ℂ) = (1 + Complex.I) * famNum (together F) k := by
  have l : ∀ L : List (Outs n), (L.map phases).sum k = (L.map fun o => phases o k).sum := fun L => by
    induction L with
    | nil => rfl
    | cons o L ih => simp [ih]
  rw [APFSib.NoRepeats.a_familys_number_is_its_members_sum, Finset.sum_apply, map_sum, famNum, l, together, List.map_map, Finset.sum_map_toList, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => number_of_a_context c k

theorem one_number_there (F F' : SetFamily n) (h : numN (setDrawing F) = numN (setDrawing F')) : famNum (together F) = famNum (together F') := by
  have ne : (1 + Complex.I) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  funext k
  exact mul_left_cancel₀ ne (by rw [← number_of_a_family, ← number_of_a_family, h])

/-- **5. A record reads a family only through its oriented multiplicity:** any record that a later question could leave, of what can follow the family. The older ends
took this beside call 7. -/
theorem a_record_reads_only_oriented_multiplicity (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (k : Later n × ℝ) (F F' : SetFamily n)
    (h : omult oppN (setDrawing F) = omult oppN (setDrawing F')) : tells k (familyObject e T F) = tells k (familyObject e T F') := by
  rw [familyObject, familyObject, fixed_by_the_number e T hT _ _ (one_number_there F F' ((one_number_exactly_when_one_oriented_multiplicity _ _).2 h))]

/-- **6. One drawing, one object.** The older end for families at a place, with the object what can follow the family, and its two premises on records proved. -/
theorem families_of_one_drawing_are_one_on_held_rings (e : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n)
    (h : setDrawing F = setDrawing F') : familyObject e T F = familyObject e T F' :=
  families_with_one_drawing_are_one_in_the_sentences_scope (fun _ => True) (familyObject e T) tells objects_no_record_tells_apart_are_one
    (fun k F F' _ _ q => a_record_reads_only_oriented_multiplicity e T hT k F F' q) F F' trivial trivial h

/-- **7. One number, one object,** likewise. And one object has one number, up to a phase over all of it: every reading of the one is the other's. -/
theorem families_of_one_number_are_one_on_held_rings (e : ℝ) (he : 0 < e) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F F' : SetFamily n) :
    (numN (setDrawing F) = numN (setDrawing F') → familyObject e T F = familyObject e T F') ∧
    (familyObject e T F = familyObject e T F' → ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A →
      twoEnded (famNum (together F)) (famNum (together F)) (A.map GaussianInt.toComplex) =
        twoEnded (famNum (together F')) (famNum (together F')) (A.map GaussianInt.toComplex)) :=
  ⟨APFSib.NoRepeats.k3s_end_at_a_place_in_the_sentences_scope (fun _ => True) (familyObject e T) tells objects_no_record_tells_apart_are_one
    (fun k F F' _ _ q => a_record_reads_only_oriented_multiplicity e T hT k F F' q) F F' trivial trivial,
    fun h A hA => it_tells_every_reading e he T hT _ _ h A hA⟩

variable {d : ℕ}

theorem number_on_one_ring (k : Fin n) (s : Bool) : famNum (onOneRing k s) = Pi.single k (if s then -2 else 2) := by
  funext r
  by_cases h : r = k
  · subst h
    cases s <;> simp [famNum, onOneRing, phases, ph] <;> norm_num
  · simp [famNum, onOneRing, phases, ph, h]

theorem number_of_a_hop (h : Fin d × Bool) (j : Fin d) :
    famNum (markOf h) 0 = 0 ∧ famNum (markOf h) j.succ = 2 * (((if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1 : Fin d → ℤ) j : ℤ) : ℂ) := by
  obtain ⟨i, s⟩ := h
  rw [markOf, number_on_one_ring]
  refine ⟨Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm _, ?_⟩
  by_cases q : j = i
  · subst q; cases s <;> simp
  · cases s <;> simp [q]

/-- **8. The number of a run of hops:** two on the ring no hop touches, and on each axis' ring twice how far the run goes along it. -/
theorem number_of_a_run (w : List (Fin d × Bool)) : famNum (marksOf w) 0 = 2 ∧ ∀ j : Fin d, famNum (marksOf w) j.succ = 2 * ((steps w j : ℤ) : ℂ) := by
  have go : ∀ v : List (Fin d × Bool), famNum (v.flatMap markOf) 0 = 0 ∧ ∀ j : Fin d, famNum (v.flatMap markOf) j.succ = 2 * ((steps v j : ℤ) : ℂ) := fun v => by
    induction v with
    | nil => simp [famNum, steps]
    | cons h v ih =>
      rw [List.flatMap_cons, APFSib.K2OnTheOccupant.famNum_append]
      refine ⟨by rw [Pi.add_apply, (number_of_a_hop h ⟨h.1, h.1.2⟩).1, ih.1, add_zero], fun j => ?_⟩
      rw [Pi.add_apply, (number_of_a_hop h j).2, ih.2 j, steps, Pi.add_apply]
      push_cast; ring
  rw [marksOf, APFSib.K2OnTheOccupant.famNum_append, number_on_one_ring]
  refine ⟨by simp [(go w).1], fun j => by simp [(go w).2 j]⟩

/-- **9. One place exactly when one count along every axis.** Nothing is taken of places, of records or of runs that come back. -/
theorem one_place_exactly_when_one_count (e : ℝ) (he : 0 < e) (T : Outs (d + 1) → List (Hold (d + 1))) (hT : ∀ o, Tests (T o) o) (w w' : List (Fin d × Bool)) :
    placeOf e T w = placeOf e T w' ↔ steps w = steps w' := by
  constructor
  · intro h
    funext j
    have q := it_tells_every_reading e he T hT _ _ h (Matrix.single 0 j.succ 1 + Matrix.single j.succ 0 1)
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
    refine fixed_by_the_number e T hT _ _ (funext fun k => ?_)
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [(number_of_a_run w).1, (number_of_a_run w').1]
    · rw [(number_of_a_run w).2 j, (number_of_a_run w').2 j, h]

theorem steps_are_the_drawing (w : List (Fin d × Bool)) (j : Fin d) : steps w j = omult hopBack (runDrawing w) (j, true) := by
  induction w with
  | nil => simp [steps, omult, runDrawing]
  | cons h w ih =>
    obtain ⟨i, s⟩ := h
    rw [steps, Pi.add_apply, ih]
    simp only [omult, runDrawing, hopBack, List.count_cons, Bool.not_true]
    by_cases q : j = i
    · subst q; cases s <;> simp <;> ring
    · have q' : i ≠ j := fun z => q z.symm
      cases s <;> simp [q, q']

/-- **10. The older grid's end, on held rings, with its premises proved.** A place is what can follow the marks a run of hops leaves. The places that the runs which
can be made reach sit one to one in the grid: the start at nought, a hop one step along its axis. Call 7's sentence, that a record reads a run only through its
oriented multiplicity, and that runs to one place have one count, were premises there and are theorems here. What is still supposed is of which runs can be made:
that the empty one can, and that a run that can be made can be made less its last hop. -/
theorem the_places_are_the_grid_on_held_rings (e : ℝ) (he : 0 < e) (T : Outs (d + 1) → List (Hold (d + 1))) (hT : ∀ o, Tests (T o) o)
    (Made : List (Fin d × Bool) → Prop) (hM0 : Made []) (hMt : ∀ h w, Made (h :: w) → Made w) :
    (∀ h w, placeOf e T (h :: w) = hopOn e T h (placeOf e T w)) ∧
    ∃ E : {p : Later (d + 1) → ℝ // ∃ w, Made w ∧ placeOf e T w = p} → (Fin d → ℤ), Function.Injective E ∧
      E ⟨placeOf e T [], [], hM0, rfl⟩ = 0 ∧
      (∀ w (hw : Made w), E ⟨placeOf e T w, w, hw, rfl⟩ = steps w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)),
        E ⟨placeOf e T (h :: w), h :: w, hw, rfl⟩ =
          (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + E ⟨placeOf e T w, w, hMt h w hw, rfl⟩) ∧
      ∀ v, (∃ p, E p = v) ↔ ∃ w, Made w ∧ steps w = v := by
  classical
  have hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), placeOf e T (h :: w) = hopOn e T h (placeOf e T w) := fun h w => by
    have q : ∃ v, placeOf e T v = placeOf e T w := ⟨w, rfl⟩
    rw [hopOn, dif_pos q, one_place_exactly_when_one_count e he T hT, steps, steps,
      (one_place_exactly_when_one_count e he T hT _ _).1 q.choose_spec]
  refine ⟨hrs, ?_⟩
  obtain ⟨E, i, z, c, h, s⟩ := APFOne.GridWithAnEdge.the_places_runs_that_can_be_made_reach_sit_one_to_one_in_the_grid (hopOn e T) (placeOf e T []) (placeOf e T) steps rfl hrs rfl
    (fun _ _ => rfl) Made hM0 hMt tells objects_no_record_tells_apart_are_one
    (fun k w w' _ _ q => by
      rw [(one_place_exactly_when_one_count e he T hT w w').2 (funext fun j => by rw [steps_are_the_drawing, steps_are_the_drawing, q])])
    (fun w w' _ _ q => (one_place_exactly_when_one_count e he T hT w w').1 q)
  refine ⟨E, i, z, c, fun k w hw => ?_, s⟩
  rw [c (k :: w) hw, c w (hMt k w hw), steps]

end APFBuilder.Derived661
