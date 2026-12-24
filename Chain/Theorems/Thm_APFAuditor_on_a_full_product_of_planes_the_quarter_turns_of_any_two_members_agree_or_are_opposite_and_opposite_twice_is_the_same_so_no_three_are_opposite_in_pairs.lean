/-
name: APFAuditor_on_a_full_product_of_planes_the_quarter_turns_of_any_two_members_agree_or_are_opposite_and_opposite_twice_is_the_same_so_no_three_are_opposite_in_pairs
title: On a full product of planes the quarter turns of any two members agree or are opposite, and opposite twice is the same, so no three are opposite in pairs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 241, 21 December 2026, Closet auditor/241, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A finite number of planes multiplied over the real numbers, each with its quarter turn.
 1. minus, square, commute, involution, identity, reading: the turns commute, each done twice turns over, and two of them agree or are opposite on a vector.
 2. toggle, uniqueSign, classification, triangle, noThree: on a vector where every two agree or are opposite, the signs come from one yes or no for each member. So of three, some two agree.
 3. insertValue, oriented, spanning, line, occurs: each such choice of signs occurs, on one complex line.
note: It is of the full product. That what several occupants hold is such a product is not said. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AFiniteProductOfPlanesWithEachMembersQuarterTurnAndTheSignsBetweenThem

set_option autoImplicit false

noncomputable section

namespace Auditor.Sectors241

open Complex

variable {k : ℕ}

theorem minus (a : Member k) (v : Space k) : J a (-v) = -J a v := by
  funext s
  cases a with
  | none => simp [J]
  | some i => by_cases h : i ∈ s <;> simp [J,h]

theorem square (a : Member k) (v : Space k) : J a (J a v) = -v := by
  funext s
  cases a with
  | none => simp [J,← mul_assoc,I_mul_I]
  | some i =>
    by_cases h : i ∈ s
    · simp [J,h,Finset.insert_erase h]
    · simp [J,h,Finset.erase_insert h]

theorem commute (a b : Member k) (v : Space k) :
    J a (J b v) = J b (J a v) := by
  funext s
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => by_cases h : j ∈ s <;> simp [J,h]
  | some i =>
    cases b with
    | none => by_cases h : i ∈ s <;> simp [J,h]
    | some j =>
      by_cases h : i = j
      · subst j; rfl
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
        simp [J,hi,hj,h,Ne.symm h,Finset.erase_insert_of_ne h,
          Finset.erase_insert_of_ne (Ne.symm h),Finset.erase_right_comm,Finset.insert_comm]

theorem involution (a b : Member k) (v : Space k) :
    J a (J b (J a (J b v))) = v := by
  rw [commute b a (J b v),square,square,neg_neg]

theorem identity (a b c : Member k) (v : Space k) :
    J a (J b (J b (J c v))) = -J a (J c v) := by
  rw [square,minus]

theorem reading (a b : Member k) (v : Space k) :
    (J a (J b v) = -v ↔ J a v = J b v) ∧
    (J a (J b v) = v ↔ J a v = -J b v) := by
  constructor
  · constructor
    · intro h
      have g := congrArg (J a) h
      rw [square,minus] at g
      exact neg_injective g.symm
    · intro h
      rw [← h,square]
  · constructor
    · intro h
      have g := congrArg (J a) h
      rw [square] at g
      exact g.symm
    · intro h
      have g := congrArg (J a) h
      rw [square,minus] at g
      exact neg_injective g.symm

theorem toggle (a b : Bool) (z : ℂ) :
    signed a z = signed (xor a b) (signed b z) := by
  cases a <;> cases b <;> simp [signed]

theorem uniqueSign {z : ℂ} (h : z ≠ 0) {a b : Bool}
    (e : signed a z = signed b z) : a = b := by
  have aux : -z ≠ z := by
    intro l
    have w : (2 : ℂ) * z = 0 := by
      rw [two_mul]
      exact (congrArg (· + z) l.symm).trans (neg_add_cancel z)
    exact h ((mul_eq_zero.mp w).resolve_left two_ne_zero)
  cases a <;> cases b <;> first | rfl | exact (aux e).elim | exact (aux e.symm).elim

theorem classification {e : Signs k} (h : occupied e) :
    e = pattern (fun i => e (some i) none) := by
  obtain ⟨v,n,r⟩ := h
  let t := fun i => e (some i) none
  have atRef (a : Member k) (s : Finset (Fin k)) :
      J a v s = signed (bit t a) (J none v s) := by
    cases a with
    | none => rfl
    | some i => exact r _ _ _
  funext a b
  have nz : J b v ≠ 0 := by
    intro z
    have eq := square b v
    rw [z] at eq
    have jz : J b (0 : Space k) = 0 := by
      funext s
      cases b <;> simp [J]
    rw [jz] at eq
    exact n (neg_eq_zero.mp eq.symm)
  obtain ⟨s,hs⟩ := Function.ne_iff.mp nz
  apply uniqueSign (z := J b v s) hs
  rw [← r a b s,atRef a s,atRef b s]
  exact toggle _ (bit t b) _

theorem insertValue (t : Fin k → Bool) (z : ℂ) (j : Fin k) (s : Finset (Fin k))
    (h : j ∉ s) : vector t z (insert j s) = -signed (t j) I * vector t z s := by
  simp only [vector,Finset.prod_insert h,mul_assoc]

theorem oriented (t : Fin k → Bool) (z : ℂ) (a : Member k) (s : Finset (Fin k)) :
    J a (vector t z) s = signed (bit t a) (I * vector t z s) := by
  cases a with
  | none => rfl
  | some i =>
    change (if i ∈ s then _ else _) = signed (t i) _
    split
    next h =>
      have e : vector t z s = -signed (t i) I * vector t z (s.erase i) := by
        simpa only [Finset.insert_erase h] using
          insertValue t z i (s.erase i) (Finset.notMem_erase i s)
      rw [e]
      cases t i <;> simp [signed,← mul_assoc,I_mul_I]
    next h =>
      rw [insertValue t z i s h]
      cases t i <;> simp [signed]

theorem spanning (t : Fin k → Bool) (v : Space k) :
    sector (pattern t) v ↔ v = vector t (v ∅) := by
  constructor
  · intro h
    funext s
    induction s using Finset.induction_on with
    | empty => simp [vector]
    | @insert i s hi ih =>
      have a := h (some i) none s
      simp only [J,hi,if_false,pattern,bit,Option.elim,Bool.xor_false] at a
      rw [insertValue t _ i s hi,← ih]
      cases ht : t i <;> simp [ht,signed] at a ⊢ <;> first | exact a | exact neg_eq_iff_eq_neg.mp a
  · intro e a b s
    rw [e,oriented,oriented]
    exact toggle _ (bit t b) _

theorem line (t : Fin k → Bool) (v : Space k) :
    sector (pattern t) v ↔ ∃! z : ℂ, v = vector t z := by
  constructor
  · intro h
    refine ⟨v ∅,(spanning _ _).mp h,fun z e => ?_⟩
    rw [e]
    simp [vector]
  · rintro ⟨z,rfl,_⟩
    apply (spanning _ _).mpr
    simp [vector]

theorem occurs (t : Fin k → Bool) : occupied (pattern t) := by
  refine ⟨vector t 1,?_,(spanning _ _).mpr ?_⟩
  · intro h
    have u := congrFun h ∅
    simp [vector] at u
  · simp [vector]

theorem triangle {e : Signs k} (h : occupied e) (a b c : Member k) :
    e a c = xor (e a b) (e b c) := by
  rw [classification h]
  generalize (fun i => e (some i) none) = t
  unfold pattern
  cases bit t a <;> cases bit t b <;> cases bit t c <;> decide

theorem noThree {e : Signs k} (h : occupied e) {a b c : Member k}
    (ab : e a b = true) (bc : e b c = true) : e a c = false := by
  rw [triangle h a b c,ab,bc]
  rfl

end Auditor.Sectors241
