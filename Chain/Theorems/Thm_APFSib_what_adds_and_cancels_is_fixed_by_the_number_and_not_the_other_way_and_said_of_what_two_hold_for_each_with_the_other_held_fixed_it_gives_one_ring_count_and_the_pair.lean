/-
name: APFSib_what_adds_and_cancels_is_fixed_by_the_number_and_not_the_other_way_and_said_of_what_two_hold_for_each_with_the_other_held_fixed_it_gives_one_ring_count_and_the_pair
title: What adds and cancels is fixed by the number, and not the other way; and said of what two hold, for each with the other held fixed, it gives one ring count and the pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, this is additivity (Closet sib/Research/This_is_additivity_2026-12-23), on the author's words to him of 11:15, 23 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 "Adds" is the installed sentence on oriented multiplicity: marks of one kind side by side add, and a mark beside its reverse leaves nothing.
 1. read_off_the_number, fixed_by_the_number: a reading that adds is so many of two states at each way, and so is fixed by the number.
 2. fixed_is_less_than_adding: the cube of the number is fixed by it, cancels, and does not add.
 3. one_count_from_additivity: if what two hold adds in the family of each, the other held fixed, there is one count of rings for all pairs.
 4. the_pair_from_additivity: if also a quarter turn of a mark of either is a quarter turn of what they hold, and one with one is one, it is the product of the two numbers.
 5. with_names_it_is_not: the table with a pair missing adds only if the rings have names.
note: That the sentence may be said of what two hold together, with the other held fixed, is not given by the installed words, and is not shown here. K1 has it for one occupant's own families. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AFamilyOfMarksOfNoNamesItsNumberAndWhatAddsAndCancels
import Theorems.Thm_APFSib_if_what_is_read_of_two_is_fixed_by_the_number_that_each_holds_every_ring_of_the_one_has_as_many_rings_with_every_ring_of_the_other_and_with_the_fewest_it_is_one
import Definitions.Def_APFSib_AnyCountOfRingsBetweenEachRingOfTheOneAndEachOfTheOther

set_option autoImplicit false

namespace APFSib.ThisIsAdditivity

open APFSib.Proposition APFSib.EachWithEach

variable {W : Type} [DecidableEq W]

theorem number_cons (k : Kind W) (s : Family W) (i : W) : number (k ::ₘ s) i = (if k.1 = i then num k.2 else 0) + number s i := by
  simp [number]

section

variable {G : Type} [AddCommGroup G]

/-- **1. What adds is read off the number,** and is so many of the first state and so many of the second at each way. -/
theorem read_off_the_number [Fintype W] (F : Family W → G) (h : Adds F) (s : Family W) :
    F s = ∑ i, ((number s i).re • F {(i, (false, false))} + (number s i).im • F {(i, (true, false))}) := by
  have zero : F 0 = 0 := by have := h.add 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  have rev : ∀ i q, F {(i, reverse q)} = -F {(i, q)} := fun i q => by
    have := h.nothing i q; rw [h.add] at this; exact (neg_eq_of_add_eq_zero_right this).symm
  induction s using Multiset.induction_on with
  | empty => simp [number, zero]
  | cons k s ih =>
    obtain ⟨j, q⟩ := k
    rw [← Multiset.singleton_add, h.add, ih, Multiset.singleton_add]
    have one : F {(j, q)} = ∑ i, ((if j = i then num q else 0 : GaussianInt).re • F {(i, (false, false))} +
        (if j = i then num q else 0 : GaussianInt).im • F {(i, (true, false))}) := by
      rw [Finset.sum_eq_single j (fun i _ ne => by simp [Ne.symm ne]) (by simp), if_pos rfl]
      obtain ⟨a, b⟩ := q
      have r₁ : F {(j, (true, true))} = -F {(j, (false, false))} := rev j (false, false)
      have r₂ : F {(j, (false, true))} = -F {(j, (true, false))} := rev j (true, false)
      cases a <;> cases b
      · show _ = (1 : ℤ) • _ + (0 : ℤ) • _; rw [one_smul, zero_smul, add_zero]
      · show _ = (0 : ℤ) • _ + (-1 : ℤ) • _; rw [r₂, neg_smul, one_smul, zero_smul, zero_add]
      · show _ = (0 : ℤ) • _ + (1 : ℤ) • _; rw [one_smul, zero_smul, zero_add]
      · show _ = (-1 : ℤ) • _ + (0 : ℤ) • _; rw [r₁, neg_smul, one_smul, zero_smul, add_zero]
    rw [one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [number_cons]
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, add_smul]
    abel

/-- **2. So it is fixed by the number.** -/
theorem fixed_by_the_number [Fintype W] (F : Family W → G) (h : Adds F) (s t : Family W) (e : number s = number t) : F s = F t := by
  rw [read_off_the_number F h s, read_off_the_number F h t, e]

/-- **3. It is less than additivity.** A reading can be fixed by the number, and cancel, and not add: the cube of the number (after Void). -/
theorem fixed_is_less_than_adding : ∃ F : Family Unit → GaussianInt, (∀ s t, number s = number t → F s = F t) ∧
    (∀ i q, F ({(i, q)} + {(i, reverse q)}) = 0) ∧ ¬ ∀ s t, F (s + t) = F s + F t := by
  refine ⟨fun s => number s () ^ 3, fun s t e => by simp only [e], fun i q => ?_, fun h => ?_⟩
  · obtain ⟨a, b⟩ := q; cases a <;> cases b <;> simp [number, reverse, num]
  · have := h {((), (false, false))} {((), (false, false))}
    revert this; simp [number, num]; decide

end

variable {A B : Type} [Fintype A] [Fintype B] {V : Fin 2 → Type} [∀ t, DecidableEq (V t)] [∀ t, Fintype (V t)]

theorem its_number {C X : Type} [Fintype C] [DecidableEq X] (u : C → X) (x : C → Bool × Bool) : number (family u x) = alone u x := by
  funext i
  unfold number family alone
  rw [Multiset.map_map]
  rfl

/-- **4. Each with each, from additivity.** Let what is read of the two be read of their two families, adding in each with the other held
fixed. Then there is one count for all. -/
theorem one_count_from_additivity [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] (w : A → B → GaussianInt) (i : V 0) (j : V 1)
    (J : Family (V 0) → Family (V 1) → (V 0 → V 1 → GaussianInt)) (one : ∀ t, Adds fun s => J s t) (other : ∀ s, Adds (J s))
    (is : ∀ u x v y, EachWithEach.read w u x v y = J (family u x) (family v y)) : ∃ c, w = fun _ _ => c := by
  refine (EachWithEach.exactly (W := V) w i j).1 ⟨fun u u' x x' v y e => ?_, fun u x v v' y y' e => ?_⟩
  · rw [is, is]; exact fixed_by_the_number _ (one _) _ _ (by rw [its_number, its_number, e])
  · rw [is, is]; exact fixed_by_the_number _ (other _) _ _ (by rw [its_number, its_number, e])

/-- **5. The pair, from additivity.** Let it add in each, let a quarter turn of a mark of either be the quarter turn of what they hold, and let
one with one be one. Then what they hold is the product of their two numbers. -/
theorem the_pair_from_additivity (J : Family (V 0) → Family (V 1) → (V 0 → V 1 → GaussianInt)) (one : ∀ t, Adds fun s => J s t)
    (other : ∀ s, Adds (J s)) (turn₁ : ∀ k t, J {(k, (true, false))} t = fun i j => I * J {(k, (false, false))} t i j)
    (turn₂ : ∀ s l, J s {(l, (true, false))} = fun i j => I * J s {(l, (false, false))} i j)
    (single : ∀ k l, J {(k, (false, false))} {(l, (false, false))} = fun i j => if k = i ∧ l = j then 1 else 0)
    (s : Family (V 0)) (t : Family (V 1)) (i : V 0) (j : V 1) : J s t i j = number s i * number t j := by
  have as_turns : ∀ c z : GaussianInt, c.re • z + c.im • (I * z) = c * z := by
    intro c z; ext <;> simp [I]
  have step₂ : ∀ k, J {(k, (false, false))} t i j = if k = i then number t j else 0 := by
    intro k
    have e := congrFun (congrFun (read_off_the_number (J {(k, (false, false))}) (other _) t) i) j
    rw [e]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, turn₂, single, as_turns]
    by_cases h : k = i <;> simp [h]
  have e := congrFun (congrFun (read_off_the_number (fun s => J s t) (one t) s) i) j
  have e' : J s t i j = _ := e
  rw [e']
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, turn₁, as_turns, step₂]
  simp

/-- **6. The table with a pair missing is not read of the families.** It adds ring by ring, and it needs the rings to have names. -/
theorem with_names_it_is_not : ¬ ∃ J : Family Unit → Family Unit → (Unit → Unit → GaussianInt), (∀ t, Adds fun s => J s t) ∧ (∀ s, Adds (J s)) ∧
    ∀ u x v y, EachWithEach.read (W := fun _ => Unit) twice u x v y = J (family u x) (family v y) := by
  rintro ⟨J, a, b, c⟩
  obtain ⟨d, hd⟩ := one_count_from_additivity (V := fun _ => Unit) twice () () J a b c
  have p := congrFun (congrFun hd 0) 0
  have q := congrFun (congrFun hd 0) 1
  exact absurd (p.trans q.symm) (by decide)

end APFSib.ThisIsAdditivity
