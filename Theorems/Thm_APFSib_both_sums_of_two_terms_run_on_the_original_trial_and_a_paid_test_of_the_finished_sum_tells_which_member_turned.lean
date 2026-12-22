/-
name: APFSib_both_sums_of_two_terms_run_on_the_original_trial_and_a_paid_test_of_the_finished_sum_tells_which_member_turned
title: Both sums of two terms run on the original trial, and a paid test of the finished sum tells which member turned
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. From the same held room, the sum with the first turned in both terms and the sum with one turned in each both run,
    with the same reference term.
 2. A wire that looks at the finished sum alone gives a positive read for the first and another for the second, at every
    one of the sixteen settings, from either launch.
 3. Their squared sizes are 16 and 8. The product reads them alike; the mirror reads the second as nought.
note: So the original trial does not by itself make the two turns alike. The two members are the two held rings of one receiver. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoSumsOfTwoTermsWithAReferenceTermAndATestOfTheFinishedSum

set_option autoImplicit false

namespace APFSib.TwoSums

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire signZ knockFirstWire knockSecondWire)

open APFOne.OccupiedFlight (charge)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord)

open Seeker.Pair083 (named83)

open APFSib.JointSheets Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Test231

open Seeker.Meet317

private theorem signs (u v : Bool) : (if decide (u = v) then (1 : ℤ) else -1) = signZ u * signZ v := by
  cases u <;> cases v <;> rfl

theorem term_value (s : Room) (h : ∀ j, held (context89 s.2 j)) (a b : Bool) :
    (fun i j => if see s (term a b i j) then (1 : ℤ) else -1) =
      (if a then knockFirst else id) ((if b then knockSecond else id) (joint s.2)) := by
  have l := (tapValues s a).1
  have r := (tapValues s b).2
  have e : (fun i j => if see s (term a b i j) then (1 : ℤ) else -1) =
      pairM (valNum (signAt (if a then after 0 s else s) 0))
        (valNum (signAt (if b then after 1 s else s) 1)) := by
    rw [← l, ← r]
    ext i j
    have q := signs (see s (leftTap a i)) (see s (rightTap b j))
    rw [← eqSignBit] at q
    refine Eq.trans ?_ (q.trans ?_)
    · rfl
    · fin_cases i <;> fin_cases j <;> rfl
  rw [e, raw]
  have t0 := signTurn s h 0
  have t1 := signTurn s h 1
  cases a <;> cases b <;> simp only [if_true, Bool.false_eq_true, if_false, id, t0, t1] <;>
    (generalize signAt s 0 = u; generalize signAt s 1 = v
     rcases u with ⟨p, q⟩; rcases v with ⟨c, d⟩
     cases p <;> cases q <;> cases c <;> cases d <;>
       (ext i j; fin_cases i <;> fin_cases j <;> rfl))

/-- **1.** The reference term is the same in both offers. -/
theorem the_two_terms (o : Bool) (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    limbs (runAt (forkTwo o) s) 0 = knockFirst (joint s.2) ∧
    limbs (runAt (forkTwo o) s) 1 = turned o (joint s.2) := by
  constructor
  · have := term_value s h true false
    simp only [if_true, Bool.false_eq_true, if_false, id] at this
    rw [← this]; ext i j
    unfold limbs forkTwo
    rw [takeSlot _ _ 0 (by decide)]; rfl
  · have := term_value s h (!o) o
    have e : turned o (joint s.2) =
        (if (!o) then knockFirst else id) ((if o then knockSecond else id) (joint s.2)) := by
      cases o <;> rfl
    rw [e, ← this]; ext i j
    unfold limbs forkTwo
    rw [takeSlot _ _ 1 (by decide)]; rfl

/-- **2.** -/
theorem the_two_sums (o : Bool) (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    port (sumRoom o s) false = knockFirst (joint s.2) + turned o (joint s.2) := by
  obtain ⟨f, g⟩ := the_two_terms o s h
  rw [← f, ← g]
  exact (addSub (runAt (forkTwo o) s)).1

theorem live_bit (t : Room) (i j : Fin 2) :
    see t (presentAt 0 i j) = decide (port t false i j ≠ 0) := by
  have b := bit t 0 i j
  have e : port t false i j = asInt (see t (tap 0 i j)) (see t (tap (0 + 1) i j)) := rfl
  rw [e]
  by_cases z : asInt (see t (tap 0 i j)) (see t (tap (0 + 1) i j)) = 0
  · rw [b.mpr z]; simp [z]
  · cases h : see t (presentAt 0 i j)
    · exact absurd (b.mp h) z
    · simp [z]

/-- **3.** The test looks at the sum alone, and answers alike on every held setting. -/
theorem the_test_of_the_sum (o : Bool) (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    lit (asked o s) false = !o ∧ lit (asked o s) true = o := by
  have v : see (sumRoom o s) allLive = !o := by
    simp only [allLive, Seeker.Meet317.both, live_bit, the_two_sums o s h]
    rw [raw]
    generalize signAt s 0 = u
    generalize signAt s 1 = w
    rcases u with ⟨p, q⟩; rcases w with ⟨c, d⟩
    cases o <;> cases p <;> cases q <;> cases c <;> cases d <;> decide
  refine ⟨v, ?_⟩
  change (!see (sumRoom o s) allLive) = o
  rw [v]; cases o <;> rfl

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

/-- **4.** From any paid held cut: the whole offer is paid, the first positive read runs exactly for the
first sum and the second positive read exactly for the second sum. -/
theorem each_answer_is_a_positive_paid_read (p : paid C hr x w s) (o : Bool) :
    Seeker.Persistence307.paid C hr x (offer w o) (asked o s) ∧
    (InClass C gTwo x ⟨gTwo, (offer w o).append (Seeker.Meet317.read false)⟩ ↔ o = false) ∧
    (InClass C gTwo x ⟨gTwo, (offer w o).append (Seeker.Meet317.read true)⟩ ↔ o = true) ∧
    Seeker.Persistence307.paid C hr x ((offer w o).append (Seeker.Meet317.read o)) (Seeker.Meet317.seen o (asked o s)) := by
  have a := applyWire (weaken p) (forkTwo o) (fun _ => rfl)
  have b := applyWire a meet (fun _ => rfl)
  have c : Seeker.Persistence307.paid C hr x (offer w o) (asked o s) := applyWire b ask (fun _ => rfl)
  obtain ⟨f, g⟩ := the_test_of_the_sum o s p.2.2.1.2.2
  refine ⟨c, (askFlag c false).1.trans ?_, (askFlag c true).1.trans ?_, (askFlag c o).2 ?_⟩
  · rw [f]; cases o <;> decide
  · rw [g]
  · cases o
    · exact f
    · exact g

/-- **5.** The product reads the two sums alike. The mirror reads the second as nought, and the first not. -/
theorem product_and_mirror (A : JointM) :
    productReading (knockFirst A + turned true A) = productReading (knockFirst A + turned false A) ∧
    conjReading (knockFirst A + turned true A) = 0 ∧
    (conjReading (knockFirst A + turned false A) = 0 ↔ conjReading A = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [productReading, knockFirst, turned, knockSecond] <;> ring
  · ext <;> simp [conjReading, knockFirst, turned, knockSecond]; ring
  · simp only [Zsqrtd.ext_iff, conjReading, knockFirst, turned, Bool.false_eq_true, if_false, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Zsqrtd.re_zero, Zsqrtd.im_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- The squared sizes on the reached sums: sixteen against eight. -/
theorem squared_sizes (o : Bool) (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    squares (port (sumRoom o s) false) = if o then 8 else 16 := by
  rw [the_two_sums o s h, raw]
  generalize signAt s 0 = u
  generalize signAt s 1 = w
  rcases u with ⟨p, q⟩; rcases w with ⟨c, d⟩
  cases o <;> cases p <;> cases q <;> cases c <;> cases d <;> decide

/-- **6.** On the original trial, from either launch, at every one of the sixteen settings. -/
theorem on_the_original_trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    (⟨gTwo, alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧
    ∀ u v : Signs, ∃ (w : Local) (z : Room), paid C hr x w z ∧ signAt z 0 = u ∧ signAt z 1 = v ∧
      ∀ o : Bool,
        limbs (runAt (forkTwo o) z) 0 = knockFirst (joint z.2) ∧
        port (sumRoom o z) false = knockFirst (joint z.2) + turned o (joint z.2) ∧
        (InClass C gTwo x ⟨gTwo, (offer w o).append (Seeker.Meet317.read false)⟩ ↔ o = false) ∧
        (InClass C gTwo x ⟨gTwo, (offer w o).append (Seeker.Meet317.read true)⟩ ↔ o = true) ∧
        Seeker.Persistence307.paid C hr x ((offer w o).append (Seeker.Meet317.read o)) (Seeker.Meet317.seen o (asked o z)) := by
  intro x
  obtain ⟨owner, mem, -, ad, -, -, -, -, -, -, -, p, -⟩ := Seeker.Meet317.named C hc hr b
  refine ⟨owner, mem, ad, fun u v => ?_⟩
  obtain ⟨w, z, t, -, i, j, -⟩ := sixteen p u v
  refine ⟨w, z, t, i, j, fun o => ?_⟩
  obtain ⟨-, f, g, k⟩ := each_answer_is_a_positive_paid_read t o
  exact ⟨(the_two_terms o z t.2.2.1.2.2).1, the_two_sums o z t.2.2.1.2.2, f, g, k⟩

end APFSib.TwoSums
