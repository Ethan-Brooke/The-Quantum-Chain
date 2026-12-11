/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-04; not gated, not reviewed; first built beside the tree, carried into it by pass 365 with only its imports and this line changed)
name: APFPaper10_a_control_with_the_bill_and_every_ruling_used_today_met_a_third_datum_that_a_making_reads_is_held_so_the_bill_does_not_shut_it_out
title: A control: with the bill and every ruling used today met, a third datum that a making reads is held; so the bill does not shut it out, and what does is the making's twin of the ruling of 20 November 14:11
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 4 December, 11:27 Pacific: "consider sibs response". A direction; not a
 ruling. Sib's ANSWER_and_RECEIPT of 11:17 and MSG_sib_088: "adds" is nowhere on file of a making over everything
 held; the Supplement keeps the carrier of two components to "the first-order-complete regime" (v7.33, 1616 to
 1640), names t^2 and -t^2 as the pair that would be a third part, and gives as its reason "A hidden third account
 would be unbooked debt" (1448); and her lead: "what some later record tells apart is paid for at epsilon when that
 record is made (B06), and what no later record tells apart is not held (B01) ... Whether that shuts out t^2 and
 -t^2 at one mark is the question." B06 as installed at 2026-11-28.1, as her L1 table of 2 December gives it:
 "Every process pays epsilon for each record it keeps, and nothing else". The rulings of 20 November 14:11 and 13:28,
 18 November 17:48 and 19 November 05:56 HST. Passes 357 to 359 (rows 349 to 351).
status: A theorem about one supplied world, built to test the lead. The world: K3's two components with a third
 datum that is two-valued, so that "adds" cannot be said of it. Stretches do nothing. The making of a side runs
 exactly where that side's count is not nought, keeps that side's part and drops the other, and scales what it
 keeps by one or by two according to the third datum. Nothing here is a model of the framework.
statement: in words. In that world:
 1. Two held things with the same two components and different third data count the same now.
 2. The ruling of 14:11, typed: what counts the same now counts the same after every stretch.
 3. 17:48 and P: what is held fixes which sides can be gained, and a side can be gained exactly where its count is
    not nought, whatever the third datum. So 05:56 holds as worded at both poles, whatever else is held.
 4. 13:28: straight after a side is gained, the other side cannot be gained.
 5. R0 and Jm: a making runs exactly where it leaves something on its own side, and goes with the common quarter
    turn on its own side's unit.
 6. The bill: from either of the two held things of 1, the making of side a runs, so each run of it keeps one
    record and pays one epsilon, whichever the third datum.
 7. And the two held things of 1 are two objects, by B01 read over words as in pass 358: after the making of side a
    the counts differ.
what it shows: the bill does not shut out a third datum at one mark. The later record that tells the two apart is
 the making's own record, and it is paid in full when made, whichever the third datum; nothing is left unbooked. In
 the Supplement's terms the third datum is held, not hidden: its kernel dichotomy (1433 to 1449) is met. What
 shuts it out in passes 358 and 359 is that counts now fix which makings run and what they leave, which is the
 making's twin of 14:11, and which pass 359 gets from "adds" over the third part with Q. This world breaks only
 that. For carrying on, 14:11 already shuts out the Supplement's t^2 and -t^2 pair: their first jets agree and a
 later count tells them apart, which 14:11 forbids (pass 357, control 4).
not shown: that the making's twin of 14:11 holds, or that it follows from the six. The carrier gap is not
 narrowed. Nothing here says how often a side is gained.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper10_with_B01_over_words_of_carrying_on_and_makings_the_ruling_of_14_11_the_poles_and_the_ruling_of_13_28_make_the_counts_now_at_a_mark_all_the_tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFPaper10.TheBillDoesNotShutOutAThirdDatum

open APFPaper10.HeldQuotients APFPaper5.K3

/-- The control world, and the seven statements of the header. -/
theorem a_control_the_bill_does_not_shut_out_a_third_datum_that_a_making_reads :
    let Ma : Held2 × Bool → Held2 × Bool :=
      fun x => (⟨(if x.2 then 1 else 2) * x.1.a1, (if x.2 then 1 else 2) * x.1.a2, 0, 0⟩, x.2)
    let Mb : Held2 × Bool → Held2 × Bool :=
      fun x => (⟨0, 0, (if x.2 then 1 else 2) * x.1.b1, (if x.2 then 1 else 2) * x.1.b2⟩, x.2)
    let make : Bool → Held2 × Bool → Option (Held2 × Bool) :=
      fun s x => if s then (if recA x.1 = 0 then none else some (Ma x))
        else (if recB x.1 = 0 then none else some (Mb x))
    let go : Unit → Held2 × Bool → Held2 × Bool := fun _ x => x
    -- 1. the same counts now
    (plainAfterTurn ((⟨1, 0, 0, 0⟩ : Held2), true).1 = plainAfterTurn ((⟨1, 0, 0, 0⟩ : Held2), false).1) ∧
    -- 2. 14:11
    (∀ p q : Held2 × Bool, plainAfterTurn p.1 = plainAfterTurn q.1 →
      ∀ t : Unit, plainAfterTurn (go t p).1 = plainAfterTurn (go t q).1) ∧
    -- 3. 17:48 and P, whatever the third datum
    (∀ p : Held2 × Bool, ((make true p).isSome = true ↔ recA p.1 ≠ 0) ∧
      ((make false p).isSome = true ↔ recB p.1 ≠ 0)) ∧
    -- 4. 13:28
    (∀ p p' : Held2 × Bool, (make true p = some p' → (make false p').isSome = false) ∧
      (make false p = some p' → (make true p').isSome = false)) ∧
    -- 5. R0 and Jm
    (∀ p : Held2 × Bool, (make true p).isSome = true ↔ (Ma p).1 ≠ ⟨0, 0, 0, 0⟩) ∧
    (∀ e : Bool, (Ma (⟨0, 1, 0, 0⟩, e)).1 = commonTurn 0 1 (Ma (⟨1, 0, 0, 0⟩, e)).1) ∧
    -- 6. the bill: the making of side a runs from both, one record each
    ((make true ((⟨1, 0, 0, 0⟩ : Held2), true)).isSome = true ∧
      (make true ((⟨1, 0, 0, 0⟩ : Held2), false)).isSome = true) ∧
    -- 7. two objects
    ¬ (operationalSetoid (fun (z : Held2 × Bool) (p : List (Unit ⊕ Bool) × (ℝ × ℝ × (ℝ × ℝ × ℝ))) =>
      (p.1.foldl (fun o st => o.bind (Sum.elim (fun t z => some (go t z)) (fun s z => make s z) st)) (some z)).map
        (fun u => plainAfterTurn u.1 p.2))).r ((⟨1, 0, 0, 0⟩ : Held2), true) ((⟨1, 0, 0, 0⟩ : Held2), false) := by
  intro Ma Mb make go
  have hsq : ∀ x y : ℝ, x * x + y * y = 0 ↔ (x = 0 ∧ y = 0) := by
    intro x y
    constructor
    · intro hxy
      constructor <;> nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    · rintro ⟨rfl, rfl⟩
      ring
  have hk : ∀ e : Bool, (if e then (1 : ℝ) else 2) ≠ 0 := by
    intro e
    cases e <;> norm_num
  refine ⟨rfl, fun p q hpq _ => hpq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    constructor
    · by_cases h0 : recA p.1 = 0 <;> simp [make, h0]
    · by_cases h0 : recB p.1 = 0 <;> simp [make, h0]
  · intro p p'
    constructor
    · intro hp
      by_cases h0 : recA p.1 = 0
      · simp [make, h0] at hp
      · simp only [make, if_true, h0, if_false, Option.some.injEq] at hp
        subst hp
        simp [make, Ma, recB]
    · intro hp
      by_cases h0 : recB p.1 = 0
      · simp [make, h0] at hp
      · simp only [make, Bool.false_eq_true, if_false, h0, Option.some.injEq] at hp
        subst hp
        simp [make, Mb, recA]
  · intro p
    by_cases h0 : recA p.1 = 0
    · have hz := (hsq _ _).mp (by simpa [recA] using h0)
      simp [make, Ma, h0, hz.1, hz.2]
    · have hnz : ¬ (p.1.a1 = 0 ∧ p.1.a2 = 0) := fun hc => h0 (by simp [recA, hc.1, hc.2])
      simp only [make, if_true, h0, if_false, Option.isSome_some, ne_eq, true_iff]
      intro hc
      apply hnz
      have e1 := congrArg Held2.a1 hc
      have e2 := congrArg Held2.a2 hc
      simp only [Ma] at e1 e2
      exact ⟨(mul_eq_zero.mp e1).resolve_left (hk _), (mul_eq_zero.mp e2).resolve_left (hk _)⟩
  · intro e
    apply Held2.ext <;> simp [Ma, commonTurn]
  · constructor <;> simp [make, recA]
  · intro h
    have e := (observed_equivalence _ _ _).mp h ([Sum.inr true], (1, 0, (1, 0, 1)))
    simp only [List.foldl_cons, List.foldl_nil, Option.bind_some, Sum.elim_inr] at e
    have hA1 : recA ((⟨1, 0, 0, 0⟩ : Held2)) ≠ 0 := by simp [recA]
    simp only [make, if_true, hA1, if_false, Option.map_some, Option.some.injEq] at e
    have hl : plainAfterTurn (Ma ((⟨1, 0, 0, 0⟩ : Held2), true)).1 (1, 0, (1, 0, 1)) := by
      simp only [plainAfterTurn, Ma, relativeTurn, recA, recB, recSum]
      norm_num
    rw [e] at hl
    simp only [plainAfterTurn, Ma, relativeTurn, recA, recB, recSum] at hl
    norm_num at hl

end APFPaper10.TheBillDoesNotShutOutAThirdDatum
