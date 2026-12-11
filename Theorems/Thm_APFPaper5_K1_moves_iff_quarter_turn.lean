/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_moves_iff_quarter_turn
title: A rearrangement of a finite region's distinctions moves every record one opposition away, and not back in two steps, exactly when it is the quarter turn of one pair and leaves the rest
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: ordinary mathematics on Def_APFPaper5_K1_Moves, Def_APFPaper5_K1_PairParity and
 Def_APFPaper5_K1_AlignmentCount. Sentence IV of NOTE_derivation_pass_35_2026-11-13 is the hypothesis; it is a
 named hypothesis and is not in FOUNDATION_INPUTS. Paper 5 Supplement v7.33:1714-1723 (the quarter turn in the
 two-component model, and the control that a pair {I, -I} gives none).
consumes_inputs: none.
named_hypotheses: MovesOneAway and TwoStepsNotBack (sentence IV), in quarter_turn_of_moves and
 moves_iff_quarter_turn.
statement: (overlap_turn_one_over) a record and the same record with one distinction turned over have overlap
 equal to the number of distinctions less two. (quarterOn_apply) what the quarter turn of a pair does, place
 by place. (quarterOn_moves_one_away, quarterOn_two_steps_turn_both_over, quarterOn_two_steps_not_back) it
 moves every record one opposition away; two steps turn both distinctions of the pair over; so two steps are
 never back. (quarter_turn_of_moves) a rearrangement with turn-overs that moves every record one opposition
 away, and is never back in two steps, exchanges exactly two distinctions, turns exactly one of the two over,
 and leaves every other distinction as it was. (moves_iff_quarter_turn) the two are equivalent.
reading: with a hold a rearrangement (pass 41), sentence IV leaves one kind of hold: the quarter turn of one
 pair. One distinction cannot do it. Nothing else can be going on at the same time.
not_claimed: that any hold moves; that IV is derivable; that the grain of a move is one opposition for a
 reason given by the inputs; anything continuous.
-/
import Definitions.Def_APFPaper5_K1_Moves
import Theorems.Thm_APFPaper5_K1_keeps_relations_iff_rearranged

set_option autoImplicit false
namespace APFPaper5.K1

theorem overlap_turn_one_over {D : Type*} [Fintype D] [DecidableEq D] (v : D → Bool) (c : D) :
    overlapOn Finset.univ v (Function.update v c (!(v c)))
      = ((Finset.univ : Finset D).card : ℝ) - 2 := by
  rw [overlap_update, overlap_of_same_alignment, side_not]
  have e : side (v c) * (-side (v c) - side (v c)) = -2 * (side (v c) * side (v c)) := by ring
  rw [e, side_mul_self]
  ring

theorem quarterOn_apply {D : Type*} [DecidableEq D] (d1 d2 : D) (hne : d1 ≠ d2) (v : D → Bool) :
    quarterOn d1 d2 v d1 = !(v d2) ∧ quarterOn d1 d2 v d2 = v d1 ∧
      ∀ d : D, d ≠ d1 → d ≠ d2 → quarterOn d1 d2 v d = v d := by
  refine ⟨?_, ?_, fun d h1 h2 => ?_⟩
  · show xor (Function.update (fun _ => false) d1 true d1) (v (Equiv.swap d1 d2 d1)) = !(v d2)
    rw [Function.update_self, Equiv.swap_apply_left]
    cases v d2 <;> rfl
  · show xor (Function.update (fun _ => false) d1 true d2) (v (Equiv.swap d1 d2 d2)) = v d1
    rw [Function.update_of_ne (fun h => hne h.symm), Equiv.swap_apply_right]
    cases v d1 <;> rfl
  · show xor (Function.update (fun _ => false) d1 true d) (v (Equiv.swap d1 d2 d)) = v d
    rw [Function.update_of_ne h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
    cases v d <;> rfl

theorem quarterOn_moves_one_away {D : Type*} [Fintype D] [DecidableEq D] (d1 d2 : D)
    (hne : d1 ≠ d2) : MovesOneAway (quarterOn d1 d2) := by
  intro v
  obtain ⟨h1, h2, h3⟩ := quarterOn_apply d1 d2 hne v
  by_cases hv : v d1 = v d2
  · have e : quarterOn d1 d2 v = Function.update v d1 (!(v d1)) := by
      funext d
      by_cases hd1 : d = d1
      · rw [hd1, Function.update_self, h1, hv]
      · rw [Function.update_of_ne hd1]
        by_cases hd2 : d = d2
        · rw [hd2, h2, hv]
        · exact h3 d hd1 hd2
    rw [e, overlap_turn_one_over]
  · have hv' : v d1 = !(v d2) := bool_ne_not (v d1) (v d2) hv
    have e : quarterOn d1 d2 v = Function.update v d2 (!(v d2)) := by
      funext d
      by_cases hd2 : d = d2
      · rw [hd2, Function.update_self, h2, hv']
      · rw [Function.update_of_ne hd2]
        by_cases hd1 : d = d1
        · rw [hd1, h1, hv']
        · exact h3 d hd1 hd2
    rw [e, overlap_turn_one_over]

theorem quarterOn_two_steps_turn_both_over {D : Type*} [DecidableEq D] (d1 d2 : D) (hne : d1 ≠ d2)
    (v : D → Bool) :
    quarterOn d1 d2 (quarterOn d1 d2 v) d1 = !(v d1) ∧
      quarterOn d1 d2 (quarterOn d1 d2 v) d2 = !(v d2) := by
  obtain ⟨a1, a2, _⟩ := quarterOn_apply d1 d2 hne (quarterOn d1 d2 v)
  obtain ⟨b1, b2, _⟩ := quarterOn_apply d1 d2 hne v
  exact ⟨by rw [a1, b2], by rw [a2, b1]⟩

theorem quarterOn_two_steps_not_back {D : Type*} [DecidableEq D] (d1 d2 : D) (hne : d1 ≠ d2) :
    TwoStepsNotBack (quarterOn d1 d2) := by
  intro v h
  have h1 := congrFun h d1
  rw [(quarterOn_two_steps_turn_both_over d1 d2 hne v).1] at h1
  cases hv : v d1 <;> rw [hv] at h1 <;> exact Bool.noConfusion h1

theorem quarter_turn_of_moves {D : Type*} [Fintype D] [DecidableEq D] (f : D → Bool)
    (sigma : D ≃ D) (hmove : MovesOneAway (holdStep f sigma))
    (hnot : TwoStepsNotBack (holdStep f sigma)) :
    ∃ d1 d2 : D, d1 ≠ d2 ∧ sigma = Equiv.swap d1 d2 ∧
      f = Function.update (fun _ => false) d1 true := by
  obtain ⟨o, ho⟩ : ∃ o : D → Bool, ∀ d : D, o d = false := ⟨fun _ => false, fun _ => rfl⟩
  have ho' : o = fun _ => false := funext ho
  have hfo : holdStep f sigma o = f := funext fun d => by
    show xor (f d) (o (sigma d)) = f d
    rw [ho]
    cases f d <;> rfl
  have h0 := hmove o
  rw [hfo] at h0
  obtain ⟨ds, hds⟩ := one_apart_of_overlap o f h0
  have hf : f = Function.update o ds true := by
    rw [hds, ho ds]
    rfl
  have hfo' : ∀ d : D, d ≠ ds → f d = false := fun d hd => by
    rw [hf, Function.update_of_ne hd, ho]
  have key : ∀ e : D, sigma e ≠ e → e = ds ∨ sigma.symm e = ds := by
    intro e he
    by_contra hno
    have hno1 : e ≠ ds := fun h => hno (Or.inl h)
    have hno2 : sigma.symm e ≠ ds := fun h => hno (Or.inr h)
    obtain ⟨c, hc⟩ := one_apart_of_overlap (Function.update o e true) _
      (hmove (Function.update o e true))
    have hce : c = e := by
      by_contra hne
      have h1 := congrFun hc e
      rw [Function.update_of_ne (fun h : e = c => hne h.symm), Function.update_self] at h1
      have h2 : holdStep f sigma (Function.update o e true) e = false := by
        show xor (f e) (Function.update o e true (sigma e)) = false
        rw [hfo' e hno1, Function.update_of_ne he, ho]
        all_goals rfl
      rw [h2] at h1
      exact Bool.noConfusion h1
    have hc0e : sigma.symm e ≠ e := by
      intro h
      have h1 := congrArg sigma h
      rw [Equiv.apply_symm_apply] at h1
      exact he h1.symm
    have hcc0 : c = sigma.symm e := by
      by_contra hne
      have h1 := congrFun hc (sigma.symm e)
      rw [Function.update_of_ne (fun h : sigma.symm e = c => hne h.symm),
        Function.update_of_ne hc0e, ho] at h1
      have h2 : holdStep f sigma (Function.update o e true) (sigma.symm e) = true := by
        show xor (f (sigma.symm e))
          (Function.update o e true (sigma (sigma.symm e))) = true
        rw [hfo' _ hno2, Equiv.apply_symm_apply, Function.update_self]
        all_goals rfl
      rw [h2] at h1
      exact Bool.noConfusion h1
    exact hc0e (hcc0.symm.trans hce)
  have hnotid : ∃ e : D, sigma e ≠ e := by
    by_contra hno
    have hall : ∀ e : D, sigma e = e := fun e => by
      by_contra h
      exact hno ⟨e, h⟩
    apply hnot o
    funext d
    show xor (f d) (xor (f (sigma d)) (o (sigma (sigma d)))) = o d
    rw [hall d, hall d, bool_cancel]
  obtain ⟨e, he⟩ := hnotid
  have hds_moves : sigma ds ≠ ds := by
    rcases key e he with h | h
    · rw [← h]
      exact he
    · intro hfix
      have h1 : e = sigma ds := by rw [← h, Equiv.apply_symm_apply]
      rw [hfix] at h1
      exact he (by rw [h1]; exact hfix)
  have hmoved : ∀ d : D, sigma d ≠ d → d = ds ∨ d = sigma ds := by
    intro d hd
    rcases key d hd with h | h
    · exact Or.inl h
    · right
      rw [← h, Equiv.apply_symm_apply]
  have hback : sigma (sigma ds) = ds := by
    have h1 : sigma (sigma ds) ≠ sigma ds := fun h => hds_moves (sigma.injective h)
    have h2 : sigma (sigma (sigma ds)) ≠ sigma (sigma ds) := fun h => h1 (sigma.injective h)
    rcases hmoved (sigma (sigma ds)) h2 with h | h
    · exact h
    · exact absurd h h1
  refine ⟨ds, sigma ds, fun h => hds_moves h.symm, Equiv.ext fun d => ?_, by rw [hf, ho']⟩
  by_cases h1 : d = ds
  · rw [h1, Equiv.swap_apply_left]
  · by_cases h2 : d = sigma ds
    · rw [h2, Equiv.swap_apply_right, hback]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      by_contra hd
      rcases hmoved d hd with h | h
      · exact h1 h
      · exact h2 h

theorem moves_iff_quarter_turn {D : Type*} [Fintype D] [DecidableEq D] (f : D → Bool)
    (sigma : D ≃ D) :
    (MovesOneAway (holdStep f sigma) ∧ TwoStepsNotBack (holdStep f sigma)) ↔
      ∃ d1 d2 : D, d1 ≠ d2 ∧ holdStep f sigma = quarterOn d1 d2 := by
  constructor
  · rintro ⟨hmove, hnot⟩
    obtain ⟨d1, d2, hne, hs, hf⟩ := quarter_turn_of_moves f sigma hmove hnot
    exact ⟨d1, d2, hne, by rw [hs, hf]; rfl⟩
  · rintro ⟨d1, d2, hne, hq⟩
    rw [hq]
    exact ⟨quarterOn_moves_one_away d1 d2 hne, quarterOn_two_steps_not_back d1 d2 hne⟩

end APFPaper5.K1
