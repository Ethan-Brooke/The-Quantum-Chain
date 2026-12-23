/-
name: APFSib_an_occupant_that_holds_every_distinction_of_its_context_makes_the_list_finite_and_paid_for_and_no_finite_family_holds_the_list_of_the_two_modulators_on_file
title: An occupant that holds every distinction of its context makes the list finite and paid for, and no finite family holds the list of the two modulators on file
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. By B06's sentences 1 to 7 and 9, with every distinction tested and the family the whole list: the context makes only finitely
    many distinctions, and epsilon for each is inside its capacity.
 2. In the world of held rings, with no record kept, holds that keep nothing bring any output to either side. With every record kept,
    a hold that still runs leaves the object the same.
 3. In the context of two modulators on file, the grid's half lists the pair's record at every point of the grid. No finite family
    holds them all.
note: On the author's word that the occupant holds every distinction its context can make, with none left out (record 250). Item 2 is shown in that world only. By item 3 no occupant in the context on file carries its whole list. What a finite list means for the grid's half is open. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_in_that_world_the_free_steps_are_P2s_holds_K1s_typed_form_holds_of_its_occupant_every_run_is_run_by_holds_for_nothing_and_a_spare_ring_costs_two_epsilon
import Theorems.Thm_APFSib_in_the_context_of_two_modulators_on_file_two_states_at_rest_read_alike_to_every_listed_distinction_while_the_outputs_read_against_one_ring_are_turned_over
import Definitions.Def_APFSib_TheBookOfThatWorldAHoldWithOneRingLeftAloneAndARingThatStandsBy
import Definitions.Def_APFSib_TheFourOutputsOfTheTwoModulatorsAndTwoStatesAtRest
import Theorems.Thm_APFB06_B06_sentence_by_sentence_what_it_gives_how_it_stands_to_the_form_certified_on_27_November_and_when_the_readings_of_its_last_sentence_agree

set_option autoImplicit false

namespace APFSib.TheWholeList

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.SentenceBySentence APFSib.K1Finish

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

section Count

variable {Dn Pr Rec : Type*} {M : Pr → Set Rec} {A : Pr → Set Rec → Dn → Prop} {V : Pr → Dn → Set Rec → Prop}
  {test : Dn → Prop}

/-- **1. A family drawn exactly, with every part drawn alone, keeps at least a record for each member.** -/
theorem a_record_for_each_member (one : OneRecordEach M A V) (every : EveryRecordIsDrawn M A V test) {p : Pr}
    {S : Finset Dn} (h : DrawsExactly M A V test p S) (parts : EveryPartDrawnAlone M A V test S)
    (tst : ∀ d ∈ S, test d) (K : Finset Rec) (hK : (↑K : Set Rec) = M p) : S.card ≤ K.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · simp
  have own : ∀ d ∈ S, ∃ a ∈ K, a ∈ itsRecord M A V d ∧ a ∉ sourceNeeds M A V (S.erase d) := fun d hd => by
    obtain ⟨a, ha, h1, h2⟩ := each_member_has_a_record_the_rest_does_not_need one every h parts hd (tst d hd)
    exact ⟨a, Finset.mem_coe.1 (hK ▸ ha), h1, h2⟩
  have : Nonempty Rec := ⟨(own d₀ hd₀).choose⟩
  choose! f hf using own
  refine Finset.card_le_card_of_injOn f (fun d hd => (hf d hd).1) fun d hd e he hfe => ?_
  by_contra hne
  refine (hf e he).2.2 ?_
  rw [← hfe]
  intro q hq
  exact (hf d hd).2.1 q (hq d (Finset.mem_erase.2 ⟨hne, hd⟩))

end Count

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **2. So the occupant's context can make only finitely many distinctions, and `epsilon` for each is inside its
capacity.** From B06's sentences 1 to 7 and 9, with the occupant's family the whole list. -/
theorem the_list_is_finite_and_paid_for
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) → Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop) (epsilon : Context → ℝ)
    (h5 : Sentence5 step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (h6 : Sentence6 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p)
    (all : ∀ t, tested o.1 t) (whole : IsEverything (tested o.1) o.2) :
    (Set.univ : Set (Task (Cont step resource calibration C o.1) (D o.1))).Finite ∧
      epsilon o.1 * (o.2.carried.card : ℝ) ≤ C o.1 := by
  refine ⟨(Finset.finite_toSet o.2.carried).subset fun t _ => Finset.mem_coe.2 (whole t (all t)), ?_⟩
  obtain ⟨pos, bill⟩ := h7 o.1
  obtain ⟨_, _, _, _, x, _, adm⟩ := h14
  have c := a_record_for_each_member (h5 o.1) (h6 o.1) h9.1 h9.2 (fun d _ => all d)
    (keptByFragments keptFrag o.1 p.val.2) rfl
  calc epsilon o.1 * (o.2.carried.card : ℝ) ≤ epsilon o.1 * ((keptByFragments keptFrag o.1 p.val.2).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast c) pos.le
    _ = (calibration o.1 (resource o.1 p.val) : ℝ) := (bill p.val).symm
    _ ≤ C o.1 := by exact_mod_cast adm

end Form

variable (eps : NNReal) (C : ℕ → NNReal)

/-- **3. Before it draws, the occupant is raw on every output.** From any state with no record kept, a word of holds that
keeps nothing brings each output's reading to either side. -/
theorem raw_before_it_draws (n : ℕ) (x : St n) (hx : x.2 = ∅) (o : Rd n) (b : Bool) :
    ∃ (W : Word Fr n n) (y : St n), Executes step W x y ∧ drawn W = ∅ ∧ readAgainst y.1 o = b := by
  by_cases h : readAgainst x.1 o = b
  · exact ⟨Word.nil n, x, rfl, rfl, h⟩
  · let k : Hold n := ⟨1, fun _ => false, fun r => decide (r = o.1)⟩
    refine ⟨Word.cons (Fr.hold (lift k)) (Word.nil n), ((lift k).act x.1, x.2),
      ⟨_, ⟨rfl, fun q hq => by rw [hx] at hq; exact absurd hq (Finset.notMem_empty q)⟩, rfl⟩, rfl, ?_⟩
    show readAgainst ((lift k).act x.1) o = b
    rw [a_lifted_hold_acts_on_the_readings]
    simp only [Hold.act, mono, k]
    cases h' : readAgainst x.1 o <;> cases b <;> simp_all

/-- **4. Once it has drawn everything, no free step changes the object.** Where every output's record is kept, a hold that
still runs leaves each reading as it was, and the state after it is the same object. -/
theorem recorded_after_it_draws (n : ℕ) (x y : St n) (hx : x.2 = Finset.univ) (h : Hold (n + 1))
    (run : step n n (Fr.hold h) x y) :
    readAgainst y.1 = readAgainst x.1 ∧
      APFB01.physicalClass (Ct eps C n) y = APFB01.physicalClass (Ct eps C n) x := by
  obtain ⟨hy, hk⟩ := run
  have e : readAgainst y.1 = readAgainst x.1 := funext fun o => hk o (by rw [hx]; exact Finset.mem_univ o)
  refine ⟨e, ?_⟩
  have turn : ∀ (m : ℕ) (z : St n),
      APFB01.physicalClass (Ct eps C n) (cknock^[m] z.1, z.2) = APFB01.physicalClass (Ct eps C n) z := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
        intro z
        rw [Function.iterate_succ_apply]
        exact (ih (cknock z.1, z.2)).trans (the_common_knock_is_not_told eps C n z)
  obtain ⟨m, a0, a1⟩ := some_common_knocks_bring_a_ring_to_its_first_state x.1
  obtain ⟨m', b0, b1⟩ := some_common_knocks_bring_a_ring_to_its_first_state y.1
  have same : cknock^[m'] y.1 = cknock^[m] x.1 := by
    funext p
    obtain ⟨r, b⟩ := p
    refine Fin.cases ?_ (fun r => ?_) r
    · cases b
      · rw [a0, b0]
      · rw [a1, b1]
    · have u := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[m] x.1)).2.2 a0 a1 (r, b)
      have v := (read_against_one_more_ring_the_common_knock_changes_nothing (cknock^[m'] y.1)).2.2 b0 b1 (r, b)
      rw [reading_after_any_common_knocks] at u v
      rw [← u, ← v, e]
  rw [← turn m' y, ← turn m x, same, show y.2 = x.2 by rw [hy]]

open APFOne APFPaper6.TurnRule3 in
/-- **5. The one world's lists are not finite.** At the occupant's context the grid's half lists the pair's record at every
point; no finite family holds them all. So no occupant there can carry the whole list. -/
theorem no_finite_family_holds_the_one_worlds_list (S : Finset (Dist gTwo)) : ∃ d : Dist gTwo, d ∉ S := by
  classical
  by_contra h
  push Not at h
  let f : V3 → Dist gTwo := fun p => dGridTwo p
  have inj : Function.Injective f := by
    intro p q e
    have := congrFun (congrArg Subtype.val e) (occTwo p)
    have hp : (dGridTwo p).val (occTwo p) = true := by
      show decide (APFPaper6.TiedGrid.pairRec (0, 0) p false = APFPaper6.TiedGrid.pairRec (0, 0) p false) = true
      exact decide_eq_true rfl
    have hq : (dGridTwo q).val (occTwo p) = true := by rw [← hp]; exact this.symm
    have hq : decide (APFPaper6.TiedGrid.pairRec (0, 0) q false = APFPaper6.TiedGrid.pairRec (0, 0) p false) = true := hq
    have := Sum.inr.inj (of_decide_eq_true hq)
    exact (congrArg Prod.fst this).symm
  let g : ℕ → V3 := fun k => ⟨k, 0, 0⟩
  have ginj : Function.Injective g := fun a b e => by
    have : (a : ℤ) = (b : ℤ) := congrArg V3.x e
    exact_mod_cast this
  exact Set.infinite_univ (α := ℕ) ((Set.toFinite (↑S : Set (Dist gTwo))).preimage (inj.comp ginj).injOn |>.subset
    fun k _ => Finset.mem_coe.2 (h (f (g k))))

end APFSib.TheWholeList
