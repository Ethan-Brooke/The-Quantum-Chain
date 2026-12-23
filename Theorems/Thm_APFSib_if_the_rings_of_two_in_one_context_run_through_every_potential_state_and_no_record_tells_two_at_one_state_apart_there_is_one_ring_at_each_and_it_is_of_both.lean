/-
name: APFSib_if_the_rings_of_two_in_one_context_run_through_every_potential_state_and_no_record_tells_two_at_one_state_apart_there_is_one_ring_at_each_and_it_is_of_both
title: If the rings of two in one context run through every potential state and no record tells two at one state apart, there is one ring at each and it is of both
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from one context, Closet 06955c303, 23 December 2026, on the author's word to him of 07:47, "yes - but i want p10 derived"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. one_ring_for_each_potential_state, each_ring_is_of_both: so, for any number of sides, and whatever other distinctions the context has.
 2. a_step_of_either_is_one_act: a step of all that is the one's is a step of all that is the other's, whatever a ring's own step is.
 3. one_ring_for_each_combination: if the two headings are all the distinctions there, the rings are the combinations of their sides.
 4. Controls: with_two_addresses_there_are_two_rings, side_by_side_does_not_reach, changed_over_is_another_joint. there_is_such_a_context: the premises hold together.
note: That each of the two has a ring at every potential state is a premise with no source in the basement's sentence, as Sib says on his page of 08:18: there one ring runs through the four static forms of its own two
 outputs. That a record tells of a ring only what is so of its potential state is a reading of B06. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoOccupantsInOneContextWithRingsThatRunThroughItsPotentialStates
import Theorems.Thm_APFSib_the_four_rings_of_one_context_held_as_pairs_of_its_two_members_read_pairOf_and_a_step_of_either_is_the_one_quarter_turn_of_whatever_joint_it_reads
import Definitions.Def_APFSib_AFamilyOfReadingsOfTwoRingsReadAsANumberAndOneOfFourRingsReadAsAJointOfTwo

set_option autoImplicit false

namespace APFSib.OneRingForEachCombination

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.OneContextIsP10

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf cmul jquarter quarter)

variable {m n : ℕ} {Pot Ring K V : Type*}

variable {side₁ : Pot → Fin m} {side₂ : Pot → Fin n} {through : Ring → Pot} {first second : Ring → Prop} {ρ : K → Ring → V}

/-- **1. There is one ring for each potential state,** no fewer and no more. -/
theorem one_ring_for_each_potential_state (h : InOneContext side₁ side₂ through first second ρ) :
    Function.Bijective through := by
  constructor
  · intro r s e
    refine h.B01 r s fun k => ?_
    obtain ⟨d, hd⟩ := h.B06 k
    rw [hd, hd, e]
  · intro p
    obtain ⟨r, _, t⟩ := h.runs₁ p
    exact ⟨r, t⟩

/-- **2. And each ring is of both.** -/
theorem each_ring_is_of_both (h : InOneContext side₁ side₂ through first second ρ) (r : Ring) : first r ∧ second r := by
  obtain ⟨a, fa, ta⟩ := h.runs₁ (through r)
  obtain ⟨b, fb, tb⟩ := h.runs₂ (through r)
  exact ⟨(one_ring_for_each_potential_state h).1 ta ▸ fa, (one_ring_for_each_potential_state h).1 tb ▸ fb⟩

/-- **3. With nothing more than the two headings, there is one ring for each combination of their sides.** -/
theorem one_ring_for_each_combination (h : InOneContext side₁ side₂ through first second ρ) (o : NothingMore side₁ side₂) :
    Function.Bijective (combo side₁ side₂ through) := by
  constructor
  · intro r s e
    exact (one_ring_for_each_potential_state h).1 (o _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
  · rintro ⟨i, j⟩
    obtain ⟨p, a, b⟩ := h.B02 i j
    obtain ⟨r, t⟩ := (one_ring_for_each_potential_state h).2 p
    exact ⟨r, by simp [combo, t, a, b]⟩

/-- **4. So a step of either is one and the same act,** whatever a ring's own step is, and whatever other distinctions the
context has. Nothing is said here of which way round, and no number is read. -/
theorem a_step_of_either_is_one_act (h : InOneContext side₁ side₂ through first second ρ) {S : Type*} (u : Ring → S → S)
    (x : Ring → S) : stepOf first u x = stepOf second u x := by
  funext r; simp [stepOf, (each_ring_is_of_both h r).1, (each_ring_is_of_both h r).2]

/-- **Two addresses.** Let whose ring it is be a third distinction, with each of the two always on its own side of it. B02, B06
and B01 all hold. What fails is that each runs through every potential state. There are two rings at each combination, and
a step of the one is not a step of the other. -/
theorem with_two_addresses_there_are_two_rings (i₀ : Fin m) (j₀ : Fin n) :
    let first : Bool × (Fin m × Fin n) → Prop := fun r => r.1 = true
    let second : Bool × (Fin m × Fin n) → Prop := fun r => r.1 = false
    (∀ w i j, ∃ p : Bool × (Fin m × Fin n), p.1 = w ∧ p.2.1 = i ∧ p.2.2 = j) ∧
    (¬ ∀ p : Bool × (Fin m × Fin n), ∃ r, first r ∧ r = p) ∧
    Fintype.card (Bool × (Fin m × Fin n)) = 2 * (m * n) ∧
    stepOf first (fun _ (z : ZMod 4) => z + 1) (fun _ => 0) ≠ stepOf second (fun _ (z : ZMod 4) => z + 1) (fun _ => 0) := by
  refine ⟨fun w i j => ⟨(w, i, j), rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨r, a, b⟩ := h (false, i₀, j₀)
    subst b; simp at a
  · simp
  · intro e
    have := congrFun e (true, (i₀, j₀))
    simp [stepOf] at this
    exact absurd this (by decide)

/-- **Side by side.** If each keeps only a ring for each of its own sides, then neither runs through the potential states of
the two: `m` rings do not reach `m * n` combinations when the other has more than one side. -/
theorem side_by_side_does_not_reach (hm : 0 < m) (hn : 1 < n) : ¬ ∃ through : Fin m → Fin m × Fin n, Function.Surjective through := by
  rintro ⟨f, hf⟩
  have := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_fin, Fintype.card_prod] at this
  nlinarith

/-- **B01 is said of the rings at one potential state, and not of the two occupants altogether.** That would be too much: one
number each, changed over, is another joint. -/
theorem changed_over_is_another_joint : ∃ x y : Num4, pairOf x y ≠ pairOf y x :=
  ⟨⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, by simp [pairOf, cmul]⟩

/-- **The premises hold together:** the rings of one context, one at each combination, meet them all. -/
theorem there_is_such_a_context : InOneContext (m := m) (n := n) (Pot := Fin m × Fin n) (Ring := Fin m × Fin n) Prod.fst Prod.snd id
    (fun _ => True) (fun _ => True) (fun (_ : Unit) r => r) ∧ NothingMore (m := m) (n := n) Prod.fst Prod.snd :=
  ⟨⟨fun i j => ⟨(i, j), rfl, rfl⟩, fun p => ⟨p, trivial, rfl⟩, fun p => ⟨p, trivial, rfl⟩, fun _ => ⟨id, fun _ => rfl⟩,
    fun _ _ k => k ()⟩, fun _ _ => Prod.ext⟩

end APFSib.OneRingForEachCombination
