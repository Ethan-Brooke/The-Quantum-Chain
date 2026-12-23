/-
name: APFBuilder_K1_as_Paper_5_asks_it_holds_on_every_occupant_of_B06_whose_context_is_held_rings_on_the_physical_objects_of_that_context_and_the_records_it_keeps
title: K1 as Paper 5 asks it holds on every occupant of B06 whose context is held rings, on the physical objects of that context and the records it keeps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 22 December 2026 (MSG builder 612), on the author's word of 08:01 Pacific:
 "No, I want k1 discharged, let's finish this"; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 Let o be any occupant that B06 speaks of, and p any whole protocol that draws its family. What is taken, each from the inputs:
  B06: sentences 1 to 5 and 7 to 9.
  P5, "A context is held rings.", a ring's ways being what tells its held states apart, with one ring to read the others against (told).
  B01, "Objects no record tells apart are one.": the state after the common knock is the same object (common).
  P2, "A hold of a context rearranges the listed outputs of its held rings ... keeps K1's table": one ring's knock leads to a state
   (knocks), each output is listed, by either side (listed, tst), and the holds keep the table (keeps).
  Record 250: the occupant leaves none of its context's distinctions out (whole).
 Then:
 1. The listed outputs, read against that ring, are the occupant's own distinctions, and every full reading of them is some physical
    object. B02 is not used.
 2. On the physical objects of the context, as completed tests and as completed preparations, the score that the occupant's own kept
    records give meets K1 as Paper 5 asks it (row 4048): one completed ordered score, the exchange of the two roles, and a faithful
    nonnegative diagonal.
 3. The score adds over families drawn side by side.
 4. It is epsilon k times the occupant's score, and 2 n k epsilon is inside the capacity.
note: A theorem from the sentences named, for every such occupant. Three readings enter: the completed classes are B01's physical objects in both roles; the exchange carries each to itself in the opposite role (15 November); an output is listed as it reads when ring 0 is at its first state (Auditor 273). The exact bill, with B02, is row 4025. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_WhatACompletedClassReadsOnTheListedOutputsAndTheCompletedScoreOnASetOfKeptRecords
import Theorems.Thm_APFBuilder_a_score_read_by_classes_that_span_through_a_symmetric_faithful_and_nonnegative_pairing_meets_K1_as_Paper_5_asks_it_and_the_full_readings_of_n_rings_span
import Definitions.Def_APFBuilder_K1AsPaper5AsksItOfAScoreOnCompletedClassesTheTwoSpacesBuiltFromTheScoreAloneAndTheirClasses

set_option autoImplicit false

namespace APFBuilder.K1Closed

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFAuditor.Home275

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

/-- **4. K1 on every occupant of B06.** Let `o` be any occupant that B06 speaks of, and `p` any whole protocol that
draws its family (sentences 1 to 5 and 7 to 9). Its context is held rings, one of them to read against (P5): what the
rings show is all its distinctions tell (`told`), and the state after the common knock is the same object, since no
record tells the two apart (`common`, B01). A hold acts on the listed outputs (P2): one ring's knock leads to a state
(`knocks`), each output is listed, by either side (`listed`), and the holds keep K1's table (`keeps`). The occupant
leaves none of its distinctions out (`whole`, record 250).

Then the listed outputs are the occupant's own distinctions, and every full reading of them is some physical object.
On the physical objects of that context, as completed tests and completed preparations, the score that the occupant's own
kept records give meets K1 as Paper 5 asks it. It adds over families drawn side by side. It is a positive multiple of
the occupant's score, and what it rests on is inside the capacity. -/
theorem K1_on_every_occupant_of_B06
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
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (h8 : Sentence8 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p)
    [DecidableEq (Task (Cont step resource calibration C o.1) (D o.1))] (n : ℕ) (rings : Raw o.1 → Outs (n + 1))
    (held : IsHeldRings (Cont step resource calibration C o.1) (D o.1) rings)
    (knocks : ∀ r x, ∃ y, rings y = one r (rings x))
    (out : Fin n × Bool → Task (Cont step resource calibration C o.1) (D o.1)) (s : Fin n × Bool → Bool)
    (listed : ∀ i x, rings x (0, false) = false → rings x (0, true) = false →
      (out i).1 (APFB01.physicalClass _ x) = xor (rings x (i.1.succ, i.2)) (s i))
    (tst : ∀ i, tested o.1 (out i)) (whole : IsEverything (tested o.1) o.2)
    (keeps : HoldsKeep (partyScore (fun _ : ↥(keptByFragments keptFrag o.1 p.val.2) => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out
        (keptByFragments keptFrag o.1 p.val.2)))) :
    let read := readOf (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
    let score := completedScore (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
      (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1)
      (keptByFragments keptFrag o.1 p.val.2) (epsilon o.1)
    (∀ x, read (APFB01.physicalClass _ x) = readAgainst (rings x)) ∧ (∀ i, out i ∈ o.2.carried) ∧
      (∀ v : Outs n, ∃ q, read q = v) ∧
      K1Holds score ∧
      (∀ (f f' : List (Outs n)) z,
        let F := recordForm (fun _ : ↥(keptByFragments keptFrag o.1 p.val.2) => epsilon o.1)
          (partyMark (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out
            (keptByFragments keptFrag o.1 p.val.2)))
        F z (famNum (f ++ f')) = F z (famNum f) + F z (famNum f') ∧
          F (famNum (f ++ f')) z = F (famNum f) z + F (famNum f') z) ∧
      ∃ k : ℕ, 1 ≤ k ∧ epsilon o.1 * (2 * n * k : ℕ) ≤ C o.1 ∧
        ∀ e q, score e q = epsilon o.1 * k * APFSib.K1OnNRings.score (phases (read e)) (phases (read q)) := by
  classical
  obtain ⟨x₀, _⟩ := Quot.exists_rep o.2.carrier
  have shown := every_outputs_are_shown rings knocks x₀
  have rd : ∀ i x, (out i).1 (APFB01.physicalClass _ x) = xor (readAgainst (rings x) i) (s i) := fun i x =>
    a_listed_output_is_the_output_read_against_one_ring held _ i (s i) (listed i) x
  have unmarked : ∀ i, ∃ x, (out i).1 (APFB01.physicalClass _ x) = false := fun i => by
    obtain ⟨u, hu⟩ := some_outputs_read_as_given fun j => s j
    obtain ⟨y, hy⟩ := shown u
    exact ⟨y, by rw [rd, hy, hu, Bool.xor_self]⟩
  have needs : ∀ T : Finset (Fin n × Bool), sourceNeeds (keptByProtocol protocols keptFrag o.1) (sufficient o.1)
      (usesToRealize o.1) (T.image out) ⊆ (↑(keptByFragments keptFrag o.1 p.val.2) : Set (Record o.1)) := fun T =>
    Auditor249.cover h9.1.1 out (fun i => whole _ (tst i)) T
  obtain ⟨_, mem, _, k, hk, cap, _, meets⟩ := K1_on_an_occupant_of_B06 step resource calibration C D protocols J
    actualJoint keptFrag sufficient usesToRealize tested epsilon h5 h7 h8 o p h14 h9 n rings held out s listed tst whole
    unmarked _ needs keeps
  intro read score
  have back : ∀ x, read (APFB01.physicalClass _ x) = readAgainst (rings x) := fun x => funext fun i => by
    show xor ((out i).1 (APFB01.physicalClass _ x)) (s i) = _
    rw [rd, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have every : ∀ v : Outs n, ∃ q, read q = v := fun v => by
    obtain ⟨u, hu⟩ := some_outputs_read_as_given v
    obtain ⟨y, hy⟩ := shown u
    exact ⟨APFB01.physicalClass _ y, by rw [back, hy, hu]⟩
  have adds := the_table_adds_over_families_of_readings meets
  obtain ⟨form, bil, non, diag, _, _⟩ := meets
  have sym : ∀ x y : Fin n → ℂ, APFSib.K1OnNRings.score x y = APFSib.K1OnNRings.score y x := fun x y => by
    rw [score_eq, score_eq]; exact Finset.sum_congr rfl fun i _ => term_symm _ _
  refine ⟨back, mem, every, ?_, fun f f' z => adds f f' z, k, hk, cap, fun e q => form _ _⟩
  refine a_score_read_by_classes_that_span_meets_K1 (fun q => phases (read q)) ?_ _ bil non
    (fun x y => by rw [form, form, sym]) fun x => ⟨diag.1 x, diag.2 x⟩
  have : Set.range (fun q => phases (read q)) = Set.range (phases : Outs n → Fin n → ℂ) := by
    ext z; constructor
    · rintro ⟨q, rfl⟩; exact ⟨read q, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨q, hq⟩ := every v
      exact ⟨q, by show phases (read q) = _; rw [hq]⟩
  rw [this]; exact full_readings_span

end Form

end APFBuilder.K1Closed
