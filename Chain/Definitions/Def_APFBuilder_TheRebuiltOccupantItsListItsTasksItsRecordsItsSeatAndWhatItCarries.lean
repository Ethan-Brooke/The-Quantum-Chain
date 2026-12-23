/-
name: APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries
title: The rebuilt occupant: its list, its tasks, its records, its seat and what it carries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: definitions only.
statement: in words.
 1. rdM, DM, TkM, tkM, nmM: a reading on physical objects, the list, its tasks, and the output a task reads.
 2. sufficientM, usesM, JM, actualJointM: a distinction's own record is the one used for it, the joint class, and the irreducibly
    joint alignments (calls 15, 21, 23).
 3. seatM, occupantM: where the occupant sits, and the occupant, which carries the whole list.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFAuditor_on_the_occupants_own_protocol_every_kept_record_has_an_output_as_party_so_its_whole_bill_is_exactly_two_n_k_epsilon
import Definitions.Def_APFBuilder_HeldRingsMadeOfAnythingTheirStatesWhenAFragmentRunsAndWhatCanFollow
import Theorems.Thm_APFBuilder_whatever_the_held_rings_are_made_of_what_can_follow_is_read_off_their_outputs_and_the_records_kept_and_the_common_knock_leaves_the_object_as_it_is

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFSib.K1sTableOfOwnRecords

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- A listed output, read against ring 0, on physical objects. -/
def rdM (g : ℕ) (o : Rd g) : APFB01.PhysicalState (CtM m eps C g) → Bool :=
  Quot.lift (fun x => readAgainst (m.outs g x.1) o) fun x y h => each_reading_is_fixed m eps C hC g o x y h

/-- The list of the context: the listed outputs, each read against ring 0, and nothing else. -/
def DM (g : ℕ) : Set (APFB01.PhysicalState (CtM m eps C g) → Bool) := Set.range (rdM m eps C hC g)

abbrev TkM (g : ℕ) := Task (CtM m eps C g) (DM m eps C hC g)

def tkM (g : ℕ) (o : Rd g) : TkM m eps C hC g := ⟨rdM m eps C hC g o, o, rfl⟩

/-- The output a task reads. -/
noncomputable def nmM {g : ℕ} (t : TkM m eps C hC g) : Rd g := Classical.choose t.2

noncomputable instance (g : ℕ) : DecidableEq (TkM m eps C hC g) := Classical.decEq _

/-- A distinction's own record is sufficient for it, and it is the record used for it (call 15). -/
def sufficientM (g : ℕ) (_ : Pr g) (s : Set (Rec g)) (t : TkM m eps C hC g) : Prop := recOf (nmM m eps C hC t) ∈ s

def usesM (g : ℕ) (_ : Pr g) (t : TkM m eps C hC g) (s : Set (Rec g)) : Prop := s = {recOf (nmM m eps C hC t)}

/-- The original joint class: the protocols that serve the family (call 21). -/
def JM (g : ℕ) : Finset (TkM m eps C hC g) → Set (Pr g) :=
  extensionalJoint (kept g) (sufficientM m eps C hC g) (usesM m eps C hC g)

/-- The irreducibly joint alignments, as ruled (call 23). -/
def actualJointM : Set (Sigma fun g => OriginalAlignment (CtM m eps C g) (DM m eps C hC g)) :=
  {a | a.2.carried.Nonempty ∧ ∀ t ∈ a.2.carried,
    JointByTheTie (fun (p : Fin (a.1 + 1) × Bool) (x : StM m a.1) => m.outs a.1 x.1 p) allowsMarked a.2.carried
      Finset.univ (fun x => t.1 (APFB01.physicalClass (CtM m eps C a.1) x))}

/-- Where the occupant sits: rings whose outputs are ring 0 at its first state and the others a half turn from it;
nothing drawn yet. -/
noncomputable def seatM (g : ℕ) : StM m g := (Classical.choose (every_combination m g fun _ => true), ∅)

/-- The occupant: it carries everything its context distinguishes. -/
noncomputable def occupantM (g : ℕ) : OriginalAlignment (CtM m eps C g) (DM m eps C hC g) where
  carrier := APFB01.physicalClass _ (seatM m g)
  carried := Finset.univ.image (tkM m eps C hC g)
  active := by
    intro t ht
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 ht
    exact congrFun (Classical.choose_spec (every_combination m g fun _ => true)).2 o

end APFBuilder.OccupantRebuilt
