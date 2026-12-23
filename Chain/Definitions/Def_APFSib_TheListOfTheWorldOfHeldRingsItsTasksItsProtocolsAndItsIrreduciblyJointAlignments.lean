/-
name: APFSib_TheListOfTheWorldOfHeldRingsItsTasksItsProtocolsAndItsIrreduciblyJointAlignments
title: The list of the world of held rings, its tasks, its protocols and its irreducibly joint alignments
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: definitions only.
statement: in words.
 1. rd, D, Tk, tk, nm: a reading on physical objects, the list, its tasks, and the output a task reads. place: a state's rings with
    given sides.
 2. protocols, Pr, pr, kept, sufficient, uses, J: every word is a protocol, and a distinction's own record is the one used for it.
 3. actualJoint: the irreducibly joint alignments, as ruled (call 23).
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfHeldRingsItsHoldsItsDrawingsAndItsBill
import Theorems.Thm_APFSib_in_the_world_of_held_rings_what_can_follow_tells_each_reading_apart_and_does_not_tell_the_common_knock_and_a_word_costs_epsilon_for_each_reading_it_draws

set_option autoImplicit false

namespace APFSib.HeldRingWorld

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

variable (eps : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- A reading, on physical objects. -/
def rd (g : ℕ) (o : Rd g) : APFB01.PhysicalState (Ct eps C g) → Bool :=
  Quot.lift (fun x => readAgainst x.1 o) fun x y h => each_reading_is_fixed_by_what_can_follow eps C hC g o x y h

/-- The list of the context: the listed outputs, each read against ring 0. -/
def D (g : ℕ) : Set (APFB01.PhysicalState (Ct eps C g) → Bool) := Set.range (rd eps C hC g)

abbrev Tk (g : ℕ) := Task (Ct eps C g) (D eps C hC g)

/-- The task of a listed output. -/
def tk (g : ℕ) (o : Rd g) : Tk eps C hC g := ⟨rd eps C hC g o, o, rfl⟩

/-- Ring 0 at its first state, and the other rings as `v` says. -/
def place {g : ℕ} (v : Outs g) : Outs (g + 1) := fun p => Fin.cases (motive := fun _ => Bool) false (fun r => v (r, p.2)) p.1

/-- The output a task reads. -/
noncomputable def nm {g : ℕ} (t : Tk eps C hC g) : Rd g := Classical.choose t.2

noncomputable instance (g : ℕ) : DecidableEq (Tk eps C hC g) := Classical.decEq _

/-- Every word is a protocol. -/
def protocols (g : ℕ) : Set (WordFrom Fr g) := Set.univ

abbrev Pr (g : ℕ) := {p : WordFrom Fr g // p ∈ protocols g}

def pr (g : ℕ) (w : Word Fr g g) : Pr g := ⟨⟨g, w⟩, trivial⟩

abbrev kept (g : ℕ) := keptByProtocol (Record := Rec) protocols keptFrag g

/-- A distinction's own record is sufficient for it, and it is the record used for it (call 15). -/
def sufficient (g : ℕ) (_ : Pr g) (s : Set (Rec g)) (t : Tk eps C hC g) : Prop := recOf (nm eps C hC t) ∈ s

def uses (g : ℕ) (_ : Pr g) (t : Tk eps C hC g) (s : Set (Rec g)) : Prop := s = {recOf (nm eps C hC t)}

/-- The original joint class: the protocols that serve the family (call 21). -/
def J (g : ℕ) : Finset (Tk eps C hC g) → Set (Pr g) :=
  extensionalJoint (kept g) (sufficient eps C hC g) (uses eps C hC g)

/-- **The irreducibly joint alignments, as ruled (call 23), and not supplied:** those that carry something, each
distinction carried being a relation held among the outputs of the context's rings while no output has a side. -/
def actualJoint : Set (Sigma fun g => OriginalAlignment (Ct eps C g) (D eps C hC g)) :=
  {a | a.2.carried.Nonempty ∧ ∀ t ∈ a.2.carried,
    JointByTheTie (fun (p : Fin (a.1 + 1) × Bool) (x : St a.1) => x.1 p) allowsMarked a.2.carried Finset.univ
      (fun x => t.1 (APFB01.physicalClass (Ct eps C a.1) x))}

end APFSib.HeldRingWorld
