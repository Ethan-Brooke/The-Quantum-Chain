/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TwoWaysSourceData
title: Source data for two ways at a place: the four distinctions of a context, the record each needs, the protocols, what a protocol keeps, and an occupant's alignment, so that the world can be put to B06's forms
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Def_APFPaper6_TwoWaysWorld (pass 88), in full: the world these
 data are laid on. This seat's Def_APFPaper6_MarkWorldSourceData (pass 86), in full: the same data for
 the one-place world, which this file follows definition for definition. Def_APFB06_PhysicalDomain
 and Def_APF_B06_DeclaredInput (Task, OriginalAlignment).
status: SUPPLIED DATA for a consistency world. Nothing here is derived, and nothing is from the eight
 declared inputs. Choices of this seat's, none ruled: the distinctions of a context are the four
 records of the two ways' present marks; a protocol is a word that keeps records of the present marks
 only; a set of records is sufficient for a distinction when it holds the distinction's record; the
 occupant sits where the first record of the first way's first mark reads true, and carries that one
 distinction.
statement: the definitions dOf, Delta, Dist, dd, probeWay, probeSide, recOfD, protocols, Pr, readW,
 pOf, keptP, maint, suff, uses, wholeRes, occ, heldD, Respects, alignA, actualJoint, pKeep; and one
 instance.
not claimed: that the world is the physical one; that the joint it supplies is ruled for more than one
 place. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived.
-/
import Definitions.Def_APFPaper6_TwoWaysWorld
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_APFB06_ExtensionalJoint
import Definitions.Def_APFB06_PhysicalDomain
import Mathlib.Data.Finset.Dedup

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-- The four distinctions of a context: the record of side `d.2` of the present mark of the way `d.1`
reads true. -/
def dOf (c : Ctx) (d : Bool × Bool) : St → Bool := fun x => x.1 (recOf d.1 c d.2)

/-- The distinction domain of each context. -/
abbrev Delta : (c : Ctx) → (St → Bool) → Prop := fun c f => ∃ d : Bool × Bool, f = dOf c d

noncomputable instance instDecEqDomain (c : Ctx) : DecidableEq {f : St → Bool // Delta c f} :=
  Classical.decEq _

abbrev Dist (c : Ctx) : Type := {f : St → Bool // Delta c f}

/-- The distinction of side `d.2` of the present mark of the way `d.1`. -/
def dd (c : Ctx) (d : Bool × Bool) : Dist c := ⟨dOf c d, ⟨d, rfl⟩⟩

/-- A raw state on which each record reads as its way. The way of a distinction is read off it. -/
def probeWay : St := (fun r => r.1, (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩))

/-- A raw state on which each record reads as its side. The side of a distinction is read off it. -/
def probeSide : St := (fun r => r.2.2, (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩))

/-- The record a distinction needs: its own. -/
def recOfD (c : Ctx) (D : Dist c) : Rc := recOf (D.val probeWay) c (D.val probeSide)

/-- Protocols: the words of a context that keep records of the two ways' present marks only. -/
def protocols : (c : Ctx) → Set (WordFrom Fr c) := fun c =>
  {w | ∀ r ∈ keptByFragments (Rec := fun _ => Rc) keptFrag c w.2,
    ∃ d : Bool × Bool, r = recOf d.1 c d.2}

abbrev Pr (c : Ctx) : Type := {p : WordFrom Fr c // p ∈ protocols c}

/-- The word of reading fragments for the listed ways and sides. -/
def readW (c : Ctx) : List (Bool × Bool) → Word Fr c c
  | [] => Word.nil c
  | d :: l => Word.cons (Fr.rd c d.1 d.2) (readW c l)

/-- The protocol that reads the listed sides of the present marks. -/
def pOf (c : Ctx) (l : List (Bool × Bool)) : Pr c :=
  ⟨⟨c, readW c l⟩, by
    have key : ∀ l : List (Bool × Bool),
        ∀ r ∈ keptByFragments (Rec := fun _ => Rc) keptFrag c (readW c l),
          ∃ d : Bool × Bool, r = recOf d.1 c d.2 := by
      intro l
      induction l with
      | nil =>
        intro r hr
        exact absurd hr (Finset.notMem_empty r)
      | cons d l ih =>
        intro r hr
        have hr' : r ∈ ({recOf d.1 c d.2} : Finset Rc) ∪
            keptByFragments (Rec := fun _ => Rc) keptFrag c (readW c l) := hr
        rcases Finset.mem_union.mp hr' with h | h
        · exact ⟨d, Finset.mem_singleton.mp h⟩
        · exact ih r h
    exact key l⟩

/-- What a protocol keeps: the records its fragments keep. -/
def keptP (c : Ctx) (p : Pr c) : Finset Rc :=
  keptByFragments (Rec := fun _ => Rc) keptFrag c p.val.2

def maint (c : Ctx) (p : {p : WordFrom Fr c // p ∈ protocols c}) : Set Rc :=
  ↑(keptByFragments (Rec := fun _ => Rc) keptFrag c p.val.2)

def suff (c : Ctx) (_ : {p : WordFrom Fr c // p ∈ protocols c}) (s : Set Rc)
    (D : {f : St → Bool // Delta c f}) : Prop := recOfD c D ∈ s

def uses (c : Ctx) (_ : {p : WordFrom Fr c // p ∈ protocols c})
    (_ : {f : St → Bool // Delta c f}) (_ : Set Rc) : Prop := True

def wholeRes (c : Ctx) (p : {p : WordFrom Fr c // p ∈ protocols c}) : Res c :=
  resource c p.val

/-- Where the occupant is placed: the first record of the first way's first mark reads true, nothing
else is recorded, and each way's number is wholly on its first heading. -/
def occ : St := (fun r => decide (r = recOf true (0, 0) true), (⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩))

noncomputable def heldD : Finset (Dist (0, 0)) := {dd (0, 0) (true, true)}

/-- That each distinction of each context is fixed by what can follow. -/
abbrev Respects : Prop :=
  ∀ (c : Ctx) (D : {f : St → Bool // Delta c f}) (x y : St),
    InClass c x = InClass c y → D.val x = D.val y

/-- The occupant's alignment, in the first context: it sits at `occ` and carries the distinction of
the first side of the first way's mark. -/
noncomputable def alignA (hr : Respects) : APFB06.OriginalAlignment (InClass (0, 0))
    (APFB06.physicalDomain (InClass (0, 0)) (Delta (0, 0)) (hr (0, 0))) where
  carrier := APFB01.physicalClass (InClass (0, 0)) occ
  carried := heldD.map (APFB06.taskEquiv (InClass (0, 0)) (Delta (0, 0)) (hr (0, 0))).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp ht
    rw [Finset.mem_singleton.mp hD]
    show decide (recOf true (0, 0) true = recOf true (0, 0) true) = true
    exact decide_eq_true rfl

def actualJoint (hr : Respects) : Set (Sigma fun c =>
    APFB06.OriginalAlignment (InClass c) (APFB06.physicalDomain (InClass c) (Delta c) (hr c))) :=
  {⟨(0, 0), alignA hr⟩}

/-- The protocol that keeps the first record of the first way's first mark: its reading fragment. -/
def pKeep : Pr (0, 0) := pOf (0, 0) [(true, true)]

end APFPaper6.TwoWays
