/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings
title: The world of marks in the foundation's own word data: the fragments are wires and readings of a place's own cell; a process is a word of them; what can follow is the foundation's class of words that run and bill no more than the capacity; a wire keeps the record of each place whose side it can change
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 14:22 Pacific time: "proceed - check sib note first". A direction.
 No ruling. Targets T1 and T5 of THE ONE PLAN. Sib's message 013 of 14:08, item 7, suggests the same build:
 "Words of wires with an admission and a bill, in the shape of `Cont`".
 CONSULTED FIRST. Def_APFPaper1_ContinuationWords (Word, Executes and Cont, in full) and
 Def_APFPaper1_KeptByFragments, in full. Def_APFPaper6_MarkAndMaking (the mark world of 2026-11-20 in the
 same word data: its fragments, where each runs and what each keeps), in full. This seat's pass 200 (the
 sides a process can change as the records it keeps), statements and header. FOUNDATION_INPUTS revision
 2026-11-20.2 (sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252), read today: B06's
 record has, as open for the declared form, "What each fragment of a process keeps is not among the
 foundation's word data; it has to be added as data in a definition node." This file adds it so.
 Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes, in full.
status: SUPPLIED definitions. Three choices of this seat, none ruled. (a) The fragments: a wire, which runs
 from every state; and a reading of a place's own cell, which runs only where that cell is marked and
 changes nothing. No fragment reads a cell off the list. (b) What a fragment keeps: a wire keeps the
 record of each place whose side it can change (the typing of pass 200); a reading keeps none. (c) The
 bill is one unit a record and the capacity of a context is the number of its places, as in the earlier
 mark worlds. WHAT IS NOT CHOSEN HERE: what can follow. It is `APFPaper1.Continuation.Cont`, the
 foundation's own definition. No declared input is consumed.
statement: Fr; runs; act; step; keptFrag; Res; resource; calibration; cap; InClass; one; bringIn; readOff;
 sidesOf; protocols; knockRun; knocksRun.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_OneWireAfterAnother
import Definitions.Def_APFPaper1_ContinuationWords
import Definitions.Def_APFPaper1_KeptByFragments

set_option autoImplicit false
namespace APFMark.Words

open LawsOfForm APFPaper1.Continuation
open APFMark.Inside (modulator feedBack ringWireIn)

abbrev Ctx : Type := APFMark.Inside.Ctx
abbrev St (g : Ctx) : Type := APFMark.Inside.St g

/-- The fragments of a context: a wire of it, and a reading of the own cell of one of its places. Each
begins and ends in its context. -/
inductive Fr : Ctx → Ctx → Type
  | wire (g : Ctx) (w : APFMark.Inside.Wire g.dims) : Fr g g
  | read (g : Ctx) (i : Fin (g.dims.1 + 1)) : Fr g g

/-- Where a fragment runs: a wire runs from every state; a reading runs where its cell is marked. -/
def runs : {g h : Ctx} → Fr g h → St g → Prop
  | _, _, .wire _ _, _ => True
  | _, _, .read _ i, x => value (x.1 i) = true

/-- What a fragment makes of a state: a wire redraws it; a reading leaves it. -/
def act : {g h : Ctx} → Fr g h → St g → St h
  | _, _, .wire g w, x => APFMark.Inside.runWire g.dims w x
  | _, _, .read _ _, x => x

/-- The step relation on single fragments. -/
def step : (g h : Ctx) → Fr g h → St g → St h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

open Classical in
/-- What a fragment keeps, as records of the context `g` whose ledger is read: a wire of `g` keeps the
record of each place whose side it can change; a wire of another context keeps none of `g`'s; a reading
keeps none. -/
noncomputable def keptFrag (g : Ctx) : (h k : Ctx) → Fr h k → Finset (Fin (g.dims.1 + 1))
  | _, _, .wire h w => Finset.univ.filter (fun i : Fin (g.dims.1 + 1) =>
      h = g ∧ ∃ hi : i.val < h.dims.1 + 1,
        (⟨i.val, hi⟩ : Fin (h.dims.1 + 1)) ∈
          APFMark.Inside.canChangeSide h (APFMark.Inside.runWire h.dims w))
  | _, _, .read _ _ => ∅

abbrev Res : Ctx → Type := fun g => Finset (Fin (g.dims.1 + 1))

/-- A word's resource: the records its fragments keep. A record kept by two fragments is one record. -/
noncomputable def resource : (g : Ctx) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) keptFrag g w.2

/-- The bill: one unit a record, as in the earlier mark worlds. -/
abbrev calibration : (g : Ctx) → Res g → NNReal := fun g => APFMark.Inside.calibration g

/-- The capacity of a context: the number of its places, as in the earlier mark worlds. -/
abbrev cap : Ctx → NNReal := fun g => APFMark.Inside.cap g

/-- What can follow a state: the foundation's class. A word can follow when it runs from the state and
its bill is no more than the capacity. -/
noncomputable abbrev InClass (g : Ctx) : St g → WordFrom Fr g → Prop :=
  Cont step resource calibration cap g

/-- The word of one fragment, as a process of its context. -/
def one (g : Ctx) (f : Fr g g) : WordFrom Fr g := ⟨g, Word.single f⟩

/-- The wire that draws one cell off the list into every listed cell, and leaves the cells off the
list. -/
def bringIn (g : Ctx) (j : Fin (g.dims.2 + 1)) : APFMark.Inside.Wire g.dims :=
  (fun _ => Expr.var (g.dims.1 + 1 + j.val), fun l => Expr.var (g.dims.1 + 1 + l.val))

/-- The word that reads a cell off the list: bring it in, then read the first place's own cell. -/
def readOff (g : Ctx) (j : Fin (g.dims.2 + 1)) : WordFrom Fr g :=
  ⟨g, Word.cons (Fr.wire g (bringIn g j)) (Word.single (Fr.read g 0))⟩

/-- The sides of a state, by the number of the place. -/
def sidesOf (g : Ctx) (z : St g) : Nat → Bool :=
  fun n => if h : n < g.dims.1 + 1 then APFMark.Inside.sideAt g.dims g.content ⟨n, h⟩ z else false

/-- The protocols: the one-fragment words of the wires of rows. -/
def protocols : (g : Ctx) → Set (WordFrom Fr g) := fun g =>
  {w | ∃ a : APFMark.Places.Row g.dims.1,
    w = one g (Fr.wire g (APFMark.Inside.prWire g.dims a))}

/-- A knock of the modulator as a run of five steps: the feed-back, then four steps of the ring. -/
def knockRun (a : Expr) : Word Fr modulator modulator :=
  Word.cons (Fr.wire modulator (feedBack modulator 0 0))
    (Word.cons (Fr.wire modulator (ringWireIn a))
      (Word.cons (Fr.wire modulator (ringWireIn a))
        (Word.cons (Fr.wire modulator (ringWireIn a))
          (Word.cons (Fr.wire modulator (ringWireIn a)) (Word.nil modulator)))))

/-- Any number of knocks, one run after another. -/
def knocksRun (a : Expr) : Nat → Word Fr modulator modulator
  | 0 => Word.nil modulator
  | n + 1 => (knockRun a).append (knocksRun a n)

end APFMark.Words
