/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TheTieAsAWord
title: Two ways on the grid with the mark of the pair as a word: a making and a reading of the pair's record, the bill, the story of a pair as one word, and the two ways' sides at a place read as the pull-back seat's record frame reads them
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's ruling of 2026-11-20 08:19 HST, "Yes, proceed", to this seat's
 question "is gaining a side of it one record, billed as one?" (this seat's record
 RULING_a_gain_of_a_side_of_the_mark_of_the_pair_is_one_record_billed_as_one_2026-11-20). The pull-back
 seat's Def_APFPaper1_RecordOccupant and Thm_APFPaper1_RecordOccupant_sides (its pass 22 of
 2026-11-14), read on the build machine and carried into this tree with their bytes unchanged. Paper 1
 Technical Supplement v9.28, line 7313, read on the build machine: C4, "Linking costs extra, both to
 make and to keep." Codebank v24.3, apf/core.py, the docstring of check_L_nc. This seat's
 Def_APFPaper6_TwoWaysOnTheGrid (pass 92) and Def_APFPaper6_TheMarkOfThePair (pass 93), which this
 joins.
status: SUPPLIED, with one part RULED. Ruled: a gain of a side of the mark of the pair keeps one
 record, billed as one. Supplied and not ruled: that there is such a making; that its record is of the
 place and of the two marks then present; that a reading of it is a word. That two things at two places
 hold the joint ruled for one place is this seat's step, NOT RULED.
statement: Rc is a record: a way's record of a side, or the pair's record of a side of the mark of the
 pair at a place for the two marks then present. Fr has a reading and a making for each kind of
 record, and a record of the rule for each way. made and madePair are what the two makings leave.
 runs, act, step, kf, keptFrag, resource, calibration, cap and InClass are the world's execution, kept
 records, bill and continuation class. readSide reads a record. gain and tie are the one-making words.
 story is one word: a making of the mark of the pair, a record of the rule for each way, then a making
 by the first way and one by the second. storyUntied is the same without the first making. canBe says
 the two ways can be found on a pair of sides of their present marks, one after the other. readsWay,
 readsWayOpposed, RecHere, allowsHere and gainRec read the sides, the records and the makings at one
 place as the pull-back seat's record frame reads them.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TiedGrid

/-- The axis each way's number is laid along. -/
abbrev Ctx : Type := Fin 3 × Fin 3

/-- A record: a way's record of a side of a mark at a place, or the pair's record of a side of the mark
of the pair at a place, for the two marks then present. -/
abbrev Rc : Type := TwoWaysGrid.Rc ⊕ (V3 × Fin 3 × Fin 3 × Bool)

abbrev St : Type := (Rc → Bool) × TwoWaysGrid.JField

abbrev Raw : Ctx → Type := fun _ => St

/-- The record of a side of a way's present mark at a place. -/
def wayRec (w : Bool) (c : Ctx) (p : V3) (s : Bool) : Rc := Sum.inl (TwoWaysGrid.recAt w c p s)

/-- The record of a side of the mark of the pair at a place, for the two marks then present. -/
def pairRec (c : Ctx) (p : V3) (u : Bool) : Rc := Sum.inr (p, c.1, c.2, u)

/-- The fragments: a reading and a making of a way's record, a reading and a making of the pair's
record, and a record of the rule for each way. -/
inductive Fr : Ctx → Ctx → Type
  | rd (c : Ctx) (w : Bool) (p : V3) (s : Bool) : Fr c c
  | rdPair (c : Ctx) (p : V3) (u : Bool) : Fr c c
  | mk (c : Ctx) (w : Bool) (p : V3) (s : Bool) : Fr c c
  | mkPair (c : Ctx) (p : V3) (u : Bool) : Fr c c
  | tick1 (c : Ctx) : Fr c (c.1 + 1, c.2)
  | tick2 (c : Ctx) : Fr c (c.1, c.2 + 1)

/-- What a making by a way leaves. -/
def made (c : Ctx) (w : Bool) (p : V3) (s : Bool) (x : St) : St :=
  (Function.update x.1 (wayRec w c p s) true, TwoWaysGrid.madeF w p s x.2)

/-- What a making of the mark of the pair leaves. -/
def madePair (c : Ctx) (p : V3) (u : Bool) (x : St) : St :=
  (Function.update x.1 (pairRec c p u) true, TwoWaysGrid.madePairF p u x.2)

def runs : {g h : Ctx} → Fr g h → St → Prop
  | _, _, .rd c w p s, x => x.1 (wayRec w c p s) = true
  | _, _, .rdPair c p u, x => x.1 (pairRec c p u) = true
  | _, _, .mk _ w p s, x => TwoWaysGrid.openAt w p s x.2
  | _, _, .mkPair _ p u, x => TwoWaysGrid.openPairAt p u x.2
  | _, _, .tick1 _, _ => True
  | _, _, .tick2 _, _ => True

def act : {g h : Ctx} → Fr g h → St → St
  | _, _, .rd _ _ _ _, x => x
  | _, _, .rdPair _ _ _, x => x
  | _, _, .mk c w p s, x => made c w p s x
  | _, _, .mkPair c p u, x => madePair c p u x
  | _, _, .tick1 c, x => (x.1, TwoWaysGrid.tickFirst (c.1 + 1) x.2)
  | _, _, .tick2 c, x => (x.1, TwoWaysGrid.tickSecond (c.2 + 1) x.2)

def step : (g h : Ctx) → Fr g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

def kf : {h k : Ctx} → Fr h k → Finset Rc
  | _, _, .rd c w p s => {wayRec w c p s}
  | _, _, .rdPair c p u => {pairRec c p u}
  | _, _, .mk c w p s => {wayRec w c p s}
  | _, _, .mkPair c p u => {pairRec c p u}
  | _, _, .tick1 _ => ∅
  | _, _, .tick2 _ => ∅

def keptFrag : (g h k : Ctx) → Fr h k → Finset Rc := fun _ _ _ f => kf f

abbrev Res : Ctx → Type := fun _ => Finset Rc

def resource : (g : Ctx) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := fun _ => Rc) keptFrag g w.2

/-- A record costs one unit, the pair's record like a way's. -/
def calibration : (g : Ctx) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- One capacity for the whole patch, to be given. -/
def cap (C : NNReal) : Ctx → NNReal := fun _ => C

abbrev InClass (C : NNReal) : (g : Ctx) → Raw g → WordFrom Fr g → Prop :=
  Cont step resource calibration (cap C)

/-- What is read: a side of a way's present mark at a place, or a side of the mark of the pair at a
place. -/
abbrev Dn : Type := (Bool × V3 × Bool) ⊕ (V3 × Bool)

def readSide : (g : Ctx) → Dn → Raw g → Bool
  | g, Sum.inl d, x => x.1 (wayRec d.1 g d.2.1 d.2.2)
  | g, Sum.inr d, x => x.1 (pairRec g d.1 d.2)

/-- The one-making word of a way. -/
def gain (c : Ctx) (w : Bool) (p : V3) (s : Bool) : WordFrom Fr c :=
  ⟨c, Word.cons (Fr.mk c w p s) (Word.nil c)⟩

/-- The one-making word of the mark of the pair. -/
def tie (c : Ctx) (p : V3) (u : Bool) : WordFrom Fr c :=
  ⟨c, Word.cons (Fr.mkPair c p u) (Word.nil c)⟩

/-- The story of a pair as one word: a making of the mark of the pair at `p0` on side `u`, a record of
the rule for each way, then a making by the first way at `p` on side `s` and one by the second at `q`
on side `t`. -/
def story (c : Ctx) (p0 : V3) (u : Bool) (p : V3) (s : Bool) (q : V3) (t : Bool) :
    WordFrom Fr c :=
  ⟨(c.1 + 1, c.2 + 1),
    Word.cons (Fr.mkPair c p0 u)
      (Word.cons (Fr.tick1 c)
        (Word.cons (Fr.tick2 (c.1 + 1, c.2))
          (Word.cons (Fr.mk (c.1 + 1, c.2 + 1) true p s)
            (Word.cons (Fr.mk (c.1 + 1, c.2 + 1) false q t) (Word.nil (c.1 + 1, c.2 + 1))))))⟩

/-- The same word without the making of the mark of the pair. -/
def storyUntied (c : Ctx) (p : V3) (s : Bool) (q : V3) (t : Bool) : WordFrom Fr c :=
  ⟨(c.1 + 1, c.2 + 1),
    Word.cons (Fr.tick1 c)
      (Word.cons (Fr.tick2 (c.1 + 1, c.2))
        (Word.cons (Fr.mk (c.1 + 1, c.2 + 1) true p s)
          (Word.cons (Fr.mk (c.1 + 1, c.2 + 1) false q t) (Word.nil (c.1 + 1, c.2 + 1)))))⟩

/-- The two ways can be found on this pair of sides of their present marks: the first can gain its
side, and the second can then gain its own. -/
def canBe (J : TwoWays.Joint2) (x : Bool × Bool) : Prop :=
  TwoWays.firstOpen x.1 J ∧ TwoWays.secondOpen x.2 (TwoWays.gainFirst x.1 J)

/-- The side of a way in a pair of sides. -/
def readsWay : Bool → Bool × Bool → Bool
  | true, x => x.1
  | false, x => x.2

/-- The same with the second way's sides read the other way round. -/
def readsWayOpposed : Bool → Bool × Bool → Bool
  | true, x => x.1
  | false, x => !x.2

/-- The records of one place and its two present marks: a way's record of a side, or the pair's record
of a side of the mark of the pair. -/
abbrev RecHere : Type := (Bool × Bool) ⊕ Bool

/-- The pairs of sides a record allows. -/
def allowsHere : RecHere → Bool × Bool → Prop
  | Sum.inl (true, s), x => x.1 = s
  | Sum.inl (false, t), x => x.2 = t
  | Sum.inr true, x => x.1 = x.2
  | Sum.inr false, x => x.1 = !x.2

/-- What the making of a record leaves of a joint. -/
def gainRec : RecHere → TwoWays.Joint2 → TwoWays.Joint2
  | Sum.inl (true, s), J => TwoWays.gainFirst s J
  | Sum.inl (false, t), J => TwoWays.gainSecond t J
  | Sum.inr u, J => TwoWaysGrid.gainPair u J

end APFPaper6.TiedGrid
