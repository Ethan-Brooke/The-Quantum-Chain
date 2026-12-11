/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_MarksOnTheGrid
title: Marks at every place of the grid: a way's two-part number at each place, a record of the rule that turns it onto the next axis and hops it one place, a making at a place that gains a side and leaves what is held at that place, and readings
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Def_APFPaper6_MarkAndMaking (pass 86: the place with three marks),
 Def_APFPaper6_OneAxisRule (fieldStep3N, the one-axis rule on a whole field, pass 74) and
 NOTE_derivation_pass_86, section 8 ("Marks at more than one place. The ways between places still keep
 no record and meet no mark."). The author's rulings of 2026-11-19 13:31 HST (at a place a way holds one
 two-part number, read along each of the three axes) and 2026-11-18 17:48 HST. The pull-back seat's
 two-sided world (pass 134), for the shape of fragments, bill and words. The author's word of
 2026-11-19 23:32 HST: "complete the things undone".
status: SUPPLIED. Supplied: one way only; the axes taken round and round (the order with the axes there
 and back, row 9 of the world ledger, is NOT modelled); the context is the axis the whole field is laid
 along, the same at every place; a making at a place leaves what is held wholly at that place, on the
 heading gained; a record costs one unit; one capacity for the whole patch.
statement: Rc is a record: a place, a mark and a side. St is a raw state: how the records read, and the
 two-part number at each place as laid along the present axis. ahead and behind are the neighbours of a
 place along an axis. tickField is one record of the rule on the whole field: at each place the number
 turns onto the next axis, and the part on each heading hops one place along it. onlyAt is a field that
 is nought but at one place. Fr is the fragments: a reading, a making at a place, a record of the rule.
 made, runs, act, step, kf, keptFrag, resource, calibration, cap, InClass are as at the place with three
 marks, with the capacity a number to be given. readSide reads a record. gain is the one-making word.
 hopOf and grow say how far a word can have carried what is held: one more place along its axis for each
 record of the rule. HeldInBox says a field is nought outside a box round a place.
-/
import Definitions.Def_APFPaper6_MarkAndMaking

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkGrid

/-- A record: a place, a mark and a side. -/
abbrev Rc : Type := V3 × Fin 3 × Bool

/-- A raw state: how the records read, and the two-part number at each place as laid along the present
axis. -/
abbrev St : Type := (Rc → Bool) × (V3 → Num4)

abbrev Raw : Fin 3 → Type := fun _ => St

/-- The next place along an axis. -/
def ahead : Fin 3 → V3 → V3
  | ⟨0, _⟩, p => ⟨p.x + 1, p.y, p.z⟩
  | ⟨1, _⟩, p => ⟨p.x, p.y + 1, p.z⟩
  | ⟨2, _⟩, p => ⟨p.x, p.y, p.z + 1⟩

/-- The place before along an axis. -/
def behind : Fin 3 → V3 → V3
  | ⟨0, _⟩, p => ⟨p.x - 1, p.y, p.z⟩
  | ⟨1, _⟩, p => ⟨p.x, p.y - 1, p.z⟩
  | ⟨2, _⟩, p => ⟨p.x, p.y, p.z - 1⟩

/-- One record of the rule on the whole field, onto axis `k`: at each place the number turns onto the
axis, the part on the heading with the axis arrives from the place behind, and the part on the heading
against it from the place ahead. -/
def tickField (k : Fin 3) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  ⟨(MarkWorld.relay (ψ (behind k p))).r, (MarkWorld.relay (ψ (behind k p))).x,
    (MarkWorld.relay (ψ (ahead k p))).y, (MarkWorld.relay (ψ (ahead k p))).z⟩

/-- A field that is nought but at one place. -/
def onlyAt (c : V3) (q : Num4) : V3 → Num4 := fun p => if p = c then q else ⟨0, 0, 0, 0⟩

/-- The fragments: a reading of a record, a making at a place, and a record of the rule. -/
inductive Fr : Fin 3 → Fin 3 → Type
  | rd (p : V3) (k : Fin 3) (s : Bool) : Fr k k
  | mk (p : V3) (k : Fin 3) (s : Bool) : Fr k k
  | tick (k : Fin 3) : Fr k (k + 1)

/-- What a making leaves: its record reads true, and what is held is at its place, on the heading
gained. -/
def made (p : V3) (k : Fin 3) (s : Bool) (x : St) : St :=
  (Function.update x.1 (p, k, s) true, onlyAt p (MarkWorld.partOn s (x.2 p)))

def runs : {g h : Fin 3} → Fr g h → St → Prop
  | _, _, .rd p k s, x => x.1 (p, k, s) = true
  | _, _, .mk p _ s, x => MarkWorld.SideOpen s (x.2 p)
  | _, _, .tick _, _ => True

def act : {g h : Fin 3} → Fr g h → St → St
  | _, _, .rd _ _ _, x => x
  | _, _, .mk p k s, x => made p k s x
  | _, _, .tick k, x => (x.1, tickField (k + 1) x.2)

def step : (g h : Fin 3) → Fr g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

def kf : {h k : Fin 3} → Fr h k → Finset Rc
  | _, _, .rd p k s => {(p, k, s)}
  | _, _, .mk p k s => {(p, k, s)}
  | _, _, .tick _ => ∅

def keptFrag : (g h k : Fin 3) → Fr h k → Finset Rc := fun _ _ _ f => kf f

abbrev Res : Fin 3 → Type := fun _ => Finset Rc

def resource : (g : Fin 3) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := fun _ => Rc) keptFrag g w.2

def calibration : (g : Fin 3) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- One capacity for the whole patch, to be given. -/
def cap (C : NNReal) : Fin 3 → NNReal := fun _ => C

abbrev InClass (C : NNReal) : (g : Fin 3) → Raw g → WordFrom Fr g → Prop :=
  Cont step resource calibration (cap C)

/-- A record read: the side `d.2` of the mark of the present axis at the place `d.1`. -/
def readSide : (g : Fin 3) → V3 × Bool → Raw g → Bool := fun g d x => x.1 (d.1, g, d.2)

/-- The one-making word. -/
def gain (p : V3) (g : Fin 3) (s : Bool) : WordFrom Fr g := ⟨g, Word.single (Fr.mk p g s)⟩

/-- How far one fragment can carry what is held: a record of the rule, one place more along its axis. -/
def hopOf : {g h : Fin 3} → Fr g h → V3 → V3
  | _, _, .rd _ _ _, n => n
  | _, _, .mk _ _ _, n => n
  | _, _, .tick k, n => ahead (k + 1) n

/-- How far a word can carry what is held. -/
def grow : {g h : Fin 3} → Word Fr g h → V3 → V3
  | _, _, Word.nil _, n => n
  | _, _, Word.cons f w, n => grow w (hopOf f n)

/-- A field is nought outside the box round `c` with half-widths `n`. -/
def HeldInBox (c n : V3) (ψ : V3 → Num4) : Prop :=
  ∀ p : V3, ψ p ≠ ⟨0, 0, 0, 0⟩ →
    c.x - n.x ≤ p.x ∧ p.x ≤ c.x + n.x ∧ c.y - n.y ≤ p.y ∧ p.y ≤ c.y + n.y ∧
      c.z - n.z ≤ p.z ∧ p.z ≤ c.z + n.z

end APFPaper6.MarkGrid
