/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_LineWorld
title: A supplied order of records on a line of contexts, in which a later record is at most as many contexts away as it is records later
inputs_revision: 2026-11-18.3 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-18 23:14 PST: "time is realted to the speed of light ... its an artifact of the
 refresh rate of distinction". This is that sentence taken literally as data: each context makes its records
 one after another, and a way carries from one context to the next in one record.
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight. This seat's
 choices: the contexts stand on a line and are numbered by the whole numbers; every context makes records
 at one rate; one context a record is the most a way carries. The rate is put in by hand and is the thing
 the author's idea would have to explain.
statement: a LineRecord is a pair: which record of its context it is (count), and which context (ctx). One
 is before another when the second is at most as many contexts away, in either direction, as it is records
 later. toTwoWay sends a record to the pair (count plus ctx, count minus ctx). interval is the square of the
 records later minus the square of the contexts away.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.LineWorld

/-- A record on a line of contexts: which record of its context, and which context. -/
@[ext] structure LineRecord where
  /-- Which record of its context it is. -/
  count : ℤ
  /-- Which context it is a record of. -/
  ctx : ℤ

/-- One record is before another when the second is at most as many contexts away, in either
direction, as it is records later. -/
instance : PartialOrder LineRecord where
  le a b := a.ctx - b.ctx ≤ b.count - a.count ∧ b.ctx - a.ctx ≤ b.count - a.count
  le_refl a := by constructor <;> omega
  le_trans a b c h1 h2 := by
    obtain ⟨h11, h12⟩ := h1
    obtain ⟨h21, h22⟩ := h2
    constructor <;> omega
  le_antisymm a b h1 h2 := by
    obtain ⟨h11, h12⟩ := h1
    obtain ⟨h21, h22⟩ := h2
    apply LineRecord.ext <;> omega

/-- The two ways of the line: records later plus contexts along, and records later minus contexts
along. -/
def toTwoWay (r : LineRecord) : ℤ × ℤ := (r.count + r.ctx, r.count - r.ctx)

/-- The square of the records later minus the square of the contexts away. -/
def interval (x y : LineRecord) : ℤ := (y.count - x.count) ^ 2 - (y.ctx - x.ctx) ^ 2

end APFPaper6.LineWorld
