/-
name: APFBuilder_ThePageWithRingsAndMoversAndRecordsAllDrawnInMarksAndLinesThatARecordHoldsBack
title: The page with rings and movers and records all drawn in marks and lines that a record holds back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 24 December 2026, on the author's word of 13:24 ("Let's get b06 first"), with the strict rule taken from Auditor 330, passed by Auditor 332 and landed on record 284. The form of rings and movers is Sib's (rows 5625 and 5626). No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Cell, cellStep, seenAs, cellRest, Quiet, StagesOf, Gate, PName, Touches, (an instance), Page, redrawPage, atRest, noLine, only, settlePage, crossLine, SettledPage, book, dataOf, pageRest, held, through, gatesAt, BookIs, written. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_and_movers_are_both_drawn_in_marks_and_whose_every_hold_is_a_run_of_crossings
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

/-- the nine marks where one output is written down. `c0` to `c3`: the output, as the reference stands at none, one, two or three knocks. `nt`: a cross round the four. `nd`: a cross
round the line. `g`: marked while the line is crossed and the output stands marked. `nk`, `k`: the record, a mark that re-enters its own cross -/
structure Cell where
  (c0 c1 c2 c3 nt nd g nk k : Bool)
  deriving DecidableEq

/-- every mark of the place redrawn once. `d`: its line. `v`: the ring it reads. `w`: the reference -/
def cellStep (b d : Bool) (v w : Seen) (x : Cell) : Cell where
  c0 := cross [w.s3, w.s7, if b then v.s6 else v.s2]
  c1 := cross [w.s2, w.s7, if b then v.s3 else v.s6]
  c2 := cross [w.s2, w.s6, if b then v.s7 else v.s3]
  c3 := cross [w.s3, w.s6, if b then v.s2 else v.s7]
  nt := cross [x.c0, x.c1, x.c2, x.c3]
  nd := cross [d]
  g := cross [x.nd, x.nt]
  nk := cross [x.k, x.g]
  k := cross [x.nk]

/-- what a ring with outputs `p` reads at `b`, against a reference with outputs `q` -/
def seenAs (b : Bool) (p q : Out) : Bool := if b then (against q.1 q.2 p.1 p.2).2 else (against q.1 q.2 p.1 p.2).1

/-- the place at rest: the record as it stands, the other marks as the two rings have them -/
def cellRest (b κ : Bool) (p q : Out) : Cell :=
  { c0 := !(q.1 || q.2 || !(if b then p.2 else p.1)), c1 := !(!q.1 || q.2 || !(if b then !p.1 else p.2)), c2 := !(!q.1 || !q.2 || (if b then p.2 else p.1)),
    c3 := !(q.1 || !q.2 || (if b then !p.1 else p.2)), nt := !(seenAs b p q), nd := true, g := false, nk := !κ, k := κ }

/-- the record's own line at rest, and the record standing as `κ` says -/
def Quiet (κ : Bool) (x : Cell) : Prop := x.nd = true ∧ x.g = false ∧ x.nk = !κ ∧ x.k = κ

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

/-- **the four stages of a crossing, and the way back from the first.** From rest with outputs `p`: each stage is reached in twelve redrawings and stays; the last is the rest that the
tree's step ends at. And if after the first the line opens again with no pass, the form is as it was. -/
def StagesOf (ℓ : Name N m) (p : Fin N → Out) (S1 S2 S3 : Form N m) : Prop :=
  (settle τ (shutAt ℓ) (rest τ p) = S1 ∧ redraw τ (shutAt ℓ) S1 = S1) ∧ (settle τ (passAt ℓ) S1 = S2 ∧ redraw τ (passAt ℓ) S2 = S2) ∧
    (settle τ (shutAt ℓ) S2 = S3 ∧ redraw τ (shutAt ℓ) S3 = S3) ∧ settle τ quiet S3 = rest τ (doesTo τ ℓ p) ∧ settle τ quiet S1 = rest τ p

variable {n : ℕ}

/-- two marks more on each line of a ring or of a mover: `e`, a cross round the line, and `f`, a cross round `e` and round every record that the line would move -/
structure Gate where
  (e f : Bool)
  deriving DecidableEq

/-- the lines of the page: those of the rings and the movers, and one for each record -/
abbrev PName (n : ℕ) : Type := Name (n + 1) 2 ⊕ Rd n

/-- the records a line would move. Of the reference's own line, and of a mover's: all. Of a data ring's own line: the two of that ring -/
def Touches : Name (n + 1) 2 → Rd n → Prop
  | .inl r, o => r = 0 ∨ r = o.1.succ
  | .inr _, _ => True

instance (ℓ : Name (n + 1) 2) (o : Rd n) : Decidable (Touches ℓ o) := by cases ℓ <;> unfold Touches <;> infer_instance

/-- **the page:** Sib's form of rings and movers; its lines, each let by through its two marks; and a place for the record of each output of the data -/
@[ext] structure Page (n : ℕ) where
  form : Form (n + 1) 2
  gates : Name (n + 1) 2 → Gate
  places : Rd n → Cell

/-- every mark of the page redrawn once. The form is redrawn as on the tree, but that a line passes only where its mark `f` stands -/
def redrawPage (shut pass : Name (n + 1) 2 → Bool) (d : Rd n → Bool) (z : Page n) : Page n where
  form := redraw (twoMovers n) ⟨shut, fun ℓ => (z.gates ℓ).f⟩ z.form
  gates ℓ := ⟨cross [pass ℓ], cross [(z.gates ℓ).e, decide (∃ o, Touches ℓ o ∧ (z.places o).k = true)]⟩
  places o := cellStep o.2 (d o) (z.form o.1.succ).1.seen (z.form 0).1.seen (z.places o)

/-- no line crossed -/
def atRest : Name (n + 1) 2 → Bool := fun _ => false

def noLine : Rd n → Bool := fun _ => false

/-- one line crossed -/
def only (ℓ : Name (n + 1) 2) : Name (n + 1) 2 → Bool := fun k => decide (k = ℓ)

/-- let it settle: sixteen redrawings, which is enough -/
def settlePage (shut pass : Name (n + 1) 2 → Bool) (d : Rd n → Bool) (z : Page n) : Page n := (redrawPage shut pass d)^[16] z

/-- **to cross a line of the page.** A ring's or a mover's goes through its four stages, as on the tree: shut, pass, stop, open. A record's line is crossed, and crossed back. **Any
line may be crossed at any time** -/
def crossLine : PName n → Page n → Page n
  | .inl ℓ, z => settlePage atRest atRest noLine (settlePage (only ℓ) atRest noLine (settlePage (only ℓ) (only ℓ) noLine (settlePage (only ℓ) atRest noLine z)))
  | .inr o, z => settlePage atRest atRest noLine (settlePage atRest atRest (fun o' => decide (o' = o)) z)

/-- a page is settled when, with every line at rest, redrawing it changes nothing -/
def SettledPage (z : Page n) : Prop := redrawPage atRest atRest noLine z = z

/-- **the book:** the records that stand -/
def book (z : Page n) : Finset (Rd n) := Finset.univ.filter fun o => (z.places o).k = true

/-- what the data read, against the reference -/
def dataOf (p : Fin (n + 1) → Out) : Outs n := readAgainst (asOuts p)

/-- the page at rest, with these outputs and these records -/
def pageRest (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : Page n where
  form := rest (twoMovers n) p
  gates _ := ⟨true, false⟩
  places o := cellRest o.2 (decide (o ∈ B)) (p o.1.succ) (p 0)

/-- a line is held: some record that it would move stands -/
def held (B : Finset (Rd n)) (ℓ : Name (n + 1) 2) : Bool := decide (∃ o, Touches ℓ o ∧ o ∈ B)

/-- what comes through -/
def through (pass : Name (n + 1) 2 → Bool) (B : Finset (Rd n)) : Name (n + 1) 2 → Bool := fun ℓ => pass ℓ && !held B ℓ

def gatesAt (pass : Name (n + 1) 2 → Bool) (B : Finset (Rd n)) : Name (n + 1) 2 → Gate := fun ℓ => ⟨!pass ℓ, through pass B ℓ⟩

/-- every record stands as the book says, and no record's line is crossed -/
def BookIs (B : Finset (Rd n)) (c : Rd n → Cell) : Prop := ∀ o, Quiet (decide (o ∈ B)) (c o)

/-- what a record's line leaves in the book -/
def written (o : Rd n) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : Finset (Rd n) := if dataOf p o = true then insert o B else B

end APFBuilder.TheBookDrawn
