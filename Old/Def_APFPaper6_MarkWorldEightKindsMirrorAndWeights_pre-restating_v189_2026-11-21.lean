/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_MarkWorldEightKindsMirrorAndWeights
title: At the place with three marks: the eight kinds as a list, the key of a raw state, the mirror image of a number, a raw state, a fragment and a word, and the table of weights between the six headings
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Def_APFPaper6_KindOfWhatIsHeldAtAMark and
 NOTE_derivation_pass_86 (its section 8: the count of eight kinds, the count of 512 and the remark on one
 hand were by hand; a score between sides of different marks was not typed). The world ledger's
 mismatch 4 (the bank's gauge template is one-handed; the test was to run when records entered the
 world). The author's word of 2026-11-19 23:32 HST: "complete the things undone".
status: SUPPLIED. Names for use in three theorem files of this pass.
statement: eightKinds is the list of eight kinds: every side shut; no side shut; one side shut, for each
 of the six. keyOf is how the six records read together with the kind. flipNum is the mirror image of a
 number: the parts on the two headings exchanged, the second of each pair turned over, one pair reversed.
 mirrorSt is the mirror image of a raw state: the mirror number, with the two records of each mark
 exchanged. mirrorFr and mirrorWord rename each side in a fragment and in a word. headingTable is one
 for a heading with itself, nought for the two headings of one axis, and a half for headings of
 different axes.
-/
import Definitions.Def_APFPaper6_KindOfWhatIsHeldAtAMark
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- The eight kinds: every side shut (nothing held); no side shut; one side shut, for each of the six. -/
def eightKinds : Finset (Fin 3 × Bool → Bool) :=
  insert (fun _ => true) (insert (fun _ => false)
    (Finset.univ.image (fun i : Fin 3 × Bool => fun j => decide (j = i))))

/-- The key of a raw state: how its six records read, and its kind. -/
def keyOf (x : St) : (Rc → Bool) × (Fin 3 × Bool → Bool) := (x.1, kindOf x.2)

/-- The mirror image of a number. -/
def flipNum (q : Num4) : Num4 := ⟨q.y, -q.z, -q.r, q.x⟩

/-- The mirror image of a raw state: the mirror number, with the two records of each mark exchanged. -/
def mirrorSt (x : St) : St := (fun r => x.1 (r.1, !r.2), flipNum x.2)

/-- A fragment with its side renamed. -/
def mirrorFr : {g h : Fin 3} → Fr g h → Fr g h
  | _, _, .rd k s => .rd k (!s)
  | _, _, .mk k s => .mk k (!s)
  | _, _, .cross k => .cross k

/-- A word with every side renamed. -/
def mirrorWord : {g h : Fin 3} → Word Fr g h → Word Fr g h
  | _, _, Word.nil g => Word.nil g
  | _, _, Word.cons f w => Word.cons (mirrorFr f) (mirrorWord w)

/-- The table of weights between the six headings: one for a heading with itself, nought for the two
headings of one axis, a half for headings of different axes. -/
noncomputable def headingTable : Fin 3 × Bool → Fin 3 × Bool → ℝ := fun i j =>
  if i = j then 1 else if i.1 = j.1 then 0 else 1 / 2

end APFPaper6.MarkWorld
