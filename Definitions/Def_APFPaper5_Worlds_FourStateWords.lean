/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_FourStateWords
title: Supplied data for worlds on four raw states in which an admitted one-letter word acts on the states: the run of a word, the continuation relation it gives, and four maps of the states
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
revision_note: these are worlds built on the data of World C (Def_APFPaper5_Worlds_FourObjects). EightHoldOn4
 is built from the declared Lean forms as they stood at FOUNDATION_INPUTS revision 2026-10-04.1; B02's added
 sentence (revision 2026-11-14.1) is proved of each world separately.
source: supplied data, chosen by this seat. The reading of "the state after a word" is that of
 Thm_APFB01_hold_rearranges (APFB01 hold_draws_nothing_of_derivative): the state after a word u is one whose
 continuation profile is the profile before, read after u.
standing: supplied data only. Nothing here is an input, a reading or a claim about a physical context.
contents: run4 t s x w is the raw state reached from x by the word w, where the letter true acts by the map t
 and the letter false by the map s. contOf t s admits a word at a raw state when dA is held on its true side at
 the state the word leads to. opposed4 counts the distinctions (dA, dB) on which two raw states are held on
 opposite sides. quarterMap sends (a, b) to (b, not a). mixMap sends (a, b) to (a, a differs from b).
 mergeMap sends (a, b) to (a, a). swapMap sends (a, b) to (b, a). Here a is the side of dA and b that of dB.
-/
import Definitions.Def_APFPaper5_Worlds_FourObjects

set_option autoImplicit false
namespace APFPaper5.Worlds

/-- The raw state reached by a word: the letter true acts by `t`, the letter false by `s`. -/
def run4 (t s : Fin 4 → Fin 4) : Fin 4 → List Bool → Fin 4
  | x, [] => x
  | x, true :: w => run4 t s (t x) w
  | x, false :: w => run4 t s (s x) w

/-- A word is admitted at a raw state when dA is held on its true side at the state the word leads to. -/
def contOf (t s : Fin 4 → Fin 4) (x : Fin 4) (w : List Bool) : Prop := dA (run4 t s x w) = true

/-- The number of the two distinctions on which two raw states are held on opposite sides. -/
def opposed4 (x y : Fin 4) : ℕ :=
  (if dA x = dA y then 0 else 1) + (if dB x = dB y then 0 else 1)

/-- Exchange the two distinctions and turn one over: (a, b) to (b, not a). -/
def quarterMap (x : Fin 4) : Fin 4 := if x = 0 then 2 else if x = 1 then 0 else if x = 2 then 3 else 1

/-- Keep dA; dB comes to read whether the two were opposed: (a, b) to (a, a differs from b). -/
def mixMap (x : Fin 4) : Fin 4 := if x = 0 then 0 else if x = 1 then 3 else if x = 2 then 2 else 1

/-- Both distinctions take the side dA had: (a, b) to (a, a). -/
def mergeMap (x : Fin 4) : Fin 4 := if x = 0 then 0 else if x = 1 then 3 else if x = 2 then 0 else 3

/-- Exchange the two distinctions: (a, b) to (b, a). -/
def swapMap (x : Fin 4) : Fin 4 := if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 1 else 3

end APFPaper5.Worlds
