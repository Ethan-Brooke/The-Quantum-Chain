/-
name: APFSeeker_SevenRefreshesAndTheirMirrorAndWhatTheThirdMarkReadsAfterEach
title: Seven refreshes and their mirror and what the third mark reads after each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: first, schedule, checkEnd, read3, Verified, (an instance), Checked. Both orders settle the ring.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ListsOfGatesToRefreshAndTheTwoWaysOutOfTheBlankRing
import Theorems.Thm_APFSeeker_One_fixed_list_blanks_a_ring_crossed_back_after_one_change_from_every_settled_start_and_from_the_blank_ring_two_lists_of_three_lead_to_two_settled_ends

set_option autoImplicit false

namespace Blank362

open LawsOfForm CausalOrder OwnMotion CompletionStudy

open APFPaper5.K1.SideAndRing (St held knock)

open APFSib.E4AsWritten (TurnsSome)

def first : List Selection :=
  let p := pick [0,1,2,5,6]
  [p,p,pick [0,1,2,3,5,6],allEight,allEight,allEight,pick [0,1,2,3,4,6,7]]

def schedule (b : Bool) := if b then first.map swapG else first

def checkEnd (b : Bool) (x : St) : St := (x.1,finish x.1 x.2 (schedule b))

def read3 (b : Bool) (x : St) : Bool := (checkEnd b x).2 3

def Verified (x : St) : Prop :=
  let y := CompletionStudy.flip x
  (held (checkEnd false y) ∧ held (checkEnd true y)) ∧
  (enabled x = true ↔ ¬held y ∧ read3 false y = read3 true y)

instance (x : St) : Decidable (Verified x) := by unfold Verified; dsimp only; unfold held; infer_instance

/-- The crossing test uses neither a prescribed endpoint nor a duration. -/
inductive Checked (u : St) : ℕ → Bool → St → Prop where
  | start : held u → Checked u 0 true u
  | gate {n : ℕ} {p : Bool} {x : St} {v : Gates} :
      Checked u n p x → TurnsSome x.1 x.2 v → Checked u n true (x.1,v)
  | cross {n : ℕ} {x : St} :
      Checked u n true x → ¬ held (CompletionStudy.flip x) →
      read3 false (CompletionStudy.flip x) = read3 true (CompletionStudy.flip x) →
      Checked u (n+1) false (CompletionStudy.flip x)

end Blank362
