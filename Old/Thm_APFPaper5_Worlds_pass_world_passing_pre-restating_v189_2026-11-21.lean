/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_pass_world_passing
title: In the pass world the mark crosses only where it is held and the pool is held, the crossing keeps the pool's record and bills one floor, one floor of cost leaves one context and lands at the other with the total unchanged, and the way back is there or not as the world is set
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_PassWorld). Paper 27 v1.2, section 2 and Appendix A (cost passes
 between two distinctions through a shared pool, the total fixed, nothing in transit, no transfer without
 the pool; A.5: what is released at one interface is absorbed at another). Paper 24 v1.4, section 4 (what
 a moving anchor sheds). The two hold readings (RULING_hold_readings_2026-11-14). FOUNDATION_INPUTS is not
 consumed.
consumes_inputs: none. Every statement is about supplied data.
statement: (pass_admitted_iff, no_pool_no_pass, no_mark_no_pass) the pass is a continuation exactly where
 the mark is here and the pool is held (and, from B, the way back is admitted). (pass_keeps_pool_record,
 pass_bills_one) it keeps the pool's record and bills 1. (moving_keeps_pool_record,
 moving_bills_at_least_one) every word with a pass in it keeps the pool's record and bills at least 1.
 (resting_fixes_the_state) a word with no pass in it leaves the state where it was.
 (flip_moves_the_mark, flip_leaves_the_pool, mark_arrives, pass_takes_occupant_to_occupant) the pass takes
 the mark from one context to the other, leaves the pool, and takes the occupant's state at A to the
 occupant's state at B. (cost_held) the family a state holds at a context costs the number of records it
 needs. (cost_passes_from_A_to_B) before the pass what is held at A costs 2 and what is held at B costs 1;
 after it, 1 and 2. (needed_total_fixed, cost_total_fixed) the cost of what is held, added over the two
 contexts with the pool counted at each, is the same before and after a pass. (cost_carried) an occupant's
 family costs 2.
 (nothing_drawn, still_held_after, flip_flip) the map of the pass on states, taken at every state, turns
 one distinction over at each context and meets both hold readings; two passes are back. (pass_adds_nothing_where_pool_kept) appending a pass to a
 word that already keeps the pool's record adds no record. (serve_and_pass_admitted, serve_and_pass_serves,
 serve_and_pass_keeps_what_serving_keeps, serve_and_pass_attains_the_family_cost) the word that serves the
 occupant's family and then passes is admitted at the occupant, serves every family, keeps what serving
 alone keeps, and its bill is the cost of the occupant's family. With the way back (ret = true): (round_trip_returns,
 round_trip_admitted, round_trip_bills_one) over and back is admitted at the occupant, returns it, and
 bills 1, no more than going over; (pass_is_undone_with_the_way_back) every admitted pass is undone by an
 admitted pass from where it arrives. Without it (ret = false): (stays_where_it_arrived, no_way_back,
 return_pass_not_admitted, pass_is_not_undone_without_the_way_back) every word that starts at B leaves the
 state where it was and ends at B, so no word undoes a pass.
reading: a hold that must keep a record in order to move is consistent with the eight declared forms and
 the record sentences (for the hold readings see the correction below). The floor is paid for keeping the pool, not for crossing: one who keeps the pool's
 record crosses at no further bill, and where the pool is not held nothing crosses. With the way back this
 is the exchange of Paper 27; without it, the one-way shedding of Paper 24.
bearing on the continuity clause: its third part (2026-11-12) is typed "every admissible turn is undone by
 an admissible turn" (APFPaper5.K3.TurnsLoseNothing), on one set of turns with no contexts. Read across
 contexts as "undone by an admitted turn from where it arrives", the world with the way back meets it and
 the world without it does not. That reading across contexts is this seat's, not a ruling.
correction (pass 52, 2026-11-14 17:30 HST): nothing_drawn and still_held_after are about the map `flip` taken
 at every state. The pass runs only where the mark is here and the pool is held. This header first said the
 pass "meets both hold readings"; said of the pass as it runs, the second reading holds on the mark exactly
 with the way back, and fails for the pool's own distinction in both settings
 (Thm_APFPaper5_Worlds_pass_world_hold_reading). The theorems are unchanged; prior header in Old/.
not_claimed: that the total is forced to be fixed (here it is fixed by construction: the mark is at A or
 at B); that the pass is a quarter turn (two passes are back, so the second half of sentence IV is not met
 by the pass); any rate, phase or sine law; that A2 selects moving over resting.
-/
import Theorems.Thm_APFPaper5_Worlds_pass_world_eight
import Definitions.Def_APFB02_HoldOnDistinctions

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.Worlds.PassWorld

theorem other_ne (g : Ctx) : g ≠ other g := by
  cases g <;> decide

theorem pass_executes (ret : Bool) (g : Ctx) (x y : G) :
    Executes (step ret) (wPass g).2 x y ↔
      (here g x = true ∧ x.2 = true ∧ (g = Ctx.B → ret = true)) ∧ y = flip x := by
  have e : Executes (step ret) (wPass g).2 x y ↔
      runs ret g (other g) Fr.pass x ∧ y = act Fr.pass x :=
    executes_single ret g (other g) Fr.pass x y
  rw [e]
  constructor
  · rintro ⟨⟨_, h1, h2, h3⟩, hy⟩
    exact ⟨⟨h1, h2, h3⟩, hy⟩
  · rintro ⟨⟨h1, h2, h3⟩, hy⟩
    exact ⟨⟨other_ne g, h1, h2, h3⟩, hy⟩

theorem pass_admitted_iff (ret : Bool) (g : Ctx) (x : G) :
    K ret g x (wPass g) ↔ here g x = true ∧ x.2 = true ∧ (g = Ctx.B → ret = true) := by
  constructor
  · rintro ⟨⟨y, hy⟩, _⟩
    exact ((pass_executes ret g x y).mp hy).1
  · intro h
    exact ⟨⟨flip x, (pass_executes ret g x (flip x)).mpr ⟨h, rfl⟩⟩, budget _ _⟩

theorem no_pool_no_pass (ret : Bool) (g : Ctx) (x : G) (hx : x.2 = false) :
    ¬ K ret g x (wPass g) := by
  intro h
  have h2 := ((pass_admitted_iff ret g x).mp h).2.1
  rw [hx] at h2
  exact Bool.noConfusion h2

theorem no_mark_no_pass (ret : Bool) (g : Ctx) (x : G) (hx : here g x = false) :
    ¬ K ret g x (wPass g) := by
  intro h
  have h1 := ((pass_admitted_iff ret g x).mp h).1
  rw [hx] at h1
  exact Bool.noConfusion h1

theorem pass_keeps_pool_record (g : Ctx) : kept g (wPass g) = {false} := by
  show (({false} : Finset Rec) ∪ ∅) = {false}
  rw [Finset.union_empty]

theorem pass_bills_one (g : Ctx) : calibration g (resource g (wPass g)) = 1 := by
  show ((kept g (wPass g)).card : NNReal) = 1
  rw [pass_keeps_pool_record, Finset.card_singleton, Nat.cast_one]

theorem moving_keeps_pool_record {g h : Ctx} (w : Word Frag g h) (hw : hasPass w = true) :
    false ∈ keptW w := by
  induction w with
  | nil g => exact Bool.noConfusion hw
  | cons f w ih =>
    have hw' : (decide (f = Fr.pass) || hasPass w) = true := hw
    rcases Bool.or_eq_true_iff.mp hw' with h1 | h1
    · have hf : f = Fr.pass := of_decide_eq_true h1
      show false ∈ fragRec f ∪ keptW w
      rw [hf]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ (ih h1)

theorem moving_bills_at_least_one (g h : Ctx) (w : Word Frag g h) (hw : hasPass w = true) :
    1 ≤ calibration g (resource g ⟨h, w⟩) := by
  show (1 : NNReal) ≤ ((keptW w).card : NNReal)
  have h1 : 1 ≤ (keptW w).card := Finset.card_pos.mpr ⟨false, moving_keeps_pool_record w hw⟩
  exact_mod_cast h1

theorem resting_fixes_the_state (ret : Bool) {g h : Ctx} (w : Word Frag g h)
    (hw : hasPass w = false) (x y : G) (hrun : Executes (step ret) w x y) : y = x := by
  induction w generalizing x with
  | nil g => exact hrun.symm
  | cons f w ih =>
    obtain ⟨y', ⟨_, hy'⟩, hrest⟩ := hrun
    have hw' : (decide (f = Fr.pass) || hasPass w) = false := hw
    have h1 := Bool.or_eq_false_iff.mp hw'
    have hf : f ≠ Fr.pass := of_decide_eq_false h1.1
    have hy'' : y' = x := by
      rw [hy']
      cases f
      · rfl
      · rfl
      · exact absurd rfl hf
    rw [← hy'']
    exact ih h1.2 y' hrest

theorem flip_moves_the_mark (g : Ctx) (x : G) : here g (flip x) = !(here g x) := by
  cases g <;> rfl

theorem flip_leaves_the_pool (x : G) : dS (flip x) = dS x := rfl

theorem flip_flip (x : G) : flip (flip x) = x := Prod.ext (Bool.not_not x.1) rfl

theorem here_other (g : Ctx) (x : G) : here (other g) x = !(here g x) := by
  cases g
  · rfl
  · show x.1 = !(!x.1)
    rw [Bool.not_not]

theorem mark_arrives (g : Ctx) (x : G) (hx : here g x = true) :
    here g (flip x) = false ∧ here (other g) (flip x) = true := by
  constructor
  · rw [flip_moves_the_mark, hx]
    rfl
  · rw [here_other, flip_moves_the_mark, hx]
    rfl

theorem pass_takes_occupant_to_occupant (ret : Bool) :
    Executes (step ret) (wPass Ctx.A).2 (occ Ctx.A) (occ Ctx.B) :=
  (pass_executes ret Ctx.A (occ Ctx.A) (occ Ctx.B)).mpr
    ⟨⟨rfl, rfl, fun h => absurd h (by decide)⟩, rfl⟩

theorem needed_total_fixed :
    ∀ x : G, (neededAt Ctx.A (flip x)).card + (neededAt Ctx.B (flip x)).card
      = (neededAt Ctx.A x).card + (neededAt Ctx.B x).card := by
  decide

theorem cost_carried (g : Ctx) :
    APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      (carriedDist g) = 2 := by
  rw [cost_eq_card]
  have e : (carriedDist g).biUnion need = ({true, false} : Finset Rec) := by
    show Finset.biUnion (insert (dMd g) ({dSd g} : Finset (Dist g))) need = _
    rw [Finset.biUnion_insert, Finset.singleton_biUnion]
    show (({here g (markOnly g)} : Finset Rec) ∪ {dS (markOnly g)}) = _
    rw [here_markOnly, dS_markOnly]
    rfl
  rw [e]
  norm_num

theorem mem_heldAt (g : Ctx) (x : G) (d : Dist g) : d ∈ heldAt g x ↔ d.val x = true := by
  unfold heldAt
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨d, hd⟩ := d
  rcases hd with rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem needed_of_held (g : Ctx) (x : G) : (heldAt g x).biUnion need = neededAt g x := by
  apply Finset.ext
  intro r
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hr⟩
    have hx := (mem_heldAt g x d).mp hd
    have hr' : r = d.val (markOnly g) := Finset.mem_singleton.mp hr
    obtain ⟨d, hdd⟩ := d
    rcases hdd with rfl | rfl
    · have hx' : here g x = true := hx
      have e : r = true := hr'.trans (here_markOnly g)
      unfold neededAt
      rw [if_pos hx', e]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · have hx' : x.2 = true := hx
      have e : r = false := hr'.trans (dS_markOnly g)
      unfold neededAt
      rw [if_pos hx', e]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · intro hr
    unfold neededAt at hr
    rcases Finset.mem_union.mp hr with h | h
    · by_cases hx : here g x = true
      · rw [if_pos hx] at h
        refine ⟨dMd g, (mem_heldAt g x _).mpr hx, ?_⟩
        show r ∈ ({here g (markOnly g)} : Finset Rec)
        rw [here_markOnly]
        exact h
      · rw [if_neg hx] at h
        exact absurd h (Finset.notMem_empty r)
    · by_cases hx : x.2 = true
      · rw [if_pos hx] at h
        refine ⟨dSd g, (mem_heldAt g x _).mpr hx, ?_⟩
        show r ∈ ({dS (markOnly g)} : Finset Rec)
        rw [dS_markOnly]
        exact h
      · rw [if_neg hx] at h
        exact absurd h (Finset.notMem_empty r)

theorem cost_held (g : Ctx) (x : G) :
    APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      (heldAt g x) = ((neededAt g x).card : ℝ) := by
  rw [cost_eq_card, needed_of_held]

theorem cost_passes_from_A_to_B :
    APFPaper1.Source.familyCost (wholeRes Ctx.A) (calibration Ctx.A) (maint Ctx.A) (suff Ctx.A)
        (uses Ctx.A) (heldAt Ctx.A (occ Ctx.A)) = 2 ∧
    APFPaper1.Source.familyCost (wholeRes Ctx.B) (calibration Ctx.B) (maint Ctx.B) (suff Ctx.B)
        (uses Ctx.B) (heldAt Ctx.B (occ Ctx.A)) = 1 ∧
    APFPaper1.Source.familyCost (wholeRes Ctx.A) (calibration Ctx.A) (maint Ctx.A) (suff Ctx.A)
        (uses Ctx.A) (heldAt Ctx.A (flip (occ Ctx.A))) = 1 ∧
    APFPaper1.Source.familyCost (wholeRes Ctx.B) (calibration Ctx.B) (maint Ctx.B) (suff Ctx.B)
        (uses Ctx.B) (heldAt Ctx.B (flip (occ Ctx.A))) = 2 := by
  have h1 : (neededAt Ctx.A (occ Ctx.A)).card = 2 := by decide
  have h2 : (neededAt Ctx.B (occ Ctx.A)).card = 1 := by decide
  have h3 : (neededAt Ctx.A (flip (occ Ctx.A))).card = 1 := by decide
  have h4 : (neededAt Ctx.B (flip (occ Ctx.A))).card = 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cost_held, h1]
    norm_num
  · rw [cost_held, h2]
    norm_num
  · rw [cost_held, h3]
    norm_num
  · rw [cost_held, h4]
    norm_num

theorem cost_total_fixed (x : G) :
    APFPaper1.Source.familyCost (wholeRes Ctx.A) (calibration Ctx.A) (maint Ctx.A) (suff Ctx.A)
        (uses Ctx.A) (heldAt Ctx.A (flip x))
      + APFPaper1.Source.familyCost (wholeRes Ctx.B) (calibration Ctx.B) (maint Ctx.B) (suff Ctx.B)
        (uses Ctx.B) (heldAt Ctx.B (flip x))
    = APFPaper1.Source.familyCost (wholeRes Ctx.A) (calibration Ctx.A) (maint Ctx.A) (suff Ctx.A)
        (uses Ctx.A) (heldAt Ctx.A x)
      + APFPaper1.Source.familyCost (wholeRes Ctx.B) (calibration Ctx.B) (maint Ctx.B) (suff Ctx.B)
        (uses Ctx.B) (heldAt Ctx.B x) := by
  rw [cost_held, cost_held, cost_held, cost_held]
  exact_mod_cast needed_total_fixed x

theorem nothing_drawn (g : Ctx) :
    APFB02.NothingDrawn (fun (d : Dist g) (x : G) => d.val x) flip := by
  intro d
  obtain ⟨d, hd⟩ := d
  rcases hd with rfl | rfl
  · refine ⟨dMd g, true, fun x => ?_⟩
    show here g (flip x) = xor true (here g x)
    rw [flip_moves_the_mark, Bool.true_xor]
  · refine ⟨dSd g, false, fun x => ?_⟩
    show x.2 = xor false x.2
    rw [Bool.false_xor]

theorem still_held_after (g : Ctx) :
    APFB02.StillHeldAfter (fun (d : Dist g) (x : G) => d.val x) flip := by
  intro S v
  obtain ⟨x, hx⟩ := every_combination_held g S v
  refine ⟨flip x, fun e he => ?_⟩
  show e.val (flip (flip x)) = v e
  rw [flip_flip]
  exact hx e he

/-! ### The floor is paid for keeping the pool, not for crossing -/

theorem pass_adds_nothing_where_pool_kept {g h : Ctx} (w : Word Frag g h) (k : Ctx)
    (hw : false ∈ keptW w) :
    kept g ⟨k, w.append (Word.single (g := h) (h := k) Fr.pass)⟩ = kept g ⟨h, w⟩ := by
  show keptW (w.append (Word.single (g := h) (h := k) Fr.pass)) = keptW w
  rw [keptW_append]
  show keptW w ∪ (({false} : Finset Rec) ∪ ∅) = keptW w
  rw [Finset.union_empty]
  exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hw)

theorem serve_and_pass_executes (ret : Bool) :
    Executes (step ret) wServeAndPass.2 (occ Ctx.A) (occ Ctx.B) :=
  ⟨occ Ctx.A, ⟨⟨rfl, rfl⟩, rfl⟩, occ Ctx.A, ⟨⟨rfl, rfl⟩, rfl⟩,
    (executes_single ret Ctx.A Ctx.B Fr.pass (occ Ctx.A) (occ Ctx.B)).mpr
      ⟨⟨by decide, rfl, rfl, fun h => absurd h (by decide)⟩, rfl⟩⟩

theorem serve_and_pass_admitted (ret : Bool) : K ret Ctx.A (occ Ctx.A) wServeAndPass :=
  ⟨⟨occ Ctx.B, serve_and_pass_executes ret⟩, budget _ _⟩

theorem serve_and_pass_keeps_what_serving_keeps :
    kept Ctx.A wServeAndPass = kept Ctx.A (wBoth Ctx.A) := by
  decide

theorem serve_and_pass_serves (ret : Bool)
    (S : Finset (APFB06.Task (K ret Ctx.A) (D ret Ctx.A))) :
    (⟨wServeAndPass, Set.mem_univ _⟩ : Proto Ctx.A) ∈ J ret Ctx.A S :=
  fun _ _ => ⟨maint Ctx.A ⟨wServeAndPass, Set.mem_univ _⟩, subset_rfl,
    fun r _ => Finset.mem_coe.mpr (by
      show r ∈ kept Ctx.A wServeAndPass
      rw [serve_and_pass_keeps_what_serving_keeps]
      exact mem_kept_wBoth Ctx.A r), trivial⟩

theorem serve_and_pass_attains_the_family_cost :
    ((calibration Ctx.A (resource Ctx.A wServeAndPass) : NNReal) : ℝ)
      = APFPaper1.Source.familyCost (wholeRes Ctx.A) (calibration Ctx.A) (maint Ctx.A) (suff Ctx.A)
          (uses Ctx.A) (carriedDist Ctx.A) := by
  rw [cost_carried]
  have h : (kept Ctx.A wServeAndPass).card = 2 := by decide
  show (((kept Ctx.A wServeAndPass).card : NNReal) : ℝ) = 2
  rw [h]
  norm_num

/-! ### With the way back: over and back -/

theorem round_trip_returns : Executes (step true) wRound.2 (occ Ctx.A) (occ Ctx.A) :=
  ⟨occ Ctx.B, ⟨⟨by decide, rfl, rfl, fun _ => rfl⟩, rfl⟩,
    (executes_single true Ctx.B Ctx.A Fr.pass (occ Ctx.B) (occ Ctx.A)).mpr
      ⟨⟨by decide, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩

theorem round_trip_admitted : K true Ctx.A (occ Ctx.A) wRound :=
  ⟨⟨occ Ctx.A, round_trip_returns⟩, budget _ _⟩

theorem round_trip_bills_one : calibration Ctx.A (resource Ctx.A wRound) = 1 := by
  have h : (kept Ctx.A wRound).card = 1 := by decide
  show ((kept Ctx.A wRound).card : NNReal) = 1
  rw [h, Nat.cast_one]

theorem pass_is_undone_with_the_way_back (g : Ctx) (x : G) (hx : K true g x (wPass g)) :
    K true (other g) (flip x) (wPass (other g)) ∧
      Executes (step true) (wPass (other g)).2 (flip x) x := by
  obtain ⟨h1, h2, _⟩ := (pass_admitted_iff true g x).mp hx
  have h3 : here (other g) (flip x) = true := (mark_arrives g x h1).2
  have h4 : (flip x).2 = true := h2
  exact ⟨(pass_admitted_iff true (other g) (flip x)).mpr ⟨h3, h4, fun _ => rfl⟩,
    (pass_executes true (other g) (flip x) x).mpr ⟨⟨h3, h4, fun _ => rfl⟩, (flip_flip x).symm⟩⟩

/-! ### Without the way back: what has arrived stays -/

theorem stays_where_it_arrived {g h : Ctx} (w : Word Frag g h) (hg : g = Ctx.B) (x y : G)
    (hrun : Executes (step false) w x y) : y = x ∧ h = Ctx.B := by
  induction w generalizing x with
  | nil g => exact ⟨hrun.symm, hg⟩
  | cons f w ih =>
    obtain ⟨y', ⟨hr, hy'⟩, hrest⟩ := hrun
    cases f
    · obtain ⟨e1, e2⟩ := ih (hr.1.symm.trans hg) y' hrest
      exact ⟨by rw [e1, hy']; rfl, e2⟩
    · obtain ⟨e1, e2⟩ := ih (hr.1.symm.trans hg) y' hrest
      exact ⟨by rw [e1, hy']; rfl, e2⟩
    · exact absurd (hr.2.2.2 hg) (by decide)

theorem no_way_back (h : Ctx) (w : Word Frag Ctx.B h) (x y : G)
    (hrun : Executes (step false) w x y) : here Ctx.B y = here Ctx.B x := by
  rw [(stays_where_it_arrived w rfl x y hrun).1]

theorem pass_is_not_undone_without_the_way_back (x : G) (h : Ctx) (w : Word Frag Ctx.B h) (y : G)
    (hrun : Executes (step false) w (flip x) y) : y ≠ x := by
  rw [(stays_where_it_arrived w rfl (flip x) y hrun).1]
  intro e
  have h' : (!x.1) = x.1 := congrArg Prod.fst e
  cases hx1 : x.1 <;> rw [hx1] at h' <;> exact absurd h' (by decide)

theorem return_pass_not_admitted (x : G) : ¬ K false Ctx.B x (wPass Ctx.B) := fun h =>
  absurd (((pass_admitted_iff false Ctx.B x).mp h).2.2 rfl) (by decide)

end APFPaper5.Worlds.PassWorld
