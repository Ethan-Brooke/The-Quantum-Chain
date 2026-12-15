/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_the_gap_closed_by_families_a_coin_splits_a_room_into_two_rooms_the_grids_numbers_are_families_numbers_and_T_carries_the_world_to_the_mirror_coins_with_links_turned_over
title: The gap closed by families: a coin splits a room into two rooms, the grid's numbers are families' numbers, and T
 carries the world to the mirror coin's with links turned over
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 18:37 Pacific: "lets close the gap" (see the definition file). Seeker 194's
 obstacle: no room has a relay's output as its raw two-ring reading. Record 155: one occupant's family is read by the
 sum of its members' numbers, ring by ring. The author, 4 December: a family of contexts at each point, not one.
status: PROVED from the definitions named; no input is used. Research, under record 196.
statement: in words. A room is a raw two-ring reading (four signs). A family's number is a sum of rooms.
 1. Two modulators always read a room (APFMark numOfTwo).
 2. The obstacle, typed: no coin (the relay, the mirror coin, the glass coin) takes a room to a room.
 3. The answer: each coin takes a room to exactly two rooms summed. The relay's are the first ring read on both
    headings, and the second ring turned on along the first heading and turned back along the second.
 4. A number is a family's number exactly when its four entries are all even or all odd. Rooms, sums, negatives,
    the unit's turns, the parts exchanged, the frame and T keep families; each coin takes any family to a family
    whose entries are all even; twice any number is a family.
 5. So a tick, with any of the three coins and through any links, takes a field of families to a field of families,
    and so does every run of ticks. A field of rooms ticks to a field of two-room families, given member by member:
    at each place, the first rings arriving from behind and from ahead, and the second rings arriving from behind
    and from ahead.
 6. The mirrors keep rooms: Part 8's mirror, Part 9's mirror and T each take a field of rooms to a field of rooms.
 7. T reverses the unit's turn, takes the relay to the mirror coin, and carries every tick and every run of ticks
    through links L exactly to the mirror coin's through the links turned over, with no factor.
note: What it shows. The intervening data Seeker 194 finds no room for is a family of rooms, and the encoding is
 record 155's sum, already ruled: no new encoding is supplied here. The factors of two in Parts 1 and 7 are member
 counts: twice a number is a family, and with record 181's common scale every field the packet's theorems speak of
 is a family's number. And T, which Seeker 194 executes on the original receiver and which takes held signs to held
 signs, is at the field the exact time reversal of the grid: the world's ticks to the mirror coin's ticks, links
 turned over. What it does not show: that the original receiver executes a coin as an admitted continuation, so that
 a room is split into its two rooms by B06 steps (the members are held sign patterns; the split is a reading under
 record 155, not a process shown here); that every sign pattern is held (Seeker 193's table gives the four sign pairs
 of a held ring; not retyped here); anything about makings, which take a family to one side (a record); anything
 about weights or probabilities. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_RoomsAndFamiliesTheRawTwoRingReadingAFamilysNumberAsASumOfThemTheTwoRoomsACoinSplitsAPlaceIntoAndTheConjugationT
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Theorems.Thm_APFSib_the_mirror_is_a_symmetry_inversion_about_the_centre_of_a_flux_square_with_a_turn_at_each_place_carries_the_tube_form_world_to_itself_and_keeps_every_weight

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links APFOne.TickRule APFOne.AWaysCarrying

/-! ### 1. Rooms -/

/-- Two modulators always read a room. -/
theorem two_modulators_read_a_room :
    ∀ z1 z2, Raw (APFMark.Inside.numOfTwo z1 z2) := by
  intro z1 z2
  simp only [Raw, APFMark.Inside.numOfTwo, APFMark.Inside.signZ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> simp

theorem raw_iTurn {q : Num4} (h : Raw q) : Raw (iTurn q) := by
  rw [iTurn_apply]; simp only [Raw] at h ⊢; omega

theorem iPow_keeps (P : Num4 → Prop) (hP : ∀ q, P q → P (iTurn q)) (n : ZMod 4) (q : Num4) (h : P q) :
    P (iPow n q) := by
  have : ∀ (m : ℕ) (q : Num4), P q → P (iTurn^[m] q) := by
    intro m
    induction m with
    | zero => intro q h; exact h
    | succ m ih => intro q h; rw [Function.iterate_succ_apply']; exact hP _ (ih q h)
  exact this n.val q h

theorem raw_iPow (n : ZMod 4) {q : Num4} (h : Raw q) : Raw (iPow n q) :=
  iPow_keeps Raw (fun _ => raw_iTurn) n q h

theorem raw_swapParts {q : Num4} (h : Raw q) : Raw (swapParts q) := by
  simp only [Raw, swapParts] at h ⊢; omega

theorem raw_frame {q : Num4} (h : Raw q) : Raw (frame q) := by
  simp only [Raw, frame] at h ⊢; omega

theorem raw_conjT {q : Num4} (h : Raw q) : Raw (conjT q) := by
  simp only [Raw, conjT] at h ⊢; omega

theorem raw_famNeg {q : Num4} (h : Raw q) : Raw (famNeg q) := by
  simp only [Raw, famNeg] at h ⊢; omega

theorem raw_trueFrom {a b : Num4} (ha : Raw a) (hb : Raw b) : Raw (trueFrom a b) := by
  simp only [Raw, trueFrom] at ha hb ⊢; omega

/-! ### 2. The obstacle -/

/-- No coin takes a room to a room: each output's first entry is even. -/
theorem no_coin_takes_a_room_to_a_room {q : Num4} (h : Raw q) :
    ¬ Raw (relay q) ∧ ¬ Raw (relayBack q) ∧ ¬ Raw (glassCoin q) := by
  simp only [Raw, relay, relayBack, glassCoin] at h ⊢; omega

/-! ### 3. Each coin takes a room to two rooms -/

theorem relay_splits (q : Num4) : relay q = famPlus (splitA q) (splitB q) := by
  ext <;> simp [relay, famPlus, splitA, splitB] <;> ring

theorem relayBack_splits (q : Num4) : relayBack q = famPlus (splitBackA q) (splitBackB q) := by
  ext <;> simp [relayBack, famPlus, splitBackA, splitBackB] <;> ring

theorem glassCoin_splits (q : Num4) : glassCoin q = famPlus (glassA q) (glassB q) := by
  ext <;> simp [glassCoin, famPlus, glassA, glassB] <;> ring

theorem the_splits_are_rooms {q : Num4} (h : Raw q) :
    Raw (splitA q) ∧ Raw (splitB q) ∧ Raw (splitBackA q) ∧ Raw (splitBackB q) ∧ Raw (glassA q) ∧
      Raw (glassB q) := by
  simp only [Raw, splitA, splitB, splitBackA, splitBackB, glassA, glassB] at h ⊢; omega

theorem famPlus_zero (a : Num4) : famPlus a ⟨0, 0, 0, 0⟩ = a := by
  ext <;> simp [famPlus]

theorem famSum_pair (a b : Num4) : famSum [a, b] = famPlus a b := by
  simp only [famSum, famPlus_zero]

/-- Each coin takes a room to exactly two rooms summed. -/
theorem each_coin_takes_a_room_to_two_rooms {q : Num4} (h : Raw q) :
    (famSum [splitA q, splitB q] = relay q ∧ Raw (splitA q) ∧ Raw (splitB q)) ∧
      (famSum [splitBackA q, splitBackB q] = relayBack q ∧ Raw (splitBackA q) ∧ Raw (splitBackB q)) ∧
      (famSum [glassA q, glassB q] = glassCoin q ∧ Raw (glassA q) ∧ Raw (glassB q)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := the_splits_are_rooms h
  rw [famSum_pair, famSum_pair, famSum_pair, ← relay_splits, ← relayBack_splits, ← glassCoin_splits]
  exact ⟨⟨rfl, h1, h2⟩, ⟨rfl, h3, h4⟩, ⟨rfl, h5, h6⟩⟩

/-! ### 4. Families are the numbers of one parity -/

theorem famSum_append (a b : List Num4) : famSum (a ++ b) = famPlus (famSum a) (famSum b) := by
  induction a with
  | nil => ext <;> simp [famSum, famPlus]
  | cons m a ih =>
    simp only [List.cons_append, famSum, ih]
    ext <;> simp [famPlus] <;> ring

theorem family_of_raw {q : Num4} (h : Raw q) : Family q :=
  ⟨[q], fun m hm => by simp only [List.mem_singleton] at hm; rw [hm]; exact h, by
    simp only [famSum, famPlus_zero]⟩

theorem family_plus {a b : Num4} (ha : Family a) (hb : Family b) : Family (famPlus a b) := by
  obtain ⟨la, hla, rfl⟩ := ha
  obtain ⟨lb, hlb, rfl⟩ := hb
  refine ⟨la ++ lb, fun m hm => ?_, famSum_append la lb⟩
  rcases List.mem_append.1 hm with h | h
  · exact hla m h
  · exact hlb m h

theorem family_scale (n : ℤ) {u : Num4} (hu : Raw u) : Family (scaleBy n u) := by
  refine Int.induction_on n ?_ ?_ ?_
  · exact ⟨[], fun m hm => by simp at hm, by ext <;> simp [famSum, scaleBy]⟩
  · intro i ih
    have e : scaleBy ((i : ℤ) + 1) u = famPlus u (scaleBy i u) := by
      ext <;> simp [scaleBy, famPlus] <;> ring
    rw [e]
    exact family_plus (family_of_raw hu) ih
  · intro i ih
    have e : scaleBy (-(i : ℤ) - 1) u = famPlus (famNeg u) (scaleBy (-(i : ℤ)) u) := by
      ext <;> simp [scaleBy, famPlus, famNeg] <;> ring
    rw [e]
    exact family_plus (family_of_raw (raw_famNeg hu)) ih

theorem famSum_parity : ∀ l : List Num4, (∀ m ∈ l, Raw m) →
    (famSum l).r % 2 = (l.length : ℤ) % 2 ∧ (famSum l).x % 2 = (l.length : ℤ) % 2 ∧
      (famSum l).y % 2 = (l.length : ℤ) % 2 ∧ (famSum l).z % 2 = (l.length : ℤ) % 2 := by
  intro l
  induction l with
  | nil => intro _; simp [famSum]
  | cons m l ih =>
    intro h
    have hm := h m List.mem_cons_self
    have hl := ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    simp only [famSum, famPlus, List.length_cons, Raw] at hm hl ⊢
    push_cast
    omega

/-- A number is a family's number exactly when its four entries are all even or all odd. -/
theorem a_family_is_a_number_of_one_parity (q : Num4) : Family q ↔ SameParity q := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    have := famSum_parity l hl
    simp only [SameParity]
    omega
  · intro h
    simp only [SameParity] at h
    have hv1 : Raw ⟨1, 1, 1, 1⟩ := by simp [Raw]
    have hv2 : Raw ⟨1, 1, 1, -1⟩ := by simp [Raw]
    have hv3 : Raw ⟨1, 1, -1, 1⟩ := by simp [Raw]
    have hv4 : Raw ⟨1, -1, 1, 1⟩ := by simp [Raw]
    have e : q = famPlus (scaleBy (q.r - (q.r - q.z) / 2 - (q.r - q.y) / 2 - (q.r - q.x) / 2) ⟨1, 1, 1, 1⟩)
        (famPlus (scaleBy ((q.r - q.z) / 2) ⟨1, 1, 1, -1⟩)
          (famPlus (scaleBy ((q.r - q.y) / 2) ⟨1, 1, -1, 1⟩) (scaleBy ((q.r - q.x) / 2) ⟨1, -1, 1, 1⟩))) := by
      ext <;> simp only [famPlus, scaleBy] <;> omega
    rw [e]
    exact family_plus (family_scale _ hv1)
      (family_plus (family_scale _ hv2) (family_plus (family_scale _ hv3) (family_scale _ hv4)))

/-- Twice any number is a family's number. -/
theorem twice_any_number_is_a_family (q : Num4) : Family (twice q) := by
  rw [a_family_is_a_number_of_one_parity]
  simp only [SameParity, twice]
  omega

theorem sameParity_iTurn {q : Num4} (h : SameParity q ∧ q.r % 2 = 0) : SameParity (iTurn q) ∧ (iTurn q).r % 2 = 0 := by
  rw [iTurn_apply]; simp only [SameParity] at h ⊢; omega

theorem sameParity_iTurn' {q : Num4} (h : SameParity q) : SameParity (iTurn q) := by
  rw [iTurn_apply]; simp only [SameParity] at h ⊢; omega

/-- The unit's turns, the parts exchanged, the frame, T and the negative keep families. -/
theorem the_turns_frames_and_T_keep_families {q : Num4} (h : Family q) (n : ZMod 4) :
    Family (iPow n q) ∧ Family (swapParts q) ∧ Family (frame q) ∧ Family (conjT q) ∧ Family (famNeg q) := by
  rw [a_family_is_a_number_of_one_parity] at h ⊢
  refine ⟨iPow_keeps SameParity (fun _ => sameParity_iTurn') n q h, ?_, ?_, ?_, ?_⟩ <;>
    rw [a_family_is_a_number_of_one_parity] <;> simp only [SameParity, swapParts, frame, conjT, famNeg] at h ⊢ <;>
    omega

/-- Each coin takes a family to a family whose entries are all even. -/
theorem each_coin_takes_a_family_to_an_even_family {q : Num4} (h : SameParity q) :
    (SameParity (relay q) ∧ (relay q).r % 2 = 0) ∧ (SameParity (relayBack q) ∧ (relayBack q).r % 2 = 0) ∧
      (SameParity (glassCoin q) ∧ (glassCoin q).r % 2 = 0) := by
  simp only [SameParity, relay, relayBack, glassCoin] at h ⊢; omega

/-! ### 5. Ticks keep families -/

theorem sameParity_trueFrom {a b : Num4} (ha : SameParity a) (hb : SameParity b) (hab : a.r % 2 = b.r % 2) :
    SameParity (trueFrom a b) := by
  simp only [SameParity, trueFrom] at ha hb ⊢; omega

/-- A tick with a coin that takes families to even families keeps families, and leaves them even. -/
theorem a_tick_keeps_families (c : Num4 → Num4) (hc : ∀ q, SameParity q → SameParity (c q) ∧ (c q).r % 2 = 0)
    (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (h : ∀ p, SameParity (ψ p)) (p : V3) :
    SameParity (tickCoin c k lnk ψ p) ∧ (tickCoin c k lnk ψ p).r % 2 = 0 := by
  simp only [tickCoin]
  have hA := iPow_keeps (fun q => SameParity q ∧ q.r % 2 = 0) (fun _ => sameParity_iTurn) (lnk (behind k p)) _
    (hc _ (h (behind k p)))
  have hB := iPow_keeps (fun q => SameParity q ∧ q.r % 2 = 0) (fun _ => sameParity_iTurn) (-(lnk p)) _
    (hc _ (h (ahead k p)))
  refine ⟨sameParity_trueFrom hA.1 hB.1 (by rw [hA.2, hB.2]), ?_⟩
  simp only [trueFrom]
  exact hA.2

theorem relay_ok : ∀ q, SameParity q → SameParity (relay q) ∧ (relay q).r % 2 = 0 :=
  fun _ h => (each_coin_takes_a_family_to_an_even_family h).1

theorem relayBack_ok : ∀ q, SameParity q → SameParity (relayBack q) ∧ (relayBack q).r % 2 = 0 :=
  fun _ h => (each_coin_takes_a_family_to_an_even_family h).2.1

theorem glassCoin_ok : ∀ q, SameParity q → SameParity (glassCoin q) ∧ (glassCoin q).r % 2 = 0 :=
  fun _ h => (each_coin_takes_a_family_to_an_even_family h).2.2

/-- Every run of ticks, with such a coin and through any links, keeps a field of families. -/
theorem every_run_keeps_families (c : Num4 → Num4) (hc : ∀ q, SameParity q → SameParity (c q) ∧ (c q).r % 2 = 0)
    (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (ψ : V3 → Num4), (∀ p, Family (ψ p)) → ∀ p, Family (runCoin c L ks ψ p) := by
  intro ks
  induction ks with
  | nil => intro ψ h; exact h
  | cons k ks ih =>
    intro ψ h
    apply ih
    intro p
    rw [a_family_is_a_number_of_one_parity]
    exact (a_tick_keeps_families c hc k (L k) ψ (fun p' => (a_family_is_a_number_of_one_parity _).1 (h p')) p).1

theorem iTurn_famPlus (a b : Num4) : iTurn (famPlus a b) = famPlus (iTurn a) (iTurn b) := by
  simp only [iTurn_apply]; ext <;> simp [famPlus] <;> ring

theorem iPow_famPlus (n : ZMod 4) (a b : Num4) : iPow n (famPlus a b) = famPlus (iPow n a) (iPow n b) := by
  have : ∀ (m : ℕ) (a b : Num4), iTurn^[m] (famPlus a b) = famPlus (iTurn^[m] a) (iTurn^[m] b) := by
    intro m
    induction m with
    | zero => intro a b; rfl
    | succ m ih =>
      intro a b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        iTurn_famPlus]
  exact this n.val a b

theorem trueFrom_famPlus (a b c d : Num4) :
    trueFrom (famPlus a b) (famPlus c d) = famPlus (trueFrom a c) (trueFrom b d) := rfl

/-- A field of rooms ticks to a field of two-room families, member by member: the first rings arriving from behind
and from ahead, and the second rings arriving from behind and from ahead. -/
theorem a_tick_takes_rooms_to_two_room_families (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4)
    (h : ∀ p, Raw (ψ p)) (p : V3) :
    tickThrough k lnk ψ p =
        famSum [trueFrom (iPow (lnk (behind k p)) (splitA (ψ (behind k p)))) (iPow (-(lnk p)) (splitA (ψ (ahead k p)))),
          trueFrom (iPow (lnk (behind k p)) (splitB (ψ (behind k p)))) (iPow (-(lnk p)) (splitB (ψ (ahead k p))))] ∧
      Raw (trueFrom (iPow (lnk (behind k p)) (splitA (ψ (behind k p)))) (iPow (-(lnk p)) (splitA (ψ (ahead k p))))) ∧
      Raw (trueFrom (iPow (lnk (behind k p)) (splitB (ψ (behind k p)))) (iPow (-(lnk p)) (splitB (ψ (ahead k p))))) := by
  obtain ⟨a1, b1, -⟩ := the_splits_are_rooms (h (behind k p))
  obtain ⟨a2, b2, -⟩ := the_splits_are_rooms (h (ahead k p))
  refine ⟨?_, raw_trueFrom (raw_iPow _ a1) (raw_iPow _ a2), raw_trueFrom (raw_iPow _ b1) (raw_iPow _ b2)⟩
  rw [famSum_pair, ← trueFrom_famPlus, ← iPow_famPlus, ← iPow_famPlus, ← relay_splits, ← relay_splits]
  rfl

/-! ### 6. The mirrors keep rooms -/

/-- Part 8's mirror, Part 9's mirror and T each take a field of rooms to a field of rooms. -/
theorem the_mirrors_keep_rooms (ψ : V3 → Num4) (h : ∀ p, Raw (ψ p)) :
    (∀ p, Raw (mirrorF ψ p)) ∧ (∀ (c : V3) (hh : V3 → ZMod 4) (p : V3), Raw (parityF c hh ψ p)) ∧
      (∀ p, Raw (conjT (ψ p))) :=
  ⟨fun _ => raw_frame (h _), fun _ _ _ => raw_iPow _ (raw_swapParts (h _)), fun p => raw_conjT (h p)⟩

/-! ### 7. T is the time reversal of the grid -/

theorem conjT_conjT (q : Num4) : conjT (conjT q) = q := by
  ext <;> simp [conjT]

theorem conjT_relay (q : Num4) : conjT (relay q) = relayBack (conjT q) := by
  ext <;> simp [conjT, relay, relayBack] <;> ring

theorem conjT_relayBack (q : Num4) : conjT (relayBack q) = relay (conjT q) := by
  rw [← conjT_conjT (relay (conjT q)), conjT_relay, conjT_conjT]

theorem conjT_iTurn (q : Num4) : conjT (iTurn q) = iTurn (iTurn (iTurn (conjT q))) := by
  simp only [iTurn_apply]; ext <;> simp [conjT]

theorem conjT_trueFrom (a b : Num4) : conjT (trueFrom a b) = trueFrom (conjT a) (conjT b) := rfl

/-- T reverses the unit's turn. -/
theorem conjT_iPow (n : ZMod 4) (q : Num4) : conjT (iPow n q) = iPow (-n) (conjT q) := by
  fin_cases n
  · rfl
  · show conjT (iTurn q) = iTurn (iTurn (iTurn (conjT q)))
    exact conjT_iTurn q
  · show conjT (iTurn (iTurn q)) = iTurn (iTurn (conjT q))
    rw [conjT_iTurn, conjT_iTurn, iTurn_four]
  · show conjT (iTurn (iTurn (iTurn q))) = iTurn (conjT q)
    rw [conjT_iTurn, conjT_iTurn, conjT_iTurn, iTurn_four, iTurn_four]

/-- T carries a tick of the world through links exactly to the mirror coin's tick through the links turned over. -/
theorem T_carries_a_tick_to_the_mirror_coins_tick_with_the_links_turned_over (k : Fin 3) (lnk : V3 → ZMod 4)
    (ψ : V3 → Num4) :
    (fun p => conjT (tickCoin relay k lnk ψ p)) =
      tickCoin relayBack k (fun q => -(lnk q)) (fun p => conjT (ψ p)) := by
  funext p
  simp only [tickCoin, conjT_trueFrom, conjT_iPow, conjT_relay, neg_neg]

/-- And every run of ticks. -/
theorem T_carries_every_run_to_the_mirror_coins_run_with_the_links_turned_over (L : Fin 3 → V3 → ZMod 4) :
    ∀ (ks : List (Fin 3)) (ψ : V3 → Num4),
      (fun p => conjT (runCoin relay L ks ψ p)) =
        runCoin relayBack (fun k q => -(L k q)) ks (fun p => conjT (ψ p)) := by
  intro ks
  induction ks with
  | nil => intro ψ; rfl
  | cons k ks ih =>
    intro ψ
    simp only [runCoin]
    rw [ih, T_carries_a_tick_to_the_mirror_coins_tick_with_the_links_turned_over]

/-! ### 8. Together -/

/-- The gap closed by families. Two modulators read a room; no coin takes a room to a room, but each takes it to
two rooms summed; families are the numbers of one parity, twice any number is one, and every run of ticks keeps a
field of them; the mirrors keep rooms; and T carries every run of the world to the mirror coin's run through the
links turned over. -/
theorem the_gap_closed_by_families (L : Fin 3 → V3 → ZMod 4) :
    (∀ z1 z2, Raw (APFMark.Inside.numOfTwo z1 z2)) ∧
      (∀ q, Raw q → ¬ Raw (relay q) ∧ famSum [splitA q, splitB q] = relay q ∧ Raw (splitA q) ∧ Raw (splitB q)) ∧
      (∀ q, Family q ↔ SameParity q) ∧ (∀ q, Family (twice q)) ∧
      (∀ (ks : List (Fin 3)) (ψ : V3 → Num4), (∀ p, Family (ψ p)) → ∀ p, Family (runCoin relay L ks ψ p)) ∧
      (∀ (ks : List (Fin 3)) (ψ : V3 → Num4),
        (fun p => conjT (runCoin relay L ks ψ p)) =
          runCoin relayBack (fun k q => -(L k q)) ks (fun p => conjT (ψ p))) :=
  ⟨two_modulators_read_a_room,
    fun _ h => ⟨(no_coin_takes_a_room_to_a_room h).1, (each_coin_takes_a_room_to_two_rooms h).1⟩,
    a_family_is_a_number_of_one_parity, twice_any_number_is_a_family, every_run_keeps_families relay relay_ok L,
    T_carries_every_run_to_the_mirror_coins_run_with_the_links_turned_over L⟩

end APFSib.Undoing
