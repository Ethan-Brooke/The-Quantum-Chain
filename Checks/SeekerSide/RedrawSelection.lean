import RelativeRepair

set_option autoImplicit false
set_option maxRecDepth 8000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm
open APFOne.RelativeRead

namespace APFOne.RedrawSelection

/-- One installed step of the second ring with its present drive held fixed. -/
def tick : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (secondRingWire secondCellIn))
def redraw (s : St gTwo) := act tick s

theorem executes_tick (s : St gTwo) : Executes step (Word.single tick) s (redraw s) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

private abbrev localState := APFPaper5.K1.SideAndRing.St
private abbrev held := APFPaper5.K1.SideAndRing.held
private def gates (z : localState) : Outputs := (z.2 3,z.2 7)
private def physicalTick (z : localState) : localState := (z.1, eightStep z.1 z.2)
def invert (u : Outputs) : Outputs := (!u.1,!u.2)

private theorem read_tick (s : St gTwo) :
    code (redraw s) = compareBits (outs (firstOf s.2))
      (gates (physicalTick (readsCell (secondOf s.2)))) := rfl

private theorem short_flips (v : RingBasin.Packed) (short : RingBasin.shortCode v = true) :
    gates (physicalTick (RingBasin.decode v)) = invert (gates (RingBasin.decode v)) := by
  have table : ∀ d : Bool, ∀ k : Fin 256,
      let w : RingBasin.Packed := (d,BitVec.ofNat 8 k.val)
      RingBasin.shortCode w = true →
        gates (physicalTick (RingBasin.decode w)) = invert (gates (RingBasin.decode w)) := by
    decide +kernel
  obtain ⟨d,w⟩ := v
  simpa using table d ⟨w.toNat,w.isLt⟩ (by simpa using short)

/-- A settled post-transient ring is fixed under this elementary redraw. In
the other basin the very same single redraw complements both relative bits. -/
theorem redraw_response (s : St gTwo) :
    let x := moved s 0 2
    (held (readsCell (secondOf x.2)) → code (redraw x) = code x) ∧
    (¬ held (readsCell (secondOf x.2)) → code (redraw x) = invert (code x)) := by
  let x := moved s 0 2
  let z := readsCell (secondOf s.2)
  let v := RingBasin.step (RingBasin.step (RingBasin.encode z))
  have terminal : (RingBasin.settledCode v || RingBasin.shortCode v) = true := RingBasin.terminal_cases _
  have right : readsCell (secondOf x.2) = RingBasin.decode v := by
    have h := (congrArg readsCell (APFMark.Wired.the_two_parts_after_knocks_of_both_places 0 2 s.2).2).trans
      (knocks_given_the_cell_read_as_the_archives_knocks 2 _)
    change readsCell (secondOf x.2) = APFPaper5.K1.SideAndRing.knock^[2] z at h
    rw [h]
    dsimp only [v]
    rw [RingBasin.decode_step,RingBasin.decode_step,RingBasin.decode_encode]
    rfl
  dsimp only
  constructor
  · intro fixed
    have stayed : physicalTick (readsCell (secondOf x.2)) = readsCell (secondOf x.2) := Prod.ext rfl fixed
    rw [read_tick,stayed]
    rfl
  · intro unsteady
    change ¬ held (readsCell (secondOf x.2)) at unsteady
    rw [right] at unsteady
    have nonsettled : ¬RingBasin.settledCode v = true := fun k => unsteady ((RingBasin.count_test_iff_held v).mp k)
    have cases_ : RingBasin.settledCode v = true ∨ RingBasin.shortCode v = true := by simpa only [Bool.or_eq_true] using terminal
    have short := cases_.resolve_left nonsettled
    change code (redraw x) = invert (compareBits (outs (firstOf x.2)) (gates (readsCell (secondOf x.2))))
    rw [read_tick,right,short_flips v short]
    exact (by decide : ∀ a b : Outputs, compareBits a (invert b) = invert (compareBits a b)) _ _

/-- Each individual bit is an exact invariance test for settling, over any first
ring and any raw input. -/
theorem fixed_bit_iff_settled (s : St gTwo) :
    let x := moved s 0 2
    ((code (redraw x)).1 = (code x).1 ↔ held (readsCell (secondOf x.2))) ∧
    ((code (redraw x)).2 = (code x).2 ↔ held (readsCell (secondOf x.2))) := by
  let x := moved s 0 2
  classical
  obtain ⟨on,off⟩ := redraw_response s
  by_cases h : held (readsCell (secondOf x.2))
  · dsimp only
    rw [on h]
    exact ⟨iff_of_true rfl h,iff_of_true rfl h⟩
  · dsimp only
    rw [off h]
    have b := (by decide : ∀ u : Outputs, (invert u).1 ≠ u.1 ∧ (invert u).2 ≠ u.2) (code x)
    exact ⟨iff_of_false b.1 h,iff_of_false b.2 h⟩

#print axioms executes_tick
#print axioms redraw_response
#print axioms fixed_bit_iff_settled
end APFOne.RedrawSelection
