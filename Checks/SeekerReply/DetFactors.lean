import X42Rank

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 Seeker.Kernel042
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)

namespace APFSib.DetFactors

/-- The way-one factor at `i`: the with part of the north flight times the against part of the south flight. -/
def xAt (i : ℕ) : Amp := mul42 ((up42 i site).r, (up42 i site).x) ((down42 i site).y, (down42 i site).z)

/-- The crossed factor at `i`: the with part of the south flight times the against part of the north flight. -/
def yAt (i : ℕ) : Amp := mul42 ((down42 i site).r, (down42 i site).x) ((up42 i site).y, (up42 i site).z)

/-- **The determinant of a return splits by axis.** `det42 (mat42 i k) = x(i)·x(k) − y(i)·y(k)`. So a nonzero
singular return is a pair with `x(i)x(k) = y(i)y(k)` and some entry nonzero. -/
theorem det_of_a_return_is_x_times_x_less_y_times_y (i k : ℕ) :
    det42 (mat42 i k) = mul42 (xAt i) (xAt k) - mul42 (yAt i) (yAt k) := by
  simp only [det42, mat42, xAt, yAt, mul42]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

end APFSib.DetFactors
