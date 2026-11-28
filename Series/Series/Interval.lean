module

public import Interval.Interval.Complex
public import Series.Series.IntervalMul
public import Series.Series.Scalar

/-!
# `Interval` satisfies our `Series` typeclasses
-/

@[expose] public section

/-- A point interval near the middle of `x`. Any rounding is fine: `ApproxMid` asks only that the
result approximates something, which every `Interval` does. -/
def Interval.mid (x : Interval) : Interval :=
  ((x.lo.add x.hi false).div2 : Floating)

instance : SeriesScalar Interval where
  mid := Interval.mid
  meets x y := ∃ a : ℝ, approx x a ∧ approx y a
  inter := Interval.inter
  seriesMul := Series.imul
  order_seriesMul := Series.order_imul

instance : ApproxSeries Interval ℝ where
  approx_mid _ := ⟨_, Interval.lo_mem⟩
  meets_of_approx ax ay := ⟨_, ax, ay⟩
  approx_inter _ := Interval.approx_inter
  approx_seriesMul := Series.approx_imul

instance : ApproxSeries Interval ℂ where
  approx_mid x := ⟨((Interval.mid x).lo.val : ℂ), by
    refine ⟨?_, Complex.ofReal_im _⟩
    rw [Complex.ofReal_re]
    exact Interval.lo_mem (x := Interval.mid x)⟩
  meets_of_approx ax ay := ⟨_, ax.1, ay.1⟩
  approx_inter _ ax ay := ⟨Interval.approx_inter ax.1 ay.1, ax.2⟩
  approx_seriesMul := Series.approx_imul_complex
