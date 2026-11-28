module

public import Series.Series.Mul

/-!
# Scalars for series arithmetic

`SeriesScalar` and `ApproxSeries` bundle what a scalar type needs for series arithmetic, and for
that arithmetic to be conservative. They also carry series multiplication itself, so that a scalar
type can replace Karatsuba (the default) by something better suited to it.
-/

@[expose] public section

variable {α 𝕜 : Type}

/-- Typeclass that pulls in everything we need to define ring operations and Newton solves -/
class SeriesScalar (α : Type) extends Zero α, One α, Neg α, Add α,
  Sub α, Mul α, NatCast α, AddZeroClass' α, SubZeroClass α, Mid α, Inter α where
  /-- Series multiplication, by default Karatsuba -/
  seriesMul : Series α → Series α → Series α := Series.mul
  order_seriesMul : ∀ f g : Series α, (seriesMul f g).order = min f.order g.order := by
    intro f g; exact Series.order_kmul

/-- Typeclass that pulls in everything we need for ring operations to be conservative -/
class ApproxSeries (α 𝕜 : Type) [SeriesScalar α] [NontriviallyNormedField 𝕜] extends Approx α 𝕜,
  ApproxZero α 𝕜, ApproxOne α 𝕜, ApproxZeroIff α 𝕜, ApproxAdd α 𝕜, ApproxSub α 𝕜, ApproxMul α 𝕜,
  ApproxNatCast α 𝕜, ApproxMid α 𝕜, ApproxInter α 𝕜 where
  approx_seriesMul : ∀ {f g : Series α} {f' g' : 𝕜 → 𝕜}, Approx.approx f f' → Approx.approx g g' →
    Approx.approx (SeriesScalar.seriesMul f g) (f' * g') := by
    intro f g f' g' fa ga; exact Series.approx_kmul fa ga

namespace Series

/-- Multiplication of `Series`, as the scalar type defines it -/
instance instMulScalar [SeriesScalar α] : Mul (Series α) where
  mul f g := SeriesScalar.seriesMul f g

lemma mul_eq_seriesMul [SeriesScalar α] (f g : Series α) :
    f * g = SeriesScalar.seriesMul f g := rfl

@[simp] lemma order_mul [SeriesScalar α] {f g : Series α} :
    (f * g).order = min f.order g.order :=
  SeriesScalar.order_seriesMul f g

/-- Series multiplication is conservative -/
instance instApproxMulFun [SeriesScalar α] [NontriviallyNormedField 𝕜] [ApproxSeries α 𝕜] :
    ApproxMul (Series α) (𝕜 → 𝕜) where
  approx_mul fa ga := ApproxSeries.approx_seriesMul fa ga

end Series
