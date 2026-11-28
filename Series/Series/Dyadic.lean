module

public import Interval.Approx.Dyadic
public import Series.Series.Scalar

/-!
# Dyadic rationals approximate series computations over any field

We want to do power series computations over `Dyadic`, where these approximate `ℂ` as a ring.
This works because our `spray` series functions uses only ring operation and `div2` on scalars.
-/

@[expose] public section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

instance : SeriesScalar Dyadic where
  mid x := x
  isExact := true
  inter x _ := x
instance : ApproxSeries Dyadic 𝕜 where
  approx_mid _ := ⟨_, rfl⟩
  approx_inter ax _ := ax
