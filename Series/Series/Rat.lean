module

public import Interval.Approx.Rat
public import Series.Series.Scalar

/-!
# Rationals approximate series computations over any field

We want to do power series computations over `ℚ`, where these approximate `ℂ` via field structure.
This works because our `spray` series functions uses only field operations on scalars.
-/

@[expose] public section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

instance : SeriesScalar ℚ where
  mid x := x
  isExact := true
  meets _ _ := True
  inter x _ _ := x
instance : ApproxSeries ℚ 𝕜 where
  approx_mid _ := ⟨_, rfl⟩
  meets_of_approx _ _ := trivial
  approx_inter _ ax _ := ax
