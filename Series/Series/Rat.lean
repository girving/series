module

public import Interval.Approx.Rat
public import Series.Series.Basic

/-!
# Rationals approximate series computations over any field

We want to do power series computations over `ℚ`, where these approximate `ℂ` via field structure.
This works because our `spray` series functions uses only field operations on scalars.
-/

@[expose] public section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

instance : SeriesScalar ℚ where
  mid x := x
instance : ApproxSeries ℚ 𝕜 where
  approx_mid x := ⟨_, rfl⟩
