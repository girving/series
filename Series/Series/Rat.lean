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

/-!
### Closed instances over `ℂ`

The instances above take the field as an argument, and `ℂ`'s field is not computable, so a compiled
function with an `[ApproxSeries α ℂ]` argument could not be called at `ℚ` through them. These
closed instances are computable: their only data is the relation, which the compiler erases.
-/

instance (priority := high) Rat.instApproxComplex : Approx ℚ ℂ where
  approx x x' := (x : ℂ) = x'

instance (priority := high) Rat.instApproxSeriesComplex : ApproxSeries ℚ ℂ where
  approx_zero := approx_zero (A := ℚ) (R := ℂ)
  approx_one := approx_one (A := ℚ) (R := ℂ)
  approx_zero_imp := ApproxZeroIff.approx_zero_imp (A := ℚ) (R := ℂ)
  approx_add := ApproxAdd.approx_add (A := ℚ) (R := ℂ)
  approx_sub := ApproxSub.approx_sub (A := ℚ) (R := ℂ)
  approx_mul := ApproxMul.approx_mul (A := ℚ) (R := ℂ)
  approx_natCast := ApproxNatCast.approx_natCast (A := ℚ) (R := ℂ)
  approx_mid _ := ⟨_, rfl⟩
  meets_of_approx _ _ := trivial
  approx_inter _ ax _ := ax
