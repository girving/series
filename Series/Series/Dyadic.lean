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
  meets _ _ := True
  inter x _ _ := x
instance : ApproxSeries Dyadic 𝕜 where
  approx_mid _ := ⟨_, rfl⟩
  meets_of_approx _ _ := trivial
  approx_inter _ ax _ := ax

/-!
### Closed instances over `ℂ`

The instances above take the field as an argument, and `ℂ`'s field is not computable, so a compiled
function with an `[ApproxSeries α ℂ]` argument could not be called at `Dyadic` through them. These
closed instances are computable: their only data is the relation, which the compiler erases.
-/

instance (priority := high) Dyadic.instApproxComplex : Approx Dyadic ℂ where
  approx x x' := (x.toRat : ℂ) = x'

instance (priority := high) Dyadic.instApproxSeriesComplex : ApproxSeries Dyadic ℂ where
  approx_zero := approx_zero (A := Dyadic) (R := ℂ)
  approx_one := approx_one (A := Dyadic) (R := ℂ)
  approx_zero_imp := ApproxZeroIff.approx_zero_imp (A := Dyadic) (R := ℂ)
  approx_add := ApproxAdd.approx_add (A := Dyadic) (R := ℂ)
  approx_sub := ApproxSub.approx_sub (A := Dyadic) (R := ℂ)
  approx_mul := ApproxMul.approx_mul (A := Dyadic) (R := ℂ)
  approx_natCast := ApproxNatCast.approx_natCast (A := Dyadic) (R := ℂ)
  approx_mid _ := ⟨_, rfl⟩
  meets_of_approx _ _ := trivial
  approx_inter _ ax _ := ax
