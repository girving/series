module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Series.Series.Module
public import Series.Series.Mul
public import Series.Series.Newton
public import Series.Series.Scalar

/-!
# Power series inverses using Newton's method

Inverses are given by

  `f x = 1/x - y`
  `f' x = -1/x^2`
  `x - f x / f' x = x - (1/x - y) / (-1/x^2) = x + (x - x^2 y) = x (2 - x y)`

We mostly care about the monic case, but pass in an arbitrary "inverse of the constant term" for
generality.

The interval Newton step from a point `p` inside an enclosure `x` uses the slope of `1/x` between `p`
and `x`, which is `-1/(p x)`:

  `p - (1/p - y) / (-1/(p x)) = p + x (1 - y p)`

The residual `1 - y p` is evaluated at the point `p`, so the width of `x` enters only multiplied by
this small residual.

`Series.inv` takes a proof that its argument approximates something invertible (`Series.HasInv`),
since the Newton solve intersects enclosures and needs to know that they meet.
-/

@[expose] public section

open Set
open scoped ContDiff Topology

variable {α 𝕜 : Type} [SeriesScalar α] [RCLike 𝕜] [ApproxSeries α 𝕜]

/-- The slope of `1/x` between `a` and `b` is `-1/(a b)` -/
lemma dslope_one_div {𝕜 : Type} [NontriviallyNormedField 𝕜] {a b : 𝕜} (a0 : a ≠ 0) (b0 : b ≠ 0) :
    dslope (fun x : 𝕜 ↦ 1 / x) a b = -(a * b)⁻¹ := by
  by_cases ba : b = a
  · simp only [ba, dslope_same, one_div, deriv_inv', pow_two]
  · rw [dslope_of_ne _ ba, slope_def_field]
    have ne : b - a ≠ 0 := sub_ne_zero.mpr ba
    field_simp
    ring

/-- Newton iteration for series inversion -/
def inv_newton (y : Series α) (i : α) : Newton α where
  order := y.order
  start := i
  step x _ := x * (.const 2 x.order - x * y)
  tight p x _ := p + x * (.const 1 x.order - y * p)
  order_step f _ le := by simp [le]
  order_tight p x _ po le := by simp [po, le]

/-- Newton iteration for series inversion is correct -/
lemma valid_inv_newton {y : Series α} {y' : 𝕜 → 𝕜} (ay : approx y y') {i : α}
    (yo : y.order ≠ 0) (y0 : y' 0 ≠ 0) (ai : approx i (y' 0)⁻¹) :
    (inv_newton y i).Valid (fun _ x ↦ 1 / x) y' (y' 0)⁻¹ where
  df := by
    simp only [inv_newton, one_div, Function.uncurry_def]
    exact ContDiffAt.inv (by fun_prop) (by simp [y0])
  dy := by
    simp only [inv_newton]
    exact Series.contDiffAt_of_approx ay yo
  fc := by simp
  f0 := by simp [y0]
  start := by simp [inv_newton, ai]
  step := by
    intro x x' _ xy ax o0 ole
    unfold newton_step_fun
    simp only [inv_newton, one_div, deriv_inv', div_neg, div_inv_eq_mul, sub_mul, neg_sub]
    have e : (x' * (2 - x' * y')) =ᶠ[𝓝 0]
        fun z ↦ x' z - (y' z * x' z ^ 2 - (x' z)⁻¹ * x' z ^ 2) := by
      filter_upwards with z
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply, mul_sub, ← mul_assoc, pow_two,
        inv_mul_mul_self]
      ring
    refine Series.congr_right_of_eventuallyEq ?_ e.symm
    approx
  tight := by
    intro p x p' x' _ ap p0 ax x0 po xo xle fx
    simp only [inv_newton] at xle
    have px : p' 0 = x' 0 := p0.trans x0.symm
    have x0' : x' 0 ≠ 0 := by simp [x0, y0]
    have dp : ContDiffAt 𝕜 (x.order - 1) p' 0 := po ▸ Series.contDiffAt_of_approx ap (po ▸ xo)
    have dx : ContDiffAt 𝕜 (x.order - 1) x' 0 := Series.contDiffAt_of_approx ax xo
    have dy : ContDiffAt 𝕜 (x.order - 1) y' 0 :=
      (Series.contDiffAt_of_approx ay yo).of_le (tsub_le_tsub_right (by exact_mod_cast xle) _)
    refine Newton.approx_of_newton_tight (k := x.order) (f := fun _ x ↦ 1 / x) ?_ ?_ px dp dx dy
      fx ?_ ?_
    · simp only [one_div, Function.uncurry_def]
      exact ContDiffAt.inv (by fun_prop) x0'
    · simp [x0']
    · have e : newton_tight_fun (fun _ x ↦ 1 / x) y' p' x' =ᶠ[𝓝 0] p' + x' * (1 - y' * p') := by
        filter_upwards [dp.continuousAt.eventually_ne (px ▸ x0'),
          dx.continuousAt.eventually_ne x0'] with z pz xz
        simp only [newton_tight_fun, dslope_one_div pz xz, Pi.add_apply, Pi.mul_apply,
          Pi.sub_apply, Pi.one_apply]
        field_simp
        ring
      refine Series.congr_right_of_eventuallyEq ?_ e
      simp only [inv_newton]
      approx
    · simp [inv_newton, po, xle]

/-- What `Series.inv y i` needs to know: `y` approximates something with nonzero constant term, and
`i` approximates the inverse of that term. The field is hidden inside the `Prop`, so that it does
not become an argument of the computation. -/
inductive Series.HasInv (y : Series α) (i : α) : Prop where
  | intro {𝕜 : Type} [RCLike 𝕜] [ApproxSeries α 𝕜] {y' : 𝕜 → 𝕜} (ay : approx y y')
      (y0 : y' 0 ≠ 0) (ai : approx i (y' 0)⁻¹) : HasInv y i

omit [RCLike 𝕜] [ApproxSeries α 𝕜] in
lemma Series.HasInv.isValid {y : Series α} {i : α} (h : y.HasInv i) (yo : y.order ≠ 0) :
    (inv_newton y i).IsValid := by
  obtain ⟨ay, y0, ai⟩ := h
  exact (valid_inv_newton ay yo y0 ai).isValid

/-- Series inversion using Newton's method. We allow passing in an arbitrary constant term to
support `ℕ` series in the monic case. -/
def Series.inv (y : Series α) (i : α) (h : y.HasInv i) : Series α :=
  if yo : y.order = 0 then y else
  (inv_newton y i).solve (h.isValid yo) y.order (le_refl _)

omit [RCLike 𝕜] [ApproxSeries α 𝕜] in
@[simp] lemma Series.order_inv (y : Series α) (i : α) (h : y.HasInv i) :
    (y.inv i h).order = y.order := by
  rw [inv]
  split_ifs
  · rfl
  · exact Newton.order_solve

/-- Series inversion is conservative -/
lemma Series.approx_inv {y : Series α} {y' : 𝕜 → 𝕜} {i : α} {h : y.HasInv i} (ay : approx y y')
    (ai : approx i (y' 0)⁻¹) (y0 : y' 0 ≠ 0) : approx (Series.inv y i h) y'⁻¹ := by
  by_cases yo : y.order = 0
  · apply Series.approx_of_order_eq_zero
    rw [order_inv, yo]
  have dy := Series.contDiffAt_of_approx ay yo
  have dy' : ∀ i < y.order, ContDiffAt 𝕜 i y' 0 := by
    intro i lt
    exact dy.of_le (by norm_cast; omega)
  have dyi : ∀ i < y.order, ContDiffAt 𝕜 i y'⁻¹ 0 := fun i lt ↦ (dy' i lt).inv y0
  simp only [inv, yo, ↓reduceDIte]
  apply (valid_inv_newton ay yo y0 ai).approx_exact
  · simp
  · exact dyi
  · simp only [Pi.inv_apply, div_inv_eq_mul, one_mul]
    exact SeriesEq.refl dy'
