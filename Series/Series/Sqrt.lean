module

public import Series.Series.Div2
public import Series.Series.Inverse
public import Series.Misc.Sqrt
public import Series.Series.Scalar

/-!
# Power series square roots using Newton's method

Square roots are given by

  `f x = x^2 - y`
  `f' x = 2x`
  `x - f x / f' x = x - (x^2 - y) / 2x = x - (x/2 - y/2x) = (x - y/x) / 2`

We restrict to the monic case for simplicity.

The interval Newton step from a point `p` inside an enclosure `x` uses the slope of `x^2` between `p`
and `x`, which is `p + x`:

  `p - (p^2 - y) / (p + x) = p - ((p^2 - y) / ((p + x) / 2)) / 2`

where `(p + x) / 2` is again monic.

`Series.sqrt` takes a proof that its argument approximates something monic (`Series.Monic`), since
the Newton solve intersects enclosures and needs to know that they meet. The solver's `good` and
`good2` say that the series we invert have inverses.
-/

@[expose] public section

open Set
open scoped ContDiff Topology

variable {α : Type} [SeriesScalar α] [Div2 α] [Div2Zero α]
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- What `Series.sqrt y` needs to know: `y` approximates something monic. The approximation
instances are hidden inside the `Prop`, so that they do not become arguments of the computation. -/
inductive Series.Monic (y : Series α) : Prop where
  | intro [ApproxSeries α ℂ] [ApproxDiv2 α ℂ] {y' : ℂ → ℂ} (ay : approx y y') (y0 : y' 0 = 1) :
      Monic y

/-- Newton iteration for monic series square root -/
def sqrt_newton (y : Series α) : Newton α where
  order := y.order
  start := 1
  good x := x.HasInv 1
  good2 p x := (div2 (p + x)).HasInv 1
  step x g := div2 (x + y * x.inv 1 g)
  tight p x g := p - div2 ((p * p - y) * (div2 (p + x)).inv 1 g)
  order_step f _ le := by simp; omega
  order_tight p x _ po le := by simp [po]; omega

@[simp] lemma pow_two_div_self {x : 𝕜} : x ^ 2 / x = x := by
  simp only [pow_two, mul_self_div_self]

/-- The slope of `x^2` between `a` and `b` is `a + b` -/
lemma dslope_sq {a b : 𝕜} : dslope (fun x : 𝕜 ↦ x ^ 2) a b = a + b := by
  by_cases ba : b = a
  · simp [ba, dslope_same, two_mul]
  · rw [dslope_of_ne _ ba, slope_def_field]
    have ne : b - a ≠ 0 := sub_ne_zero.mpr ba
    field_simp
    ring

variable [ApproxSeries α ℂ] [ApproxDiv2 α ℂ]

/-- Newton iteration for series square root is correct -/
lemma valid_sqrt_newton {y : Series α} {y' : ℂ → ℂ} (ay : approx y y')
    (yo : y.order ≠ 0) (y0 : y' 0 = 1) :
    (sqrt_newton y).Valid (fun _ x ↦ x ^ 2) y' 1 where
  df := by
    simp only [sqrt_newton, Function.uncurry_def]
    fun_prop
  dy := by
    simp only [sqrt_newton]
    exact (Series.contDiffAt_of_approx ay yo).of_le (by norm_cast)
  fc := by simp [y0]
  f0 := by simp
  start := by simp [sqrt_newton]
  good x0 ax _ _ := ⟨ax, by simp [x0], by simp [x0]⟩
  good2 {p x p' x'} ap p0 ax x0 _ _ _ := by
    refine .intro (y' := fun z ↦ div2 (p' z + x' z)) (approx_div2 (approx_add ap ax)) ?_ ?_
    · simp only [p0, x0, div2_eq_mul]
      norm_num
    · simp only [p0, x0, div2_eq_mul]
      norm_num
  step := by
    intro x x' g xy ax o0 ole
    unfold newton_step_fun
    simp only [sqrt_newton, differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, mul_comm (2 : ℂ), deriv_id'', mul_one, sub_div _ _ (_ * _),
      ← div_div _ _ (2 : ℂ), pow_two_div_self, ← sub_add]
    ring_nf
    simp only [one_div, mul_comm _ (2⁻¹ : ℂ), ← mul_add]
    simp only [← div2_eq_mul]
    refine approx_div2 (approx_add ax (approx_mul ay ?_))
    exact Series.approx_inv ax (by simp [xy]) (by simp [xy])
  tight := by
    intro p x p' x' g ap p0 ax x0 po xo xle fx
    simp only [sqrt_newton] at xle
    have px : p' 0 = x' 0 := p0.trans x0.symm
    have dp : ContDiffAt ℂ (x.order - 1) p' 0 := po ▸ Series.contDiffAt_of_approx ap (po ▸ xo)
    have dx : ContDiffAt ℂ (x.order - 1) x' 0 := Series.contDiffAt_of_approx ax xo
    have dy : ContDiffAt ℂ (x.order - 1) y' 0 :=
      (Series.contDiffAt_of_approx ay yo).of_le (tsub_le_tsub_right (by exact_mod_cast xle) _)
    refine Newton.approx_of_newton_tight (k := x.order) (f := fun _ x ↦ x ^ 2) ?_ ?_ px dp dx dy
      fx ?_ ?_
    · simp only [Function.uncurry_def]
      fun_prop
    · simp [x0]
    · have s0 : p' 0 + x' 0 ≠ 0 := by simp [p0, x0]
      have e : newton_tight_fun (fun _ x ↦ x ^ 2) y' p' x' =ᶠ[𝓝 0]
          fun z ↦ p' z - div2 ((p' z * p' z - y' z) * (div2 (p' z + x' z))⁻¹) := by
        filter_upwards [(dp.continuousAt.add dx.continuousAt).eventually_ne s0] with z sz
        simp only [newton_tight_fun, dslope_sq, div2_eq_mul]
        field_simp
      refine Series.congr_right_of_eventuallyEq ?_ e
      simp only [sqrt_newton]
      refine approx_sub ap (approx_div2 (approx_mul (approx_sub (approx_mul ap ap) ay) ?_))
      refine Series.approx_inv (y' := fun z ↦ div2 (p' z + x' z)) (approx_div2 (approx_add ap ax))
        ?_ ?_
      · simp only [p0, x0, div2_eq_mul]
        norm_num
      · simp only [p0, x0, div2_eq_mul]
        norm_num
    · simp [sqrt_newton, po]

omit [ApproxSeries α ℂ] [ApproxDiv2 α ℂ] in
lemma Series.Monic.isValid {y : Series α} (h : y.Monic) (yo : y.order ≠ 0) :
    (sqrt_newton y).IsValid := by
  obtain ⟨ay, y0⟩ := h
  exact (valid_sqrt_newton ay yo y0).isValid

/-- Monic series square root using Newton's method -/
def Series.sqrt (y : Series α) (h : y.Monic) : Series α :=
  if yo : y.order = 0 then y else
  (sqrt_newton y).solve (h.isValid yo) y.order (le_refl _)

omit [ApproxSeries α ℂ] [ApproxDiv2 α ℂ] in
@[simp] lemma Series.order_sqrt (y : Series α) (h : y.Monic) : (y.sqrt h).order = y.order := by
  rw [sqrt]
  split_ifs
  · rfl
  · exact Newton.order_solve

/-- Series square root is conservative -/
lemma Series.approx_sqrt {y : Series α} {y' : ℂ → ℂ} {h : y.Monic} (ay : approx y y')
    (y0 : y' 0 = 1) : approx (y.sqrt h) (Complex.sqrt ∘ y') := by
  by_cases yo : y.order = 0
  · apply Series.approx_of_order_eq_zero
    rw [order_sqrt, yo]
  have dy := Series.contDiffAt_of_approx ay yo
  have dy' : ∀ i < y.order, ContDiffAt ℂ i y' 0 := by
    intro i lt
    exact dy.of_le (by norm_cast; omega)
  simp only [sqrt, yo, ↓reduceDIte]
  apply (valid_sqrt_newton ay yo y0).approx_exact
  · simp only [Function.comp_apply, y0, Complex.sqrt_one]
  · intro i lt
    refine (ContDiffAt.csqrt ?_).comp _ (dy' i lt)
    simp only [y0, Complex.one_mem_slitPlane]
  · simp only [Function.comp_apply, Complex.sq_sqrt]
    exact SeriesEq.refl dy'

omit [ApproxSeries α ℂ] [ApproxDiv2 α ℂ] in
/-- Square roots of monic series have inverses -/
lemma Series.Monic.hasInv_sqrt {y : Series α} (h : y.Monic) : (y.sqrt h).HasInv 1 := by
  obtain ⟨ay, y0⟩ := h
  exact ⟨approx_sqrt ay y0, by simp [y0], by simp [y0]⟩
