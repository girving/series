module

public import Interval.Interval.Complex
public import Interval.Interval.Conversion
public import Series.Series.Dyadic
public import Series.Series.Mul

/-!
# Midpoint-radius multiplication of `Interval` series

Karatsuba multiplication is slack for intervals: the subtraction in
`(a0 + a1) (b0 + b1) - a0 b0 - a1 b1` cannot cancel interval widths, so widths grow like a power of
the order. But Karatsuba is exact for exact scalars. So we write each coefficient as a ball
`m ± r` with exact dyadic midpoint and radius, and compute

1. The product of the midpoints, exactly, by Karatsuba over `Dyadic`.
2. A bound on the radius of the product, `(|ma| + ra) rb + ra |mb|`, by two more Karatsuba
   products of nonnegative `Dyadic` series.

Each coefficient of the result is then rounded outwards once.

Exact dyadic arithmetic costs time proportional to the spread of exponents among the coefficients,
which we control in two ways:

1. We scale coefficient `i` by `2 ^ (s * i)` before multiplying, for an integer `s` chosen to level
   out geometric growth or decay. Scaling commutes with multiplication.
2. We round scaled midpoints down to a fixed number of bits below the largest, moving the rounding
   error into the radius. This loses precision only for coefficients that many bits below the
   largest one.

Both choices are heuristics that affect only tightness and speed, not correctness.
-/

@[expose] public section

open Finset (antidiagonal)
open Set

/-!
### Exact dyadic balls around intervals
-/

namespace Floating

/-- The exact dyadic value of a `Floating` -/
def toDyadic (x : Floating) : Dyadic :=
  .ofIntWithPrec (x.n : ℤ) (2 ^ 63 - x.s.toInt)

@[simp] lemma toRat_toDyadic (x : Floating) : ((x.toDyadic.toRat : ℚ) : ℝ) = x.val := by
  rw [toDyadic, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, ← coe_valq, valq, neg_sub]

end Floating

/-- Scaling a `Dyadic` by a power of two -/
lemma Dyadic.toRat_shiftRight_neg (x : Dyadic) (t : ℤ) :
    (x >>> (-t)).toRat = x.toRat * 2 ^ t := by
  rw [Dyadic.toRat_shiftRightInt, zpow_neg, div_inv_eq_mul]

variable {x : Interval} {u : ℝ} {t p : ℤ}

/-- The midpoint of an interval, exactly -/
def Interval.dmid (x : Interval) : Dyadic := Div2.div2 (x.lo.toDyadic + x.hi.toDyadic)

/-- The radius of an interval, exactly -/
def Interval.drad (x : Interval) : Dyadic := Div2.div2 (x.hi.toDyadic - x.lo.toDyadic)

/-- The midpoint scaled by `2 ^ t`, rounded down to a multiple of `2 ^ (-p)` -/
def Interval.smid (x : Interval) (t p : ℤ) : Dyadic := (x.dmid >>> (-t)).roundDown p

/-- The radius scaled by `2 ^ t`, plus the rounding error of `smid` -/
def Interval.srad (x : Interval) (t p : ℤ) : Dyadic :=
  (x.drad >>> (-t)) + ((x.dmid >>> (-t)) - x.smid t p)

lemma Interval.abs_sub_dmid_le (n : x ≠ nan) (a : approx x u) :
    |u - (x.dmid.toRat : ℝ)| ≤ (x.drad.toRat : ℝ) := by
  rw [Interval.approx_eq_Icc n] at a
  simp only [dmid, drad, Dyadic.toRat_div2, div2_eq_mul, Dyadic.toRat_add, Dyadic.toRat_sub,
    Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Floating.toRat_toDyadic, Rat.cast_inv,
    Rat.cast_ofNat]
  rw [_root_.abs_le]
  constructor <;> linarith [a.1, a.2]

/-- Scaled balls contain scaled values -/
lemma Interval.abs_sub_smid_le (n : x ≠ nan) (a : approx x u) :
    |2 ^ t * u - ((x.smid t p).toRat : ℝ)| ≤ ((x.srad t p).toRat : ℝ) := by
  have h := abs_sub_dmid_le n a
  have r : ((x.smid t p).toRat : ℝ) ≤ ((x.dmid >>> (-t)).toRat : ℝ) := by
    exact_mod_cast Dyadic.toRat_le_toRat_iff.mpr Dyadic.roundDown_le
  have p2 : (0 : ℝ) < 2 ^ t := by positivity
  simp only [srad, Dyadic.toRat_add, Dyadic.toRat_sub, Dyadic.toRat_shiftRight_neg, Rat.cast_add,
    Rat.cast_sub, Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at r ⊢
  have e : 2 ^ t * u - ((x.smid t p).toRat : ℝ) =
      2 ^ t * (u - x.dmid.toRat) + (x.dmid.toRat * 2 ^ t - (x.smid t p).toRat) := by ring
  rw [e]
  refine le_trans (_root_.abs_add_le _ _)
    (add_le_add ?_ (le_of_eq (_root_.abs_of_nonneg (by linarith))))
  rw [_root_.abs_mul, _root_.abs_of_pos p2, mul_comm]
  exact mul_le_mul_of_nonneg_right h p2.le

@[simp] lemma Interval.dmid_zero : (0 : Interval).dmid = 0 := by
  simp [dmid, Floating.toDyadic, Dyadic.ofIntWithPrec_zero]

@[simp] lemma Interval.drad_zero : (0 : Interval).drad = 0 := by
  simp [drad, Floating.toDyadic, Dyadic.ofIntWithPrec_zero]

lemma Dyadic.zero_shiftRight_neg (t : ℤ) : ((0 : Dyadic) >>> (-t)) = 0 := by
  apply Dyadic.toRat_inj.mp
  simp

@[simp] lemma Interval.smid_zero : (0 : Interval).smid t p = 0 := by
  rw [smid, dmid_zero, Dyadic.zero_shiftRight_neg,
    Dyadic.roundDown_eq_self_of_le (by simp [Dyadic.precision_zero])]

@[simp] lemma Interval.srad_zero : (0 : Interval).srad t p = 0 := by
  simp [srad, Dyadic.zero_shiftRight_neg]

/-!
### Small facts about `Dyadic`, `Interval` and real balls
-/

instance : Nontrivial Dyadic := ⟨0, 1, by decide⟩

/-- Absolute value of a `Dyadic` -/
def Dyadic.abs (x : Dyadic) : Dyadic := if x.blt 0 then -x else x

@[simp] lemma Dyadic.toRat_abs (x : Dyadic) : x.abs.toRat = |x.toRat| := by
  simp only [Dyadic.abs]
  split_ifs with h
  · simp only [Dyadic.blt_iff_toRat, Dyadic.toRat_zero] at h
    rw [Dyadic.toRat_neg, abs_of_neg h]
  · simp only [Dyadic.blt_iff_toRat, Dyadic.toRat_zero, not_lt] at h
    rw [abs_of_nonneg h]

@[simp] lemma Dyadic.abs_zero : (0 : Dyadic).abs = 0 := by decide

lemma Dyadic.toRat_sum {ι : Type} (s : Finset ι) (f : ι → Dyadic) :
    (∑ i ∈ s, f i).toRat = ∑ i ∈ s, (f i).toRat := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => simp only [Finset.sum_cons, Dyadic.toRat_add, ih]

/-- The hull of two intervals contains everything between them -/
lemma Interval.approx_union_of_mem {x y : Interval} {p q w : ℝ} (ax : approx x p)
    (ay : approx y q) (pw : p ≤ w) (wq : w ≤ q) : approx (x ∪ y) w := by
  by_cases n : x ∪ y = nan
  · simp only [n, approx_nan]
  obtain ⟨xn, yn⟩ := ne_nan_of_union n
  rw [approx_eq_Icc n]
  rw [approx_eq_Icc xn] at ax
  rw [approx_eq_Icc yn] at ay
  simp only [lo_union, hi_union, Floating.val_min, mem_Icc]
  rw [Floating.val_max (x.hi_ne_nan xn) (y.hi_ne_nan yn)]
  exact ⟨by linarith [min_le_left x.lo.val y.lo.val, ax.1],
    by linarith [le_max_right x.hi.val y.hi.val, ay.2]⟩

/-- The product of two balls is inside the product ball -/
lemma abs_mul_sub_mul_le {U V m m' r r' : ℝ} (hu : |U - m| ≤ r) (hv : |V - m'| ≤ r') :
    |U * V - m * m'| ≤ (|m| + r) * r' + r * |m'| := by
  have e : U * V - m * m' = (U - m) * (V - m') + (U - m) * m' + m * (V - m') := by ring
  have r0 : 0 ≤ r := le_trans (abs_nonneg _) hu
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  refine le_trans (add_le_add (abs_add_le _ _) (le_refl _)) ?_
  simp only [abs_mul]
  nlinarith [mul_le_mul hu hv (abs_nonneg _) r0, mul_le_mul_of_nonneg_right hu (abs_nonneg m'),
    mul_le_mul_of_nonneg_left hv (abs_nonneg m)]

/-!
### The multiplication
-/

namespace Series

/-- A series of dyadics from a coefficient function, which should vanish from `n` on -/
def ofCoeff (n o : ℕ) (c : ℕ → Dyadic) : Series Dyadic :=
  ⟨.ofFn fun i : Fin (min n o) ↦ c i, o, by simp⟩

@[simp] lemma order_ofCoeff (n o : ℕ) (c : ℕ → Dyadic) : (ofCoeff n o c).order = o := rfl

lemma extend_ofCoeff {n o i : ℕ} {c : ℕ → Dyadic} (z : ∀ i, n ≤ i → c i = 0) (lt : i < o) :
    (ofCoeff n o c).extend i = c i := by
  simp only [ofCoeff, extend_def, Array.extend_ofFn]
  split_ifs with h
  · rfl
  · exact (z i (by omega)).symm

/-- Midpoint-radius multiplication of `Interval` series, scaling coefficient `i` by `2 ^ (s * i)`
and rounding scaled midpoints to precisions `pf, pg` -/
def ballMul (f g : Series Interval) (s pf pg : ℤ) : Series Interval :=
  let o := min f.order g.order
  let mf := ofCoeff f.c.size o fun a ↦ (f.extend a).smid (s * a) pf
  let mg := ofCoeff g.c.size o fun b ↦ (g.extend b).smid (s * b) pg
  let rf := ofCoeff f.c.size o fun a ↦ (f.extend a).srad (s * a) pf
  let rg := ofCoeff g.c.size o fun b ↦ (g.extend b).srad (s * b) pg
  let uf := ofCoeff f.c.size o fun a ↦
    ((f.extend a).smid (s * a) pf).abs + (f.extend a).srad (s * a) pf
  let ag := ofCoeff g.c.size o fun b ↦ ((g.extend b).smid (s * b) pg).abs
  let m := mf.mul mg
  let r1 := uf.mul rg
  let r2 := rf.mul ag
  ⟨.ofFn fun i : Fin (min o (f.c.size + g.c.size)) ↦
    let c := m.extend i
    let r := r1.extend i + r2.extend i
    (((c - r) >>> (s * (i : ℕ) : ℤ)).toRat : Interval) ∪ (((c + r) >>> (s * (i : ℕ) : ℤ)).toRat : Interval),
    o, by simp⟩

@[simp] lemma order_ballMul (f g : Series Interval) (s pf pg : ℤ) :
    (ballMul f g s pf pg).order = min f.order g.order := rfl

/-- Karatsuba on `ofCoeff` series is the exact convolution -/
lemma toRat_extend_mul_ofCoeff {n n' o i : ℕ} {c c' : ℕ → Dyadic} (z : ∀ i, n ≤ i → c i = 0)
    (z' : ∀ i, n' ≤ i → c' i = 0) (lt : i < o) :
    (((ofCoeff n o c).mul (ofCoeff n' o c')).extend i).toRat =
      ∑ p ∈ antidiagonal i, (c p.1).toRat * (c' p.2).toRat := by
  have e : ((ofCoeff n o c).mul (ofCoeff n' o c')).extend i =
      ∑ p ∈ antidiagonal i, (ofCoeff n o c).extend p.1 * (ofCoeff n' o c').extend p.2 :=
    extend_kmul (by simpa only [order_ofCoeff, min_self] using lt)
  rw [e, Dyadic.toRat_sum]
  refine Finset.sum_congr rfl fun p m ↦ ?_
  simp only [Finset.mem_antidiagonal] at m
  rw [extend_ofCoeff z (by omega), extend_ofCoeff z' (by omega), Dyadic.toRat_mul]

variable {f g : Series Interval} {s pf pg : ℤ}

/-- `ballMul` is conservative, coefficient version -/
lemma approx_extend_ballMul (fn : ∀ a, f.extend a ≠ nan) (gn : ∀ b, g.extend b ≠ nan)
    {u v : ℕ → ℝ} (fu : ∀ a < f.order, approx (f.extend a) (u a))
    (gv : ∀ b < g.order, approx (g.extend b) (v b)) {i : ℕ} (lt : i < min f.order g.order) :
    approx ((ballMul f g s pf pg).extend i) (∑ p ∈ antidiagonal i, u p.1 * v p.2) := by
  have fz : ∀ a, f.c.size ≤ a → f.extend a = 0 := fun a h ↦ by
    simp only [extend_def, Array.extend_of_le h]
  have gz : ∀ b, g.c.size ≤ b → g.extend b = 0 := fun b h ↦ by
    simp only [extend_def, Array.extend_of_le h]
  have fo : ∀ p ∈ antidiagonal i, p.1 < f.order ∧ p.2 < g.order := by
    intro p m
    simp only [Finset.mem_antidiagonal] at m
    simp only [lt_min_iff] at lt
    omega
  by_cases big : f.c.size + g.c.size ≤ i
  · -- Beyond the explicit coefficients, everything is zero
    have z : ∑ p ∈ antidiagonal i, u p.1 * v p.2 = 0 := by
      refine Finset.sum_eq_zero fun p m ↦ ?_
      obtain ⟨p1, p2⟩ := fo p m
      simp only [Finset.mem_antidiagonal] at m
      rcases (by omega : f.c.size ≤ p.1 ∨ g.c.size ≤ p.2) with h | h
      · have a := fu p.1 p1
        rw [fz _ h, Interval.approx_zero] at a
        simp only [a, zero_mul]
      · have a := gv p.2 p2
        rw [gz _ h, Interval.approx_zero] at a
        simp only [a, mul_zero]
    rw [z]
    simp only [ballMul, extend_def]
    rw [Array.extend_of_le (by simp only [Array.size_ofFn]; omega)]
    simp only [Interval.approx_zero]
  · simp only [not_le] at big
    -- The balls around scaled coefficients
    set ma : ℕ → ℝ := fun a ↦ ((f.extend a).smid (s * a) pf).toRat with hma
    set ra : ℕ → ℝ := fun a ↦ ((f.extend a).srad (s * a) pf).toRat with hra
    set mb : ℕ → ℝ := fun b ↦ ((g.extend b).smid (s * b) pg).toRat with hmb
    set rb : ℕ → ℝ := fun b ↦ ((g.extend b).srad (s * b) pg).toRat with hrb
    have ha : ∀ a < f.order, |2 ^ (s * a : ℤ) * u a - ma a| ≤ ra a :=
      fun a h ↦ Interval.abs_sub_smid_le (fn a) (fu a h)
    have hb : ∀ b < g.order, |2 ^ (s * b : ℤ) * v b - mb b| ≤ rb b :=
      fun b h ↦ Interval.abs_sub_smid_le (gn b) (gv b h)
    -- The exact midpoint product and radius
    set M : ℝ := ∑ p ∈ antidiagonal i, ma p.1 * mb p.2 with hM
    set R : ℝ := ∑ p ∈ antidiagonal i, ((|ma p.1| + ra p.1) * rb p.2 + ra p.1 * |mb p.2|) with hR
    set W : ℝ := ∑ p ∈ antidiagonal i, u p.1 * v p.2 with hW
    have two : (0 : ℝ) < 2 ^ (s * i : ℤ) := by positivity
    have key : |2 ^ (s * i : ℤ) * W - M| ≤ R := by
      have sc : 2 ^ (s * i : ℤ) * W = ∑ p ∈ antidiagonal i,
          (2 ^ (s * p.1 : ℤ) * u p.1) * (2 ^ (s * p.2 : ℤ) * v p.2) := by
        rw [hW, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p m ↦ ?_
        simp only [Finset.mem_antidiagonal] at m
        rw [← m]
        push_cast
        rw [mul_add, zpow_add₀ (two_ne_zero (α := ℝ))]
        ring
      rw [sc, hM, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p m ↦ ?_)
      obtain ⟨p1, p2⟩ := fo p m
      exact abs_mul_sub_mul_le (ha _ p1) (hb _ p2)
    -- Unfold the computation
    have io : i < min f.order g.order := lt
    have zmf : ∀ a, f.c.size ≤ a → (f.extend a).smid (s * a) pf = 0 := fun a h ↦ by
      rw [fz a h, Interval.smid_zero]
    have zrf : ∀ a, f.c.size ≤ a → (f.extend a).srad (s * a) pf = 0 := fun a h ↦ by
      rw [fz a h, Interval.srad_zero]
    have zmg : ∀ b, g.c.size ≤ b → (g.extend b).smid (s * b) pg = 0 := fun b h ↦ by
      rw [gz b h, Interval.smid_zero]
    have zrg : ∀ b, g.c.size ≤ b → (g.extend b).srad (s * b) pg = 0 := fun b h ↦ by
      rw [gz b h, Interval.srad_zero]
    have zuf : ∀ a, f.c.size ≤ a →
        ((f.extend a).smid (s * a) pf).abs + (f.extend a).srad (s * a) pf = 0 := fun a h ↦ by
      rw [zmf a h, zrf a h, Dyadic.abs_zero, add_zero]
    have zag : ∀ b, g.c.size ≤ b → ((g.extend b).smid (s * b) pg).abs = 0 := fun b h ↦ by
      rw [zmg b h, Dyadic.abs_zero]
    simp only [ballMul, extend_def]
    rw [Array.extend_of_lt (by
      simp only [Array.size_ofFn, lt_min_iff]; exact ⟨lt_min_iff.mp io, big⟩)]
    simp only [Array.getElem_ofFn, ← extend_def]
    refine Interval.approx_union_of_mem (p := (M - R) / 2 ^ (s * i : ℤ))
      (q := (M + R) / 2 ^ (s * i : ℤ)) ?_ ?_ ?_ ?_
    · convert approx_ratCast (A := Interval) (R := ℝ) using 1
      simp only [Dyadic.toRat_shiftRightInt, Dyadic.toRat_sub, Dyadic.toRat_add,
        toRat_extend_mul_ofCoeff zmf zmg io, toRat_extend_mul_ofCoeff zuf zrg io,
        toRat_extend_mul_ofCoeff zrf zag io, Dyadic.toRat_abs, hM, hR, Finset.sum_add_distrib]
      push_cast
      rfl
    · convert approx_ratCast (A := Interval) (R := ℝ) using 1
      simp only [Dyadic.toRat_shiftRightInt, Dyadic.toRat_add,
        toRat_extend_mul_ofCoeff zmf zmg io, toRat_extend_mul_ofCoeff zuf zrg io,
        toRat_extend_mul_ofCoeff zrf zag io, Dyadic.toRat_abs, hM, hR, Finset.sum_add_distrib]
      push_cast
      rfl
    · rw [div_le_iff₀ two]
      linarith [(abs_le.mp key).1]
    · rw [le_div_iff₀ two]
      linarith [(abs_le.mp key).2]

/-- `ballMul` is conservative, complex coefficient version -/
lemma approx_extend_ballMul_complex (fn : ∀ a, f.extend a ≠ nan) (gn : ∀ b, g.extend b ≠ nan)
    {u v : ℕ → ℂ} (fu : ∀ a < f.order, approx (f.extend a) (u a))
    (gv : ∀ b < g.order, approx (g.extend b) (v b)) {i : ℕ} (lt : i < min f.order g.order) :
    approx ((ballMul f g s pf pg).extend i) (∑ p ∈ antidiagonal i, u p.1 * v p.2) := by
  have r := approx_extend_ballMul (s := s) (pf := pf) (pg := pg) fn gn (u := fun a ↦ (u a).re)
    (v := fun b ↦ (v b).re) (fun a h ↦ (fu a h).1) (fun b h ↦ (gv b h).1) lt
  have e : ∑ p ∈ antidiagonal i, u p.1 * v p.2 =
      ((∑ p ∈ antidiagonal i, (u p.1).re * (v p.2).re : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun p m ↦ ?_
    simp only [Finset.mem_antidiagonal] at m
    simp only [lt_min_iff] at lt
    have iu := (fu p.1 (by omega)).2
    have iv := (gv p.2 (by omega)).2
    rw [Complex.ext_iff]
    simp [iu, iv]
  rw [e]
  exact ⟨by rw [Complex.ofReal_re]; exact r, Complex.ofReal_im _⟩

/-!
### Choosing the scale and precisions, and the final multiplication
-/

/-- The biased binary exponent of the larger end of an interval, or `0` if the interval is `0` -/
def mag (x : Interval) : ℤ :=
  max (if x.lo.n = 0 then 0 else x.lo.s.toInt) (if x.hi.n = 0 then 0 else x.hi.s.toInt)

/-- The average growth in binary exponent per coefficient, between the first and last nonzero
coefficients, rounded to nearest -/
def slope (f : Series Interval) : ℤ :=
  let nz := (List.range f.c.size).filter fun a ↦ mag (f.extend a) ≠ 0
  match nz.head?, nz.getLast? with
  | some a, some b =>
    if a < b then (2 * (mag (f.extend b) - mag (f.extend a)) + ((b : ℤ) - a)) / (2 * ((b : ℤ) - a))
    else 0
  | _, _ => 0

/-- The largest biased binary exponent after scaling coefficient `a` by `2 ^ (s * a)` -/
def top (f : Series Interval) (s : ℤ) : ℤ :=
  (List.range f.c.size).foldl (fun t a ↦
    let m := mag (f.extend a)
    if m = 0 then t else if t = 0 then m + s * a else max t (m + s * a)) 0

/-- Midpoints are rounded to this many bits below the top of the largest scaled coefficient.
`Floating` has 64 bit mantissas, so nothing is lost unless coefficients span more than 960 bits
after scaling. -/
def ballBits : ℤ := 1024

/-- The precision to round scaled midpoints to -/
def ballPrec (f : Series Interval) (s : ℤ) : ℤ :=
  ballBits - 63 + 2 ^ 63 - top f s

/-- Whether any explicit coefficient is `nan` -/
def hasNan (f : Series Interval) : Bool := f.c.any (· == nan)

lemma extend_ne_nan (h : hasNan f = false) (a : ℕ) : f.extend a ≠ nan := by
  simp only [extend_def, Array.extend_def]
  split_ifs with lt
  · simp only [hasNan, Array.any_eq_false, beq_iff_eq] at h
    exact h a lt
  · decide +kernel

/-- Multiplication of `Interval` series: midpoint-radius if there are no `nan`s, else Karatsuba -/
def imul (f g : Series Interval) : Series Interval :=
  if hasNan f || hasNan g then f.mul g else
  let s := -((slope f + slope g) / 2)
  ballMul f g s (ballPrec f s) (ballPrec g s)

lemma order_imul (f g : Series Interval) : (imul f g).order = min f.order g.order := by
  unfold imul
  split_ifs
  · exact Series.order_kmul
  · rfl

/-- `imul` is conservative over `ℝ` -/
lemma approx_imul {f' g' : ℝ → ℝ} (fa : approx f f') (ga : approx g g') :
    approx (imul f g) (f' * g') := by
  unfold imul
  split_ifs with h
  · exact Series.approx_kmul fa ga
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    exact approx_mul_of_coeff (le_refl _) (fun u v fu gv i lt ↦
      approx_extend_ballMul (extend_ne_nan h.1) (extend_ne_nan h.2) fu gv lt) fa ga

/-- `imul` is conservative over `ℂ` -/
lemma approx_imul_complex {f' g' : ℂ → ℂ} (fa : approx f f') (ga : approx g g') :
    approx (imul f g) (f' * g') := by
  unfold imul
  split_ifs with h
  · exact Series.approx_kmul fa ga
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    exact approx_mul_of_coeff (le_refl _) (fun u v fu gv i lt ↦
      approx_extend_ballMul_complex (extend_ne_nan h.1) (extend_ne_nan h.2) fu gv lt) fa ga

end Series
