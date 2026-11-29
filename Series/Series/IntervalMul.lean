module

public import Interval.Interval.Complex
public import Interval.Interval.Conversion
public import Series.Misc.Kronecker
public import Series.Series.Mul

/-!
# Midpoint-radius multiplication of `Interval` series

Karatsuba multiplication is slack for intervals: the subtraction in
`(a0 + a1) (b0 + b1) - a0 b0 - a1 b1` cannot cancel interval widths, so widths grow like a power of
the order. Exact arithmetic has no such problem. So we write each coefficient as a ball `m ± r`
whose midpoint and radius are integer multiples of a common power of two, and compute

1. The product of the midpoints, exactly, as one integer convolution.
2. A bound on the radius of the product, `(|ma| + ra) rb + ra |mb|`, as two more integer
   convolutions of nonnegative arrays.

Each coefficient of the result is then rounded outwards once. The convolutions are single big
integer multiplications (`Kron.mul`), which is far faster than multiplying coefficient by
coefficient. The integers are temporaries of bounded size: they are built from 64 bit midpoints
for one multiplication and discarded after it, so nothing grows with the order.

The size of the integers is proportional to the spread of exponents among the coefficients, which
we control in two ways:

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
### Integer balls around scaled intervals
-/

namespace Floating

/-- The unbiased binary exponent of the mantissa. We subtract the bias as `UInt64`s, since integers
near `2 ^ 63` would be allocated as big numbers. -/
def exp (x : Floating) : ℤ :=
  if 2 ^ 63 ≤ x.s then ((x.s - 2 ^ 63).toNat : ℤ) else -((2 ^ 63 - x.s).toNat : ℤ)

lemma exp_eq (x : Floating) : x.exp = x.s.toInt - 2 ^ 63 := by
  have e : (2 ^ 63 : UInt64).toNat = 2 ^ 63 := by decide +kernel
  rw [exp, UInt64.toInt]
  split_ifs with h
  · rw [UInt64.toNat_sub_of_le _ _ h, e]
    rw [UInt64.le_iff_toNat_le, e] at h
    omega
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le] at h ⊢; omega), e]
    rw [UInt64.le_iff_toNat_le, e] at h
    omega

/-- The binary exponent of `x * 2 ^ k`, as a multiple of its mantissa -/
def expAt (x : Floating) (k : ℤ) : ℤ := x.exp + k

/-- `⌊x * 2 ^ k⌋`, by shifting the mantissa -/
def floorAt (x : Floating) (k : ℤ) : ℤ :=
  if 0 ≤ x.expAt k then (x.n : ℤ) <<< (x.expAt k).toNat
  else (x.n : ℤ) >>> (-x.expAt k).toNat

/-- `⌈x * 2 ^ k⌉`, by shifting the mantissa -/
def ceilAt (x : Floating) (k : ℤ) : ℤ :=
  if 0 ≤ x.expAt k then (x.n : ℤ) <<< (x.expAt k).toNat
  else -((-(x.n : ℤ)) >>> (-x.expAt k).toNat)

lemma val_mul_two_zpow (x : Floating) (k : ℤ) :
    x.val * 2 ^ k = ((x.n : ℤ) : ℝ) * 2 ^ x.expAt k := by
  rw [val, expAt, exp_eq, mul_assoc, ← zpow_add₀ (two_ne_zero (α := ℝ))]

/-- Shifting left is exact -/
lemma cast_shiftLeft_toNat (n : ℤ) {e : ℤ} (e0 : 0 ≤ e) :
    ((n <<< e.toNat : ℤ) : ℝ) = n * 2 ^ e := by
  rw [Int.shiftLeft_eq]
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg e0]

/-- Shifting right rounds down -/
lemma cast_shiftRight_toNat_le (n : ℤ) {e : ℤ} (e0 : e < 0) :
    ((n >>> (-e).toNat : ℤ) : ℝ) ≤ n * 2 ^ e := by
  rw [Int.shiftRight_eq_div_pow]
  have h : ((n / ((2 ^ (-e).toNat : ℕ) : ℤ) * ((2 ^ (-e).toNat : ℕ) : ℤ) : ℤ) : ℝ) ≤ n := by
    exact_mod_cast Int.ediv_mul_le n (by positivity)
  have p2 : (0 : ℝ) < 2 ^ (-e) := by positivity
  have e2 : (((2 ^ (-e).toNat : ℕ) : ℤ) : ℝ) = 2 ^ (-e) := by
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_mul, e2] at h
  rw [(by ring : e = -(-e)), zpow_neg, ← div_eq_mul_inv, le_div_iff₀ p2]
  simpa only [neg_neg] using h

lemma floorAt_le (x : Floating) (k : ℤ) : (x.floorAt k : ℝ) ≤ x.val * 2 ^ k := by
  rw [val_mul_two_zpow, floorAt]
  generalize x.expAt k = e
  split_ifs with h
  · exact le_of_eq (cast_shiftLeft_toNat _ h)
  · exact cast_shiftRight_toNat_le _ (by omega)

lemma le_ceilAt (x : Floating) (k : ℤ) : x.val * 2 ^ k ≤ (x.ceilAt k : ℝ) := by
  rw [val_mul_two_zpow, ceilAt]
  generalize x.expAt k = e
  split_ifs with h
  · exact le_of_eq (cast_shiftLeft_toNat _ h).symm
  · have l := cast_shiftRight_toNat_le (-(x.n : ℤ)) (e := e) (by omega)
    push_cast at l ⊢
    linarith

@[simp] lemma floorAt_zero (k : ℤ) : (0 : Floating).floorAt k = 0 := by
  simp only [floorAt, show (0 : Floating).n = 0 from rfl, Int64.coe_zero, Int.zero_shiftLeft,
    Int.shiftRight_eq_div_pow, Int.zero_ediv, ite_self]

@[simp] lemma ceilAt_zero (k : ℤ) : (0 : Floating).ceilAt k = 0 := by
  simp [ceilAt]

end Floating

variable {x : Interval} {u : ℝ} {t p : ℤ}

/-- A midpoint of the interval scaled by `2 ^ t`, in units of `2 ^ (-p)` -/
def Interval.imid (x : Interval) (t p : ℤ) : ℤ :=
  (x.lo.floorAt (t + p) + x.hi.ceilAt (t + p)) >>> (1 : ℕ)

/-- A radius around `imid` that covers the interval scaled by `2 ^ t`, in units of `2 ^ (-p)` -/
def Interval.irad (x : Interval) (t p : ℤ) : ℤ :=
  x.hi.ceilAt (t + p) - x.imid t p

/-- Integer balls contain scaled values -/
lemma Interval.abs_sub_imid_le (n : x ≠ nan) (a : approx x u) :
    |2 ^ t * u - (x.imid t p : ℝ) * 2 ^ (-p)| ≤ (x.irad t p : ℝ) * 2 ^ (-p) := by
  rw [Interval.approx_eq_Icc n] at a
  have q0 : (0 : ℝ) < 2 ^ (t + p) := by positivity
  have fl := le_trans (x.lo.floorAt_le (t + p)) (mul_le_mul_of_nonneg_right a.1 q0.le)
  have ce := le_trans (mul_le_mul_of_nonneg_right a.2 q0.le) (x.hi.le_ceilAt (t + p))
  have hm : 2 * x.imid t p ≤ x.lo.floorAt (t + p) + x.hi.ceilAt (t + p) := by
    rw [imid, Int.shiftRight_eq_div_pow]
    omega
  have hm' : (2 : ℝ) * x.imid t p ≤ x.lo.floorAt (t + p) + x.hi.ceilAt (t + p) := by
    exact_mod_cast hm
  have p0 : (0 : ℝ) < 2 ^ (-p) := by positivity
  have e : 2 ^ t * u = u * 2 ^ (t + p) * 2 ^ (-p) := by
    rw [zpow_add₀ (two_ne_zero (α := ℝ)), zpow_neg]
    field_simp
  rw [e, ← sub_mul, abs_mul, abs_of_pos p0]
  refine mul_le_mul_of_nonneg_right ?_ p0.le
  rw [irad, Int.cast_sub, abs_le]
  constructor <;> linarith

@[simp] lemma Interval.imid_zero : (0 : Interval).imid t p = 0 := by
  simp only [imid, lo_zero, hi_zero, Floating.floorAt_zero, Floating.ceilAt_zero, add_zero,
    Int.shiftRight_eq_div_pow, Int.zero_ediv]

@[simp] lemma Interval.irad_zero : (0 : Interval).irad t p = 0 := by
  simp only [irad, hi_zero, Floating.ceilAt_zero, imid_zero, sub_zero]

/-!
### Small facts about `Interval` and real balls
-/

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

/-- The interval hull of the ball `(c ± r) * 2 ^ (-q)`. We convert the integers first and scale
after, since converting a rational with a large numerator and denominator is slow. -/
def Interval.ofBall (c r q : ℤ) : Interval :=
  if c = 0 ∧ r = 0 then 0 else
  if h : 0 ≤ r ∧ -2 ^ 62 ≤ q ∧ q ≤ 2 ^ 62 then
    (mix (.ofInt (c - r) false) (.ofInt (c + r) true) (fun n0 n1 ↦
      le_trans (Floating.ofInt_le n0) (le_trans
        (by exact_mod_cast (by omega : c - r ≤ c + r)) (Floating.le_ofInt n1)))).scaleB
      (Int64.ofInt (-q))
  else nan

lemma Interval.approx_ofBall {c r q : ℤ} {w : ℝ} (lo : ((c - r : ℤ) : ℝ) * 2 ^ (-q) ≤ w)
    (hi : w ≤ ((c + r : ℤ) : ℝ) * 2 ^ (-q)) : approx (ofBall c r q) w := by
  rw [ofBall]
  split_ifs with z h
  · simp only [z.1, z.2, sub_zero, add_zero, Int.cast_zero, zero_mul] at lo hi
    simp only [le_antisymm hi lo, approx_zero]
  · have e : ((Int64.ofInt (-q) : Int64) : ℤ) = -q :=
      Int64.toInt_ofInt_of_le (by omega) (by omega)
    have p2 : (0 : ℝ) < 2 ^ q := by positivity
    rw [zpow_neg, ← div_eq_mul_inv] at lo hi
    generalize hm : mix (.ofInt (c - r) false) (.ofInt (c + r) true) _ = m
    have a : approx m (w * 2 ^ q) := by
      by_cases n : m = nan
      · simp only [n, approx_nan]
      · rw [approx_eq_Icc n]
        rw [← hm] at n ⊢
        obtain ⟨n0, n1⟩ := ne_nan_of_mix n
        rw [lo_mix n, hi_mix n]
        exact ⟨le_trans (Floating.ofInt_le n0) ((div_le_iff₀ p2).mp lo),
          le_trans ((le_div_iff₀ p2).mp hi) (Floating.le_ofInt n1)⟩
    have s := approx_scaleB (t := Int64.ofInt (-q)) a
    rw [e, mul_assoc, ← zpow_add₀ (two_ne_zero (α := ℝ)), add_neg_cancel, zpow_zero,
      mul_one] at s
    exact s
  · simp only [approx_nan]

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

/-- An integer array from a coefficient function, which should vanish from `n` on -/
def ofCoeff (n o : ℕ) (c : ℕ → ℤ) : Array ℤ :=
  Array.parOfFn c 0 (min n o)

lemma extend_ofCoeff {n o i : ℕ} {c : ℕ → ℤ} (z : ∀ i, n ≤ i → c i = 0) (lt : i < o) :
    (ofCoeff n o c).extend i = c i := by
  simp only [ofCoeff, Array.extend_parOfFn]
  split_ifs with h
  · rfl
  · exact (z i (by omega)).symm

/-- Convolutions of `ofCoeff` arrays are convolutions of the coefficient functions -/
lemma extend_mul_ofCoeff {n n' o i : ℕ} {c c' : ℕ → ℤ} (z : ∀ i, n ≤ i → c i = 0)
    (z' : ∀ i, n' ≤ i → c' i = 0) (lt : i < o) :
    (Kron.mul (ofCoeff n o c) (ofCoeff n' o c')).extend i =
      ∑ p ∈ antidiagonal i, c p.1 * c' p.2 := by
  rw [Kron.extend_mul, Kron.conv]
  refine Finset.sum_congr rfl fun p m ↦ ?_
  simp only [Finset.mem_antidiagonal] at m
  rw [extend_ofCoeff z (by omega), extend_ofCoeff z' (by omega)]

/-- Coefficients of a series built by `Array.parOfFn` -/
lemma extend_mk_parOfFn {n o i : ℕ} (F : ℕ → Interval) (h : (Array.parOfFn F 0 n).size ≤ o)
    (lt : i < n) : (⟨Array.parOfFn F 0 n, o, h⟩ : Series Interval).extend i = F i := by
  simp only [extend_def, Array.extend_parOfFn, lt, ↓reduceIte]

/-- Midpoint-radius multiplication of `Interval` series, scaling coefficient `i` by `2 ^ (s * i)`
and rounding scaled midpoints to multiples of `2 ^ (-pf), 2 ^ (-pg)` -/
def ballMul (f g : Series Interval) (s pf pg : ℤ) : Series Interval :=
  let o := min f.order g.order
  let mf := ofCoeff f.c.size o fun a ↦ (f.extend a).imid (s * a) pf
  let mg := ofCoeff g.c.size o fun b ↦ (g.extend b).imid (s * b) pg
  let rf := ofCoeff f.c.size o fun a ↦ (f.extend a).irad (s * a) pf
  let rg := ofCoeff g.c.size o fun b ↦ (g.extend b).irad (s * b) pg
  let uf := ofCoeff f.c.size o fun a ↦
    |(f.extend a).imid (s * a) pf| + (f.extend a).irad (s * a) pf
  let ag := ofCoeff g.c.size o fun b ↦ |(g.extend b).imid (s * b) pg|
  -- The three products are independent, so they run side by side
  let m := par (parGrain < o) fun _ ↦ Kron.mul mf mg
  let r1 := par (parGrain < o) fun _ ↦ Kron.mul uf rg
  let r2 := Kron.mul rf ag
  ⟨Array.parOfFn (fun i ↦
    Interval.ofBall (m.get.extend i) (r1.get.extend i + r2.extend i) (pf + pg + s * i))
    0 (min o (f.c.size + g.c.size)),
    o, by simp⟩

@[simp] lemma order_ballMul (f g : Series Interval) (s pf pg : ℤ) :
    (ballMul f g s pf pg).order = min f.order g.order := rfl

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
    rw [Array.extend_of_le (by simp only [Array.size_parOfFn]; omega)]
    simp only [Interval.approx_zero]
  · simp only [not_le] at big
    -- The integer balls around scaled coefficients
    set ma : ℕ → ℝ := fun a ↦ ((f.extend a).imid (s * a) pf : ℝ) * 2 ^ (-pf) with hma
    set ra : ℕ → ℝ := fun a ↦ ((f.extend a).irad (s * a) pf : ℝ) * 2 ^ (-pf) with hra
    set mb : ℕ → ℝ := fun b ↦ ((g.extend b).imid (s * b) pg : ℝ) * 2 ^ (-pg) with hmb
    set rb : ℕ → ℝ := fun b ↦ ((g.extend b).irad (s * b) pg : ℝ) * 2 ^ (-pg) with hrb
    have ha : ∀ a < f.order, |2 ^ (s * a : ℤ) * u a - ma a| ≤ ra a :=
      fun a h ↦ Interval.abs_sub_imid_le (fn a) (fu a h)
    have hb : ∀ b < g.order, |2 ^ (s * b : ℤ) * v b - mb b| ≤ rb b :=
      fun b h ↦ Interval.abs_sub_imid_le (gn b) (gv b h)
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
    -- The integers we compute
    have pp : (2 : ℝ) ^ (-pf) * 2 ^ (-pg) = 2 ^ (-(pf + pg)) := by
      rw [neg_add, zpow_add₀ (two_ne_zero (α := ℝ))]
    have p0 : (0 : ℝ) ≤ 2 ^ (-pf) := by positivity
    have q0 : (0 : ℝ) ≤ 2 ^ (-pg) := by positivity
    have eM : M = ((∑ p ∈ antidiagonal i,
        (f.extend p.1).imid (s * p.1) pf * (g.extend p.2).imid (s * p.2) pg : ℤ) : ℝ) *
        2 ^ (-(pf + pg)) := by
      simp only [hM, hma, hmb, Int.cast_sum, Int.cast_mul, Finset.sum_mul, ← pp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    have eR : R = ((∑ p ∈ antidiagonal i,
        (|(f.extend p.1).imid (s * p.1) pf| + (f.extend p.1).irad (s * p.1) pf) *
          (g.extend p.2).irad (s * p.2) pg +
        ∑ p ∈ antidiagonal i,
          (f.extend p.1).irad (s * p.1) pf * |(g.extend p.2).imid (s * p.2) pg| : ℤ) : ℝ) *
        2 ^ (-(pf + pg)) := by
      simp only [hR, hma, hmb, hra, hrb, Int.cast_sum, Int.cast_mul, Int.cast_add,
        Int.cast_abs, Finset.sum_mul, ← pp, ← Finset.sum_add_distrib, abs_mul,
        abs_of_nonneg p0, abs_of_nonneg q0]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    -- Unfold the computation
    have io : i < min f.order g.order := lt
    have zmf : ∀ a, f.c.size ≤ a → (f.extend a).imid (s * a) pf = 0 := fun a h ↦ by
      rw [fz a h, Interval.imid_zero]
    have zrf : ∀ a, f.c.size ≤ a → (f.extend a).irad (s * a) pf = 0 := fun a h ↦ by
      rw [fz a h, Interval.irad_zero]
    have zmg : ∀ b, g.c.size ≤ b → (g.extend b).imid (s * b) pg = 0 := fun b h ↦ by
      rw [gz b h, Interval.imid_zero]
    have zrg : ∀ b, g.c.size ≤ b → (g.extend b).irad (s * b) pg = 0 := fun b h ↦ by
      rw [gz b h, Interval.irad_zero]
    have zuf : ∀ a, f.c.size ≤ a →
        |(f.extend a).imid (s * a) pf| + (f.extend a).irad (s * a) pf = 0 := fun a h ↦ by
      rw [zmf a h, zrf a h, abs_zero, add_zero]
    have zag : ∀ b, g.c.size ≤ b → |(g.extend b).imid (s * b) pg| = 0 := fun b h ↦ by
      rw [zmg b h, abs_zero]
    have sq : (2 : ℝ) ^ (-(pf + pg + s * i)) = 2 ^ (-(pf + pg)) / 2 ^ (s * i : ℤ) := by
      rw [neg_add, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_neg (2 : ℝ) (s * i), div_eq_mul_inv]
    simp only [ballMul, par_get]
    rw [extend_mk_parOfFn _ _ (lt_min_iff.mpr ⟨io, big⟩)]
    simp only [extend_mul_ofCoeff zmf zmg io, extend_mul_ofCoeff zuf zrg io,
      extend_mul_ofCoeff zrf zag io]
    have k := abs_le.mp key
    refine Interval.approx_ofBall ?_ ?_
    · rw [sq, ← mul_div_assoc, div_le_iff₀ two]
      rw [Int.cast_sub, sub_mul, ← eM, ← eR]
      linarith [k.1]
    · rw [sq, ← mul_div_assoc, le_div_iff₀ two]
      rw [Int.cast_add, add_mul, ← eM, ← eR]
      linarith [k.2]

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

/-- The binary exponents of the smaller and larger nonzero ends of an interval, if it is not `0` -/
def expEnds (x : Interval) : Option (ℤ × ℤ) :=
  if x.lo.n = 0 then (if x.hi.n = 0 then none else some (x.hi.exp, x.hi.exp))
  else if x.hi.n = 0 then some (x.lo.exp, x.lo.exp)
  else some (min x.lo.exp x.hi.exp, max x.lo.exp x.hi.exp)

/-- The average growth in binary exponent per coefficient, between the first and last nonzero
coefficients among the first `o`, rounded to nearest. Only coefficients below the order of the
product matter: looking at the rest can throw the scale off by thousands of bits. -/
def slope (f : Series Interval) (o : ℕ) : ℤ := Id.run do
  let mut first : Option (ℕ × ℤ) := none
  let mut last : ℕ × ℤ := (0, 0)
  for a in [0:min f.c.size o] do
    match expEnds (f.extend a) with
    | none => pure ()
    | some (_, e) =>
      if first.isNone then first := some (a, e)
      last := (a, e)
  match first with
  | none => return 0
  | some (a, e) =>
    let d : ℤ := (last.1 : ℤ) - a
    return if d = 0 then 0 else (2 * (last.2 - e) + d) / (2 * d)

/-- The smallest and largest binary exponents after scaling coefficient `a` by `2 ^ (s * a)`, among
the first `o` coefficients -/
def spread (f : Series Interval) (s : ℤ) (o : ℕ) : Option (ℤ × ℤ) := Id.run do
  let mut r : Option (ℤ × ℤ) := none
  for a in [0:min f.c.size o] do
    match expEnds (f.extend a) with
    | none => pure ()
    | some (l, h) =>
      let l := l + s * a
      let h := h + s * a
      r := match r with
        | none => some (l, h)
        | some (l', h') => some (min l l', max h h')
  return r

/-- The most bits we keep below the top of the largest scaled coefficient. This matters only when
the scaled coefficients span more binary orders of magnitude than this, in which case the smallest
ones lose precision. -/
def ballCap : ℤ := 4096

/-- The precision of scaled midpoints: enough for every scaled endpoint to be an even integer in
units of `2 ^ (-p)`, so that nothing is rounded, unless that would take more than `ballCap`
bits. -/
def ballPrec (f : Series Interval) (s : ℤ) (o : ℕ) : ℤ :=
  match spread f s o with
  | none => 0
  | some (l, h) => 1 - max l (h - ballCap)

/-- How many binary orders of magnitude the first `o` coefficients of `f` and `g` span, after
scaling by `2 ^ (s * a)` -/
def spreadBits (f g : Series Interval) (s : ℤ) (o : ℕ) : ℤ :=
  let w (h : Series Interval) : ℤ := match spread h s o with | none => 0 | some (l, u) => u - l
  max (w f) (w g)

/-- The scale for a product: the average slope of the factors if that narrows their spread, else
none. The slope is a guess from two coefficients, so we check that it helps. -/
def ballScale (f g : Series Interval) (o : ℕ) : ℤ :=
  let s := -((slope f o + slope g o) / 2)
  if s ≠ 0 ∧ spreadBits f g s o < spreadBits f g 0 o then s else 0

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
  let o := min f.order g.order
  let s := ballScale f g o
  ballMul f g s (ballPrec f s o) (ballPrec g s o)

lemma order_imul (f g : Series Interval) : (imul f g).order = min f.order g.order := by
  unfold imul
  split_ifs
  · exact Series.order_kmul
  · exact order_ballMul _ _ _ _ _

/-- `imul` is conservative over `ℝ` -/
lemma approx_imul {f' g' : ℝ → ℝ} (fa : approx f f') (ga : approx g g') :
    approx (imul f g) (f' * g') := by
  unfold imul
  split_ifs with h
  · exact Series.approx_kmul fa ga
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    exact approx_mul_of_coeff (order_ballMul _ _ _ _ _).le (fun u v fu gv i lt ↦
      approx_extend_ballMul (extend_ne_nan h.1) (extend_ne_nan h.2) fu gv lt) fa ga

/-- `imul` is conservative over `ℂ` -/
lemma approx_imul_complex {f' g' : ℂ → ℂ} (fa : approx f f') (ga : approx g g') :
    approx (imul f g) (f' * g') := by
  unfold imul
  split_ifs with h
  · exact Series.approx_kmul fa ga
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    exact approx_mul_of_coeff (order_ballMul _ _ _ _ _).le (fun u v fu gv i lt ↦
      approx_extend_ballMul_complex (extend_ne_nan h.1) (extend_ne_nan h.2) fu gv lt) fa ga

end Series
