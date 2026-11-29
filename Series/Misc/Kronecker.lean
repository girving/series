module

public import Series.Misc.Parallel
public import Series.Misc.Polynomial

/-!
# Integer convolution through one big multiplication (Kronecker substitution)

To multiply two integer polynomials, evaluate both at `2 ^ N`, multiply the two big integers, and
read the coefficients of the product off as balanced base `2 ^ N` digits. This is exact as long as
`N` is large enough that the coefficients of the product fit, and it hands the whole multiplication
to the bignum library, which is far faster than any coefficientwise algorithm we could write.

Packing and unpacking split in halves, so that both are near linear in the total size.
-/

@[expose] public section

open Finset (antidiagonal)
open Polynomial (X)

namespace Kron

variable {c : ℕ → ℤ} {N k : ℕ}

/-- The integer `∑ i < k, c i * 2 ^ (N * i)` that packs `k` coefficients, `N` bits apart -/
def eval (c : ℕ → ℤ) (N k : ℕ) : ℤ := ∑ i ∈ Finset.range k, c i * 2 ^ (N * i)

/-- Packed coefficients split at any point -/
lemma eval_split (c : ℕ → ℤ) (N : ℕ) {h k : ℕ} (hk : h ≤ k) :
    eval c N k = eval c N h + 2 ^ (N * h) * eval (fun i ↦ c (h + i)) N (k - h) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [eval, Nat.add_sub_cancel_left, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.mul_add, pow_add]
  ring

/-- Packed coefficients below `2 ^ (N - 1)` in absolute value stay below half of `2 ^ (N * k)` -/
lemma two_abs_eval_lt (N1 : 1 ≤ N) (b : ∀ i < k, |c i| < 2 ^ (N - 1)) :
    2 * |eval c N k| < 2 ^ (N * k) := by
  induction' k with k ih
  · simp [eval]
  · have h1 := ih (fun i hi ↦ b i (by omega))
    have h2 := b k (by omega)
    have e : (2 : ℤ) ^ (N * (k + 1)) = 2 ^ (N * k) * (2 * 2 ^ (N - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have pk : (0 : ℤ) < 2 ^ (N * k) := by positivity
    have s : eval c N (k + 1) = eval c N k + c k * 2 ^ (N * k) := by
      simp only [eval, Finset.sum_range_succ]
    have a := abs_add_le (eval c N k) (c k * 2 ^ (N * k))
    rw [abs_mul, abs_of_pos pk] at a
    have m := mul_le_mul_of_nonneg_right (by omega : |c k| ≤ 2 ^ (N - 1) - 1) pk.le
    rw [s, e]
    nlinarith

/-!
### Packing
-/

/-- Pack `a[lo], …, a[lo + k - 1]` into one integer, `N` bits apart. The top `d` levels of the
recursion run their halves in parallel; `d` is small, since a task that waits holds a thread. -/
def pack (a : Array ℤ) (N lo k d : ℕ) : ℤ :=
  if k = 0 then 0 else if k = 1 then a.extend lo else
  let t := par (0 < d && parGrain < k) fun _ ↦ pack a N lo (k / 2) (d - 1)
  let r := pack a N (lo + k / 2) (k - k / 2) (d - 1)
  t.get + r <<< (N * (k / 2))
termination_by k
decreasing_by all_goals omega

lemma pack_eq (a : Array ℤ) (N lo k d : ℕ) :
    pack a N lo k d = eval (fun i ↦ a.extend (lo + i)) N k := by
  induction' k using Nat.strong_induction_on with k ih generalizing lo d
  rw [pack]
  split_ifs with k0 k1
  · simp only [k0, eval, Finset.range_zero, Finset.sum_empty]
  · simp only [k1, eval, Finset.range_one, Finset.sum_singleton, add_zero, mul_zero, pow_zero,
      mul_one]
  · simp only [par_get]
    rw [ih _ (by omega), ih _ (by omega), eval_split _ N (Nat.div_le_self k 2), Int.shiftLeft_eq,
      mul_comm]
    simp only [Nat.add_assoc]

/-!
### Unpacking
-/

/-- The balanced remainder modulo `2 ^ k`, by shifts, which unlike division take linear time -/
def bmodPow (P : ℤ) (k : ℕ) : ℤ :=
  let r := P - ((P >>> k) <<< k)
  if r >>> (k - 1) = 0 then r else r - ((1 : ℤ) <<< k)

lemma bmodPow_eq (P : ℤ) (k : ℕ) : bmodPow P k = P.bmod (2 ^ k) := by
  have e : P - ((P >>> k) <<< k) = P % 2 ^ k := by
    rw [Int.shiftRight_eq_div_pow, Int.shiftLeft_eq, Int.emod_def]
    push_cast
    ring
  have p0 : (0 : ℤ) < 2 ^ k := by positivity
  have r0 := Int.emod_nonneg P p0.ne'
  have r1 := Int.emod_lt_of_pos P p0
  rw [bmodPow]
  simp only [e]
  rw [Int.bmod_def]
  simp only [Int.shiftRight_eq_div_pow, Int.shiftLeft_eq, one_mul]
  push_cast
  generalize P % 2 ^ k = r at r0 r1
  rcases k with _ | k
  · simp only [pow_zero] at r1
    have z : r = 0 := by omega
    simp [z]
  · simp only [Nat.add_sub_cancel]
    have q0 : (0 : ℤ) < 2 ^ k := by positivity
    have h : (2 ^ (k + 1) + 1 : ℤ) / 2 = 2 ^ k := by rw [pow_succ]; omega
    rw [h]
    by_cases lt : r < 2 ^ k
    · simp only [Int.ediv_eq_zero_of_lt r0 lt, lt, ↓reduceIte]
    · have ge : 1 ≤ r / 2 ^ k := Int.le_ediv_of_mul_le q0 (by omega)
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h lt)]

/-- Read `k` balanced digits base `2 ^ N` off an integer. The top `d` levels of the recursion run
their halves in parallel. -/
def unpack (P : ℤ) (N k d : ℕ) : List ℤ :=
  if k = 0 then [] else if k = 1 then [P] else
  let lo := bmodPow P (N * (k / 2))
  let t := par (0 < d && parGrain < k) fun _ ↦ unpack lo N (k / 2) (d - 1)
  let r := unpack ((P - lo) >>> (N * (k / 2))) N (k - k / 2) (d - 1)
  t.get ++ r
termination_by k
decreasing_by all_goals omega

/-- Unpacking recovers packed coefficients, if they are small enough -/
lemma unpack_eval (N1 : 1 ≤ N) (b : ∀ i < k, |c i| < 2 ^ (N - 1)) (d : ℕ) :
    unpack (eval c N k) N k d = (List.range k).map c := by
  induction' k using Nat.strong_induction_on with k ih generalizing c d
  rw [unpack]
  split_ifs with k0 k1
  · simp only [k0, List.range_zero, List.map_nil]
  · simp only [k1, eval, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, mul_one,
      List.range_one, List.map_cons, List.map_nil]
  · simp only [par_get]
    generalize hh : k / 2 = h
    have hk : h ≤ k := by omega
    have sp := eval_split c N hk
    have lo : (eval c N k).bmod (2 ^ (N * h)) = eval c N h := by
      rw [Int.bmod_eq_iff (by positivity)]
      have t := two_abs_eval_lt (c := c) (k := h) N1 (fun i hi ↦ b i (by omega))
      have a1 := neg_abs_le (eval c N h)
      have a2 := le_abs_self (eval c N h)
      push_cast
      generalize (2 : ℤ) ^ (N * h) = Q at t sp ⊢
      refine ⟨by omega, by omega, ?_⟩
      rw [sp]
      exact ⟨-eval (fun i ↦ c (h + i)) N (k - h), by ring⟩
    have hi : (eval c N k - eval c N h) >>> (N * h) = eval (fun i ↦ c (h + i)) N (k - h) := by
      rw [sp, add_sub_cancel_left, Int.shiftRight_eq_div_pow]
      push_cast
      exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [bmodPow_eq, lo, hi, ih h (by omega) (fun i hi ↦ b i (by omega)),
      ih (k - h) (by omega) (fun i hi ↦ b (h + i) (by omega))]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.add_sub_cancel_left, List.range_add, List.map_append, List.map_map]
    rfl

/-!
### Convolution
-/

/-- The convolution of two integer arrays, extended by zero -/
def conv (a b : Array ℤ) (l : ℕ) : ℤ := ∑ p ∈ antidiagonal l, a.extend p.1 * b.extend p.2

/-- The sum of the absolute values of an array -/
def norm1 (a : Array ℤ) : ℕ := ∑ i ∈ Finset.range a.size, (a.extend i).natAbs

/-- The largest bit length among the first `k` entries, and `m` -/
def maxBits (a : Array ℤ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => maxBits a k (max m ((a.extend k).natAbs.log2 + 1))

lemma le_maxBits (a : Array ℤ) (k m : ℕ) : m ≤ maxBits a k m := by
  induction' k with k ih generalizing m
  · rfl
  · exact le_trans (le_max_left _ _) (ih _)

lemma natAbs_lt_maxBits (a : Array ℤ) {i k : ℕ} (m : ℕ) (lt : i < k) :
    (a.extend i).natAbs < 2 ^ maxBits a k m := by
  induction' k with k ih generalizing m
  · omega
  · rw [maxBits]
    by_cases e : i = k
    · rw [e]
      exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num)
        (le_trans (le_max_right _ _) (le_maxBits _ _ _)))
    · exact ih _ (by omega)

/-- A cheap bound on `norm1`, from bit lengths alone -/
def normBits (a : Array ℤ) : ℕ := maxBits a a.size 0 + a.size.log2 + 1

lemma norm1_lt (a : Array ℤ) : norm1 a < 2 ^ normBits a := by
  by_cases a0 : a.size = 0
  · simp [norm1, a0]
  · have s : norm1 a ≤ a.size * (2 ^ maxBits a a.size 0 - 1) := by
      have h := Finset.sum_le_card_nsmul (Finset.range a.size) (fun i ↦ (a.extend i).natAbs)
        (2 ^ maxBits a a.size 0 - 1) fun i m ↦ by
          have lt := natAbs_lt_maxBits a 0 (Finset.mem_range.mp m)
          omega
      rw [Finset.card_range, smul_eq_mul] at h
      exact h
    have p : 0 < 2 ^ maxBits a a.size 0 := by positivity
    have n : a.size < 2 ^ (a.size.log2 + 1) := Nat.lt_log2_self
    rw [normBits, add_assoc, pow_add]
    calc norm1 a ≤ a.size * (2 ^ maxBits a a.size 0 - 1) := s
      _ < a.size * 2 ^ maxBits a a.size 0 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ 2 ^ (a.size.log2 + 1) * 2 ^ maxBits a a.size 0 := Nat.mul_le_mul_right _ n.le
      _ = _ := Nat.mul_comm _ _

/-- How many levels of packing and unpacking run in parallel -/
def parDepth : ℕ := 3

/-- Convolution through one big multiplication -/
def mul (a b : Array ℤ) : Array ℤ :=
  if a.size = 0 ∨ b.size = 0 then #[] else
  let N := normBits a + normBits b + 1
  let pa := par (parGrain < a.size) fun _ ↦ pack a N 0 a.size parDepth
  let pb := pack b N 0 b.size parDepth
  (unpack (pa.get * pb) N (a.size + b.size - 1) parDepth).toArray

variable {a b : Array ℤ} {l : ℕ}

/-- Convolutions vanish past the sizes -/
lemma conv_eq_zero (h : a.size + b.size ≤ l + 1) : conv a b l = 0 := by
  refine Finset.sum_eq_zero fun p m ↦ ?_
  simp only [Finset.mem_antidiagonal] at m
  rcases (by omega : a.size ≤ p.1 ∨ b.size ≤ p.2) with h | h
  · simp only [Array.extend_of_le h, zero_mul]
  · simp only [Array.extend_of_le h, mul_zero]

/-- Convolutions are bounded by the product of the norms -/
lemma abs_conv_le (a b : Array ℤ) (l : ℕ) : |conv a b l| ≤ (norm1 a * norm1 b : ℕ) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  simp only [abs_mul, norm1, Nat.cast_mul, Nat.cast_sum, Int.natCast_natAbs, Finset.sum_mul_sum,
    ← Finset.sum_product']
  rw [← Finset.sum_filter_of_ne (p := fun p ↦ p ∈ Finset.range a.size ×ˢ Finset.range b.size)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun p m ↦ (Finset.mem_filter.mp m).2)
      (fun p _ _ ↦ by positivity)
  · intro p _ ne
    simp only [Finset.mem_product, Finset.mem_range]
    by_contra h
    rcases (by omega : a.size ≤ p.1 ∨ b.size ≤ p.2) with h | h
    · simp only [Array.extend_of_le h, abs_zero, zero_mul, ne_eq, not_true_eq_false] at ne
    · simp only [Array.extend_of_le h, abs_zero, mul_zero, ne_eq, not_true_eq_false] at ne

/-- A polynomial evaluates to the sum of its low terms, if the rest vanish -/
lemma eval_eq_sum_of_coeff_zero (q : Polynomial ℤ) (k0 : 0 < k) (z : ∀ m, k ≤ m → q.coeff m = 0)
    (x : ℤ) : q.eval x = ∑ i ∈ Finset.range k, q.coeff i * x ^ i := by
  have d : q.natDegree < k := by
    by_cases q0 : q = 0
    · simp only [q0, Polynomial.natDegree_zero, k0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt q0).mpr
        ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr z)
  exact Polynomial.eval_eq_sum_range' d x

/-- Packing an array is evaluating its polynomial -/
lemma eval_extend (a : Array ℤ) (N : ℕ) (a0 : 0 < a.size) :
    eval a.extend N a.size = a.poly.eval (2 ^ N) := by
  rw [eval_eq_sum_of_coeff_zero a.poly a0 (fun m h ↦ by
    rw [← Array.extend_eq_coeff_poly, Array.extend_of_le h])]
  simp only [eval, ← Array.extend_eq_coeff_poly, pow_mul]

/-- The product of two packed arrays is their packed convolution -/
lemma eval_mul_eval (a0 : 0 < a.size) (b0 : 0 < b.size) (N : ℕ) :
    eval a.extend N a.size * eval b.extend N b.size = eval (conv a b) N (a.size + b.size - 1) := by
  have cf : ∀ m, (a.poly * b.poly).coeff m = conv a b m := by
    intro m
    simp only [Polynomial.coeff_mul, conv, Array.extend_eq_coeff_poly]
  rw [eval_extend a N a0, eval_extend b N b0, ← Polynomial.eval_mul,
    eval_eq_sum_of_coeff_zero (k := a.size + b.size - 1) _ (by omega) (fun m h ↦ by
      rw [cf]; exact conv_eq_zero (by omega))]
  simp only [eval, cf, pow_mul]

/-- `mul` is convolution -/
theorem extend_mul (a b : Array ℤ) (l : ℕ) : (mul a b).extend l = conv a b l := by
  rw [mul]
  split_ifs with e
  · have z : conv a b l = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rcases e with e | e
      · simp only [Array.extend_of_le (by omega : a.size ≤ p.1), zero_mul]
      · simp only [Array.extend_of_le (by omega : b.size ≤ p.2), mul_zero]
    rw [z]
    simp only [List.size_toArray, List.length_nil, zero_le, Array.extend_of_le]
  · have a0 : 0 < a.size := by omega
    have b0 : 0 < b.size := by omega
    simp only [par_get]
    generalize hN : normBits a + normBits b + 1 = N
    have bound : ∀ i < a.size + b.size - 1, |conv a b i| < 2 ^ (N - 1) := by
      intro i _
      refine lt_of_le_of_lt (abs_conv_le a b i) ?_
      have lt : norm1 a * norm1 b < 2 ^ (normBits a + normBits b) := by
        rw [pow_add]
        exact Nat.mul_lt_mul'' (norm1_lt a) (norm1_lt b)
      rw [(by omega : N - 1 = normBits a + normBits b)]
      exact_mod_cast lt
    have p0 := pack_eq a N 0 a.size parDepth
    have p1 := pack_eq b N 0 b.size parDepth
    simp only [zero_add] at p0 p1
    rw [p0, p1]
    change ((unpack (eval a.extend N a.size * eval b.extend N b.size) N
      (a.size + b.size - 1) parDepth).toArray).extend l = _
    rw [eval_mul_eval a0 b0, unpack_eval (by omega) bound]
    by_cases lt : l < a.size + b.size - 1
    · rw [Array.extend_of_lt (by simpa using lt)]
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    · rw [Array.extend_of_le (by simpa using lt), conv_eq_zero (by omega)]

end Kron
