module

public import Series.Analysis.Trunc
public import Series.Series.Basic

/-!
# Point series inside series enclosures, and intersections of enclosures

Interval Newton steps evaluate the function at a point inside the current enclosure, and only the
slope on the whole enclosure (see `Series.Analysis.Newton`). For this we need a way to pick a thin
element out of an approximation: the midpoint of an interval, or the value itself for exact scalars.

Nothing is required of `mid x` (see `Mid` and `ApproxMid`) except that it approximates something:
the Newton step is conservative for any point, and merely tighter for a point close to the solution.
-/

@[expose] public section

open scoped ContDiff Topology

variable {α : Type} [Zero α] [Mid α]
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

namespace Series

/-- A point series inside `x`: the constant term is replaced by `s` (which we usually know exactly),
and each later coefficient by a thin element of itself -/
def mid (x : Series α) (s : α) : Series α :=
  if h : x.order = 0 then x else
  ⟨#[s] ++ (x.c.extract 1 x.c.size).map Mid.mid, x.order, by
    have le := x.le
    simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil, zero_add,
      Array.size_map, Array.size_extract, min_self]
    omega⟩

@[simp] lemma order_mid (x : Series α) (s : α) : (x.mid s).order = x.order := by
  unfold mid
  split_ifs <;> rfl

lemma extend_mid {x : Series α} {s : α} (o : x.order ≠ 0) (i : ℕ) :
    (x.mid s).extend i =
      if i = 0 then s else if h : i < x.c.size then Mid.mid x.c[i] else 0 := by
  rw [mid, dite_eq_right_of_eq_false (eq_false o)]
  simp only [extend_def, Array.extend_def]
  rcases i with _ | i
  · simp
  · simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil, zero_add,
      Array.size_map, Array.size_extract, min_self, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte]
    by_cases h : i + 1 < x.c.size
    · have h' : i + 1 < 1 + (x.c.size - 1) := by omega
      simp [h, h', Array.getElem_append_right, add_comm 1 i]
    · have h' : ¬i + 1 < 1 + (x.c.size - 1) := by omega
      simp [h, h']

/-- `x.mid s` approximates a function with constant term anything that `s` approximates -/
lemma exists_approx_mid [Approx α 𝕜] [ApproxZero α 𝕜] [ApproxMid α 𝕜] {x : Series α} {s : α}
    {c : 𝕜} (sc : approx s c) (o : x.order ≠ 0) :
    ∃ p : 𝕜 → 𝕜, approx (x.mid s) p ∧ p 0 = c := by
  choose v hv using (ApproxMid.approx_mid (α := α) (𝕜 := 𝕜))
  set a : ℕ → 𝕜 := fun i ↦ if i = 0 then c else if h : i < x.c.size then v x.c[i] else 0
  refine ⟨fun z ↦ ∑ i ∈ Finset.range x.order, a i * z ^ i, ?_, ?_⟩
  · intro i lt
    simp only [order_mid] at lt
    refine ⟨by fun_prop, ?_⟩
    simp only [series_coeff_sum_monomial, lt, ↓reduceIte, extend_mid o]
    by_cases i0 : i = 0
    · simpa only [i0, ↓reduceIte, a] using sc
    · by_cases h : i < x.c.size
      · simpa only [i0, ↓reduceIte, h, ↓reduceDIte, a] using hv _
      · simp only [i0, ↓reduceIte, h, ↓reduceDIte, a, approx_zero]
  · simp only
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, pow_zero, mul_one, a]
    · intro i _ i0
      simp only [zero_pow i0, mul_zero]
    · intro h
      simp only [Finset.mem_range, not_lt, nonpos_iff_eq_zero] at h
      exact (o h).elim

/-!
### Intersection of two enclosures of the same function
-/

variable [Meet α]

/-- Two series meet if their explicit coefficients do. A coefficient that either series leaves
implicit is exactly zero, so there is nothing to check. -/
def Meets (x y : Series α) : Prop :=
  ∀ i (hx : i < x.c.size) (hy : i < y.c.size), Meet.meets x.c[i] y.c[i]

/-- Coefficientwise intersection of two series that meet. A coefficient that either series leaves
implicit is exactly zero, so it stays implicit. -/
def inter (x y : Series α) (h : x.Meets y) : Series α :=
  ⟨Array.ofFn (n := min x.c.size y.c.size) fun i ↦
      Meet.inter x.c[i] y.c[i] (h i (by omega) (by omega)),
    min x.order y.order, by
    simp only [Array.size_ofFn]
    exact min_le_min x.le y.le⟩

omit [Mid α] in
@[simp] lemma order_inter (x y : Series α) (h : x.Meets y) :
    (x.inter y h).order = min x.order y.order := rfl

omit [Mid α] [CharZero 𝕜] in
/-- Enclosures of the same function meet -/
lemma meets_of_approx [Approx α 𝕜] [ApproxZero α 𝕜] [ApproxInter α 𝕜]
    {x y : Series α} {f : 𝕜 → 𝕜} (ax : approx x f) (ay : approx y f) : x.Meets y := by
  intro i hx hy
  obtain ⟨_, ax⟩ := ax i (lt_of_lt_of_le hx x.le)
  obtain ⟨_, ay⟩ := ay i (lt_of_lt_of_le hy y.le)
  simp only [extend_def, Array.extend_def, hx, hy, ↓reduceDIte] at ax ay
  exact ApproxInter.meets_of_approx ax ay

omit [Mid α] [CharZero 𝕜] in
/-- Series intersection is conservative -/
lemma approx_inter [Approx α 𝕜] [ApproxZero α 𝕜] [ApproxZeroIff α 𝕜] [ApproxInter α 𝕜]
    {x y : Series α} {f : 𝕜 → 𝕜} {h : x.Meets y} (ax : approx x f) (ay : approx y f) :
    approx (x.inter y h) f := by
  intro i lt
  simp only [order_inter, lt_min_iff] at lt
  obtain ⟨d, ax⟩ := ax i lt.1
  obtain ⟨_, ay⟩ := ay i lt.2
  refine ⟨d, ?_⟩
  simp only [extend_def, Array.extend_def, inter, Array.size_ofFn, lt_min_iff] at ax ay ⊢
  by_cases hx : i < x.c.size
  · by_cases hy : i < y.c.size
    · simpa only [hx, hy, and_self, ↓reduceDIte, Array.getElem_ofFn, Fin.getElem_fin] using
        ApproxInter.approx_inter _ (by simpa only [hx, ↓reduceDIte] using ax)
          (by simpa only [hy, ↓reduceDIte] using ay)
    · simp only [hy, ↓reduceDIte, approx_zero_iff] at ay
      simp only [hy, and_false, ↓reduceDIte, ay, approx_zero]
  · simp only [hx, ↓reduceDIte, approx_zero_iff] at ax
    simp only [hx, false_and, ↓reduceDIte, ax, approx_zero]

end Series
