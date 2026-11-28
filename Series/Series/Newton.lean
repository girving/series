module

public import Mathlib.Algebra.Order.Floor.Div
public import Series.Analysis.Comp
public import Series.Analysis.Newton
public import Series.Analysis.Unique
public import Series.Series.Const
public import Series.Series.Mid

/-!
# Newton's method for power series

Newton's method for scalar equations `f x = 0` is

  `x ← x - f x / f' x`

Sometimes in numerical analysis we apply Newton's method after some exact arithmetic trickery, so
our machinery is passed the entire iterative step rather than approximate routines for `f` and `f'`
separately.

## Interval Newton

With interval scalars the plain Newton step is slack: it evaluates `f` on the whole enclosure of the
previous iterate, so the width of the new coefficients is first order in the width of the old ones,
and every doubling loses precision. We therefore split each doubling into two steps:

1. `step` *extends* an order `k` enclosure to a (slack) order `2k` enclosure, as before.
2. `tight` *tightens* an enclosure `x` at fixed order, given a point series `p` inside it. The
   intended implementation is the interval Newton step `p - (f p - y) / dslope f p x`, which
   evaluates `f` only at the point `p` and the slope on the enclosure `x` (see `newton_tight`).
   Its width is the roundoff in `f p - y` plus a second order term.

All we require of `tight` is that it preserves solutions: if `x` encloses a solution then so does
`tight p x`. It defaults to `fun _ x ↦ x`, which recovers plain Newton. Since `x` also encloses the
solution, we keep the intersection of `tight p x` and `x`. Exact scalars (`Mid.isExact`) skip the
tightening step, which could not improve them.

## Proofs inside the computation

Intersecting two enclosures needs a proof that they meet, and they meet because both enclose a
solution. So `solve` takes a proof that the iteration is valid for some equation (`IsValid`), and
carries the fact that each iterate encloses every solution (`Encloses`) through the recursion.
The field of the equation is hidden inside `IsValid`, since it is not computable.
`step` and `tight` may likewise need to know that their arguments enclose something (they might
take a series inverse, say), so a `Newton` declares what it needs as `good` and `good2`, and `solve`
supplies it.
-/

@[expose] public section

open Function (uncurry)
open Set
open scoped ContDiff Topology

variable {𝕜 : Type} [RCLike 𝕜]
variable {α : Type} [Zero α]

/-- Machinery for power series Newton iteration -/
structure Newton (α : Type) [Zero α] : Type where
  order : ℕ
  start : α
  /-- What `step` needs to know about its argument -/
  good : Series α → Prop := fun _ ↦ True
  /-- What `tight` needs to know about its arguments -/
  good2 : Series α → Series α → Prop := fun _ _ ↦ True
  /-- Extend an enclosure with order `⌈k/2⌉`, zero extended to order `k`, to order `k` -/
  step : (x : Series α) → good x → Series α
  /-- Tighten an enclosure `x` at fixed order, given a point series `p` inside it -/
  tight : (p x : Series α) → good2 p x → Series α := fun _ x _ ↦ x
  order_step : ∀ (f : Series α) (g : good f), f.order ≤ order → (step f g).order = f.order
  order_tight : ∀ (p x : Series α) (g : good2 p x), p.order = x.order →
    x.order ≤ order → (tight p x g).order = x.order := by intros; rfl

namespace Newton

variable [Approx α 𝕜] {j k : ℕ} {n : Newton α} {f : 𝕜 → 𝕜 → 𝕜} {y : 𝕜 → 𝕜} {c : 𝕜}
attribute [simp] Newton.order_step

/-- Validity of a Newton iteration -/
structure Valid (n : Newton α) (f : 𝕜 → 𝕜 → 𝕜) (y : 𝕜 → 𝕜) (c : 𝕜) : Prop where
  df : ContDiffAt 𝕜 (n.order + 1) (uncurry f) (0, c)
  dy : ContDiffAt 𝕜 (n.order - 1) y 0
  fc : f 0 c = y 0
  f0 : deriv (f 0) c ≠ 0
  start : approx n.start c
  good : ∀ {x : Series α} {x' : 𝕜 → 𝕜}, x' 0 = c → approx x x' → x.order ≠ 0 →
    x.order ≤ n.order → n.good x := by intros; trivial
  step : ∀ {x : Series α} {x' : 𝕜 → 𝕜} (g : n.good x), x' 0 = c → approx x x' → x.order ≠ 0 →
    x.order ≤ n.order → approx (n.step x g) (newton_step_fun f y x')
  good2 : ∀ {p x : Series α} {p' x' : 𝕜 → 𝕜}, approx p p' → p' 0 = c → approx x x' → x' 0 = c →
    p.order = x.order → x.order ≠ 0 → x.order ≤ n.order → n.good2 p x := by intros; trivial
  tight : ∀ {p x : Series α} {p' x' : 𝕜 → 𝕜} (g : n.good2 p x), approx p p' →
    p' 0 = c → approx x x' → x' 0 = c → p.order = x.order → x.order ≠ 0 → x.order ≤ n.order →
    ((fun z ↦ f z (x' z)) =ˢ[x.order] y) →
    approx (n.tight p x g) x'

/-- The exact iteration that `solve` approximates -/
noncomputable def exact_solve (f : 𝕜 → 𝕜 → 𝕜) (y : 𝕜 → 𝕜) (c : 𝕜) (k : ℕ) : 𝕜 → 𝕜 :=
  if k ≤ 1 then fun _ ↦ c else
  newton_step_fun f y (exact_solve f y c (k ⌈/⌉ 2))
  termination_by k
  decreasing_by simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_one_sub_one]; omega

/-- `exact_solve` finds a solution of `f x = 0` -/
lemma Valid.exact_solve_correct (v : Valid n f y c) (jk : j ≤ n.order) :
    let x := exact_solve f y c j
    x 0 = c ∧ ContDiffAt 𝕜 (n.order - 1) x 0 ∧ (fun z ↦ f z (x z)) =ˢ[j] y := by
  induction' j using Nat.strong_induction_on with j h
  rw [exact_solve]
  split_ifs with j1
  · refine ⟨by simp, contDiffAt_const, fun i ij ↦ ?_⟩
    have i0 : i = 0 := by omega
    refine ⟨?_, v.dy.of_le (by simp [i0]), by simp [i0, v.fc]⟩
    simp [i0]
    exact (v.df.of_le zero_le).comp (f := fun z ↦ (z, c)) _ (by fun_prop)
  · generalize hm : j ⌈/⌉ 2 = m
    have mj : m < j := by simp [Nat.ceilDiv_eq_add_pred_div] at hm; omega
    have mk : m < n.order := lt_of_lt_of_le (by norm_cast) jk
    have k1 : Sub.sub n.order 1 = n.order - 1 := rfl
    obtain ⟨x0, dx, fx⟩ := h m mj mk.le
    refine ⟨?_, ?_, ?_⟩
    · simp [newton_step_fun, x0, v.fc]
    · apply ContDiffAt.newton_step (m := n.order + 1)
      · simp [x0]
        exact v.df.of_le (by norm_cast)
      · simp [x0, v.f0]
      · exact dx.of_le (by rfl)
      · apply v.dy
      · norm_cast; apply add_le_add_left; simp
    · apply newton_step_quadratic (m := n.order + 1)
      · simp only [x0]
        exact v.df.of_le (by norm_cast)
      · simp [x0, v.f0]
      · exact dx.of_le (by apply tsub_le_tsub_right; norm_cast)
      · apply v.dy.of_le; apply tsub_le_tsub_right; norm_cast
      · exact fx
      · exact add_le_add_left (by norm_cast) _
      · simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_one_sub_one] at hm
        omega

/-- Every valid iteration has a solution to each order -/
lemma Valid.exists_solution (v : Valid n f y c) (jk : j ≤ n.order) :
    ∃ x : 𝕜 → 𝕜, x 0 = c ∧ (∀ i < j, ContDiffAt 𝕜 i x 0) ∧ (fun z ↦ f z (x z)) =ˢ[j] y := by
  obtain ⟨x0, dx, fx⟩ := v.exact_solve_correct jk
  exact ⟨_, x0, fun i ij ↦ dx.of_le (by norm_cast; omega), fx⟩

variable [Mid α] [Meet α]

/-- The iteration is valid for some equation over some field. The field is hidden inside the
`Prop`, so that it does not become an argument of the computation (`ℂ` is not computable). -/
inductive IsValid (n : Newton α) : Prop where
  | intro {𝕜 : Type} [RCLike 𝕜] [Approx α 𝕜] [ApproxZero α 𝕜] [ApproxZeroIff α 𝕜]
      [ApproxMid α 𝕜] [ApproxInter α 𝕜] {f : 𝕜 → 𝕜 → 𝕜} {y : 𝕜 → 𝕜} {c : 𝕜}
      (v : n.Valid f y c) : IsValid n

/-- `s` has order `k`, and encloses every order `k` solution of every equation `n` is valid for,
over every field. This is the invariant of `solve`. -/
def Encloses (n : Newton α) (k : ℕ) (s : Series α) : Prop :=
  s.order = k ∧ ∀ (𝕜 : Type) [RCLike 𝕜] [Approx α 𝕜] [ApproxZero α 𝕜] [ApproxZeroIff α 𝕜]
    [ApproxMid α 𝕜] [ApproxInter α 𝕜] (f : 𝕜 → 𝕜 → 𝕜) (y : 𝕜 → 𝕜) (c : 𝕜), n.Valid f y c →
    ∀ x : 𝕜 → 𝕜, x 0 = c → (∀ i < k, ContDiffAt 𝕜 i x 0) → ((fun z ↦ f z (x z)) =ˢ[k] y) →
    approx s x

section Encloses

variable [ApproxZero α 𝕜] [ApproxZeroIff α 𝕜] [ApproxMid α 𝕜] [ApproxInter α 𝕜] {u s t : Series α}

lemma Valid.isValid (v : Valid n f y c) : n.IsValid := ⟨v⟩

/-- The starting enclosure -/
lemma encloses_const (j1 : j ≤ 1) : n.Encloses j (.const n.start j) := by
  refine ⟨by simp, fun 𝕜 _ _ _ _ _ _ f y c v x x0 dx fx i lt ↦ ?_⟩
  simp only [Series.order_const] at lt
  have i0 : i = 0 := by omega
  have j0 : j ≠ 0 := by omega
  simp only [i0, CharP.cast_eq_zero, Series.extend_const, ne_eq, j0, not_false_eq_true, and_self,
    ↓reduceIte, series_coeff_zero']
  exact ⟨dx _ (by omega), x0 ▸ v.start⟩

/-- Enclosures have the order they claim -/
lemma Encloses.order_eq (e : n.Encloses j s) : s.order = j := e.1

/-- The zero extension of the previous enclosure approximates the truncation of a solution -/
lemma Encloses.approx_withOrder (e : n.Encloses (j ⌈/⌉ 2) u) (v : n.Valid f y c) (j1 : ¬j ≤ 1)
    {x : 𝕜 → 𝕜} (x0 : x 0 = c) (dx : ∀ i < j ⌈/⌉ 2, ContDiffAt 𝕜 i x 0)
    (fx : (fun z ↦ f z (x z)) =ˢ[j ⌈/⌉ 2] y) :
    approx (u.withOrder j) (seriesTrunc x (j ⌈/⌉ 2) 0) ∧ seriesTrunc x (j ⌈/⌉ 2) 0 0 = c := by
  have ij : j ⌈/⌉ 2 < j := by simp only [Nat.ceilDiv_eq_add_pred_div]; omega
  have i1 : 1 ≤ j ⌈/⌉ 2 := by simp only [Nat.ceilDiv_eq_add_pred_div]; omega
  have ux := Series.approx_withOrder_seriesTrunc (n := j) (e.2 𝕜 f y c v x x0 dx fx)
  rw [e.1, min_eq_left ij.le] at ux
  exact ⟨ux, by rw [seriesTrunc_const (by omega), x0]⟩

/-- The input of an extension step is `good` -/
lemma Encloses.good_withOrder (e : n.Encloses (j ⌈/⌉ 2) u) (h : n.IsValid) (j1 : ¬j ≤ 1)
    (jk : j ≤ n.order) : n.good (u.withOrder j) := by
  obtain @⟨𝕜, _, _, _, _, _, _, f, y, c, v⟩ := h
  have ij : j ⌈/⌉ 2 < j := by simp only [Nat.ceilDiv_eq_add_pred_div]; omega
  obtain ⟨x, x0, dx, fx⟩ := v.exists_solution (le_trans ij.le jk)
  obtain ⟨ux, xt0⟩ := e.approx_withOrder v j1 x0 dx fx
  exact v.good xt0 ux (by simp; omega) (by simp; omega)

/-- An extension step turns an enclosure of half the order into an enclosure -/
lemma Encloses.step (e : n.Encloses (j ⌈/⌉ 2) u) (j1 : ¬j ≤ 1) (jk : j ≤ n.order)
    (g : n.good (u.withOrder j)) : n.Encloses j (n.step (u.withOrder j) g) := by
  have so : (n.step (u.withOrder j) g).order = j := by rw [order_step] <;> simp [jk]
  refine ⟨so, fun 𝕜 _ _ _ _ _ _ f y c v x x0 dx fx ↦ ?_⟩
  generalize hi : j ⌈/⌉ 2 = i at e
  have hi' := hi
  simp only [Nat.ceilDiv_eq_add_pred_div] at hi'
  have ij : i < j := by omega
  have i1 : 1 ≤ i := by omega
  have io : i ≤ n.order := le_trans (by order) jk
  obtain ⟨ux, xt0⟩ := (hi ▸ e : n.Encloses (j ⌈/⌉ 2) u).approx_withOrder v j1 x0
    (fun _ lt ↦ dx _ (by omega)) (fx.mono (by omega))
  rw [hi] at ux xt0
  refine Series.congr_right (n := j) (v.step g xt0 ux (by simp; omega) (by simp; omega)) ?_ so.le
  refine solution_unique (x0 ▸ v.df) (x0 ▸ v.f0) dx ?_ fx ?_ ?_ ?_
  · intro a aj
    apply (xt0 ▸ v.df).newton_step (xt0 ▸ v.f0)
    · fun_prop
    · apply v.dy.of_le
      trans ↑j - 1
      · norm_cast; omega
      · apply tsub_le_tsub_right; norm_cast
    · simp only [WithTop_ENat.add_one_le_add_one]
      trans ↑j
      · simp [aj.le]
      · norm_cast
  · refine newton_step_quadratic (xt0 ▸ v.df) (xt0 ▸ v.f0) (k := i) (by fun_prop) ?_ ?_
      (by simp; norm_cast) (by omega)
    · apply v.dy.of_le; apply tsub_le_tsub_right; norm_cast
    · refine SeriesEq.trans (SeriesEq.comp_param_left ?_ ?_) (fx.mono (by omega))
      · exact fun a ai ↦ (xt0 ▸ v.df).of_le (by
          trans ↑n.order; trans ↑i; simp [ai.le]; norm_cast; simp)
      · exact SeriesEq.trunc fun a ai ↦ dx _ (by omega)
  · simp [newton_step_fun, xt0, v.fc, x0]
  · have k1 : Add.add n.order 1 = n.order + 1 := rfl
    norm_cast
    exact le_trans jk (by simp [add_assoc])

/-- An enclosure and the point series inside it are `good2` -/
lemma Encloses.good2 (e : n.Encloses j s) (h : n.IsValid) (j0 : j ≠ 0) (jk : j ≤ n.order) :
    n.good2 (s.mid n.start) s := by
  obtain @⟨𝕜, _, _, _, _, _, _, f, y, c, v⟩ := h
  have so := e.1
  obtain ⟨x, x0, dx, fx⟩ := v.exists_solution jk
  obtain ⟨p, ap, p0⟩ := Series.exists_approx_mid (x := s) v.start (by omega)
  exact v.good2 ap p0 (e.2 𝕜 f y c v x x0 dx fx) x0 (by simp) (by omega) (by omega)

/-- A tightening step turns an enclosure into an enclosure -/
lemma Encloses.tight (e : n.Encloses j s) (j0 : j ≠ 0) (jk : j ≤ n.order)
    (g : n.good2 (s.mid n.start) s) : n.Encloses j (n.tight (s.mid n.start) s g) := by
  have so := e.1
  refine ⟨by rw [order_tight] <;> simp [so, jk], fun 𝕜 _ _ _ _ _ _ f y c v x x0 dx fx ↦ ?_⟩
  obtain ⟨p, ap, p0⟩ := Series.exists_approx_mid (x := s) v.start (by omega)
  exact v.tight g ap p0 (e.2 𝕜 f y c v x x0 dx fx) x0 (by simp) (by omega) (by omega)
    (by rw [so]; exact fx)

/-- Two enclosures meet, since there is a solution for both to enclose -/
lemma Encloses.meets (et : n.Encloses j t) (es : n.Encloses j s) (h : n.IsValid)
    (jk : j ≤ n.order) : t.Meets s := by
  obtain @⟨𝕜, _, _, _, _, _, _, f, y, c, v⟩ := h
  obtain ⟨x, x0, dx, fx⟩ := v.exists_solution jk
  exact Series.meets_of_approx (et.2 𝕜 f y c v x x0 dx fx) (es.2 𝕜 f y c v x x0 dx fx)

/-- The intersection of two enclosures is an enclosure -/
lemma Encloses.inter (et : n.Encloses j t) (es : n.Encloses j s)
    (m : t.Meets s) : n.Encloses j (t.inter s m) :=
  ⟨by simp [et.1, es.1], fun 𝕜 _ _ _ _ _ _ f y c v x x0 dx fx ↦
    Series.approx_inter (et.2 𝕜 f y c v x x0 dx fx) (es.2 𝕜 f y c v x x0 dx fx)⟩

end Encloses

section Solve

lemma ceilDiv_two_le (j1 : ¬j ≤ 1) (jk : j ≤ k) : j ⌈/⌉ 2 ≤ k := by
  simp only [Nat.ceilDiv_eq_add_pred_div]; omega

/-- Solve an equation via power series Newton's method, together with the proof that the result
encloses every solution. The proof is what lets us intersect enclosures. -/
def solveAux (n : Newton α) (h : n.IsValid) (k : ℕ) (le : k ≤ n.order) :
    {s : Series α // n.Encloses k s} :=
  if k1 : k ≤ 1 then ⟨.const n.start k, encloses_const k1⟩ else
  let u := n.solveAux h (k ⌈/⌉ 2) (ceilDiv_two_le k1 le)
  have ex := u.2.step k1 le (u.2.good_withOrder h k1 le)
  let x := n.step (u.1.withOrder k) (u.2.good_withOrder h k1 le)
  if Mid.isExact α then ⟨x, ex⟩ else
  have k0 : k ≠ 0 := by omega
  have et := ex.tight k0 le (ex.good2 h k0 le)
  let t := n.tight (x.mid n.start) x (ex.good2 h k0 le)
  ⟨t.inter x (et.meets ex h le), et.inter ex _⟩
  termination_by k
  decreasing_by simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_one_sub_one]; omega

/-- Solve an equation via power series Newton's method. `h` says that the iteration is valid for
some equation, and is used only to show that the enclosures we intersect do meet. -/
def solve (n : Newton α) (h : n.IsValid) (k : ℕ) (le : k ≤ n.order) : Series α :=
  (n.solveAux h k le).1

/-- `solve` achieves the desired order -/
@[simp] lemma order_solve {h : n.IsValid} {le : k ≤ n.order} : (n.solve h k le).order = k :=
  (n.solveAux h k le).2.1

/-- Newton solves approximate any solution to the equation -/
lemma Valid.approx_exact [ApproxZero α 𝕜] [ApproxZeroIff α 𝕜] [ApproxMid α 𝕜] [ApproxInter α 𝕜]
    (v : n.Valid f y c) {h : n.IsValid} {jk : j ≤ n.order} {x : 𝕜 → 𝕜}
    (x0 : x 0 = c) (dx : ∀ i < j, ContDiffAt 𝕜 i x 0) (fx : (fun z ↦ f z (x z)) =ˢ[j] y) :
    approx (n.solve h j jk) x :=
  (n.solveAux h j jk).2.2 𝕜 f y c v x x0 dx fx

end Solve

omit [Mid α] [Meet α] in
/-- The intended `tight`: anything approximating the interval Newton step approximates solutions -/
lemma approx_of_newton_tight {t : Series α} {p' x' : 𝕜 → 𝕜}
    (df : ContDiffAt 𝕜 (k + 1 : ℕ) (uncurry f) (0, x' 0)) (f0 : deriv (f 0) (x' 0) ≠ 0)
    (p0 : p' 0 = x' 0) (dp : ContDiffAt 𝕜 (k - 1) p' 0) (dx : ContDiffAt 𝕜 (k - 1) x' 0)
    (dy : ContDiffAt 𝕜 (k - 1) y 0) (fx : (fun z ↦ f z (x' z)) =ˢ[k] y)
    (a : approx t (newton_tight_fun f y p' x')) (le : t.order ≤ k) : approx t x' :=
  Series.congr_right a (newton_tight df f0 p0 dp dx dy fx (by norm_cast)).symm le
