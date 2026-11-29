# series

Truncated power series arithmetic in Lean 4, proved conservative against Mathlib analysis, on top of
[interval](https://github.com/girving/interval). README.md has the overview.

## Building

- Build with `stamp build` (all of `Series`) or `stamp build +Series.Series.Newton` (one module and
  its imports). Do not install elan or run `lake` directly.
- Mathlib comes prebuilt from stamp's store, so the pins must match a stored bundle: Lean
  `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Change them only as a change of
  their own.
- `stamp deps fetch` prints where each dependency's source tree lives; grep Mathlib there.
- Do not pipe `stamp build` into a command that exits early (`head`, `awk '{exit}'`): the build
  hangs. Write the output to a file and filter that.
- Every file is a Lean module: `module`, `public import`, then `@[expose] public section` after the
  module docstring. stamp refuses non-module files.

## Layout

- `Series/Analysis`: exact mathematics about `series_coeff`, `=ˢ[n]` (series equality to order
  `n`), smoothness, uniqueness of implicit solutions, and Newton steps. No computation.
- `Series/Series`: the computable `Series α` type and its operations (`Mul` is Karatsuba, `Newton`
  is the generic solver, `Inverse` and `Sqrt` are built on it), each with an `approx` lemma.
- A `Newton` has two steps: `step` extends an enclosure to twice the order, and `tight` tightens it
  at fixed order by an interval Newton step from a point series (`Series.mid`). `Newton.Valid.tight`
  asks only that `tight` preserves solutions; `Newton.approx_of_newton_tight` proves that for
  anything that approximates `newton_tight_fun`. A solver without a `tight` gets the identity, and
  its `Valid.tight` is `by intros; assumption`. `solve` keeps the intersection of `tight p x` and
  `x`, and skips the tightening for exact scalars (`Mid.isExact`).
- Intersection takes a proof that its arguments meet (`Meet.inter`, `Series.inter`); there is no
  fallback value for disjoint enclosures. So the computation carries proofs: `Newton.solve` takes
  `IsValid` and threads the invariant `Encloses` through its recursion, `Series.inv` takes `HasInv`,
  `Series.sqrt` takes `Monic`, and a `Newton` states what its `step` and `tight` need of their
  arguments as `good` and `good2`.
- Noncomputable instances must not reach compiled code. The compiler erases proofs and relations,
  but not instance structures, and `ℂ`'s field is noncomputable. Two consequences:
  - `Newton.solve` and `Series.inv` are generic over the field, so `IsValid` and `HasInv` are
    inductive `Prop`s that hide the field and its instances. Do not give a computable definition
    an `[RCLike 𝕜]` argument.
  - `[ApproxSeries α ℂ]` is fine as an argument (`Series.sqrt` takes one), because every scalar has
    a closed instance over `ℂ`. The generic `ApproxSeries ℚ 𝕜` and `ApproxSeries Dyadic 𝕜` take the
    field as an argument, so `Rat.lean` and `Dyadic.lean` also declare closed, high priority
    instances over `ℂ`. A new exact scalar, or a new field, needs the same.
- Multiplication is a field of `SeriesScalar` (`seriesMul`, in `Series/Series/Scalar.lean`) that
  defaults to Karatsuba. `Interval` overrides it with `Series.imul` (`IntervalMul.lean`), because
  Karatsuba on intervals is slack. Each coefficient becomes an integer ball (midpoint and radius in
  units of a common power of two, read straight off the float fields), the midpoints and the radius
  bound are multiplied exactly by `Kron.mul` (`Series/Misc/Kronecker.lean`: pack into one big
  integer, multiply once, unpack), and each result is rounded outwards once. The integers are
  temporaries of bounded size, so this is still an `Interval` computation. Inside `Mul.lean`, `*`
  is Karatsuba through a local instance.
- `Series/Misc/Parallel.lean` has `par` and `Array.parOfFn`. `Task.spawn` is definitionally
  transparent, so parallel code needs no extra proof. Spawn all the tasks before collecting any: a
  task that waits on another holds a worker thread, and nested waiting scales badly.
- The scale and precision heuristics in `IntervalMul.lean` (`ballScale`, `ballPrec`) affect only
  tightness and speed. They must look only at the coefficients below the order of the product.
- Performance notes for `imul`: almost all the time of a Newton solve is spent there, at a roughly
  constant cost per coefficient. Avoid `ℤ` arithmetic on values near `2 ^ 63` in per-coefficient
  code (biased exponents): integers outside 32 bits are heap allocated. `Floating.exp` exists for
  this reason.
- `Series/Misc`: small extensions of core and Mathlib (`Array`, `Subarray`, `Polynomial`, `ENat`).

## Conventions

- `approx x x'` (from interval's `Approx`) says the computed `x` conservatively approximates the
  exact `x'`. A `Series α` approximates a function `𝕜 → 𝕜` when each coefficient below `order`
  approximates the matching `series_coeff` at `0`, and the function is smooth enough there.
- Series operations are generic over the scalar (`SeriesScalar α`, `ApproxSeries α 𝕜`): intervals,
  `ℕ`, `ℚ`, dyadic rationals. Keep new operations free of division where the monic case allows it.
- Before adding a lemma about derivatives, arrays or polynomials, search Mathlib: several lemmas
  that used to live here have been upstreamed.
- Follow the existing style: 100 columns, `fun x ↦`, `simp only [...]` in library proofs.
