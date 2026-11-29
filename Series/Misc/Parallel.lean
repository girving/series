module

public import Series.Misc.Array

/-!
# Parallel evaluation that is invisible to proofs

`Task.spawn f` starts `f ()` on another thread, and `Task.get` waits for it. Logically
`(Task.spawn f).get = f ()` by definition, so splitting work across tasks changes how fast we
compute, but nothing about what we compute.
-/

@[expose] public section

variable {α : Type}

/-- Below this many items, we do not bother to split work across tasks -/
def parGrain : ℕ := 256

/-- Compute `f ()` in a new task if `c`, else right here -/
@[inline] def par (c : Bool) (f : Unit → α) : Task α :=
  if c then Task.spawn f else .pure (f ())

@[simp] lemma par_get (c : Bool) (f : Unit → α) : (par c f).get = f () := by
  cases c <;> rfl

/-- `Array.ofFn` splits at any point -/
lemma Array.ofFn_add_split (f : ℕ → α) (lo : ℕ) {h n : ℕ} (hn : h ≤ n) :
    Array.ofFn (n := h) (fun i ↦ f (lo + i)) ++ Array.ofFn (n := n - h) (fun i ↦ f (lo + h + i)) =
      Array.ofFn (n := n) fun i ↦ f (lo + i) := by
  apply Array.ext
  · simp only [Array.size_append, Array.size_ofFn]
    omega
  · intro i h1 h2
    simp only [Array.getElem_append, Array.size_ofFn, Array.getElem_ofFn]
    split_ifs with lt
    · rfl
    · congr 1
      omega

/-- One task per chunk of `s` items of `f (lo + ·)`, for `n` items in all. Nothing waits here, so
every chunk is running before the first is collected. -/
def spawnChunks (f : ℕ → α) (lo n s : ℕ) : List (Task (Array α)) :=
  if n ≤ s ∨ s = 0 then [Task.spawn fun _ ↦ Array.ofFn (n := n) fun i ↦ f (lo + i)] else
  (Task.spawn fun _ ↦ Array.ofFn (n := s) fun i ↦ f (lo + i)) :: spawnChunks f (lo + s) (n - s) s
termination_by n
decreasing_by omega

lemma foldl_spawnChunks (f : ℕ → α) (lo n s : ℕ) (acc : Array α) :
    (spawnChunks f lo n s).foldl (fun a t ↦ a ++ t.get) acc =
      acc ++ Array.ofFn (n := n) fun i ↦ f (lo + i) := by
  induction' n using Nat.strong_induction_on with n ih generalizing lo acc
  rw [spawnChunks]
  split_ifs with h
  · rfl
  · simp only [not_or, not_le] at h
    have e : (Task.spawn fun _ ↦ Array.ofFn (n := s) fun i ↦ f (lo + i)).get =
        Array.ofFn (n := s) fun i ↦ f (lo + i) := rfl
    rw [List.foldl_cons, e, ih _ (by omega), Array.append_assoc,
      Array.ofFn_add_split f lo h.1.le]

/-- The most chunks we split an array computation into -/
def parChunks : ℕ := 64

/-- `Array.ofFn fun i : Fin n ↦ f (lo + i)`, computed in parallel chunks -/
def Array.parOfFn (f : ℕ → α) (lo n : ℕ) : Array α :=
  if n ≤ parGrain then Array.ofFn (n := n) fun i ↦ f (lo + i) else
  (spawnChunks f lo n (max parGrain (n / parChunks + 1))).foldl (fun a t ↦ a ++ t.get)
    (Array.emptyWithCapacity n)

lemma Array.parOfFn_eq (f : ℕ → α) (lo n : ℕ) :
    Array.parOfFn f lo n = Array.ofFn (n := n) fun i ↦ f (lo + i) := by
  rw [Array.parOfFn]
  split_ifs with h
  · rfl
  · rw [foldl_spawnChunks]
    simp only [Array.emptyWithCapacity_eq, Array.empty_append]

@[simp] lemma Array.size_parOfFn (f : ℕ → α) (lo n : ℕ) : (Array.parOfFn f lo n).size = n := by
  simp only [Array.parOfFn_eq, Array.size_ofFn]

lemma Array.extend_parOfFn [Zero α] (f : ℕ → α) (n i : ℕ) :
    (Array.parOfFn f 0 n).extend i = if i < n then f i else 0 := by
  simp only [Array.parOfFn_eq, Array.extend_ofFn, zero_add]
  split_ifs <;> rfl
