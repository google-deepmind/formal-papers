module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Matrix Column Reduction and the Persistent Homology Pairing Formula

This module implements the standard left-to-right column reduction algorithm for finite square
matrices $D \in M_N(K)$ over a field $K$ and proves the Persistent Homology Pairing Formula for
strictly upper-triangular boundary matrices satisfying $D^2 = 0$.

For any vector $v : \mathrm{Fin}\,N \to K$, `AlgebraicTopology.lowPivot? v` returns the largest
index $i \in \mathrm{Fin}\,N$ with $v_i \neq 0$ (`none` when $v = 0$), and
`AlgebraicTopology.prefixSpan N K p` is the prefix coordinate subspace
$\{v \mid \forall i,\, p \le i \implies v_i = 0\}$ of dimension $\min(p, N)$. Left-to-right
column reduction (`AlgebraicTopology.reduceColFuel`, `AlgebraicTopology.reduceCol`,
`AlgebraicTopology.reduceStep`, `AlgebraicTopology.reducePrefix`, and
`AlgebraicTopology.reduceMatrix`) reduces each column $j$ iteratively from left to right using
explicit structural fuel, yielding $R := \mathrm{reduceMatrix}\,D$ whose nonzero columns have
pairwise distinct low pivots, span the same prefix column subspaces as $D$, and determine
$\mathrm{rank}\,D$ and $\dim(\mathrm{im}\,D_{< q} \cap K^p)$.

When $D$ is strictly upper-triangular ($D_{ij} \neq 0 \implies i < j$) and $D^2 = 0$, every
pivot index $i = \mathrm{low}(R_{\bullet, j})$ satisfies $i < j$ and $R_{\bullet, i} = 0$, the
prefix cycle dimension $\dim(\ker D \cap K^p)$ counts zero columns $i < p$, and for $p \le q$ the
persistent Betti dimension $\dim(\ker D \cap K^p) - \dim(\mathrm{im}\,D_{< q} \cap K^p)$ equals
the count of unpaired zero columns $i < p$ plus the count of pivot pairs $(i, j)$ with $i < p$ and
$q \le j$. A concrete $3 \times 3$ boundary matrix over $\mathbb{Z}/2\mathbb{Z}$ witnesses
nontrivial column cancellation and rank $1$.

## Main declarations

- `AlgebraicTopology.lowPivot?`: greatest nonzero coordinate index of $v : \mathrm{Fin}\,N \to K$,
  with characterization, scaling, and pivot-cancellation lemmas.
- `AlgebraicTopology.prefixSpan`, `AlgebraicTopology.finrank_prefixSpan`: prefix coordinate
  subspace of dimension $\min(p, N)$.
- `AlgebraicTopology.reduceColFuel`, `AlgebraicTopology.reduceCol`,
  `AlgebraicTopology.reduceStep`, `AlgebraicTopology.reducePrefix`,
  `AlgebraicTopology.reduceMatrix`: structurally fueled left-to-right column reduction.
- `AlgebraicTopology.reduceMatrix_pivots_injective`,
  `AlgebraicTopology.span_reduceMatrix_prefix_eq`,
  `AlgebraicTopology.linearIndependent_reduceMatrix_nonzero`,
  `AlgebraicTopology.finrank_span_cols_prefix_inter`: core reduction invariants.
- `AlgebraicTopology.lowPivot?_col_lt`,
  `AlgebraicTopology.col_eq_zero_of_lowPivot?_eq_some`,
  `AlgebraicTopology.card_nonzero_cols_eq_rank`,
  `AlgebraicTopology.finrank_ker_inter_prefix`,
  `AlgebraicTopology.pairing_formula_prefix`: Persistent Homology Pairing Theorem.
- `AlgebraicTopology.exampleBoundaryMatrix`: concrete $3 \times 3$ boundary matrix over `ZMod 2`
  witnessing $D^2 = 0$, nontrivial reduction, low pivots, and `D.rank = 1`.

## References

* Primoz Skraba, Katharine Turner, *Notes on an Elementary Proof for the Stability of
  Persistence Diagrams*, arXiv:2103.10723 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Low pivots of finite vectors -/

section LowPivot

/-- Greatest index `i : Fin N` at which `v i ≠ 0`, or `none` if `v = 0`. -/
noncomputable def lowPivot? {N : ℕ} {K : Type*} [Zero K] (v : Fin N → K) : Option (Fin N) := by
  classical
  exact if h : (Finset.univ.filter fun i : Fin N ↦ v i ≠ 0).Nonempty then
    some ((Finset.univ.filter fun i : Fin N ↦ v i ≠ 0).max' h)
  else none

/-- Definitional presentation of `lowPivot?` using a decidable equality on `K`. -/
lemma lowPivot?_def {N : ℕ} {K : Type*} [Zero K] [DecidableEq K] (v : Fin N → K) :
    lowPivot? v =
      if h : (Finset.univ.filter fun i : Fin N ↦ v i ≠ 0).Nonempty then
        some ((Finset.univ.filter fun i : Fin N ↦ v i ≠ 0).max' h)
      else none := by
  rw [lowPivot?]
  convert rfl

/-- `lowPivot? v = none` if and only if `v = 0`. -/
@[simp, grind =]
lemma lowPivot?_eq_none_iff {N : ℕ} {K : Type*} [Zero K] (v : Fin N → K) :
    lowPivot? v = none ↔ v = 0 := by
  classical
  rw [lowPivot?]
  split_ifs with h
  · simp only [false_iff]
    intro hv
    obtain ⟨i, hi⟩ := h
    simp [hv] at hi
  · refine ⟨fun _ ↦ funext fun i ↦ ?_, fun _ ↦ rfl⟩
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- The low pivot of the zero vector is `none`. -/
@[simp]
lemma lowPivot?_zero {N : ℕ} {K : Type*} [Zero K] :
    lowPivot? (0 : Fin N → K) = none :=
  (lowPivot?_eq_none_iff (0 : Fin N → K)).mpr rfl

/-- `lowPivot? v = some i` if and only if `v i ≠ 0` and `v k = 0` for all `k > i`. -/
lemma lowPivot?_eq_some_iff {N : ℕ} {K : Type*} [Zero K] (v : Fin N → K) (i : Fin N) :
    lowPivot? v = some i ↔ v i ≠ 0 ∧ ∀ k : Fin N, i < k → v k = 0 := by
  classical
  rw [lowPivot?]
  constructor
  · intro h
    split_ifs at h with hs
    obtain ⟨rfl⟩ := Option.some.inj h
    refine ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hs)).2, fun k hk ↦ ?_⟩
    by_contra hvk
    have hk_mem : k ∈ Finset.univ.filter fun j : Fin N ↦ v j ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk⟩
    exact (not_lt_of_ge (Finset.le_max' _ k hk_mem)) hk
  · rintro ⟨hvi, hgt⟩
    have hs : (Finset.univ.filter fun j : Fin N ↦ v j ≠ 0).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
    split_ifs
    congr 1
    rw [Finset.max'_eq_iff]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩, fun k hk ↦ ?_⟩
    by_contra hlt
    exact (Finset.mem_filter.mp hk).2 (hgt k (lt_of_not_ge hlt))

/-- If `lowPivot? v = some i`, then `v i ≠ 0`. -/
lemma apply_of_lowPivot?_eq_some {N : ℕ} {K : Type*} [Zero K] {v : Fin N → K} {i : Fin N}
    (h : lowPivot? v = some i) : v i ≠ 0 :=
  ((lowPivot?_eq_some_iff v i).mp h).1

/-- If `lowPivot? v = some i` and `i < k`, then `v k = 0`. -/
lemma apply_eq_zero_of_lowPivot?_lt {N : ℕ} {K : Type*} [Zero K] {v : Fin N → K} {i k : Fin N}
    (h : lowPivot? v = some i) (hik : i < k) : v k = 0 :=
  ((lowPivot?_eq_some_iff v i).mp h).2 k hik

/-- If `v ≠ 0`, then `v` has a low pivot `some i`. -/
lemma exists_lowPivot?_eq_some_of_ne_zero {N : ℕ} {K : Type*} [Zero K] {v : Fin N → K}
    (hv : v ≠ 0) : ∃ i : Fin N, lowPivot? v = some i := by
  cases h : lowPivot? v with
  | none => exact False.elim (hv ((lowPivot?_eq_none_iff v).mp h))
  | some i => exact ⟨i, rfl⟩

/-- Scaling a vector by a nonzero scalar preserves `lowPivot?`. -/
lemma lowPivot?_smul {N : ℕ} {K : Type*} [MulZeroClass K] [NoZeroDivisors K]
    {c : K} (hc : c ≠ 0) (v : Fin N → K) :
    lowPivot? (c • v) = lowPivot? v := by
  classical
  have hfilt :
      (Finset.univ.filter fun i : Fin N ↦ (c • v) i ≠ 0) =
        Finset.univ.filter fun i : Fin N ↦ v i ≠ 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul,
      ne_eq, mul_eq_zero, hc, false_or]
  rw [lowPivot?, lowPivot?]
  simp only [hfilt]

/-- Subtracting `(u i / v i) • v` cancels pivot `i`, strictly lowering any remaining low pivot. -/
lemma lowPivot?_sub_cancel_lt {N : ℕ} {K : Type*} [DivisionRing K]
    {u v : Fin N → K} {i j' : Fin N}
    (hu : lowPivot? u = some i) (hv : lowPivot? v = some i)
    (hj' : lowPivot? (u - (u i / v i) • v) = some j') : j' < i := by
  have hzero : ∀ k : Fin N, i ≤ k → (u - (u i / v i) • v) k = 0 := by
    intro k hk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [div_mul_cancel₀ _ (apply_of_lowPivot?_eq_some hv), sub_self]
    · rw [apply_eq_zero_of_lowPivot?_lt hu hlt, apply_eq_zero_of_lowPivot?_lt hv hlt,
        mul_zero, sub_zero]
  by_contra hle
  exact apply_of_lowPivot?_eq_some hj' (hzero j' (le_of_not_gt hle))

/-- Any family of nonzero vectors with pairwise distinct low pivots is linearly independent. -/
lemma linearIndependent_of_lowPivot?_injective {N : ℕ} {K : Type*} [DivisionRing K]
    {α : Type*} {w : α → (Fin N → K)} {p : α → Fin N}
    (hp : ∀ a, lowPivot? (w a) = some (p a)) (hinj : Function.Injective p) :
    LinearIndependent K w := by
  classical
  rw [linearIndependent_iff']
  intro s c hc a ha
  by_contra hca
  let s' : Finset α := s.filter fun x ↦ c x ≠ 0
  have hs' : s'.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hca⟩⟩
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := Finset.exists_max_image s' p hs'
  have hc0 : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
  have hsum : (∑ x ∈ s, c x • w x) (p a₀) = 0 := by rw [hc]; rfl
  rw [Finset.sum_apply, Finset.sum_eq_single a₀] at hsum
  · simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hsum
    rcases hsum with h0 | hw0
    · exact hc0 h0
    · exact apply_of_lowPivot?_eq_some (hp a₀) hw0
  · intro x hx hne
    by_cases hcx : c x = 0
    · simp [hcx]
    · have hx_mem : x ∈ s' := Finset.mem_filter.mpr ⟨hx, hcx⟩
      have hle : p x ≤ p a₀ := ha₀_max x hx_mem
      have hne_p : p x ≠ p a₀ := fun h ↦ hne (hinj h)
      have hlt : p x < p a₀ := lt_of_le_of_ne hle hne_p
      simp [apply_eq_zero_of_lowPivot?_lt (hp x) hlt]
  · intro ha₀_not
    exact False.elim (ha₀_not (Finset.mem_filter.mp ha₀_mem).1)

end LowPivot

/-! ### Prefix coordinate subspaces -/

section PrefixSpan

/-- Prefix coordinate submodule `{v : Fin N → K | ∀ i : Fin N, p ≤ i.1 → v i = 0}`. -/
def prefixSpan (N : ℕ) (K : Type*) [Semiring K] (p : ℕ) : Submodule K (Fin N → K) where
  carrier := {v | ∀ i : Fin N, p ≤ i.val → v i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha i hi := by simp [ha i hi]

/-- Membership characterization for `prefixSpan N K p`. -/
lemma mem_prefixSpan_iff {N : ℕ} {K : Type*} [Semiring K] {p : ℕ} {v : Fin N → K} :
    v ∈ prefixSpan N K p ↔ ∀ i : Fin N, p ≤ i.val → v i = 0 :=
  Iff.rfl

/-- `prefixSpan N K p` is monotone in `p`. -/
lemma prefixSpan_mono {N : ℕ} {K : Type*} [Semiring K] {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    prefixSpan N K p₁ ≤ prefixSpan N K p₂ :=
  fun _ hv i hi ↦ hv i (hp.trans hi)

/-- `prefixSpan N K 0 = ⊥`. -/
@[simp]
lemma prefixSpan_zero (N : ℕ) (K : Type*) [Semiring K] : prefixSpan N K 0 = ⊥ := by
  ext v
  simp only [mem_prefixSpan_iff, Nat.zero_le, forall_const, Submodule.mem_bot]
  exact ⟨fun hv ↦ funext hv, fun hv i ↦ by simp [hv]⟩

/-- When `N ≤ p`, `prefixSpan N K p = ⊤`. -/
lemma prefixSpan_eq_top_of_le {N : ℕ} {K : Type*} [Semiring K] {p : ℕ} (hp : N ≤ p) :
    prefixSpan N K p = ⊤ := by
  ext v
  simp only [mem_prefixSpan_iff, Submodule.mem_top, iff_true]
  intro i hi
  omega

/-- A vector lies in `prefixSpan N K p` if and only if any low pivot has index `< p`. -/
lemma mem_prefixSpan_iff_lowPivot?_lt {N : ℕ} {K : Type*} [Semiring K] {p : ℕ}
    {v : Fin N → K} :
    v ∈ prefixSpan N K p ↔ ∀ i : Fin N, lowPivot? v = some i → i.val < p := by
  constructor
  · intro hv i hi
    by_contra hle
    exact apply_of_lowPivot?_eq_some hi (hv i (le_of_not_gt hle))
  · intro h k hk
    by_contra hvk
    obtain ⟨i, hi⟩ := exists_lowPivot?_eq_some_of_ne_zero (fun hv0 ↦ hvk (congrFun hv0 k))
    have hip : i.val < p := h i hi
    have hki : k ≤ i := by
      by_contra hlt
      exact hvk (apply_eq_zero_of_lowPivot?_lt hi (lt_of_not_ge hlt))
    exact (not_lt_of_ge (hk.trans hki)) hip

/-- `prefixSpan N K p` is spanned by the standard basis vectors `Pi.single i 1` with `i < p`. -/
lemma prefixSpan_eq_span_single (N : ℕ) (K : Type*) [Semiring K] (p : ℕ) :
    prefixSpan N K p =
      Submodule.span K (Set.range fun i : {i : Fin N // i.val < p} ↦ Pi.single i.val (1 : K)) := by
  classical
  apply le_antisymm
  · intro v hv
    have hdecomp :
        v = ∑ i : {i : Fin N // i.val < p}, v i.val • Pi.single i.val (1 : K) := by
      ext k
      rw [Finset.sum_apply]
      by_cases hk : k.val < p
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · rintro ⟨j, hj⟩ _ hne
          have hjk : j ≠ k := fun h ↦ hne (Subtype.ext h)
          simp [Pi.single_eq_of_ne' hjk]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      · rw [hv k (le_of_not_gt hk)]
        symm
        refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
        have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
        simp [Pi.single_eq_of_ne hjk]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, hip⟩, rfl⟩ k hk
    have hik : k ≠ i := fun h ↦ (not_lt_of_ge hk) (h ▸ hip)
    exact Pi.single_eq_of_ne hik _

private def finMinEquiv (p N : ℕ) : Fin (min p N) ≃ {i : Fin N // i.val < p} where
  toFun k := ⟨⟨k.val, lt_of_lt_of_le k.isLt (min_le_right _ _)⟩,
    lt_of_lt_of_le k.isLt (min_le_left _ _)⟩
  invFun i := ⟨i.val.val, lt_min i.property i.val.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a division ring `K`, `Module.finrank K (prefixSpan N K p) = min p N`. -/
theorem finrank_prefixSpan (N : ℕ) (K : Type*) [DivisionRing K] (p : ℕ) :
    Module.finrank K (prefixSpan N K p) = min p N := by
  classical
  rw [prefixSpan_eq_span_single]
  have hli :
      LinearIndependent K
        (fun i : {i : Fin N // i.val < p} ↦ (Pi.single i.val (1 : K) : Fin N → K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrFun hc i.val
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hne
      have hji : j.val ≠ i.val := fun h' ↦ hne (Subtype.ext h')
      simp [Pi.single_eq_of_ne' hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [finrank_span_eq_card hli, Fintype.card_congr (finMinEquiv p N).symm, Fintype.card_fin]

end PrefixSpan

/-! ### Left-to-right column reduction with structural fuel -/

section ColumnReduction

/-- Structurally fueled inner loop reducing vector `v` against columns `k < j` of `R`. -/
noncomputable def reduceColFuel {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) : (Fin N → K) → ℕ → Fin N → K
  | v, 0 => v
  | v, fuel + 1 =>
      let _ := Classical.propDecidable
      match lowPivot? v with
      | none => v
      | some i =>
          if h : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some i then
            let k := Classical.choose h
            reduceColFuel R j (v - (v i / R i k) • R.col k) fuel
          else
            v

/-- Unfolding of `reduceColFuel` at `0` fuel. -/
@[simp, grind =]
lemma reduceColFuel_zero {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) (v : Fin N → K) :
    reduceColFuel R j v 0 = v := rfl

/-- Unfolding of `reduceColFuel` at `fuel + 1`. -/
lemma reduceColFuel_succ {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) (v : Fin N → K) (fuel : ℕ) :
    reduceColFuel R j v (fuel + 1) =
      let _ := Classical.propDecidable
      match lowPivot? v with
      | none => v
      | some i =>
          if h : ∃ k : Fin N, k < j ∧ lowPivot? (R.col k) = some i then
            reduceColFuel R j (v - (v i / R i (Classical.choose h)) • R.col (Classical.choose h))
              fuel
          else v := rfl

/-- Column `j` reduced against earlier columns `< j` of `R` using `N` steps of fuel. -/
noncomputable def reduceCol {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) : Fin N → K :=
  reduceColFuel R j (R.col j) N

/-- Definitional unfolding of `reduceCol`. -/
lemma reduceCol_def {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    reduceCol R j = reduceColFuel R j (R.col j) N := rfl

/-- Single matrix reduction step replacing column `j` of `R` by `reduceCol R j`. -/
noncomputable def reduceStep {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i k ↦ if k = j then reduceCol R j i else R i k

/-- Entry formula for `reduceStep`. -/
@[simp, grind =]
lemma reduceStep_apply {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j i k : Fin N) :
    reduceStep R j i k = if k = j then reduceCol R j i else R i k := rfl

/-- Column `j` of `reduceStep R j` equals `reduceCol R j`. -/
@[simp, grind =]
lemma col_reduceStep_self {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    (reduceStep R j).col j = reduceCol R j := by
  ext i
  simp [Matrix.col_apply]

/-- Columns `k ≠ j` are unchanged by `reduceStep R j`. -/
@[simp]
lemma col_reduceStep_of_ne {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) {j k : Fin N} (hk : k ≠ j) :
    (reduceStep R j).col k = R.col k := by
  ext i
  simp [Matrix.col_apply, hk]

/-- Prefix left-to-right column reduction over the first `q` columns of `D`. -/
noncomputable def reducePrefix {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) : ℕ → Matrix (Fin N) (Fin N) K
  | 0 => D
  | q + 1 => if h : q < N then reduceStep (reducePrefix D q) ⟨q, h⟩ else reducePrefix D q

/-- Unfolding of `reducePrefix` at `0`. -/
@[simp, grind =]
lemma reducePrefix_zero {N : ℕ} {K : Type*} [Field K] (D : Matrix (Fin N) (Fin N) K) :
    reducePrefix D 0 = D := rfl

/-- Unfolding of `reducePrefix` at `q + 1` when `q < N`. -/
lemma reducePrefix_succ_of_lt {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {q : ℕ} (hq : q < N) :
    reducePrefix D (q + 1) = reduceStep (reducePrefix D q) ⟨q, hq⟩ := by
  rw [reducePrefix, dite_eq_left hq]

/-- Unfolding of `reducePrefix` at `q + 1` when `N ≤ q`. -/
lemma reducePrefix_succ_of_le {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {q : ℕ} (hq : N ≤ q) :
    reducePrefix D (q + 1) = reducePrefix D q := by
  rw [reducePrefix, dite_eq_right (not_lt_of_ge hq)]

/-- Full left-to-right column reduction of `D : Matrix (Fin N) (Fin N) K`. -/
noncomputable def reduceMatrix {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K :=
  reducePrefix D N

/-- Definitional unfolding of `reduceMatrix`. -/
lemma reduceMatrix_def {N : ℕ} {K : Type*} [Field K] (D : Matrix (Fin N) (Fin N) K) :
    reduceMatrix D = reducePrefix D N := rfl

end ColumnReduction

/-! ### Core invariants of left-to-right column reduction -/

section CoreInvariants

private lemma reduceColFuel_sub_mem_span {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    ∀ (fuel : ℕ) (v : Fin N → K),
      reduceColFuel R j v fuel - v ∈
        Submodule.span K (Set.range fun k : {k : Fin N // k < j} ↦ R.col k.val)
  | 0, v => by simp
  | fuel + 1, v => by
      classical
      rw [reduceColFuel_succ]
      cases hv : lowPivot? v with
      | none => simp
      | some i =>
          dsimp only
          split_ifs with h
          · obtain ⟨hk_lt, _⟩ := Classical.choose_spec h
            let k : Fin N := Classical.choose h
            let c : K := v i / R i k
            have ih := reduceColFuel_sub_mem_span R j fuel (v - c • R.col k)
            have hdiff :
                reduceColFuel R j (v - c • R.col k) fuel - v =
                  (reduceColFuel R j (v - c • R.col k) fuel - (v - c • R.col k)) -
                    c • R.col k := by
              abel
            rw [hdiff]
            exact Submodule.sub_mem _ ih
              (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk_lt⟩, rfl⟩))
          · simp

private lemma lowPivot?_reduceColFuel_notMem {N : ℕ} {K : Type*} [Field K]
    (R : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    ∀ (fuel : ℕ) (v : Fin N → K),
      (∀ i : Fin N, lowPivot? v = some i → i.val < fuel) →
      ∀ i : Fin N, lowPivot? (reduceColFuel R j v fuel) = some i →
        ∀ k : Fin N, k < j → lowPivot? (R.col k) ≠ some i
  | 0, v, hbound, i, hi => False.elim (Nat.not_lt_zero _ (hbound i hi))
  | fuel + 1, v, hbound, i, hi => by
      classical
      rw [reduceColFuel_succ] at hi
      cases hv : lowPivot? v with
      | none =>
          rw [hv] at hi
          dsimp only at hi
          rw [hv] at hi
          cases hi
      | some i₀ =>
          rw [hv] at hi
          dsimp only at hi
          split_ifs at hi with hex
          · let k₀ : Fin N := Classical.choose hex
            obtain ⟨_, hk₀_piv⟩ := Classical.choose_spec hex
            change lowPivot? (reduceColFuel R j (v - (v i₀ / R.col k₀ i₀) • R.col k₀) fuel) =
                some i at hi
            refine lowPivot?_reduceColFuel_notMem R j fuel _ ?_ i hi
            intro i' hi'
            have hlt : i' < i₀ := lowPivot?_sub_cancel_lt hv hk₀_piv hi'
            have hi₀_lt : i₀.val < fuel + 1 := hbound i₀ hv
            omega
          · rw [hv] at hi
            obtain ⟨rfl⟩ := Option.some.inj hi
            intro k hkj hk_piv
            exact hex ⟨k, hkj, hk_piv⟩

private lemma col_reducePrefix_of_le {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    ∀ (m : ℕ) {j : Fin N}, m ≤ j.val → (reducePrefix D m).col j = D.col j
  | 0, _, _ => rfl
  | m + 1, j, hmj => by
      have hm : m < N := lt_of_le_of_lt (Nat.le_of_succ_le hmj) j.isLt
      rw [reducePrefix_succ_of_lt D hm]
      have hne : j ≠ ⟨m, hm⟩ := fun h ↦ by
        have : j.val = m := congrArg Fin.val h
        omega
      rw [col_reduceStep_of_ne _ hne]
      exact col_reducePrefix_of_le D m (Nat.le_of_succ_le hmj)

private lemma col_reducePrefix_stabilize {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (m : ℕ) :
    ∀ (q : ℕ), m ≤ q → ∀ {j : Fin N}, j.val < m →
      (reducePrefix D q).col j = (reducePrefix D m).col j
  | 0, hmq, j, hjm => by
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmq
      omega
  | q + 1, hmq, j, hjm => by
      rcases eq_or_lt_of_le hmq with rfl | hlt
      · rfl
      · have hmq' : m ≤ q := Nat.le_of_lt_succ hlt
        by_cases hq : q < N
        · rw [reducePrefix_succ_of_lt D hq]
          have hne : j ≠ ⟨q, hq⟩ := fun h ↦ by
            have : j.val = q := congrArg Fin.val h
            omega
          rw [col_reduceStep_of_ne _ hne]
          exact col_reducePrefix_stabilize D m q hmq' hjm
        · rw [reducePrefix_succ_of_le D (le_of_not_gt hq)]
          exact col_reducePrefix_stabilize D m q hmq' hjm

private lemma span_reduceStep_prefix_eq {N : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin N) (Fin N) K) (j₀ : Fin N) (q : ℕ) :
    Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ (reduceStep M j₀).col j.val) =
      Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ M.col j.val) := by
  by_cases hq : q ≤ j₀.val
  · congr 1
    ext v
    simp only [Set.mem_range, Subtype.exists]
    constructor <;> rintro ⟨j, hj, rfl⟩
    · have hne : j ≠ j₀ := fun h ↦ by omega
      exact ⟨j, hj, (col_reduceStep_of_ne M hne).symm⟩
    · have hne : j ≠ j₀ := fun h ↦ by omega
      exact ⟨j, hj, col_reduceStep_of_ne M hne⟩
  · have hj₀q : j₀.val < q := lt_of_not_ge hq
    have hsub_le :
        Submodule.span K (Set.range fun k : {k : Fin N // k < j₀} ↦ M.col k.val) ≤
          Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ M.col j.val) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨k, hkj⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨k, Nat.lt_trans hkj hj₀q⟩, rfl⟩
    have hsub_le' :
        Submodule.span K (Set.range fun k : {k : Fin N // k < j₀} ↦ M.col k.val) ≤
          Submodule.span K
            (Set.range fun j : {j : Fin N // j.val < q} ↦ (reduceStep M j₀).col j.val) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨k, hkj⟩, rfl⟩
      exact Submodule.subset_span
        ⟨⟨k, Nat.lt_trans hkj hj₀q⟩, col_reduceStep_of_ne M (ne_of_lt hkj)⟩
    have hdiff :
        reduceCol M j₀ - M.col j₀ ∈
          Submodule.span K (Set.range fun k : {k : Fin N // k < j₀} ↦ M.col k.val) :=
      reduceColFuel_sub_mem_span M j₀ N (M.col j₀)
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      by_cases hjj : j = j₀
      · subst hjj
        change (reduceStep M j).col j ∈ _
        rw [col_reduceStep_self]
        have heq : reduceCol M j = (reduceCol M j - M.col j) + M.col j := by abel
        rw [heq]
        exact Submodule.add_mem _ (hsub_le hdiff) (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · change (reduceStep M j₀).col j ∈ _
        rw [col_reduceStep_of_ne M hjj]
        exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      by_cases hjj : j = j₀
      · subst hjj
        have heq : M.col j = (reduceStep M j).col j - (reduceCol M j - M.col j) := by
          rw [col_reduceStep_self]; abel
        change M.col j ∈ _
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩) (hsub_le' hdiff)
      · exact Submodule.subset_span ⟨⟨j, hj⟩, col_reduceStep_of_ne M hjj⟩

private lemma reducePrefix_pivots_injective {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) :
    ∀ (m : ℕ), m ≤ N →
      ∀ {j₁ j₂ i : Fin N}, j₁.val < m → j₂.val < m →
        lowPivot? ((reducePrefix D m).col j₁) = some i →
        lowPivot? ((reducePrefix D m).col j₂) = some i → j₁ = j₂
  | 0, _, _, _, _, hj₁, _, _, _ => False.elim (Nat.not_lt_zero _ hj₁)
  | m + 1, hmN, j₁, j₂, i, hj₁, hj₂, h₁, h₂ => by
      have hm : m < N := hmN
      rw [reducePrefix_succ_of_lt D hm] at h₁ h₂
      let R' := reducePrefix D m
      let j₀ : Fin N := ⟨m, hm⟩
      have hnot :
          ∀ {j : Fin N}, j.val < m →
            lowPivot? ((reduceStep R' j₀).col j₀) = some i →
            lowPivot? ((reduceStep R' j₀).col j) = some i → False := by
        intro j hjm hp₀ hpj
        rw [col_reduceStep_self, reduceCol_def] at hp₀
        have hne : j ≠ j₀ := fun h ↦ by
          have : j.val = m := congrArg Fin.val h
          omega
        rw [col_reduceStep_of_ne R' hne] at hpj
        exact lowPivot?_reduceColFuel_notMem R' j₀ N (R'.col j₀)
          (fun idx _ ↦ idx.isLt) i hp₀ j hjm hpj
      by_cases h10 : j₁ = j₀ <;> by_cases h20 : j₂ = j₀
      · exact h10.trans h20.symm
      · subst h10
        have hj₂m : j₂.val < m := by
          have : j₂.val ≠ m := fun h ↦ h20 (Fin.ext h)
          omega
        exact False.elim (hnot hj₂m h₁ h₂)
      · subst h20
        have hj₁m : j₁.val < m := by
          have : j₁.val ≠ m := fun h ↦ h10 (Fin.ext h)
          omega
        exact False.elim (hnot hj₁m h₂ h₁)
      · have hj₁m : j₁.val < m := by
          have : j₁.val ≠ m := fun h ↦ h10 (Fin.ext h)
          omega
        have hj₂m : j₂.val < m := by
          have : j₂.val ≠ m := fun h ↦ h20 (Fin.ext h)
          omega
        rw [col_reduceStep_of_ne R' h10] at h₁
        rw [col_reduceStep_of_ne R' h20] at h₂
        exact reducePrefix_pivots_injective D m (Nat.le_of_lt hm) hj₁m hj₂m h₁ h₂

/-- Distinct nonzero columns of `reduceMatrix D` have distinct low pivots. -/
theorem reduceMatrix_pivots_injective {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) {j₁ j₂ i : Fin N}
    (h₁ : lowPivot? ((reduceMatrix D).col j₁) = some i)
    (h₂ : lowPivot? ((reduceMatrix D).col j₂) = some i) : j₁ = j₂ :=
  reducePrefix_pivots_injective D N le_rfl j₁.isLt j₂.isLt h₁ h₂

/-- For every `q : ℕ`, the first `q` columns of `reduceMatrix D` and `D` have the same span. -/
theorem span_reduceMatrix_prefix_eq {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (q : ℕ) :
    Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ (reduceMatrix D).col j.val) =
      Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ D.col j.val) := by
  have hprefix :
      ∀ m : ℕ,
        Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦
          (reducePrefix D m).col j.val) =
          Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ D.col j.val) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        by_cases hm : m < N
        · rw [reducePrefix_succ_of_lt D hm, span_reduceStep_prefix_eq, ih]
        · rw [reducePrefix_succ_of_le D (le_of_not_gt hm), ih]
  exact hprefix N

/-- For every `q : ℕ`, the nonzero columns of `reduceMatrix D` with index `< q` are linearly
independent. -/
theorem linearIndependent_reduceMatrix_nonzero {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (q : ℕ) :
    LinearIndependent K
      (fun j : {j : Fin N // j.val < q ∧ (reduceMatrix D).col j ≠ 0} ↦
        (reduceMatrix D).col j.val) := by
  classical
  let R := reduceMatrix D
  let α := {j : Fin N // j.val < q ∧ R.col j ≠ 0}
  let p : α → Fin N := fun j ↦
    Classical.choose (exists_lowPivot?_eq_some_of_ne_zero j.property.2)
  have hp : ∀ j : α, lowPivot? (R.col j.val) = some (p j) :=
    fun j ↦ Classical.choose_spec (exists_lowPivot?_eq_some_of_ne_zero j.property.2)
  refine linearIndependent_of_lowPivot?_injective hp fun j₁ j₂ hpeq ↦ ?_
  apply Subtype.ext
  exact reduceMatrix_pivots_injective D (hp j₁) (hpeq ▸ hp j₂)

/-- The intersection of `span {D.col j | j < q}` with `prefixSpan N K p` has dimension equal to
the number of reduced columns `j < q` whose low pivot is `< p`. -/
theorem finrank_span_cols_prefix_inter {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (p q : ℕ) :
    Module.finrank K
      ↥(Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ D.col j.val) ⊓
        prefixSpan N K p) =
      Fintype.card
        {j : Fin N //
          j.val < q ∧ ∃ i : Fin N, i.val < p ∧ lowPivot? ((reduceMatrix D).col j) = some i} := by
  classical
  let R := reduceMatrix D
  let B := {j : Fin N // j.val < q ∧ ∃ i : Fin N, i.val < p ∧ lowPivot? (R.col j) = some i}
  have hinter :
      Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ D.col j.val) ⊓
          prefixSpan N K p =
        Submodule.span K (Set.range fun j : B ↦ R.col j.val) := by
    rw [← span_reduceMatrix_prefix_eq D q]
    apply le_antisymm
    · intro v ⟨hv_span, hv_pref⟩
      have hv_nz :
          v ∈ Submodule.span K
            (Set.range fun j : {j : Fin N // j.val < q ∧ R.col j ≠ 0} ↦ R.col j.val) := by
        have hspan_eq :
            Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ R.col j.val) =
              Submodule.span K
                (Set.range fun j : {j : Fin N // j.val < q ∧ R.col j ≠ 0} ↦ R.col j.val) := by
          apply le_antisymm <;> rw [Submodule.span_le]
          · rintro _ ⟨⟨j, hj⟩, rfl⟩
            dsimp only
            by_cases h0 : R.col j = 0
            · rw [h0]; exact Submodule.zero_mem _
            · exact Submodule.subset_span ⟨⟨j, hj, h0⟩, rfl⟩
          · rintro _ ⟨⟨j, hj, _⟩, rfl⟩
            exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
        exact hspan_eq ▸ hv_span
      rw [Submodule.mem_span_range_iff_exists_fun] at hv_nz
      obtain ⟨c, rfl⟩ := hv_nz
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hjB :
            j.val ∈
              {k : Fin N | k.val < q ∧ ∃ i : Fin N, i.val < p ∧ lowPivot? (R.col k) = some i} := by
          refine ⟨j.property.1, ?_⟩
          let s : Finset {k : Fin N // k.val < q ∧ R.col k ≠ 0} :=
            Finset.univ.filter fun k ↦ c k ≠ 0
          have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩⟩
          let piv : {k : Fin N // k.val < q ∧ R.col k ≠ 0} → Fin N :=
            fun k ↦ Classical.choose (exists_lowPivot?_eq_some_of_ne_zero k.property.2)
          have hpiv : ∀ k, lowPivot? (R.col k.val) = some (piv k) :=
            fun k ↦ Classical.choose_spec (exists_lowPivot?_eq_some_of_ne_zero k.property.2)
          obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image s piv hs
          have hck₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
          have hpiv₀_lt : (piv k₀).val < p := by
            by_contra hle
            have hsum_zero : (∑ k, c k • R.col k.val) (piv k₀) = 0 :=
              (mem_prefixSpan_iff.mp hv_pref) (piv k₀) (le_of_not_gt hle)
            rw [Finset.sum_apply, Finset.sum_eq_single k₀] at hsum_zero
            · simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hsum_zero
              rcases hsum_zero with hc0 | hr0
              · exact hck₀ hc0
              · exact apply_of_lowPivot?_eq_some (hpiv k₀) hr0
            · intro k _ hkne
              by_cases hck : c k = 0
              · simp [hck]
              · have hk_mem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
                have hle_max : piv k ≤ piv k₀ := hk₀_max k hk_mem
                have hne_piv : piv k ≠ piv k₀ := fun heq ↦
                  hkne (Subtype.ext (reduceMatrix_pivots_injective D (hpiv k) (heq ▸ hpiv k₀)))
                have hzero_entry :=
                  apply_eq_zero_of_lowPivot?_lt (hpiv k) (lt_of_le_of_ne hle_max hne_piv)
                rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero]
                exact Or.inr hzero_entry
            · intro hnot
              exact False.elim (hnot (Finset.mem_univ _))
          have hle_j : piv j ≤ piv k₀ := hk₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩)
          exact ⟨piv j, lt_of_le_of_lt hle_j hpiv₀_lt, hpiv j⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.val, hjB⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hjq, i, hip, hi⟩, rfl⟩
      refine ⟨Submodule.subset_span ⟨⟨j, hjq⟩, rfl⟩, mem_prefixSpan_iff_lowPivot?_lt.mpr ?_⟩
      intro i' hi'
      rw [hi] at hi'
      obtain ⟨rfl⟩ := Option.some.inj hi'
      exact hip
  rw [hinter]
  let incl : B → {j : Fin N // j.val < q ∧ R.col j ≠ 0} := fun j ↦
    ⟨j.val, j.property.1, fun h0 ↦ by
      obtain ⟨i, _, hi⟩ := j.property.2
      simp [h0] at hi⟩
  have hincl_inj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : {j : Fin N // j.val < q ∧ R.col j ≠ 0} → Fin N) h)
  have hli : LinearIndependent K (fun j : B ↦ R.col j.val) :=
    (linearIndependent_reduceMatrix_nonzero D q).comp incl hincl_inj
  rw [finrank_span_eq_card hli]

end CoreInvariants

/-! ### Persistent homology pairing formula -/

section PairingTheorem

private lemma span_cols_prefix_le_prefixSpan {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (hup : ∀ i j : Fin N, D i j ≠ 0 → i < j) (q : ℕ) :
    Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ D.col j.val) ≤
      prefixSpan N K (q - 1) := by
  rw [Submodule.span_le]
  rintro _ ⟨⟨j, hj⟩, rfl⟩ i hi
  by_contra hne
  have hij : i < j := hup i j hne
  omega

/-- For strictly upper-triangular `D`, every low pivot `i` of column `j` in `reduceMatrix D`
satisfies `i < j`. -/
theorem lowPivot?_col_lt {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (hup : ∀ i j : Fin N, D i j ≠ 0 → i < j)
    {j i : Fin N} (h : lowPivot? ((reduceMatrix D).col j) = some i) : i < j := by
  have hmem :
      (reduceMatrix D).col j ∈
        Submodule.span K (Set.range fun k : {k : Fin N // k.val < j.val + 1} ↦ D.col k.val) := by
    rw [← span_reduceMatrix_prefix_eq D (j.val + 1)]
    exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_self _⟩, rfl⟩
  have hpref : (reduceMatrix D).col j ∈ prefixSpan N K j.val := by
    simpa only [Nat.add_sub_cancel] using span_cols_prefix_le_prefixSpan D hup (j.val + 1) hmem
  exact mem_prefixSpan_iff_lowPivot?_lt.mp hpref i h

/-- Under `D` strictly upper-triangular and `D * D = 0`, if `lowPivot? (R.col j) = some i`, then
`R.col i = 0`. -/
theorem col_eq_zero_of_lowPivot?_eq_some {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (_hup : ∀ i j : Fin N, D i j ≠ 0 → i < j)
    (hsq : D * D = 0) {j i : Fin N}
    (h : lowPivot? ((reduceMatrix D).col j) = some i) :
    (reduceMatrix D).col i = 0 := by
  classical
  let R := reduceMatrix D
  change R.col i = 0
  have hj_span : R.col j ∈ Submodule.span K (Set.range D.col) := by
    have hq :
        R.col j ∈ Submodule.span K (Set.range fun k : {k : Fin N // k.val < N} ↦ D.col k.val) := by
      rw [← span_reduceMatrix_prefix_eq D N]
      exact Submodule.subset_span ⟨⟨j, j.isLt⟩, rfl⟩
    have hle :
        Submodule.span K (Set.range fun k : {k : Fin N // k.val < N} ↦ D.col k.val) ≤
          Submodule.span K (Set.range D.col) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨k, _⟩, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
    exact hle hq
  have hmul_zero : D.mulVec (R.col j) = 0 := by
    rw [← Matrix.range_mulVecLin, LinearMap.mem_range] at hj_span
    obtain ⟨w, hw⟩ := hj_span
    rw [← hw, ← Matrix.mulVecLin_apply, ← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hsq,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
  have hmul_sum : D.mulVec (R.col j) = ∑ k : Fin N, (R.col j k) • D.col k := by
    ext r
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]
  rw [hmul_sum] at hmul_zero
  have hsplit :
      (∑ k : Fin N, (R.col j k) • D.col k) =
        (R.col j i) • D.col i +
          ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k < i, (R.col j k) • D.col k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_).symm
    · exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hk).2, Finset.mem_univ k⟩
    · have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      have hgt : i < k := lt_of_le_of_ne
        (le_of_not_gt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
        hne.symm
      have hzk := apply_eq_zero_of_lowPivot?_lt h hgt
      change R.col j k = 0 at hzk
      rw [hzk, zero_smul]
  rw [hsplit] at hmul_zero
  have hDi_eq :
      D.col i =
        -((R.col j i)⁻¹ •
          ∑ k ∈ Finset.univ.filter fun k : Fin N ↦ k < i, (R.col j k) • D.col k) := by
    have hsmul := congrArg ((R.col j i)⁻¹ • ·) hmul_zero
    rw [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ (apply_of_lowPivot?_eq_some h),
      one_smul] at hsmul
    exact eq_neg_of_add_eq_zero_left hsmul
  have hDi_spanD :
      D.col i ∈ Submodule.span K (Set.range fun k : {k : Fin N // k.val < i.val} ↦ D.col k.val)
        := by
    rw [hDi_eq]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦ ?_))
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
  have hDi_spanR :
      D.col i ∈ Submodule.span K (Set.range fun k : {k : Fin N // k.val < i.val} ↦ R.col k.val)
        := by
    rwa [span_reduceMatrix_prefix_eq D i.val]
  have hRi_sub_Di :
      R.col i - D.col i ∈
        Submodule.span K (Set.range fun k : {k : Fin N // k.val < i.val} ↦ R.col k.val) := by
    have hRi_eq : R.col i = reduceCol (reducePrefix D i.val) i := by
      have h1 : R.col i = (reducePrefix D (i.val + 1)).col i :=
        col_reducePrefix_stabilize D (i.val + 1) N i.isLt (Nat.lt_succ_self _)
      rw [h1, reducePrefix_succ_of_lt D i.isLt, col_reduceStep_self]
    have hDi_eq' : D.col i = (reducePrefix D i.val).col i :=
      (col_reducePrefix_of_le D i.val le_rfl).symm
    have hdiff_pre :
        reduceCol (reducePrefix D i.val) i - (reducePrefix D i.val).col i ∈
          Submodule.span K
            (Set.range fun k : {k : Fin N // k < i} ↦ (reducePrefix D i.val).col k.val) :=
      reduceColFuel_sub_mem_span (reducePrefix D i.val) i N _
    have hspan_eq :
        Submodule.span K
            (Set.range fun k : {k : Fin N // k < i} ↦ (reducePrefix D i.val).col k.val) =
          Submodule.span K (Set.range fun k : {k : Fin N // k.val < i.val} ↦ R.col k.val) := by
      congr 1
      ext v
      simp only [Set.mem_range, Subtype.exists]
      constructor <;> rintro ⟨k, hk, rfl⟩
      · exact ⟨k, hk, col_reducePrefix_stabilize D i.val N (le_of_lt i.isLt) hk⟩
      · exact ⟨k, hk, (col_reducePrefix_stabilize D i.val N (le_of_lt i.isLt) hk).symm⟩
    rw [hRi_eq, hDi_eq']
    exact hspan_eq ▸ hdiff_pre
  have hRi_spanR :
      R.col i ∈ Submodule.span K (Set.range fun k : {k : Fin N // k.val < i.val} ↦ R.col k.val)
        := by
    have heq : R.col i = (R.col i - D.col i) + D.col i := by abel
    rw [heq]
    exact Submodule.add_mem _ hRi_sub_Di hDi_spanR
  by_contra hRi_ne
  have hRi_span_nz :
      R.col i ∈ Submodule.span K
        (Set.range fun k : {k : Fin N // k.val < i.val ∧ R.col k ≠ 0} ↦ R.col k.val) := by
    have hle :
        Submodule.span K (Set.range fun k : {k : Fin N // k.val < i.val} ↦ R.col k.val) ≤
          Submodule.span K
            (Set.range fun k : {k : Fin N // k.val < i.val ∧ R.col k ≠ 0} ↦ R.col k.val) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨k, hk⟩, rfl⟩
      dsimp only
      by_cases h0 : R.col k = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨k, hk, h0⟩, rfl⟩
    exact hle hRi_spanR
  rw [Submodule.mem_span_range_iff_exists_fun] at hRi_span_nz
  obtain ⟨c, hc⟩ := hRi_span_nz
  let A := {k : Fin N // k.val < i.val + 1 ∧ R.col k ≠ 0}
  let iA : A := ⟨i, Nat.lt_succ_self _, hRi_ne⟩
  let incl : {k : Fin N // k.val < i.val ∧ R.col k ≠ 0} → A :=
    fun k ↦ ⟨k.val, Nat.lt_succ_of_lt k.property.1, k.property.2⟩
  have hlin : LinearIndependent K (fun k : A ↦ R.col k.val) :=
    linearIndependent_reduceMatrix_nonzero D (i.val + 1)
  have hsum_zero :
      (1 : K) • R.col iA.val -
        ∑ k : {k : Fin N // k.val < i.val ∧ R.col k ≠ 0}, c k • R.col (incl k).val = 0 := by
    rw [one_smul, sub_eq_zero]
    exact hc.symm
  let d : A → K :=
    fun k ↦ if k = iA then 1 else if hk : k.val.val < i.val then -c ⟨k.val, hk, k.property.2⟩ else 0
  have hd_sum : ∑ k : A, d k • R.col k.val = 0 := by
    have heq :
        ∑ k : A, d k • R.col k.val =
          (1 : K) • R.col iA.val +
            ∑ k ∈ Finset.univ.erase iA, d k • R.col k.val := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iA)]
      simp [d]
    have hsum_erase :
        ∑ k ∈ Finset.univ.erase iA, d k • R.col k.val =
          -∑ k : {k : Fin N // k.val < i.val ∧ R.col k ≠ 0}, c k • R.col (incl k).val := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k hk ↦ ⟨k.val, ?_, k.property.2⟩) ?_ ?_ ?_ ?_
      · have hne : k ≠ iA := (Finset.mem_erase.mp hk).1
        have hlt := k.property.1
        have hne_val : k.val.val ≠ i.val := fun h ↦ hne (Subtype.ext (Fin.ext h))
        omega
      · intro k _
        exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h
        exact Subtype.ext (Fin.ext (congrArg (fun x ↦ x.val.val) h))
      · intro k _
        refine ⟨incl k, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, rfl⟩
        have : k.val.val = i.val := congrArg (fun x : A ↦ x.val.val) h
        exact ne_of_lt k.property.1 this
      · intro k hk
        have hne : k ≠ iA := (Finset.mem_erase.mp hk).1
        have hlt : k.val.val < i.val := by
          have hne_val : k.val.val ≠ i.val := fun h ↦ hne (Subtype.ext (Fin.ext h))
          have := k.property.1
          omega
        simp only [d, hne, ↓reduceIte, dite_eq_left hlt, neg_smul]
        rfl
    rw [heq, hsum_erase, ← sub_eq_add_neg]
    exact hsum_zero
  rw [Fintype.linearIndependent_iff] at hlin
  have hd_iA := hlin d hd_sum iA
  simp [d] at hd_iA

/-- The number of nonzero columns in `reduceMatrix D` equals `D.rank`. -/
theorem card_nonzero_cols_eq_rank {N : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (D : Matrix (Fin N) (Fin N) K) :
    Fintype.card {j : Fin N // (reduceMatrix D).col j ≠ 0} = D.rank := by
  rw [← Matrix.finrank_span_range_col]
  have hspan :
      Submodule.span K (Set.range D.col) =
        Submodule.span K
          (Set.range fun j : {j : Fin N // j.val < N ∧ (reduceMatrix D).col j ≠ 0} ↦
            (reduceMatrix D).col j.val) := by
    have h1 :
        Submodule.span K (Set.range D.col) =
          Submodule.span K (Set.range fun j : {j : Fin N // j.val < N} ↦ D.col j.val) := by
      congr 1
      ext v
      simp only [Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, j.isLt, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
    rw [h1, ← span_reduceMatrix_prefix_eq D N]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      dsimp only
      by_cases h0 : (reduceMatrix D).col j = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j, hj, h0⟩, rfl⟩
    · rintro _ ⟨⟨j, hj, _⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  rw [hspan, finrank_span_eq_card (linearIndependent_reduceMatrix_nonzero D N)]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun j ↦ ⟨j.val, j.val.isLt, j.property⟩
      invFun := fun j ↦ ⟨j.val, j.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The dimension of `ker D ∩ prefixSpan N K p` equals the number of zero columns `i < p` of
`reduceMatrix D`. -/
theorem finrank_ker_inter_prefix {N : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (D : Matrix (Fin N) (Fin N) K) (p : ℕ) :
    Module.finrank K ↥(LinearMap.ker D.mulVecLin ⊓ prefixSpan N K p) =
      Fintype.card {i : Fin N // i.val < p ∧ (reduceMatrix D).col i = 0} := by
  let φ : prefixSpan N K p →ₗ[K] (Fin N → K) :=
    D.mulVecLin.comp (prefixSpan N K p).subtype
  have hker :
      LinearMap.ker φ ≃ₗ[K] ↥(LinearMap.ker D.mulVecLin ⊓ prefixSpan N K p) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v.val, hv, v.property⟩
      invFun := fun ⟨v, hv₁, hv₂⟩ ↦ ⟨⟨v, hv₂⟩, hv₁⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrange :
      LinearMap.range φ =
        Submodule.span K (Set.range fun j : {j : Fin N // j.val < p} ↦ D.col j.val) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, prefixSpan_eq_span_single,
      Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨i, hip, rfl⟩, rfl⟩
      refine ⟨i, hip, ?_⟩
      ext r
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp [Matrix.col_apply]
      · intro x _ hxi
        simp [Pi.single_eq_of_ne hxi]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · rintro ⟨i, hip, rfl⟩
      refine ⟨Pi.single i (1 : K), ⟨i, hip, rfl⟩, ?_⟩
      ext r
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
      · simp [Matrix.col_apply]
      · intro x _ hxi
        simp [Pi.single_eq_of_ne hxi]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearEquiv.finrank_eq hker, hrange, ← span_reduceMatrix_prefix_eq D p,
    finrank_prefixSpan] at hrn
  have hrange_nz :
      Submodule.span K (Set.range fun j : {j : Fin N // j.val < p} ↦ (reduceMatrix D).col j.val) =
        Submodule.span K
          (Set.range fun j : {j : Fin N // j.val < p ∧ (reduceMatrix D).col j ≠ 0} ↦
            (reduceMatrix D).col j.val) := by
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      dsimp only
      by_cases h0 : (reduceMatrix D).col j = 0
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨j, hj, h0⟩, rfl⟩
    · rintro _ ⟨⟨j, hj, _⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  rw [hrange_nz, finrank_span_eq_card (linearIndependent_reduceMatrix_nonzero D p)] at hrn
  have hpart :
      Fintype.card {i : Fin N // i.val < p ∧ (reduceMatrix D).col i ≠ 0} +
        Fintype.card {i : Fin N // i.val < p ∧ (reduceMatrix D).col i = 0} = min p N := by
    have hsplit :
        Fintype.card {i : Fin N // i.val < p ∧ (reduceMatrix D).col i ≠ 0} +
          Fintype.card {i : Fin N // i.val < p ∧ (reduceMatrix D).col i = 0} =
          Fintype.card {i : Fin N // i.val < p} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr ?_
      exact
        { toFun := Sum.elim (fun x ↦ ⟨x.val, x.property.1⟩) (fun x ↦ ⟨x.val, x.property.1⟩)
          invFun := fun x ↦
            if h0 : (reduceMatrix D).col x.val = 0 then Sum.inr ⟨x.val, x.property, h0⟩
            else Sum.inl ⟨x.val, x.property, h0⟩
          left_inv := by
            rintro (⟨x, hx₁, hx₂⟩ | ⟨x, hx₁, hx₂⟩)
            · simp [hx₂]
            · simp [hx₂]
          right_inv := fun ⟨x, hx⟩ ↦ by
            dsimp only
            split_ifs <;> rfl }
    rw [hsplit, Fintype.card_congr (finMinEquiv p N).symm, Fintype.card_fin]
  omega

/-- Persistent Homology Pairing Formula: for `p ≤ q` and a strictly upper-triangular boundary
matrix `D` with `D * D = 0`, the persistent Betti number
`finrank (ker D ⊓ prefixSpan N K p) - finrank (span {D.col j | j < q} ⊓ prefixSpan N K p)`
equals the count of unpaired zero columns `i < p` plus the count of pivot pairs `(i, j)` with
`i < p` and `q ≤ j`. -/
theorem pairing_formula_prefix {N : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (D : Matrix (Fin N) (Fin N) K) (hup : ∀ i j : Fin N, D i j ≠ 0 → i < j)
    (hsq : D * D = 0) {p q : ℕ} (hpq : p ≤ q) :
    Module.finrank K ↥(LinearMap.ker D.mulVecLin ⊓ prefixSpan N K p) -
        Module.finrank K
          ↥(Submodule.span K (Set.range fun j : {j : Fin N // j.val < q} ↦ D.col j.val) ⊓
            prefixSpan N K p) =
      Fintype.card
          {i : Fin N //
            i.val < p ∧ (reduceMatrix D).col i = 0 ∧
              ∀ j : Fin N, lowPivot? ((reduceMatrix D).col j) ≠ some i} +
        Fintype.card
          {j : Fin N //
            q ≤ j.val ∧ ∃ i : Fin N, i.val < p ∧ lowPivot? ((reduceMatrix D).col j) = some i} := by
  classical
  let R := reduceMatrix D
  rw [finrank_ker_inter_prefix D p, finrank_span_cols_prefix_inter D p q]
  let Z := {i : Fin N // i.val < p ∧ R.col i = 0}
  let U := {i : Fin N // i.val < p ∧ R.col i = 0 ∧ ∀ j : Fin N, lowPivot? (R.col j) ≠ some i}
  let P := {i : Fin N // i.val < p ∧ R.col i = 0 ∧ ∃ j : Fin N, lowPivot? (R.col j) = some i}
  let A := {j : Fin N // ∃ i : Fin N, i.val < p ∧ lowPivot? (R.col j) = some i}
  let B_lt := {j : Fin N // j.val < q ∧ ∃ i : Fin N, i.val < p ∧ lowPivot? (R.col j) = some i}
  let B_ge := {j : Fin N // q ≤ j.val ∧ ∃ i : Fin N, i.val < p ∧ lowPivot? (R.col j) = some i}
  have hZ : Fintype.card Z = Fintype.card U + Fintype.card P := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x ↦
          if h : ∀ j : Fin N, lowPivot? (R.col j) ≠ some x.val then
            Sum.inl ⟨x.val, x.property.1, x.property.2, h⟩
          else
            Sum.inr ⟨x.val, x.property.1, x.property.2, not_forall_not.mp h⟩
        invFun := Sum.elim (fun x ↦ ⟨x.val, x.property.1, x.property.2.1⟩) (fun x ↦ ⟨x.val,
          x.property.1, x.property.2.1⟩)
        left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨i, hi₁, hi₂, hi₃⟩ | ⟨i, hi₁, hi₂, hi₃⟩)
          · simp [hi₃]
          · have hnot : ¬ ∀ j : Fin N, lowPivot? (R.col j) ≠ some i := not_forall_not.mpr hi₃
            simp [hnot] }
  have hPA : Fintype.card P = Fintype.card A := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x ↦ ⟨Classical.choose x.property.2.2, ⟨x.val, x.property.1,
        Classical.choose_spec x.property.2.2⟩⟩
        invFun := fun y ↦
          ⟨Classical.choose y.property,
            (Classical.choose_spec y.property).1,
            col_eq_zero_of_lowPivot?_eq_some D hup hsq (Classical.choose_spec y.property).2,
            ⟨y.val, (Classical.choose_spec y.property).2⟩⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          dsimp only
          have hx : lowPivot? (R.col (Classical.choose x.property.2.2)) = some x.val :=
            Classical.choose_spec x.property.2.2
          have hy : lowPivot? (R.col (Classical.choose x.property.2.2)) =
              some (Classical.choose (⟨x.val, x.property.1, hx⟩ :
                ∃ i : Fin N, i.val < p ∧
                  lowPivot? (R.col (Classical.choose x.property.2.2)) = some i)) :=
            (Classical.choose_spec (⟨x.val, x.property.1, hx⟩ :
              ∃ i : Fin N, i.val < p ∧
                lowPivot? (R.col (Classical.choose x.property.2.2)) = some i)).2
          have hopt : some x.val =
              some (Classical.choose (⟨x.val, x.property.1, hx⟩ :
                ∃ i : Fin N, i.val < p ∧
                  lowPivot? (R.col (Classical.choose x.property.2.2)) = some i)) :=
            hx.symm.trans hy
          exact (Option.some.inj hopt).symm
        right_inv := fun y ↦ by
          apply Subtype.ext
          dsimp only
          have hy : lowPivot? (R.col y.val) = some (Classical.choose y.property) :=
            (Classical.choose_spec y.property).2
          have hx := Classical.choose_spec (⟨y.val, hy⟩ : ∃ j, lowPivot? (R.col j) = some _)
          exact reduceMatrix_pivots_injective D hx hy }
  have hA : Fintype.card A = Fintype.card B_lt + Fintype.card B_ge := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun y ↦
          if hq : y.val.val < q then Sum.inl ⟨y.val, hq, y.property⟩
          else Sum.inr ⟨y.val, le_of_not_gt hq, y.property⟩
        invFun := Sum.elim (fun y ↦ ⟨y.val, y.property.2⟩) (fun y ↦ ⟨y.val, y.property.2⟩)
        left_inv := fun y ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨j, hj, hj₂⟩ | ⟨j, hj, hj₂⟩)
          · simp [hj]
          · simp [not_lt_of_ge hj] }
  have _ := hpq
  have hfin_eq :
      Fintype.card {i : Fin N // i.val < p ∧ (reduceMatrix D).col i = 0} = Fintype.card Z :=
    Fintype.card_congr (Equiv.refl _)
  have hfin_U :
      Fintype.card {i : Fin N // i.val < p ∧ (reduceMatrix D).col i = 0 ∧
        ∀ j : Fin N, lowPivot? ((reduceMatrix D).col j) ≠ some i} = Fintype.card U :=
    Fintype.card_congr (Equiv.refl _)
  have hfin_Blt :
      Fintype.card {j : Fin N // j.val < q ∧ ∃ i : Fin N, i.val < p ∧
        lowPivot? ((reduceMatrix D).col j) = some i} = Fintype.card B_lt :=
    Fintype.card_congr (Equiv.refl _)
  have hfin_Bge :
      Fintype.card {j : Fin N // q ≤ j.val ∧ ∃ i : Fin N, i.val < p ∧
        lowPivot? ((reduceMatrix D).col j) = some i} = Fintype.card B_ge :=
    Fintype.card_congr (Equiv.refl _)
  rw [hfin_eq, hfin_U, hfin_Blt, hfin_Bge]
  omega

end PairingTheorem

/-! ### Concrete 3 × 3 witness over ZMod 2 -/

section Witness

/-- Concrete $3 \times 3$ strictly upper-triangular boundary matrix over `ZMod 2` with columns
`0`, `e₀`, `e₀`. -/
def exampleBoundaryMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 0 ∧ (j = 1 ∨ j = 2) then 1 else 0

/-- `exampleBoundaryMatrix` is strictly upper-triangular. -/
theorem exampleBoundaryMatrix_strictlyUpperTriangular :
    ∀ i j : Fin 3, exampleBoundaryMatrix i j ≠ 0 → i < j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [exampleBoundaryMatrix] at hij ⊢

/-- `exampleBoundaryMatrix` satisfies the boundary condition `D * D = 0`. -/
theorem exampleBoundaryMatrix_sq : exampleBoundaryMatrix * exampleBoundaryMatrix = 0 := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [exampleBoundaryMatrix, Matrix.mul_apply]

private lemma exampleBoundaryMatrix_col0 : exampleBoundaryMatrix.col 0 = 0 := by
  ext i
  fin_cases i <;> simp [exampleBoundaryMatrix, Matrix.col_apply]

private lemma exampleBoundaryMatrix_col1 :
    exampleBoundaryMatrix.col 1 = fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
  ext i
  fin_cases i <;> simp [exampleBoundaryMatrix, Matrix.col_apply]

private lemma exampleBoundaryMatrix_col2 :
    exampleBoundaryMatrix.col 2 = fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
  ext i
  fin_cases i <;> simp [exampleBoundaryMatrix, Matrix.col_apply]

private lemma lowPivot?_e0_zmod2 :
    lowPivot? (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0) = some 0 := by
  rw [lowPivot?_eq_some_iff]
  refine ⟨by simp, fun k hk ↦ ?_⟩
  fin_cases k
  · simp at hk
  · simp
  · simp

/-- Computed column-reduced form of `exampleBoundaryMatrix`: column `2` cancels against column
`1` to zero while columns `0` and `1` remain `[0, 0, 0]ᵀ` and `[1, 0, 0]ᵀ`. -/
theorem reduceMatrix_exampleBoundaryMatrix :
    reduceMatrix exampleBoundaryMatrix =
      Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then 1 else 0 := by
  classical
  have hcol0 :
      (reducePrefix exampleBoundaryMatrix 1).col 0 = 0 := by
    rw [reducePrefix_succ_of_lt _ (by decide), reducePrefix_zero]
    change (reduceStep exampleBoundaryMatrix 0).col 0 = 0
    rw [col_reduceStep_self, reduceCol_def, exampleBoundaryMatrix_col0,
      reduceColFuel_succ, lowPivot?_zero]
  have hcol1 :
      (reducePrefix exampleBoundaryMatrix 2).col 1 =
        fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
    rw [reducePrefix_succ_of_lt _ (by decide)]
    change (reduceStep (reducePrefix exampleBoundaryMatrix 1) 1).col 1 = _
    rw [col_reduceStep_self, reduceCol_def]
    have hpre1 :
        (reducePrefix exampleBoundaryMatrix 1).col 1 =
          fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
      rw [col_reducePrefix_of_le _ 1 (by decide), exampleBoundaryMatrix_col1]
    rw [hpre1, reduceColFuel_succ, lowPivot?_e0_zmod2]
    dsimp only
    rw [dite_eq_right]
    rintro ⟨k, hk, hkpiv⟩
    fin_cases k
    · simp [hcol0] at hkpiv
    · simp at hk
    · simp at hk
  have hcol2 : (reducePrefix exampleBoundaryMatrix 3).col 2 = 0 := by
    rw [reducePrefix_succ_of_lt _ (by decide)]
    change (reduceStep (reducePrefix exampleBoundaryMatrix 2) 2).col 2 = 0
    rw [col_reduceStep_self, reduceCol_def]
    have hpre2_col2 :
        (reducePrefix exampleBoundaryMatrix 2).col 2 =
          fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
      rw [col_reducePrefix_of_le _ 2 (by decide), exampleBoundaryMatrix_col2]
    have hpre2_col0 : (reducePrefix exampleBoundaryMatrix 2).col 0 = 0 := by
      rw [col_reducePrefix_stabilize _ 1 2 (by decide) (by decide), hcol0]
    have hpre2_col1 :
        (reducePrefix exampleBoundaryMatrix 2).col 1 =
          fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := hcol1
    rw [hpre2_col2, reduceColFuel_succ, lowPivot?_e0_zmod2]
    dsimp only
    have hex :
        ∃ k : Fin 3, k < 2 ∧ lowPivot? ((reducePrefix exampleBoundaryMatrix 2).col k) = some 0 :=
      ⟨1, by decide, hpre2_col1 ▸ lowPivot?_e0_zmod2⟩
    rw [dite_eq_left hex]
    obtain ⟨hk_lt, hkpiv⟩ := Classical.choose_spec hex
    generalize Classical.choose hex = k₀ at hk_lt hkpiv ⊢
    have hk_eq : k₀ = 1 := by
      fin_cases k₀ <;> dsimp only at hk_lt hkpiv ⊢
      · change lowPivot? ((reducePrefix exampleBoundaryMatrix 2).col 0) = some 0 at hkpiv
        rw [hpre2_col0, lowPivot?_zero] at hkpiv
        cases hkpiv
      · rfl
      · simp at hk_lt
    have hsub_zero :
        (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0) -
          ((if (0 : Fin 3) = 0 then (1 : ZMod 2) else 0) /
            (reducePrefix exampleBoundaryMatrix 2) 0 k₀) •
              (reducePrefix exampleBoundaryMatrix 2).col k₀ = 0 := by
      rw [hk_eq]
      have h01 : (reducePrefix exampleBoundaryMatrix 2) 0 1 = 1 := by
        simpa [Matrix.col_apply] using congrFun hpre2_col1 0
      rw [hpre2_col1]
      ext i
      fin_cases i <;> simp [h01]
    rw [hsub_zero, reduceColFuel_succ, lowPivot?_zero]
  ext i j
  change (reducePrefix exampleBoundaryMatrix 3).col j i = _
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [col_reducePrefix_stabilize _ 1 3 (by decide) (by decide), hcol0]
    simp
  · rw [col_reducePrefix_stabilize _ 2 3 (by decide) (by decide), hcol1]
    simp
  · rw [hcol2]
    simp

/-- Low pivots of the columns of `reduceMatrix exampleBoundaryMatrix`. -/
theorem lowPivot?_reduceMatrix_exampleBoundaryMatrix :
    lowPivot? ((reduceMatrix exampleBoundaryMatrix).col 0) = none ∧
      lowPivot? ((reduceMatrix exampleBoundaryMatrix).col 1) = some 0 ∧
      lowPivot? ((reduceMatrix exampleBoundaryMatrix).col 2) = none := by
  rw [reduceMatrix_exampleBoundaryMatrix]
  have hc0 : (Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ZMod 2) else 0).col 0 = 0 := by
    ext i; simp [Matrix.col_apply]
  have hc1 :
      (Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ZMod 2) else 0).col 1 =
        fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 2) else 0 := by
    ext i; simp [Matrix.col_apply]
  have hc2 : (Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ZMod 2) else 0).col 2 = 0 := by
    ext i; simp [Matrix.col_apply]
  rw [hc0, hc1, hc2, lowPivot?_zero, lowPivot?_e0_zmod2]
  exact ⟨rfl, rfl, rfl⟩

/-- `exampleBoundaryMatrix` has rank `1`. -/
theorem exampleBoundaryMatrix_rank : exampleBoundaryMatrix.rank = 1 := by
  rw [← card_nonzero_cols_eq_rank exampleBoundaryMatrix, reduceMatrix_exampleBoundaryMatrix]
  have hcard :
      Fintype.card
          {j : Fin 3 //
            (Matrix.of fun i k : Fin 3 ↦ if i = 0 ∧ k = 1 then (1 : ZMod 2) else 0).col j ≠ 0} =
        1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨1, fun h0 ↦ ?_⟩, fun ⟨j, hj⟩ ↦ Subtype.ext ?_⟩
    · have := congrFun h0 0
      simp [Matrix.col_apply] at this
    · fin_cases j
      · exfalso; apply hj; ext i; simp [Matrix.col_apply]
      · rfl
      · exfalso; apply hj; ext i; simp [Matrix.col_apply]
  exact hcard

end Witness

end AlgebraicTopology
