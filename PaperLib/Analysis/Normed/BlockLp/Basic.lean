module

public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Block-Partitioned Euclidean Spaces and Mixed $\ell_2/\ell_q$ Norms

For finite-dimensional Euclidean spaces partitioned into dependent blocks `Σ j : α, ι j` or uniform
blocks `α × m`, this module develops:

- **Block slice extraction and `PiLp` equivalence**: `EuclideanSpace.blockSlice`,
  `EuclideanSpace.blockPiLpEquiv`, norm-squared and inner-product block decompositions
  (`EuclideanSpace.norm_sq_eq_sum_norm_blockSlice_sq`,
  `EuclideanSpace.inner_eq_sum_inner_blockSlice`).
- **Block support restriction and block $\ell_0$-norm**: `EuclideanSpace.blockRestrict`,
  `EuclideanSpace.blockSupport`, `EuclideanSpace.blockL0Norm`, exact $\ell_{2,1}$ complement
  splitting (`EuclideanSpace.blockLpNorm_blockRestrict_add_compl`), and subadditivity.
- **Mixed $\ell_2/\ell_q$-norms**: `EuclideanSpace.blockLpNorm` for all exponents `q : ℝ≥0∞`
  (`q = 0`, `0 < q < ∞`, `q = ∞`), evaluation formulas, norm axioms for `1 ≤ q`, block
  Cauchy–Schwarz / Hölder duality (`EuclideanSpace.inner_le_blockLpNorm_one_mul_top`,
  `EuclideanSpace.blockLpNorm_one_le_card_rpow_mul_blockLpNorm`), exponent monotonicity,
  convexity (`EuclideanSpace.convexOn_blockLpNorm`), and continuity.
- **Fréchet differentiability and subgradients**: `EuclideanSpace.blockLpNormGrad`,
  `EuclideanSpace.hasFDerivAt_blockLpNorm` for `1 < q < ∞` on `x ≠ 0`, and
  `EuclideanSpace.blockTopSubgrad` at `q = ∞`.
- **Isometric bridges and uniform block wrappers**: `EuclideanSpace.finSigmaLinearIsometryEquiv`,
  `EuclideanSpace.sigmaProdLinearIsometryEquiv`, `EuclideanSpace.finProdLinearIsometryEquiv`, and
  `EuclideanSpace.prodBlockSlice`, `EuclideanSpace.prodBlockRestrict`,
  `EuclideanSpace.prodBlockSupport`, `EuclideanSpace.prodBlockL0Norm`,
  `EuclideanSpace.prodBlockLpNorm`.

## Main declarations

- `EuclideanSpace.blockSlice`, `EuclideanSpace.blockPiLpEquiv`
- `EuclideanSpace.blockRestrict`, `EuclideanSpace.blockSupport`, `EuclideanSpace.blockL0Norm`
- `EuclideanSpace.blockLpNorm`, `EuclideanSpace.blockLpNorm_blockRestrict_add_compl`,
  `EuclideanSpace.inner_le_blockLpNorm_one_mul_top`,
  `EuclideanSpace.blockLpNorm_one_le_card_rpow_mul_blockLpNorm`,
  `EuclideanSpace.blockLpNorm_le_of_exponent_le`, `EuclideanSpace.convexOn_blockLpNorm`
- `EuclideanSpace.blockLpNormGrad`, `EuclideanSpace.hasFDerivAt_blockLpNorm`,
  `EuclideanSpace.blockLpNorm_ge_add_inner_blockLpNormGrad`, `EuclideanSpace.blockTopSubgrad`,
  `EuclideanSpace.blockLpNorm_top_ge_add_inner_blockTopSubgrad`
- `EuclideanSpace.finSigmaLinearIsometryEquiv`, `EuclideanSpace.sigmaProdLinearIsometryEquiv`,
  `EuclideanSpace.finProdLinearIsometryEquiv`, `EuclideanSpace.prodBlockSlice`,
  `EuclideanSpace.prodBlockRestrict`, `EuclideanSpace.prodBlockSupport`,
  `EuclideanSpace.prodBlockL0Norm`, `EuclideanSpace.prodBlockLpNorm`

## References

* Zhiyong Zhou, *Block sparse signal recovery via minimizing the block $q$-ratio sparsity*,
  arXiv:2103.07145 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Real
open scoped ENNReal Topology

namespace EuclideanSpace

/-! ### Dependent Block Slices and `PiLp` Equivalence -/

section BlockSlice

section Operations

variable {𝕜 : Type*} {α : Type*} {ι : α → Type*}

/-- Extract the `j`-th Euclidean block `EuclideanSpace 𝕜 (ι j)` of
`x : EuclideanSpace 𝕜 (Σ j : α, ι j)`. -/
def blockSlice (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) : EuclideanSpace 𝕜 (ι j) :=
  WithLp.toLp 2 fun i : ι j ↦ x.ofLp ⟨j, i⟩

/-- Definitional equation for `EuclideanSpace.blockSlice`. -/
theorem blockSlice_def (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    blockSlice x j = WithLp.toLp 2 fun i : ι j ↦ x.ofLp ⟨j, i⟩ := rfl

@[simp, grind =]
theorem blockSlice_apply (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) (i : ι j) :
    (blockSlice x j).ofLp i = x.ofLp ⟨j, i⟩ := rfl

@[simp, grind =]
theorem blockSlice_zero [AddCommGroup 𝕜] (j : α) :
    blockSlice (0 : EuclideanSpace 𝕜 (Σ j : α, ι j)) j = 0 := rfl

@[simp, grind =]
theorem blockSlice_neg [AddCommGroup 𝕜] (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    blockSlice (-x) j = -blockSlice x j := rfl

@[simp, grind =]
theorem blockSlice_add [AddCommGroup 𝕜] (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    blockSlice (x + y) j = blockSlice x j + blockSlice y j := rfl

@[simp, grind =]
theorem blockSlice_sub [AddCommGroup 𝕜] (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    blockSlice (x - y) j = blockSlice x j - blockSlice y j := rfl

@[simp, grind =]
theorem blockSlice_smul {R : Type*} [SMul R 𝕜] (c : R)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    blockSlice (c • x) j = c • blockSlice x j := rfl

/-- Two block-partitioned vectors are equal if and only if all their block slices coincide. -/
theorem blockSlice_ext_iff {x y : EuclideanSpace 𝕜 (Σ j : α, ι j)} :
    x = y ↔ ∀ j : α, blockSlice x j = blockSlice y j := by
  constructor
  · rintro rfl _; rfl
  · intro h
    ext ⟨j, i⟩
    exact congrArg (fun u : EuclideanSpace 𝕜 (ι j) ↦ u.ofLp i) (h j)

/-- Block slice extraction `x ↦ blockSlice x` is injective. -/
theorem blockSlice_injective :
    Function.Injective
      (blockSlice : EuclideanSpace 𝕜 (Σ j : α, ι j) → ∀ j : α, EuclideanSpace 𝕜 (ι j)) :=
  fun _ _ h ↦ blockSlice_ext_iff.mpr fun j ↦ congrFun h j

end Operations

section PiLpEquiv

variable (𝕜 : Type*) [RCLike 𝕜] {α : Type*} {ι : α → Type*}

/-- Linear equivalence identifying `EuclideanSpace 𝕜 (Σ j : α, ι j)` with the nested `PiLp`
space `PiLp q (fun j : α ↦ EuclideanSpace 𝕜 (ι j))`. -/
def blockPiLpEquiv (q : ℝ≥0∞) :
    EuclideanSpace 𝕜 (Σ j : α, ι j) ≃ₗ[𝕜] PiLp q (fun j : α ↦ EuclideanSpace 𝕜 (ι j)) where
  toFun x := WithLp.toLp q fun j : α ↦ blockSlice x j
  invFun f := WithLp.toLp 2 fun p : Σ j : α, ι j ↦ (f.ofLp p.1).ofLp p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end PiLpEquiv

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} {ι : α → Type*}

/-- Definitional equation for `EuclideanSpace.blockPiLpEquiv`. -/
theorem blockPiLpEquiv_def (q : ℝ≥0∞) (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockPiLpEquiv 𝕜 q x = WithLp.toLp q fun j : α ↦ blockSlice x j := rfl

@[simp, grind =]
theorem blockPiLpEquiv_apply (q : ℝ≥0∞) (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    (blockPiLpEquiv 𝕜 q x).ofLp j = blockSlice x j := rfl

@[simp, grind =]
theorem blockPiLpEquiv_symm_apply (q : ℝ≥0∞)
    (f : PiLp q (fun j : α ↦ EuclideanSpace 𝕜 (ι j))) (p : Σ j : α, ι j) :
    ((blockPiLpEquiv 𝕜 q).symm f).ofLp p = (f.ofLp p.1).ofLp p.2 := rfl

section Fintype

variable [Fintype α] [∀ j, Fintype (ι j)]

/-- The squared Euclidean norm decomposes as the sum of squared Euclidean norms of all blocks. -/
theorem norm_sq_eq_sum_norm_blockSlice_sq (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    ‖x‖ ^ 2 = ∑ j : α, ‖blockSlice x j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- The Euclidean inner product decomposes as the sum of block inner products. -/
theorem inner_eq_sum_inner_blockSlice (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    inner 𝕜 x y = ∑ j : α, inner 𝕜 (blockSlice x j) (blockSlice y j) := by
  simp only [PiLp.inner_apply, Fintype.sum_sigma]
  rfl

end Fintype

end BlockSlice

/-! ### Block Restriction, Block Support, and Block $\ell_0$-Norm -/

section BlockSupport

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} {ι : α → Type*}

/-- Restrict `x : EuclideanSpace 𝕜 (Σ j : α, ι j)` to blocks in `S : Finset α`, zeroing all
coordinates outside `S`. -/
def blockRestrict [DecidableEq α] (S : Finset α) (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    EuclideanSpace 𝕜 (Σ j : α, ι j) :=
  WithLp.toLp 2 fun p : Σ j : α, ι j ↦ if p.1 ∈ S then x.ofLp p else 0

/-- Definitional equation for `EuclideanSpace.blockRestrict`. -/
theorem blockRestrict_def [DecidableEq α] (S : Finset α) (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockRestrict S x = WithLp.toLp 2 fun p : Σ j : α, ι j ↦ if p.1 ∈ S then x.ofLp p else 0 :=
  rfl

@[simp, grind =]
theorem blockRestrict_apply [DecidableEq α] (S : Finset α) (x : EuclideanSpace 𝕜 (Σ j : α, ι j))
    (p : Σ j : α, ι j) :
    (blockRestrict S x).ofLp p = if p.1 ∈ S then x.ofLp p else 0 := rfl

@[simp, grind =]
theorem blockRestrict_empty [DecidableEq α] (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockRestrict (∅ : Finset α) x = 0 := by
  ext p; simp

@[simp, grind =]
theorem blockRestrict_univ [DecidableEq α] [Fintype α] (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockRestrict (Finset.univ : Finset α) x = x := by
  ext p; simp

@[simp, grind =]
theorem blockRestrict_zero [DecidableEq α] (S : Finset α) :
    blockRestrict S (0 : EuclideanSpace 𝕜 (Σ j : α, ι j)) = 0 := by
  ext p; simp

@[simp, grind =]
theorem blockRestrict_neg [DecidableEq α] (S : Finset α) (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockRestrict S (-x) = -blockRestrict S x := by
  ext p; by_cases hp : p.1 ∈ S <;> simp [hp]

/-- Block restriction commutes with vector addition. -/
theorem blockRestrict_add [DecidableEq α] (S : Finset α)
    (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockRestrict S (x + y) = blockRestrict S x + blockRestrict S y := by
  ext p; by_cases hp : p.1 ∈ S <;> simp [hp]

/-- Block restriction commutes with vector subtraction. -/
theorem blockRestrict_sub [DecidableEq α] (S : Finset α)
    (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockRestrict S (x - y) = blockRestrict S x - blockRestrict S y := by
  ext p; by_cases hp : p.1 ∈ S <;> simp [hp]

/-- Block restriction commutes with scalar multiplication. -/
theorem blockRestrict_smul [DecidableEq α] (S : Finset α) (c : 𝕜)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockRestrict S (c • x) = c • blockRestrict S x := by
  ext p; by_cases hp : p.1 ∈ S <;> simp [hp]

@[simp, grind =]
theorem blockSlice_blockRestrict [DecidableEq α] (S : Finset α)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    blockSlice (blockRestrict S x) j = if j ∈ S then blockSlice x j else 0 := by
  ext i
  by_cases hj : j ∈ S <;> simp [hj]

/-- Decomposition of a block-partitioned vector into its restrictions to `S` and `Sᶜ`. -/
theorem blockRestrict_add_compl [DecidableEq α] [Fintype α] (S : Finset α)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockRestrict S x + blockRestrict Sᶜ x = x := by
  ext p
  by_cases hp : p.1 ∈ S <;> simp [hp]

/-- Complementary block restrictions are orthogonal. -/
theorem inner_blockRestrict_compl [DecidableEq α] [Fintype α] [∀ j, Fintype (ι j)] (S : Finset α)
    (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    inner 𝕜 (blockRestrict S x) (blockRestrict Sᶜ y) = 0 := by
  rw [inner_eq_sum_inner_blockSlice]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j ∈ S <;> simp [hj]

variable [Fintype α]

/-- The finset of block indices `j : α` on which `blockSlice x j ≠ 0`. -/
noncomputable def blockSupport (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) : Finset α :=
  (Set.toFinite {j : α | blockSlice x j ≠ 0}).toFinset

/-- Definitional equation for `EuclideanSpace.blockSupport`. -/
theorem blockSupport_def (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockSupport x = (Set.toFinite {j : α | blockSlice x j ≠ 0}).toFinset := rfl

@[simp, grind =]
theorem mem_blockSupport_iff (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    j ∈ blockSupport x ↔ blockSlice x j ≠ 0 := by
  simp [blockSupport_def]

@[simp, grind =]
theorem blockSupport_zero :
    blockSupport (0 : EuclideanSpace 𝕜 (Σ j : α, ι j)) = ∅ := by
  ext j; simp

@[simp, grind =]
theorem blockSupport_neg (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockSupport (-x) = blockSupport x := by
  ext j; simp

/-- Nonzero scalar multiplication preserves `blockSupport`. -/
theorem blockSupport_smul_of_ne_zero {c : 𝕜} (hc : c ≠ 0)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockSupport (c • x) = blockSupport x := by
  ext j; simp [hc]

/-- Subadditivity of `blockSupport` under vector addition. -/
theorem blockSupport_add_subset [DecidableEq α] (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockSupport (x + y) ⊆ blockSupport x ∪ blockSupport y := by
  intro j hj
  rw [mem_blockSupport_iff, blockSlice_add] at hj
  rw [Finset.mem_union, mem_blockSupport_iff, mem_blockSupport_iff]
  by_contra h
  push Not at h
  exact hj (by simp [h.1, h.2])

/-- The block support of `blockRestrict S x` is contained in `S`. -/
theorem blockSupport_blockRestrict_subset [DecidableEq α] (S : Finset α)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockSupport (blockRestrict S x) ⊆ S := by
  intro j hj
  rw [mem_blockSupport_iff, blockSlice_blockRestrict] at hj
  by_contra hnot
  exact hj (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)

/-- If `blockSupport x ⊆ S`, then `blockRestrict S x = x`. -/
theorem blockRestrict_eq_self_of_blockSupport_subset [DecidableEq α] {S : Finset α}
    {x : EuclideanSpace 𝕜 (Σ j : α, ι j)} (hS : blockSupport x ⊆ S) :
    blockRestrict S x = x := by
  rw [blockSlice_ext_iff]
  intro j
  rw [blockSlice_blockRestrict]
  split_ifs with hj
  · rfl
  · have hnot : j ∉ blockSupport x := fun h ↦ hj (hS h)
    rw [mem_blockSupport_iff, not_not] at hnot
    exact hnot.symm

/-- If `blockSupport x ⊆ S`, then `blockRestrict Sᶜ x = 0`. -/
theorem blockRestrict_compl_eq_zero_of_blockSupport_subset [DecidableEq α] {S : Finset α}
    {x : EuclideanSpace 𝕜 (Σ j : α, ι j)} (hS : blockSupport x ⊆ S) :
    blockRestrict Sᶜ x = 0 := by
  have h := blockRestrict_add_compl S x
  rw [blockRestrict_eq_self_of_blockSupport_subset hS] at h
  exact add_left_cancel (h.trans (add_zero x).symm)

/-- The block $\ell_0$-norm `‖x‖_{2,0}`, defined as the number of nonzero blocks
`(blockSupport x).card`. -/
noncomputable def blockL0Norm (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) : ℕ :=
  (blockSupport x).card

/-- Definitional equation for `EuclideanSpace.blockL0Norm`. -/
theorem blockL0Norm_def (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockL0Norm x = (blockSupport x).card := rfl

@[simp, grind =]
theorem blockL0Norm_zero :
    blockL0Norm (0 : EuclideanSpace 𝕜 (Σ j : α, ι j)) = 0 := by
  simp [blockL0Norm_def]

@[simp, grind =]
theorem blockL0Norm_neg (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockL0Norm (-x) = blockL0Norm x := by
  simp [blockL0Norm_def]

/-- Nonzero scalar multiplication preserves `blockL0Norm`. -/
theorem blockL0Norm_smul_of_ne_zero {c : 𝕜} (hc : c ≠ 0)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockL0Norm (c • x) = blockL0Norm x := by
  simp [blockL0Norm_def, blockSupport_smul_of_ne_zero hc]

@[simp, grind =]
theorem blockL0Norm_eq_zero_iff (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockL0Norm x = 0 ↔ x = 0 := by
  rw [blockL0Norm_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, blockSlice_ext_iff]
  simp_rw [mem_blockSupport_iff, not_not, blockSlice_zero]

/-- Positive `blockL0Norm` characterizes nonzero vectors. -/
theorem blockL0Norm_pos_iff (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    0 < blockL0Norm x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, blockL0Norm_eq_zero_iff]

/-- `blockL0Norm x` never exceeds the total number of blocks `Fintype.card α`. -/
theorem blockL0Norm_le_card (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockL0Norm x ≤ Fintype.card α :=
  Finset.card_le_univ _

/-- Subadditivity of `blockL0Norm` under vector addition. -/
theorem blockL0Norm_add_le (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockL0Norm (x + y) ≤ blockL0Norm x + blockL0Norm y := by
  classical
  rw [blockL0Norm_def, blockL0Norm_def, blockL0Norm_def]
  exact (Finset.card_le_card (blockSupport_add_subset x y)).trans (Finset.card_union_le _ _)

/-- Restricting to `S` gives `blockL0Norm (blockRestrict S x) ≤ S.card`. -/
theorem blockL0Norm_blockRestrict_le [DecidableEq α] (S : Finset α)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockL0Norm (blockRestrict S x) ≤ S.card :=
  Finset.card_le_card (blockSupport_blockRestrict_subset S x)

end BlockSupport

/-! ### Mixed $\ell_2/\ell_q$-Norms (`blockLpNorm`) -/

section BlockLpNorm

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} {ι : α → Type*}
  [Fintype α] [∀ j, Fintype (ι j)]

/-- The mixed $\ell_2/\ell_q$-norm `‖x‖_{2,q}` on `EuclideanSpace 𝕜 (Σ j : α, ι j)` for any
exponent `q : ℝ≥0∞`:
- for `0 < q < ∞`, `‖x‖_{2,q} = (∑ j, ‖x[j]‖₂ ^ q) ^ (1 / q)`,
- for `q = ∞`, `‖x‖_{2,∞} = ⨆ j, ‖x[j]‖₂`,
- for `q = 0`, `‖x‖_{2,0} = (blockL0Norm x : ℝ)`. -/
noncomputable def blockLpNorm (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (q : ℝ≥0∞) : ℝ :=
  ‖blockPiLpEquiv 𝕜 q x‖

/-- Definitional equation for `EuclideanSpace.blockLpNorm`. -/
theorem blockLpNorm_def (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (q : ℝ≥0∞) :
    blockLpNorm x q = ‖blockPiLpEquiv 𝕜 q x‖ := rfl

/-- At `q = 0`, `blockLpNorm x 0` equals `(blockL0Norm x : ℝ)`. -/
theorem blockLpNorm_zero_exp (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x 0 = (blockL0Norm x : ℝ) := by
  rw [blockLpNorm_def, PiLp.norm_eq_card, blockL0Norm_def]
  congr 2
  ext j
  simp [blockPiLpEquiv_apply, mem_blockSupport_iff]

/-- At `q = ∞`, `blockLpNorm x ⊤ = ⨆ j, ‖blockSlice x j‖`. -/
theorem blockLpNorm_top (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x ⊤ = ⨆ j : α, ‖blockSlice x j‖ := by
  rw [blockLpNorm_def, PiLp.norm_eq_ciSup]
  rfl

/-- On nonempty block index types, `blockLpNorm x ⊤` is the finite maximum of block norms. -/
theorem blockLpNorm_top_eq_sup' [Nonempty α] (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x ⊤ = Finset.univ.sup' Finset.univ_nonempty fun j : α ↦ ‖blockSlice x j‖ := by
  rw [blockLpNorm_top]
  exact le_antisymm
    (ciSup_le fun j ↦ Finset.le_sup' (fun k : α ↦ ‖blockSlice x k‖) (Finset.mem_univ j))
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
      le_ciSup (Finite.bddAbove_range (fun k : α ↦ ‖blockSlice x k‖)) j)

/-- For `0 < q.toReal`, `blockLpNorm x q = (∑ j, ‖blockSlice x j‖ ^ q.toReal) ^ (1 / q.toReal)`. -/
theorem blockLpNorm_eq_sum {q : ℝ≥0∞} (hq : 0 < q.toReal)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x q = (∑ j : α, ‖blockSlice x j‖ ^ q.toReal) ^ (1 / q.toReal) := by
  rw [blockLpNorm_def, PiLp.norm_eq_sum hq]
  rfl

/-- At `q = 1`, `blockLpNorm x 1 = ∑ j, ‖blockSlice x j‖`. -/
theorem blockLpNorm_one_eq_sum (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x 1 = ∑ j : α, ‖blockSlice x j‖ := by
  simpa using blockLpNorm_eq_sum (q := 1) (by simp) x

/-- At `q = 2`, `blockLpNorm x 2 = ‖x‖`. -/
theorem blockLpNorm_two_eq_norm (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x 2 = ‖x‖ := by
  rw [blockLpNorm_eq_sum (q := 2) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← norm_sq_eq_sum_norm_blockSlice_sq, one_div]
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
  norm_num

@[simp, grind =]
theorem blockLpNorm_zero (q : ℝ≥0∞) :
    blockLpNorm (0 : EuclideanSpace 𝕜 (Σ j : α, ι j)) q = 0 := by
  rcases q.trichotomy with rfl | rfl | hq
  · rw [blockLpNorm_zero_exp]; simp
  · rw [blockLpNorm_top]; simp
  · rw [blockLpNorm_eq_sum hq]
    simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]

@[simp, grind =]
theorem blockLpNorm_neg (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (q : ℝ≥0∞) :
    blockLpNorm (-x) q = blockLpNorm x q := by
  rcases q.trichotomy with rfl | rfl | hq
  · rw [blockLpNorm_zero_exp, blockLpNorm_zero_exp]; simp
  · simp [blockLpNorm_top]
  · simp [blockLpNorm_eq_sum hq]

/-- Nonnegativity of `blockLpNorm x q` for every `q : ℝ≥0∞`. -/
theorem blockLpNorm_nonneg (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (q : ℝ≥0∞) :
    0 ≤ blockLpNorm x q := by
  rcases q.trichotomy with rfl | rfl | hq
  · rw [blockLpNorm_zero_exp]; positivity
  · rw [blockLpNorm_top]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [blockLpNorm_eq_sum hq]; positivity

/-- Positive homogeneity of `blockLpNorm · q` for every `0 < q`. -/
theorem blockLpNorm_smul {q : ℝ≥0∞} (hq : 0 < q) (c : 𝕜)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm (c • x) q = ‖c‖ * blockLpNorm x q := by
  rcases eq_or_ne q ⊤ with rfl | htop
  · rw [blockLpNorm_top, blockLpNorm_top, Real.mul_iSup_of_nonneg (norm_nonneg c)]
    simp [norm_smul]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    rw [blockLpNorm_eq_sum hqr, blockLpNorm_eq_sum hqr]
    simp_rw [blockSlice_smul, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
      ← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hqr.ne', Real.rpow_one]

/-- Definiteness of `blockLpNorm x q` for every `0 < q`. -/
theorem blockLpNorm_eq_zero_iff {q : ℝ≥0∞} (hq : 0 < q)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x q = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rw [blockSlice_ext_iff]
    intro j
    rcases eq_or_ne q ⊤ with rfl | htop
    · rw [blockLpNorm_top] at hx
      have hle : ‖blockSlice x j‖ ≤ ⨆ i : α, ‖blockSlice x i‖ :=
        le_ciSup (Finite.bddAbove_range (fun i : α ↦ ‖blockSlice x i‖)) j
      rw [hx] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
      rw [blockLpNorm_eq_sum hqr] at hx
      have hsum : ∑ i : α, ‖blockSlice x i‖ ^ q.toReal = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : α, ‖blockSlice x i‖ ^ q.toReal :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ by positivity) (Ne.symm hne)
        have hrpos : 0 < (∑ i : α, ‖blockSlice x i‖ ^ q.toReal) ^ (1 / q.toReal) := by positivity
        linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)] at hsum
      have hj := hsum j (Finset.mem_univ j)
      rw [Real.rpow_eq_zero (norm_nonneg _) hqr.ne'] at hj
      exact norm_eq_zero.mp hj
  · rintro rfl
    exact blockLpNorm_zero q

/-- Positivity of `blockLpNorm x q` for `0 < q` and `x ≠ 0`. -/
theorem blockLpNorm_pos_iff {q : ℝ≥0∞} (hq : 0 < q)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    0 < blockLpNorm x q ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (blockLpNorm_nonneg x q), ne_comm, ne_eq,
    blockLpNorm_eq_zero_iff hq]

/-- Triangle inequality for `blockLpNorm · q` when `1 ≤ q`. -/
theorem blockLpNorm_add_le {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm (x + y) q ≤ blockLpNorm x q + blockLpNorm y q := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rw [blockLpNorm_def, blockLpNorm_def, blockLpNorm_def, map_add]
  exact norm_add_le _ _

/-- Reverse triangle inequality for `blockLpNorm · q` when `1 ≤ q`. -/
theorem abs_blockLpNorm_sub_blockLpNorm_le {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x y : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    |blockLpNorm x q - blockLpNorm y q| ≤ blockLpNorm (x - y) q := by
  have : Fact (1 ≤ q) := ⟨hq⟩
  rw [blockLpNorm_def, blockLpNorm_def, blockLpNorm_def, map_sub]
  exact abs_norm_sub_norm_le _ _

/-- Each block's Euclidean norm is bounded above by `blockLpNorm x q` for `0 < q`. -/
theorem norm_blockSlice_le_blockLpNorm {q : ℝ≥0∞} (hq : 0 < q)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) (j : α) :
    ‖blockSlice x j‖ ≤ blockLpNorm x q := by
  rcases eq_or_ne q ⊤ with rfl | htop
  · rw [blockLpNorm_top]
    exact le_ciSup (Finite.bddAbove_range (fun i : α ↦ ‖blockSlice x i‖)) j
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    rw [blockLpNorm_eq_sum hqr]
    calc ‖blockSlice x j‖
        = (‖blockSlice x j‖ ^ q.toReal) ^ (1 / q.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hqr.ne', Real.rpow_one]
      _ ≤ (∑ i : α, ‖blockSlice x i‖ ^ q.toReal) ^ (1 / q.toReal) := by
          gcongr
          exact Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.mem_univ j)

/-- Exact $\ell_{2,1}$ norm splitting across a block subset `S` and its complement `Sᶜ`. -/
theorem blockLpNorm_blockRestrict_add_compl [DecidableEq α] (S : Finset α)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm (blockRestrict S x) 1 + blockLpNorm (blockRestrict Sᶜ x) 1 = blockLpNorm x 1 := by
  simp only [blockLpNorm_one_eq_sum, blockSlice_blockRestrict]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S <;> simp [hj]

/-- Block restriction does not increase `blockLpNorm · q` for `1 ≤ q`. -/
theorem blockLpNorm_blockRestrict_le [DecidableEq α] {q : ℝ≥0∞} (hq : 1 ≤ q) (S : Finset α)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm (blockRestrict S x) q ≤ blockLpNorm x q := by
  have h0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rcases eq_or_ne q ⊤ with rfl | htop
  · rw [blockLpNorm_top]
    by_cases hα : Nonempty α
    · refine ciSup_le fun j ↦ ?_
      rw [blockSlice_blockRestrict]
      split_ifs
      · exact norm_blockSlice_le_blockLpNorm h0 x j
      · rw [norm_zero]
        exact blockLpNorm_nonneg x ⊤
    · rw [not_nonempty_iff] at hα
      have hx0 : x = 0 := blockSlice_ext_iff.mpr fun j ↦ (hα.false j).elim
      subst hx0
      simp
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos h0.ne' htop
    rw [blockLpNorm_eq_sum hqr, blockLpNorm_eq_sum hqr]
    gcongr with j
    rw [blockSlice_blockRestrict]
    split_ifs
    · exact le_rfl
    · simp

/-- Block $\ell_{2,1}$–$\ell_{2,\infty}$ Hölder inequality:
`inner ℝ x y ≤ ‖x‖_{2,1} * ‖y‖_{2,\infty}`. -/
theorem inner_le_blockLpNorm_one_mul_top (x y : EuclideanSpace ℝ (Σ j : α, ι j)) :
    inner ℝ x y ≤ blockLpNorm x 1 * blockLpNorm y ⊤ := by
  rw [inner_eq_sum_inner_blockSlice, blockLpNorm_one_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc inner ℝ (blockSlice x j) (blockSlice y j)
      ≤ ‖blockSlice x j‖ * ‖blockSlice y j‖ := real_inner_le_norm _ _
    _ ≤ ‖blockSlice x j‖ * blockLpNorm y ⊤ := by
        gcongr
        exact norm_blockSlice_le_blockLpNorm (by simp) y j

/-- Monotonicity of `blockLpNorm x q` in the exponent: for `0 < q₁ ≤ q₂`,
`blockLpNorm x q₂ ≤ blockLpNorm x q₁`. -/
theorem blockLpNorm_le_of_exponent_le {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x q₂ ≤ blockLpNorm x q₁ := by
  rcases eq_or_ne q₂ ⊤ with rfl | htop₂
  · rw [blockLpNorm_top]
    by_cases hα : Nonempty α
    · exact ciSup_le fun j ↦ norm_blockSlice_le_blockLpNorm hq₁ x j
    · rw [not_nonempty_iff] at hα
      have hx0 : x = 0 := blockSlice_ext_iff.mpr fun j ↦ (hα.false j).elim
      subst hx0
      simp
  have hqr₁ : 0 < q₁.toReal := ENNReal.toReal_pos hq₁.ne' (ne_top_of_le_ne_top htop₂ hq)
  have hqr₂ : 0 < q₂.toReal := ENNReal.toReal_pos (hq₁.trans_le hq).ne' htop₂
  have hqr_le : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono htop₂ hq
  rw [blockLpNorm_eq_sum hqr₂, blockLpNorm_eq_sum hqr₁]
  by_cases hx : x = 0
  · subst hx
    simp [Real.zero_rpow hqr₁.ne', Real.zero_rpow hqr₂.ne',
      Real.zero_rpow (inv_ne_zero hqr₁.ne'), Real.zero_rpow (inv_ne_zero hqr₂.ne')]
  have hnorm_pos : 0 < (∑ j : α, ‖blockSlice x j‖ ^ q₁.toReal) ^ (1 / q₁.toReal) := by
    rw [← blockLpNorm_eq_sum hqr₁]
    exact (blockLpNorm_pos_iff hq₁ x).mpr hx
  set M := (∑ j : α, ‖blockSlice x j‖ ^ q₁.toReal) ^ (1 / q₁.toReal)
  have hle_M (j : α) : ‖blockSlice x j‖ ≤ M :=
    (norm_blockSlice_le_blockLpNorm hq₁ x j).trans_eq (blockLpNorm_eq_sum hqr₁ x)
  have hsum_le : ∑ j : α, (‖blockSlice x j‖ / M) ^ q₂.toReal ≤ 1 := by
    calc ∑ j : α, (‖blockSlice x j‖ / M) ^ q₂.toReal
        ≤ ∑ j : α, (‖blockSlice x j‖ / M) ^ q₁.toReal := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : ‖blockSlice x j‖ = 0
          · simp [hj, hqr₁.ne', hqr₂.ne']
          have hjpos : 0 < ‖blockSlice x j‖ / M :=
            div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj)) hnorm_pos
          have hjle : ‖blockSlice x j‖ / M ≤ 1 := (div_le_one hnorm_pos).mpr (hle_M j)
          exact Real.rpow_le_rpow_of_exponent_ge hjpos hjle hqr_le
      _ = 1 := by
          simp_rw [Real.div_rpow (norm_nonneg _) hnorm_pos.le, ← Finset.sum_div]
          have hMq : M ^ q₁.toReal = ∑ j : α, ‖blockSlice x j‖ ^ q₁.toReal := by
            rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              one_div_mul_cancel hqr₁.ne', Real.rpow_one]
          rw [hMq]
          exact div_self (Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) <| by
            by_contra hall
            push Not at hall
            apply hx
            rw [blockSlice_ext_iff]
            intro j
            have h0 := hall j (Finset.mem_univ j)
            have heq0 : ‖blockSlice x j‖ ^ q₁.toReal = 0 :=
              le_antisymm h0 (Real.rpow_nonneg (norm_nonneg _) _)
            rw [Real.rpow_eq_zero (norm_nonneg _) hqr₁.ne'] at heq0
            exact norm_eq_zero.mp heq0).ne'
  have hle_sum : ∑ j : α, ‖blockSlice x j‖ ^ q₂.toReal ≤ M ^ q₂.toReal := by
    calc ∑ j : α, ‖blockSlice x j‖ ^ q₂.toReal
        = (∑ j : α, (‖blockSlice x j‖ / M) ^ q₂.toReal) * M ^ q₂.toReal := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.div_rpow (norm_nonneg _) hnorm_pos.le,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hnorm_pos _).ne']
      _ ≤ 1 * M ^ q₂.toReal := by gcongr
      _ = M ^ q₂.toReal := one_mul _
  calc (∑ j : α, ‖blockSlice x j‖ ^ q₂.toReal) ^ (1 / q₂.toReal)
      ≤ (M ^ q₂.toReal) ^ (1 / q₂.toReal) := by gcongr
    _ = M := by rw [← Real.rpow_mul hnorm_pos.le, mul_one_div_cancel hqr₂.ne', Real.rpow_one]

/-- Support-cardinality Hölder bound: for any `1 ≤ q` and any finset `S` containing
`blockSupport x`, `‖x‖_{2,1} ≤ (S.card : ℝ) ^ (1 - 1 / q.toReal) * ‖x‖_{2,q}` (including `q = ∞`,
where `1 - 1 / ⊤.toReal = 1`). -/
theorem blockLpNorm_one_le_card_rpow_mul_blockLpNorm_of_subset {q : ℝ≥0∞}
    (hq : 1 ≤ q) {S : Finset α} (x : EuclideanSpace 𝕜 (Σ j : α, ι j))
    (hS : blockSupport x ⊆ S) :
    blockLpNorm x 1 ≤ (S.card : ℝ) ^ (1 - 1 / q.toReal) * blockLpNorm x q := by
  have hsum_S : blockLpNorm x 1 = ∑ j ∈ S, ‖blockSlice x j‖ := by
    rw [blockLpNorm_one_eq_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnot : j ∉ blockSupport x := fun h ↦ hj (hS h)
    rw [mem_blockSupport_iff, not_not] at hnot
    simp [hnot]
  rw [hsum_S]
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp [hsum_S]
  rcases eq_or_ne q ⊤ with rfl | htop
  · simp only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_one]
    calc ∑ j ∈ S, ‖blockSlice x j‖
        ≤ ∑ _ ∈ S, blockLpNorm x ⊤ :=
          Finset.sum_le_sum fun j _ ↦ norm_blockSlice_le_blockLpNorm (by simp) x j
      _ = (S.card : ℝ) * blockLpNorm x ⊤ := by rw [Finset.sum_const, nsmul_eq_mul]
  · have hqr : 1 < q.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono htop hq1
    have hconj : q.toReal.HolderConjugate (q.toReal / (q.toReal - 1)) :=
      Real.HolderConjugate.conjExponent hqr
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg hconj.symm
      (s := S) (f := fun _ : α ↦ (1 : ℝ)) (g := fun j : α ↦ ‖blockSlice x j‖)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ norm_nonneg _)
    simp only [one_mul, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] at hholder
    have hexp : 1 / (q.toReal / (q.toReal - 1)) = 1 - 1 / q.toReal := by
      field_simp [hqr.ne']
    rw [hexp] at hholder
    refine hholder.trans ?_
    rw [blockLpNorm_eq_sum (zero_lt_one.trans hqr)]
    gcongr
    exact Finset.subset_univ S

/-- Block-support cardinality Hölder bound: for any `1 ≤ q`,
`‖x‖_{2,1} ≤ (blockL0Norm x : ℝ) ^ (1 - 1 / q.toReal) * ‖x‖_{2,q}`. -/
theorem blockLpNorm_one_le_card_rpow_mul_blockLpNorm {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x : EuclideanSpace 𝕜 (Σ j : α, ι j)) :
    blockLpNorm x 1 ≤ (blockL0Norm x : ℝ) ^ (1 - 1 / q.toReal) * blockLpNorm x q :=
  blockLpNorm_one_le_card_rpow_mul_blockLpNorm_of_subset hq x Finset.Subset.rfl

/-- Convexity of `x ↦ blockLpNorm x q` on `EuclideanSpace ℝ (Σ j : α, ι j)` for `1 ≤ q`. -/
theorem convexOn_blockLpNorm {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Σ j : α, ι j) ↦ blockLpNorm x q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  have h0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  calc blockLpNorm (a • x + b • y) q
      ≤ blockLpNorm (a • x) q + blockLpNorm (b • y) q := blockLpNorm_add_le hq _ _
    _ = ‖a‖ * blockLpNorm x q + ‖b‖ * blockLpNorm y q := by
        rw [blockLpNorm_smul h0, blockLpNorm_smul h0]
    _ = a • blockLpNorm x q + b • blockLpNorm y q := by
        rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul, smul_eq_mul]

/-- Continuity of `x ↦ blockLpNorm x q` on `EuclideanSpace ℝ (Σ j : α, ι j)` for `1 ≤ q`. -/
theorem continuous_blockLpNorm {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Continuous (fun x : EuclideanSpace ℝ (Σ j : α, ι j) ↦ blockLpNorm x q) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hcard : 0 ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  refine ⟨ε / (Fintype.card α + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have hbound : blockLpNorm (y - x) q ≤ (Fintype.card α : ℝ) * ‖y - x‖ := by
    calc blockLpNorm (y - x) q
        ≤ blockLpNorm (y - x) 1 := blockLpNorm_le_of_exponent_le (by simp) hq (y - x)
      _ = ∑ j : α, ‖blockSlice (y - x) j‖ := blockLpNorm_one_eq_sum (y - x)
      _ ≤ ∑ _ : α, ‖y - x‖ := Finset.sum_le_sum fun j _ ↦
          (norm_blockSlice_le_blockLpNorm (by simp) (y - x) j).trans_eq
            (blockLpNorm_two_eq_norm (y - x))
      _ = (Fintype.card α : ℝ) * ‖y - x‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc |blockLpNorm y q - blockLpNorm x q|
      ≤ blockLpNorm (y - x) q := abs_blockLpNorm_sub_blockLpNorm_le hq y x
    _ ≤ (Fintype.card α : ℝ) * ‖y - x‖ := hbound
    _ < (Fintype.card α + 1) * (ε / (Fintype.card α + 1)) := by
        gcongr
        linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

end BlockLpNorm

/-! ### Fréchet Differentiability and Subgradients of `blockLpNorm` -/

section Subgradient

section TopSubgradDef

variable {α : Type*} {ι : α → Type*} [DecidableEq α] [∀ j, Fintype (ι j)]

/-- Subgradient vector for `‖·‖_{2,∞}` at `x ≠ 0` supported on an attaining block `j₀` where
`‖blockSlice x j₀‖ = blockLpNorm x ⊤`. -/
noncomputable def blockTopSubgrad (x : EuclideanSpace ℝ (Σ j : α, ι j)) (j₀ : α) :
    EuclideanSpace ℝ (Σ j : α, ι j) :=
  WithLp.toLp 2 fun p : Σ j : α, ι j ↦
    if p.1 = j₀ then (1 / ‖blockSlice x j₀‖) * x.ofLp p else 0

/-- Definitional equation for `EuclideanSpace.blockTopSubgrad`. -/
theorem blockTopSubgrad_def (x : EuclideanSpace ℝ (Σ j : α, ι j)) (j₀ : α) :
    blockTopSubgrad x j₀ =
      WithLp.toLp 2 fun p : Σ j : α, ι j ↦
        if p.1 = j₀ then (1 / ‖blockSlice x j₀‖) * x.ofLp p else 0 :=
  rfl

@[simp, grind =]
theorem blockTopSubgrad_apply (x : EuclideanSpace ℝ (Σ j : α, ι j)) (j₀ : α)
    (p : Σ j : α, ι j) :
    (blockTopSubgrad x j₀).ofLp p =
      if p.1 = j₀ then (1 / ‖blockSlice x j₀‖) * x.ofLp p else 0 :=
  rfl

end TopSubgradDef

variable {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]

private noncomputable def blockSliceCLM (j : α) :
    EuclideanSpace ℝ (Σ k : α, ι k) →L[ℝ] EuclideanSpace ℝ (ι j) :=
  { toFun := fun x ↦ blockSlice x j
    map_add' := fun x y ↦ blockSlice_add x y j
    map_smul' := fun c x ↦ blockSlice_smul c x j
    cont := LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun x ↦ blockSlice x j
         map_add' := fun x y ↦ blockSlice_add x y j
         map_smul' := fun c x ↦ blockSlice_smul c x j } :
        EuclideanSpace ℝ (Σ k : α, ι k) →ₗ[ℝ] EuclideanSpace ℝ (ι j)) }

@[simp]
private lemma blockSliceCLM_apply (j : α) (x : EuclideanSpace ℝ (Σ k : α, ι k)) :
    blockSliceCLM j x = blockSlice x j := rfl

private lemma hasFDerivAt_rpow_norm_blockSlice {q : ℝ} (hq : 1 < q)
    (x : EuclideanSpace ℝ (Σ k : α, ι k)) (j : α) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Σ k : α, ι k) ↦ ‖blockSlice y j‖ ^ q)
      ((q * ‖blockSlice x j‖ ^ (q - 2)) •
        (innerSL ℝ (blockSlice x j)).comp (blockSliceCLM j)) x := by
  by_cases hx : blockSlice x j = 0
  · have hzero : (q * ‖blockSlice x j‖ ^ (q - 2)) •
        (innerSL ℝ (blockSlice x j)).comp (blockSliceCLM j) = 0 := by
      simp [hx]
    rw [hzero, hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0q : (0 : ℝ) ^ q = 0 := Real.zero_rpow (by linarith)
    have hbound : ∀ h : EuclideanSpace ℝ (Σ k : α, ι k),
        ‖‖blockSlice (x + h) j‖ ^ q - ‖blockSlice x j‖ ^ q - 0‖ ≤
          ‖h‖ ^ (q - 1) * ‖h‖ := fun h ↦ by
      rw [blockSlice_add, hx, zero_add, norm_zero, h0q, sub_zero, sub_zero,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hle : ‖blockSlice h j‖ ≤ ‖h‖ :=
        (norm_blockSlice_le_blockLpNorm (by simp) h j).trans_eq (blockLpNorm_two_eq_norm h)
      calc ‖blockSlice h j‖ ^ q
          ≤ ‖h‖ ^ q := Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)
        _ = ‖h‖ ^ (q - 1 + 1) := by ring_nf
        _ = ‖h‖ ^ (q - 1) * ‖h‖ := Real.rpow_add_one' (norm_nonneg h) (by linarith)
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have htend :
        Tendsto (fun h : EuclideanSpace ℝ (Σ k : α, ι k) ↦ ‖h‖ ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      have hcont :
          Continuous (fun h : EuclideanSpace ℝ (Σ k : α, ι k) ↦ ‖h‖ ^ (q - 1)) :=
        Continuous.rpow_const continuous_norm fun _ ↦ Or.inr (by linarith)
      simpa [Real.zero_rpow (by linarith : q - 1 ≠ 0)] using hcont.tendsto 0
    exact (htend.eventually (gt_mem_nhds hc)).mono fun h hh ↦
      (hbound h).trans (mul_le_mul_of_nonneg_right hh.le (norm_nonneg h))
  · have hsq_pos : 0 < ‖blockSlice x j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hsq_deriv :
        HasFDerivAt (fun y : EuclideanSpace ℝ (Σ k : α, ι k) ↦ ‖blockSlice y j‖ ^ 2)
          ((2 : ℝ) • (innerSL ℝ (blockSlice x j)).comp (blockSliceCLM j)) x := by
      have hinner : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Σ k : α, ι k) ↦
            inner ℝ (blockSlice y j) (blockSlice y j))
          ((fderivInnerCLM ℝ (blockSlice x j, blockSlice x j)).comp
            ((blockSliceCLM j).prod (blockSliceCLM j))) x :=
        (blockSliceCLM j).hasFDerivAt.inner ℝ (blockSliceCLM j).hasFDerivAt
      have heq_fun : (fun y : EuclideanSpace ℝ (Σ k : α, ι k) ↦ ‖blockSlice y j‖ ^ 2) =
          fun y ↦ inner ℝ (blockSlice y j) (blockSlice y j) := by
        ext y; rw [real_inner_self_eq_norm_sq]
      rw [heq_fun]
      refine hinner.congr_fderiv ?_
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, smul_apply, blockSliceCLM_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm (blockSlice h j) (blockSlice x j)]
      ring
    have hrpow :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hsq_pos.ne' (q / 2)).hasDerivAt.comp_hasFDerivAt x
        hsq_deriv
    have heq_rpow :
        (fun y : EuclideanSpace ℝ (Σ k : α, ι k) ↦ ‖blockSlice y j‖ ^ q) =
          (fun t : ℝ ↦ t ^ (q / 2)) ∘
            (fun y : EuclideanSpace ℝ (Σ k : α, ι k) ↦ ‖blockSlice y j‖ ^ 2) := by
      ext y
      simp only [Function.comp_apply]
      rw [← Real.rpow_two ‖blockSlice y j‖, ← Real.rpow_mul (norm_nonneg _),
        mul_div_cancel₀ q two_ne_zero]
    rw [heq_rpow]
    refine hrpow.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    rw [← Real.rpow_two ‖blockSlice x j‖, ← Real.rpow_mul (norm_nonneg _)]
    have hexp : (2 : ℝ) * (q / 2 - 1) = q - 2 := by ring
    rw [hexp]
    ring

/-- The Euclidean gradient `∇ ‖x‖_{2,q}` for `1 < q < ∞` and `x ≠ 0`, given coordinatewise by
`‖x‖_{2,q}^{1 - q} * ‖x[j]‖₂^{q - 2} * x_{(j, i)}`. -/
noncomputable def blockLpNormGrad (x : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ) :
    EuclideanSpace ℝ (Σ j : α, ι j) :=
  WithLp.toLp 2 fun p : Σ j : α, ι j ↦
    blockLpNorm x (ENNReal.ofReal q) ^ (1 - q) * ‖blockSlice x p.1‖ ^ (q - 2) * x.ofLp p

/-- Definitional equation for `EuclideanSpace.blockLpNormGrad`. -/
theorem blockLpNormGrad_def (x : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ) :
    blockLpNormGrad x q =
      WithLp.toLp 2 fun p : Σ j : α, ι j ↦
        blockLpNorm x (ENNReal.ofReal q) ^ (1 - q) * ‖blockSlice x p.1‖ ^ (q - 2) * x.ofLp p :=
  rfl

@[simp, grind =]
theorem blockLpNormGrad_apply (x : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ) (p : Σ j : α, ι j) :
    (blockLpNormGrad x q).ofLp p =
      blockLpNorm x (ENNReal.ofReal q) ^ (1 - q) * ‖blockSlice x p.1‖ ^ (q - 2) * x.ofLp p :=
  rfl

private lemma blockSlice_blockLpNormGrad (x : EuclideanSpace ℝ (Σ j : α, ι j)) (q : ℝ) (j : α) :
    blockSlice (blockLpNormGrad x q) j =
      (blockLpNorm x (ENNReal.ofReal q) ^ (1 - q) * ‖blockSlice x j‖ ^ (q - 2)) •
        blockSlice x j := by
  ext i
  simp [mul_assoc]

/-- Euler's homogeneity identity: `inner ℝ (blockLpNormGrad x q) x = ‖x‖_{2,q}` for `1 < q`
and `x ≠ 0`. -/
theorem inner_blockLpNormGrad_self {q : ℝ} (hq : 1 < q)
    {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) :
    inner ℝ (blockLpNormGrad x q) x = blockLpNorm x (ENNReal.ofReal q) := by
  have hq0 : 0 < q := by linarith
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hqpos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq0
  have hnorm_pos : 0 < blockLpNorm x (ENNReal.ofReal q) :=
    (blockLpNorm_pos_iff hqpos x).mpr hx
  rw [inner_eq_sum_inner_blockSlice]
  have hterm (j : α) :
      inner ℝ (blockSlice (blockLpNormGrad x q) j) (blockSlice x j) =
        blockLpNorm x (ENNReal.ofReal q) ^ (1 - q) * ‖blockSlice x j‖ ^ q := by
    rw [blockSlice_blockLpNormGrad, real_inner_smul_left, real_inner_self_eq_norm_sq]
    by_cases hj : blockSlice x j = 0
    · simp [hj, hq0.ne']
    · have hjpos : 0 < ‖blockSlice x j‖ := norm_pos_iff.mpr hj
      have hpow : ‖blockSlice x j‖ ^ (q - 2) * ‖blockSlice x j‖ ^ 2 = ‖blockSlice x j‖ ^ q := by
        rw [← Real.rpow_two ‖blockSlice x j‖, ← Real.rpow_add hjpos]
        congr 1
        ring
      rw [mul_assoc, hpow]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : (∑ j : α, ‖blockSlice x j‖ ^ q) = blockLpNorm x (ENNReal.ofReal q) ^ q := by
    have hb := blockLpNorm_eq_sum (𝕜 := ℝ) (q := ENNReal.ofReal q) (by simpa [hqr] using hq0) x
    rw [hqr] at hb
    rw [hb, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  rw [hsum, ← Real.rpow_add hnorm_pos, sub_add_cancel, Real.rpow_one]

/-- Fréchet differentiability of `y ↦ blockLpNorm y (ENNReal.ofReal q)` at any `x ≠ 0` for
`1 < q < ∞`. -/
theorem hasFDerivAt_blockLpNorm {q : ℝ} (hq : 1 < q)
    {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Σ j : α, ι j) ↦ blockLpNorm y (ENNReal.ofReal q))
      (innerSL ℝ (blockLpNormGrad x q)) x := by
  have hq0 : 0 < q := by linarith
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hqpos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq0
  have hnorm_pos : 0 < blockLpNorm x (ENNReal.ofReal q) :=
    (blockLpNorm_pos_iff hqpos x).mpr hx
  have hsum_fn :
      (fun y : EuclideanSpace ℝ (Σ j : α, ι j) ↦ ∑ j : α, ‖blockSlice y j‖ ^ q) =
        ∑ j ∈ (Finset.univ : Finset α),
          fun y : EuclideanSpace ℝ (Σ j : α, ι j) ↦ ‖blockSlice y j‖ ^ q := by
    ext y; simp
  have hsum_deriv :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Σ j : α, ι j) ↦ ∑ j : α, ‖blockSlice y j‖ ^ q)
        (∑ j : α, (q * ‖blockSlice x j‖ ^ (q - 2)) •
          (innerSL ℝ (blockSlice x j)).comp (blockSliceCLM j)) x := by
    rw [hsum_fn]
    exact HasFDerivAt.sum fun j _ ↦ hasFDerivAt_rpow_norm_blockSlice hq x j
  have hsum_eq : (∑ j : α, ‖blockSlice x j‖ ^ q) = blockLpNorm x (ENNReal.ofReal q) ^ q := by
    have hb := blockLpNorm_eq_sum (𝕜 := ℝ) (q := ENNReal.ofReal q) (by simpa [hqr] using hq0) x
    rw [hqr] at hb
    rw [hb, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hsum_pos : 0 < ∑ j : α, ‖blockSlice x j‖ ^ q := by
    rw [hsum_eq]; positivity
  have hcomp :=
    (Real.hasStrictDerivAt_rpow_const_of_ne hsum_pos.ne' (1 / q)).hasDerivAt.comp_hasFDerivAt x
      hsum_deriv
  have heq_fun :
      (fun y : EuclideanSpace ℝ (Σ j : α, ι j) ↦ blockLpNorm y (ENNReal.ofReal q)) =
        fun y ↦ (∑ j : α, ‖blockSlice y j‖ ^ q) ^ (1 / q) := by
    ext y
    have hb := blockLpNorm_eq_sum (𝕜 := ℝ) (q := ENNReal.ofReal q) (by simpa [hqr] using hq0) y
    simpa [hqr] using hb
  rw [heq_fun]
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    blockSliceCLM_apply, innerSL_apply_apply, smul_eq_mul]
  rw [inner_eq_sum_inner_blockSlice]
  have hterm (j : α) :
      inner ℝ (blockSlice (blockLpNormGrad x q) j) (blockSlice h j) =
        blockLpNorm x (ENNReal.ofReal q) ^ (1 - q) * ‖blockSlice x j‖ ^ (q - 2) *
          inner ℝ (blockSlice x j) (blockSlice h j) := by
    rw [blockSlice_blockLpNormGrad, real_inner_smul_left]
  simp_rw [hterm]
  rw [hsum_eq, ← Real.rpow_mul hnorm_pos.le, mul_sub, mul_one, mul_one_div_cancel hq0.ne',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hq0.ne']

/-- Supporting hyperplane inequality for `blockLpNorm · (ENNReal.ofReal q)` when `1 < q` and
`x ≠ 0`: `‖y‖_{2,q} ≥ ‖x‖_{2,q} + inner ℝ (blockLpNormGrad x q) (y - x)`. -/
theorem blockLpNorm_ge_add_inner_blockLpNormGrad {q : ℝ} (hq : 1 < q)
    {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0)
    (y : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockLpNorm y (ENNReal.ofReal q) ≥
      blockLpNorm x (ENNReal.ofReal q) + inner ℝ (blockLpNormGrad x q) (y - x) := by
  have hq0 : 0 < q := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq.le
  set f : EuclideanSpace ℝ (Σ j : α, ι j) → ℝ := fun z ↦ blockLpNorm z (ENNReal.ofReal q)
  have hconv : ConvexOn ℝ Set.univ f := convexOn_blockLpNorm hq1
  have hfd : HasFDerivAt f (innerSL ℝ (blockLpNormGrad x q)) x := hasFDerivAt_blockLpNorm hq hx
  have hderiv :
      HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x)))
        (inner ℝ (blockLpNormGrad x q) (y - x)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y - x) |>.const_add x
    have hfd0 :
        HasFDerivAt f (innerSL ℝ (blockLpNormGrad x q)) (x + (0 : ℝ) • (y - x)) := by
      simpa using hfd
    have hcomp := hfd0.comp_hasDerivAt 0 hline
    rw [innerSL_apply_apply] at hcomp
    exact hcomp
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x)) (𝓝[>] 0)
      (𝓝 (inner ℝ (blockLpNormGrad x q) (y - x))) := by
    have hs := hderiv.tendsto_slope_zero_right
    simpa [slope_def_field, div_eq_inv_mul] using hs
  have hlt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    refine (eventually_mem_nhdsWithin.and hlt1).mono fun t ⟨ht0, ht1⟩ ↦ ?_
    rw [Set.mem_Ioi] at ht0
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hcv := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith) ht0.le (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcv
    rw [inv_mul_le_iff₀ ht0]
    linarith
  linarith [le_of_tendsto htend hle_ev]

/-- Subgradient inequality for `blockLpNorm · ⊤`: if `‖blockSlice x j₀‖ = blockLpNorm x ⊤` with
`x ≠ 0`, then `‖y‖_{2,∞} ≥ ‖x‖_{2,∞} + inner ℝ (blockTopSubgrad x j₀) (y - x)` for all `y`. -/
theorem blockLpNorm_top_ge_add_inner_blockTopSubgrad [DecidableEq α]
    {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) {j₀ : α}
    (hj₀ : ‖blockSlice x j₀‖ = blockLpNorm x ⊤)
    (y : EuclideanSpace ℝ (Σ j : α, ι j)) :
    blockLpNorm y ⊤ ≥ blockLpNorm x ⊤ + inner ℝ (blockTopSubgrad x j₀) (y - x) := by
  have htop_pos : 0 < ‖blockSlice x j₀‖ := by
    rw [hj₀]
    exact (blockLpNorm_pos_iff (by simp) x).mpr hx
  have hslice_sub : blockSlice (blockTopSubgrad x j₀) j₀ =
      (1 / ‖blockSlice x j₀‖) • blockSlice x j₀ := by
    ext i; simp [blockSlice_apply]
  have hslice_ne : ∀ j ≠ j₀, blockSlice (blockTopSubgrad x j₀) j = 0 := by
    intro j hj
    ext i; simp [hj]
  have hinner_self : inner ℝ (blockTopSubgrad x j₀) x = blockLpNorm x ⊤ := by
    rw [inner_eq_sum_inner_blockSlice, Finset.sum_eq_single j₀]
    · rw [hslice_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        one_div_mul_eq_div, sq, mul_div_cancel_right₀ _ htop_pos.ne', hj₀]
    · intro j _ hj
      rw [hslice_ne j hj, inner_zero_left]
    · intro hnot
      exact (hnot (Finset.mem_univ j₀)).elim
  have hinner_y : inner ℝ (blockTopSubgrad x j₀) y ≤ blockLpNorm y ⊤ := by
    rw [inner_eq_sum_inner_blockSlice, Finset.sum_eq_single j₀]
    · rw [hslice_sub, inner_smul_left, RCLike.conj_to_real]
      calc (1 / ‖blockSlice x j₀‖) * inner ℝ (blockSlice x j₀) (blockSlice y j₀)
          ≤ (1 / ‖blockSlice x j₀‖) * (‖blockSlice x j₀‖ * ‖blockSlice y j₀‖) := by
            gcongr
            exact real_inner_le_norm _ _
        _ = ‖blockSlice y j₀‖ := by
            rw [← mul_assoc, one_div_mul_cancel htop_pos.ne', one_mul]
        _ ≤ blockLpNorm y ⊤ := norm_blockSlice_le_blockLpNorm (by simp) y j₀
    · intro j _ hj
      rw [hslice_ne j hj, inner_zero_left]
    · intro hnot
      exact (hnot (Finset.mem_univ j₀)).elim
  rw [inner_sub_right, hinner_self]
  linarith

end Subgradient

/-! ### Isometric Equivalences and Uniform Block Partitions -/

section IsometricBridges

section Equivs

section ExplicitScalar

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Reindexing along any equivalence `e : ι₁ ≃ ι₂` induces a linear isometry equivalence between
`EuclideanSpace 𝕜 ι₁` and `EuclideanSpace 𝕜 ι₂`. -/
def equivLinearIsometryEquiv {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) :
    EuclideanSpace 𝕜 ι₁ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι₂ where
  toFun x := WithLp.toLp 2 fun j : ι₂ ↦ x.ofLp (e.symm j)
  invFun y := WithLp.toLp 2 fun i : ι₁ ↦ y.ofLp (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact e.symm.sum_comp fun i ↦ ‖x.ofLp i‖ ^ 2

end ExplicitScalar

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Definitional equation for `EuclideanSpace.equivLinearIsometryEquiv`. -/
theorem equivLinearIsometryEquiv_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (x : EuclideanSpace 𝕜 ι₁) :
    equivLinearIsometryEquiv 𝕜 e x = WithLp.toLp 2 fun j : ι₂ ↦ x.ofLp (e.symm j) := rfl

@[simp, grind =]
theorem equivLinearIsometryEquiv_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (x : EuclideanSpace 𝕜 ι₁) (j : ι₂) :
    (equivLinearIsometryEquiv 𝕜 e x).ofLp j = x.ofLp (e.symm j) := rfl

@[simp, grind =]
theorem equivLinearIsometryEquiv_symm_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (y : EuclideanSpace 𝕜 ι₂) (i : ι₁) :
    ((equivLinearIsometryEquiv 𝕜 e).symm y).ofLp i = y.ofLp (e i) := rfl

end Equivs

section ExplicitDerived

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Canonical linear isometry equivalence between `EuclideanSpace 𝕜 (Σ j : Fin M, Fin (d j))` and
`EuclideanSpace 𝕜 (Fin (∑ j, d j))` via `finSigmaFinEquiv`. -/
def finSigmaLinearIsometryEquiv {M : ℕ} (d : Fin M → ℕ) :
    EuclideanSpace 𝕜 (Σ j : Fin M, Fin (d j)) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (∑ j, d j)) :=
  equivLinearIsometryEquiv 𝕜 finSigmaFinEquiv

/-- Canonical linear isometry equivalence between dependent uniform blocks
`EuclideanSpace 𝕜 (Σ _ : α, m)` and product blocks `EuclideanSpace 𝕜 (α × m)`. -/
def sigmaProdLinearIsometryEquiv (α m : Type*)
    [Fintype α] [Fintype m] :
    EuclideanSpace 𝕜 (Σ _ : α, m) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (α × m) :=
  equivLinearIsometryEquiv 𝕜 (Equiv.sigmaEquivProd α m)

/-- Canonical linear isometry equivalence between `EuclideanSpace 𝕜 (Fin M × Fin d)` and
`EuclideanSpace 𝕜 (Fin (M * d))` via `finProdFinEquiv`. -/
def finProdLinearIsometryEquiv (M d : ℕ) :
    EuclideanSpace 𝕜 (Fin M × Fin d) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (M * d)) :=
  equivLinearIsometryEquiv 𝕜 finProdFinEquiv

end ExplicitDerived

section ProdOps

variable {𝕜 α m : Type*}

/-- Extract the `j`-th uniform block `EuclideanSpace 𝕜 m` of `x : EuclideanSpace 𝕜 (α × m)`. -/
def prodBlockSlice (x : EuclideanSpace 𝕜 (α × m)) (j : α) :
    EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 fun i : m ↦ x.ofLp (j, i)

/-- Definitional equation for `EuclideanSpace.prodBlockSlice`. -/
theorem prodBlockSlice_def (x : EuclideanSpace 𝕜 (α × m)) (j : α) :
    prodBlockSlice x j = WithLp.toLp 2 fun i : m ↦ x.ofLp (j, i) := rfl

@[simp, grind =]
theorem prodBlockSlice_apply (x : EuclideanSpace 𝕜 (α × m)) (j : α) (i : m) :
    (prodBlockSlice x j).ofLp i = x.ofLp (j, i) := rfl

@[simp, grind =]
theorem prodBlockSlice_zero [AddCommGroup 𝕜] (j : α) :
    prodBlockSlice (0 : EuclideanSpace 𝕜 (α × m)) j = 0 := rfl

@[simp, grind =]
theorem prodBlockSlice_neg [AddCommGroup 𝕜] (x : EuclideanSpace 𝕜 (α × m)) (j : α) :
    prodBlockSlice (-x) j = -prodBlockSlice x j := rfl

@[simp, grind =]
theorem prodBlockSlice_add [AddCommGroup 𝕜] (x y : EuclideanSpace 𝕜 (α × m)) (j : α) :
    prodBlockSlice (x + y) j = prodBlockSlice x j + prodBlockSlice y j := rfl

@[simp, grind =]
theorem prodBlockSlice_sub [AddCommGroup 𝕜] (x y : EuclideanSpace 𝕜 (α × m)) (j : α) :
    prodBlockSlice (x - y) j = prodBlockSlice x j - prodBlockSlice y j := rfl

@[simp, grind =]
theorem prodBlockSlice_smul {R : Type*} [SMul R 𝕜] (c : R)
    (x : EuclideanSpace 𝕜 (α × m)) (j : α) :
    prodBlockSlice (c • x) j = c • prodBlockSlice x j := rfl

end ProdOps

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Uniform block slices coincide with dependent block slices under
`sigmaProdLinearIsometryEquiv`. -/
theorem prodBlockSlice_eq_blockSlice {α m : Type*} [Fintype α] [Fintype m]
    (x : EuclideanSpace 𝕜 (α × m)) (j : α) :
    prodBlockSlice x j = blockSlice ((sigmaProdLinearIsometryEquiv 𝕜 α m).symm x) j := rfl

/-- Restrict `x : EuclideanSpace 𝕜 (α × m)` to uniform blocks in `S : Finset α`. -/
def prodBlockRestrict {α m : Type*} [DecidableEq α] (S : Finset α)
    (x : EuclideanSpace 𝕜 (α × m)) : EuclideanSpace 𝕜 (α × m) :=
  WithLp.toLp 2 fun p : α × m ↦ if p.1 ∈ S then x.ofLp p else 0

/-- Definitional equation for `EuclideanSpace.prodBlockRestrict`. -/
theorem prodBlockRestrict_def {α m : Type*} [DecidableEq α] (S : Finset α)
    (x : EuclideanSpace 𝕜 (α × m)) :
    prodBlockRestrict S x = WithLp.toLp 2 fun p : α × m ↦ if p.1 ∈ S then x.ofLp p else 0 :=
  rfl

@[simp, grind =]
theorem prodBlockRestrict_apply {α m : Type*} [DecidableEq α] (S : Finset α)
    (x : EuclideanSpace 𝕜 (α × m)) (p : α × m) :
    (prodBlockRestrict S x).ofLp p = if p.1 ∈ S then x.ofLp p else 0 := rfl

/-- Uniform block support of `x : EuclideanSpace 𝕜 (α × m)`. -/
noncomputable def prodBlockSupport {α m : Type*} [Fintype α] (x : EuclideanSpace 𝕜 (α × m)) :
    Finset α :=
  (Set.toFinite {j : α | prodBlockSlice x j ≠ 0}).toFinset

/-- Definitional equation for `EuclideanSpace.prodBlockSupport`. -/
theorem prodBlockSupport_def {α m : Type*} [Fintype α] (x : EuclideanSpace 𝕜 (α × m)) :
    prodBlockSupport x = (Set.toFinite {j : α | prodBlockSlice x j ≠ 0}).toFinset := rfl

@[simp, grind =]
theorem mem_prodBlockSupport_iff {α m : Type*} [Fintype α] (x : EuclideanSpace 𝕜 (α × m))
    (j : α) :
    j ∈ prodBlockSupport x ↔ prodBlockSlice x j ≠ 0 := by
  simp [prodBlockSupport_def]

@[simp, grind =]
theorem prodBlockSupport_zero {α m : Type*} [Fintype α] :
    prodBlockSupport (0 : EuclideanSpace 𝕜 (α × m)) = ∅ := by
  ext j; simp

/-- Uniform block $\ell_0$-norm of `x : EuclideanSpace 𝕜 (α × m)`. -/
noncomputable def prodBlockL0Norm {α m : Type*} [Fintype α] (x : EuclideanSpace 𝕜 (α × m)) : ℕ :=
  (prodBlockSupport x).card

/-- Definitional equation for `EuclideanSpace.prodBlockL0Norm`. -/
theorem prodBlockL0Norm_def {α m : Type*} [Fintype α] (x : EuclideanSpace 𝕜 (α × m)) :
    prodBlockL0Norm x = (prodBlockSupport x).card := rfl

@[simp, grind =]
theorem prodBlockL0Norm_zero {α m : Type*} [Fintype α] :
    prodBlockL0Norm (0 : EuclideanSpace 𝕜 (α × m)) = 0 := by
  simp [prodBlockL0Norm_def]

/-- Uniform mixed $\ell_2/\ell_q$-norm of `x : EuclideanSpace 𝕜 (α × m)`. -/
noncomputable def prodBlockLpNorm {α m : Type*} [Fintype α] [Fintype m]
    (x : EuclideanSpace 𝕜 (α × m)) (q : ℝ≥0∞) : ℝ :=
  blockLpNorm ((sigmaProdLinearIsometryEquiv 𝕜 α m).symm x) q

/-- Definitional equation for `EuclideanSpace.prodBlockLpNorm`. -/
theorem prodBlockLpNorm_def {α m : Type*} [Fintype α] [Fintype m]
    (x : EuclideanSpace 𝕜 (α × m)) (q : ℝ≥0∞) :
    prodBlockLpNorm x q = blockLpNorm ((sigmaProdLinearIsometryEquiv 𝕜 α m).symm x) q := rfl

@[simp, grind =]
theorem prodBlockLpNorm_zero {α m : Type*} [Fintype α] [Fintype m] (q : ℝ≥0∞) :
    prodBlockLpNorm (0 : EuclideanSpace 𝕜 (α × m)) q = 0 := by
  simp [prodBlockLpNorm_def]

/-- Uniform block support coincides with dependent block support under
`sigmaProdLinearIsometryEquiv`. -/
theorem prodBlockSupport_eq_blockSupport {α m : Type*} [Fintype α] [Fintype m]
    (x : EuclideanSpace 𝕜 (α × m)) :
    prodBlockSupport x = blockSupport ((sigmaProdLinearIsometryEquiv 𝕜 α m).symm x) := by
  ext j
  simp [prodBlockSlice_eq_blockSlice]

/-- Uniform block $\ell_0$-norm coincides with dependent block $\ell_0$-norm under
`sigmaProdLinearIsometryEquiv`. -/
theorem prodBlockL0Norm_eq_blockL0Norm {α m : Type*} [Fintype α] [Fintype m]
    (x : EuclideanSpace 𝕜 (α × m)) :
    prodBlockL0Norm x = blockL0Norm ((sigmaProdLinearIsometryEquiv 𝕜 α m).symm x) := by
  rw [prodBlockL0Norm_def, blockL0Norm_def, prodBlockSupport_eq_blockSupport]

end IsometricBridges

end EuclideanSpace


