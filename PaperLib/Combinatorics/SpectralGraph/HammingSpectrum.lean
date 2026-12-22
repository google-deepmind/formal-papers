module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Adjacency Spectra, Eigenspace Decomposition, and Coordinate Slices of Hamming Graphs

This module develops the real adjacency spectral theory of uniform $q$-ary Hamming graphs
`SimpleGraph.uniformHammingGraph n q` ($H(n, q)$) on top of
`PaperLib.Combinatorics.SimpleGraph.HammingGraph`,
`PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum`, and
`PaperLib.LinearAlgebra.Matrix.Kronecker`:

1. **Box-product and Hamming tensor eigenfunctions**: `SimpleGraph.boxProdTensorFun`,
   `SimpleGraph.boxProdTensorFun_mem_eigenspace`, `SimpleGraph.uniformHammingTensorFun`,
   `SimpleGraph.uniformHammingTensorFun_mem_eigenspace`, and support multiplicativity.
2. **Eigenvalues, eigenspaces, and spectral decomposition of $H(n, q)$**:
   `SimpleGraph.uniformHammingEigenvalue` ($\lambda_i(n, q) = n(q - 1) - q i$),
   `SimpleGraph.uniformHammingEigenspace` ($U_i(n, q)$),
   `SimpleGraph.uniformHammingEigenspaceSum` ($U_{[i, j]}(n, q)$), orthogonality,
   `SimpleGraph.iSupIndep_uniformHammingEigenspace`, completeness
   `SimpleGraph.iSup_uniformHammingEigenspace_eq_top` for `1 ≤ q`, vanishing outside `[0, n]`,
   and the band-intersection formula `SimpleGraph.uniformHammingEigenspaceSum_inf`.
3. **Coordinate permutations, slices, and spectral reduction**:
   `SimpleGraph.uniformHammingPerm`, `SimpleGraph.uniformHammingSlice`, support decomposition,
   and slice reduction theorems on both $U_i(n + 1, q)$ and $U_{[i, j]}(n + 1, q)$.
4. **Concrete witnesses**: nontrivial eigenfunction and orthogonality witnesses on $H(2, 3)$.

## Main declarations

- `SimpleGraph.boxProdTensorFun`, `SimpleGraph.boxProdTensorFun_mem_eigenspace`,
  `SimpleGraph.uniformHammingTensorFun`, `SimpleGraph.uniformHammingTensorFun_mem_eigenspace`,
  `SimpleGraph.ncard_support_uniformHammingTensorFun`.
- `SimpleGraph.uniformHammingEigenvalue`, `SimpleGraph.uniformHammingEigenspace`,
  `SimpleGraph.uniformHammingEigenspaceSum`,
  `SimpleGraph.iSup_uniformHammingEigenspace_eq_top`,
  `SimpleGraph.iSupIndep_uniformHammingEigenspace`,
  `SimpleGraph.uniformHammingEigenspaceSum_inf`.
- `SimpleGraph.uniformHammingPerm`, `SimpleGraph.uniformHammingSlice`,
  `SimpleGraph.uniformHammingSlice_sub_mem_eigenspace`,
  `SimpleGraph.sum_uniformHammingSlice_mem_eigenspace`,
  `SimpleGraph.uniformHammingSlice_mem_eigenspace_sup`,
  `SimpleGraph.uniformHammingSlice_sub_mem_eigenspaceSum`,
  `SimpleGraph.sum_uniformHammingSlice_mem_eigenspaceSum`,
  `SimpleGraph.uniformHammingSlice_mem_eigenspaceSum`.

## References

* Alexandr Valyuzhenich, Konstantin Vorob'ev, *Minimum supports of functions on the Hamming
  graphs with spectral constraints*, arXiv:1807.09139 (2018) (source licensed under CC0 1.0).
-/

public section

open Finset Function
open scoped Matrix

namespace SimpleGraph

/-! ### 1. Box-Product and Hamming Tensor Eigenfunctions -/

section TensorFun

/-- The pointwise tensor product `fun p ↦ f₁ p.1 * f₂ p.2` of two real-valued vertex functions
on `V` and `W`, defined on `V × W`. -/
@[expose]
def boxProdTensorFun {V W : Type*} (f₁ : V → ℝ) (f₂ : W → ℝ) : V × W → ℝ :=
  fun p ↦ f₁ p.1 * f₂ p.2

/-- Definitional expansion of `SimpleGraph.boxProdTensorFun`. -/
theorem boxProdTensorFun_def {V W : Type*} (f₁ : V → ℝ) (f₂ : W → ℝ) :
    boxProdTensorFun f₁ f₂ = fun p ↦ f₁ p.1 * f₂ p.2 := rfl

/-- Evaluation of `SimpleGraph.boxProdTensorFun`. -/
@[simp, grind =]
theorem boxProdTensorFun_apply {V W : Type*} (f₁ : V → ℝ) (f₂ : W → ℝ) (u : V) (w : W) :
    boxProdTensorFun f₁ f₂ (u, w) = f₁ u * f₂ w := rfl

/-- Support characterization of `SimpleGraph.boxProdTensorFun`. -/
@[simp]
theorem support_boxProdTensorFun {V W : Type*} (f₁ : V → ℝ) (f₂ : W → ℝ) :
    Function.support (boxProdTensorFun f₁ f₂) =
      Function.support f₁ ×ˢ Function.support f₂ := by
  ext ⟨u, w⟩
  simp [Function.mem_support, boxProdTensorFun_def]

/-- Cardinality of the support of `SimpleGraph.boxProdTensorFun` multiplies over finite vertex
types. -/
theorem ncard_support_boxProdTensorFun {V W : Type*} (f₁ : V → ℝ) (f₂ : W → ℝ) :
    (Function.support (boxProdTensorFun f₁ f₂)).ncard =
      (Function.support f₁).ncard * (Function.support f₂).ncard := by
  rw [support_boxProdTensorFun, Set.ncard_prod]

/-- If `f₁` and `f₂` are `μ₁`- and `μ₂`-eigenfunctions of finite graphs `G` and `H`, then
`SimpleGraph.boxProdTensorFun f₁ f₂` is a `(μ₁ + μ₂)`-eigenfunction of `G □ H`. -/
theorem boxProdTensorFun_mem_eigenspace {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {μ₁ μ₂ : ℝ} {f₁ : V → ℝ} {f₂ : W → ℝ}
    (hf₁ : f₁ ∈ G.eigenspace μ₁) (hf₂ : f₂ ∈ H.eigenspace μ₂) :
    boxProdTensorFun f₁ f₂ ∈ (G □ H).eigenspace (μ₁ + μ₂) := by
  rw [mem_eigenspace_iff, adjMatrix_boxProd]
  rw [← Matrix.kroneckerSum_def]; exact Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
    ((G.mem_eigenspace_iff μ₁ f₁).mp hf₁) ((H.mem_eigenspace_iff μ₂ f₂).mp hf₂)

/-- The Hamming tensor product of `f₁ : (Fin m → Fin q) → ℝ` and `f₂ : (Fin n → Fin q) → ℝ`,
acting on `Fin (m + n) → Fin q` by splitting coordinates via `Fin.castAdd` and `Fin.natAdd`. -/
@[expose]
def uniformHammingTensorFun {m n q : ℕ} (f₁ : (Fin m → Fin q) → ℝ)
    (f₂ : (Fin n → Fin q) → ℝ) : (Fin (m + n) → Fin q) → ℝ :=
  fun x ↦ f₁ (fun i ↦ x (Fin.castAdd n i)) * f₂ (fun j ↦ x (Fin.natAdd m j))

/-- Definitional expansion of `SimpleGraph.uniformHammingTensorFun`. -/
theorem uniformHammingTensorFun_def {m n q : ℕ} (f₁ : (Fin m → Fin q) → ℝ)
    (f₂ : (Fin n → Fin q) → ℝ) :
    uniformHammingTensorFun f₁ f₂ =
      fun x ↦ f₁ (fun i ↦ x (Fin.castAdd n i)) * f₂ (fun j ↦ x (Fin.natAdd m j)) := rfl

/-- Evaluation of `SimpleGraph.uniformHammingTensorFun`. -/
@[simp, grind =]
theorem uniformHammingTensorFun_apply {m n q : ℕ} (f₁ : (Fin m → Fin q) → ℝ)
    (f₂ : (Fin n → Fin q) → ℝ) (x : Fin (m + n) → Fin q) :
    uniformHammingTensorFun f₁ f₂ x =
      f₁ (fun i ↦ x (Fin.castAdd n i)) * f₂ (fun j ↦ x (Fin.natAdd m j)) := rfl

/-- `SimpleGraph.uniformHammingTensorFun` coincides with pulling back
`SimpleGraph.boxProdTensorFun` along `SimpleGraph.uniformHammingGraphAddIsoBoxProd`. -/
theorem uniformHammingTensorFun_eq_comp_iso {m n q : ℕ} (f₁ : (Fin m → Fin q) → ℝ)
    (f₂ : (Fin n → Fin q) → ℝ) :
    uniformHammingTensorFun f₁ f₂ =
      boxProdTensorFun f₁ f₂ ∘ uniformHammingGraphAddIsoBoxProd m n q := by
  ext x
  simp [boxProdTensorFun_def]

/-- Support cardinality of `SimpleGraph.uniformHammingTensorFun` multiplies. -/
@[simp]
theorem ncard_support_uniformHammingTensorFun {m n q : ℕ} (f₁ : (Fin m → Fin q) → ℝ)
    (f₂ : (Fin n → Fin q) → ℝ) :
    (Function.support (uniformHammingTensorFun f₁ f₂)).ncard =
      (Function.support f₁).ncard * (Function.support f₂).ncard := by
  rw [uniformHammingTensorFun_eq_comp_iso, ← ncard_support_boxProdTensorFun f₁ f₂]
  have hpre :
      Function.support (boxProdTensorFun f₁ f₂ ∘ uniformHammingGraphAddIsoBoxProd m n q) =
        (uniformHammingGraphAddIsoBoxProd m n q).toEquiv ⁻¹'
          Function.support (boxProdTensorFun f₁ f₂) := by
    ext x; simp [Function.mem_support]
  rw [hpre]
  exact Set.ncard_congr (fun x _ ↦ uniformHammingGraphAddIsoBoxProd m n q x)
    (fun _ hx ↦ hx)
    (fun _ _ _ _ h ↦ (uniformHammingGraphAddIsoBoxProd m n q).injective h)
    fun y hy ↦ ⟨(uniformHammingGraphAddIsoBoxProd m n q).symm y,
      by simp only [Set.mem_preimage, RelIso.coe_fn_toEquiv, RelIso.apply_symm_apply]; exact hy,
      by simp⟩

/-- Tensor product of `μ₁`- and `μ₂`-eigenfunctions on `H(m, q)` and `H(n, q)` is a
`(μ₁ + μ₂)`-eigenfunction on `H(m + n, q)`. -/
theorem uniformHammingTensorFun_mem_eigenspace {m n q : ℕ} {μ₁ μ₂ : ℝ}
    {f₁ : (Fin m → Fin q) → ℝ} {f₂ : (Fin n → Fin q) → ℝ}
    (hf₁ : f₁ ∈ (uniformHammingGraph m q).eigenspace μ₁)
    (hf₂ : f₂ ∈ (uniformHammingGraph n q).eigenspace μ₂) :
    uniformHammingTensorFun f₁ f₂ ∈ (uniformHammingGraph (m + n) q).eigenspace (μ₁ + μ₂) := by
  rw [uniformHammingTensorFun_eq_comp_iso,
    (uniformHammingGraphAddIsoBoxProd m n q).mem_eigenspace_comp_iff]
  exact boxProdTensorFun_mem_eigenspace hf₁ hf₂

end TensorFun

/-! ### 2. Eigenvalues, Eigenspaces, and Band Subspaces of $H(n, q)$ -/

section EigenvaluesAndEigenspaces

/-- The `i`-th real adjacency eigenvalue formula `n * (q - 1) - q * i` of the Hamming graph
`H(n, q)`, indexed by `i : ℤ`. -/
@[expose]
def uniformHammingEigenvalue (n q : ℕ) (i : ℤ) : ℝ :=
  (n : ℝ) * ((q : ℝ) - 1) - (q : ℝ) * (i : ℝ)

/-- Definitional expansion of `SimpleGraph.uniformHammingEigenvalue`. -/
theorem uniformHammingEigenvalue_def (n q : ℕ) (i : ℤ) :
    uniformHammingEigenvalue n q i = (n : ℝ) * ((q : ℝ) - 1) - (q : ℝ) * (i : ℝ) := rfl

@[simp, grind =]
theorem uniformHammingEigenvalue_zero_left (q : ℕ) (i : ℤ) :
    uniformHammingEigenvalue 0 q i = -(q : ℝ) * (i : ℝ) := by
  simp [uniformHammingEigenvalue_def]

@[simp, grind =]
theorem uniformHammingEigenvalue_add (m n q : ℕ) (i j : ℤ) :
    uniformHammingEigenvalue (m + n) q (i + j) =
      uniformHammingEigenvalue m q i + uniformHammingEigenvalue n q j := by
  simp only [uniformHammingEigenvalue_def, Nat.cast_add, Int.cast_add]
  ring

@[simp]
theorem uniformHammingEigenvalue_succ_left (n q : ℕ) (i : ℤ) :
    uniformHammingEigenvalue (n + 1) q i =
      uniformHammingEigenvalue n q i + ((q : ℝ) - 1) := by
  simp only [uniformHammingEigenvalue_def, Nat.cast_add, Nat.cast_one]
  ring

theorem uniformHammingEigenvalue_succ_both (n q : ℕ) (i : ℤ) :
    uniformHammingEigenvalue (n + 1) q (i + 1) =
      uniformHammingEigenvalue n q i - 1 := by
  simp only [uniformHammingEigenvalue_def, Nat.cast_add, Nat.cast_one, Int.cast_add,
    Int.cast_one]
  ring

/-- For `1 ≤ q`, `i ↦ uniformHammingEigenvalue n q i` is injective on `ℤ`. -/
theorem uniformHammingEigenvalue_injective (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    Function.Injective (uniformHammingEigenvalue n q) := by
  intro i j hij
  simp only [uniformHammingEigenvalue_def] at hij
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hcast : (i : ℝ) = (j : ℝ) := mul_left_cancel₀ hq0 (by linarith)
  exact Int.cast_injective hcast

/-- The `i`-th eigenspace `U_i(n, q)` of `H(n, q)` for `i : ℤ`, equal to
`(uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i)` when `0 ≤ i ≤ n` and `⊥`
otherwise. -/
@[expose]
noncomputable def uniformHammingEigenspace (n q : ℕ) (i : ℤ) :
    Submodule ℝ ((Fin n → Fin q) → ℝ) :=
  if 0 ≤ i ∧ i ≤ (n : ℤ) then
    (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i)
  else ⊥

/-- Definitional expansion of `SimpleGraph.uniformHammingEigenspace`. -/
theorem uniformHammingEigenspace_def (n q : ℕ) (i : ℤ) :
    uniformHammingEigenspace n q i =
      if 0 ≤ i ∧ i ≤ (n : ℤ) then
        (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i)
      else ⊥ := rfl

/-- When `0 ≤ i ∧ i ≤ n`, `uniformHammingEigenspace n q i` is the adjacency eigenspace for
`uniformHammingEigenvalue n q i`. -/
theorem uniformHammingEigenspace_of_mem {n q : ℕ} {i : ℤ} (hi0 : 0 ≤ i) (hin : i ≤ (n : ℤ)) :
    uniformHammingEigenspace n q i =
      (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i) := by
  simp [uniformHammingEigenspace_def, hi0, hin]

/-- Outside `[0, n]`, `uniformHammingEigenspace n q i` is `⊥`. -/
theorem uniformHammingEigenspace_of_notMem {n q : ℕ} {i : ℤ} (hi : ¬ (0 ≤ i ∧ i ≤ (n : ℤ))) :
    uniformHammingEigenspace n q i = ⊥ := by
  simp [uniformHammingEigenspace_def, hi]

@[simp]
theorem uniformHammingEigenspace_of_neg {n q : ℕ} {i : ℤ} (hi : i < 0) :
    uniformHammingEigenspace n q i = ⊥ :=
  uniformHammingEigenspace_of_notMem (fun h ↦ absurd h.1 (not_le_of_gt hi))

@[simp]
theorem uniformHammingEigenspace_of_gt {n q : ℕ} {i : ℤ} (hi : (n : ℤ) < i) :
    uniformHammingEigenspace n q i = ⊥ :=
  uniformHammingEigenspace_of_notMem (fun h ↦ absurd h.2 (not_le_of_gt hi))

/-- Membership in `uniformHammingEigenspace n q i` when `0 ≤ i ≤ n`. -/
theorem mem_uniformHammingEigenspace_iff_of_mem {n q : ℕ} {i : ℤ} (hi0 : 0 ≤ i)
    (hin : i ≤ (n : ℤ)) (f : (Fin n → Fin q) → ℝ) :
    f ∈ uniformHammingEigenspace n q i ↔
      f ∈ (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i) := by
  rw [uniformHammingEigenspace_of_mem hi0 hin]

/-- Tensor product of functions in `U_i(m, q)` and `U_j(n, q)` lies in `U_{i + j}(m + n, q)`. -/
theorem uniformHammingTensorFun_mem_uniformHammingEigenspace {m n q : ℕ} {i j : ℤ}
    {f₁ : (Fin m → Fin q) → ℝ} {f₂ : (Fin n → Fin q) → ℝ}
    (hf₁ : f₁ ∈ uniformHammingEigenspace m q i)
    (hf₂ : f₂ ∈ uniformHammingEigenspace n q j) :
    uniformHammingTensorFun f₁ f₂ ∈ uniformHammingEigenspace (m + n) q (i + j) := by
  by_cases hi : 0 ≤ i ∧ i ≤ (m : ℤ)
  · by_cases hj : 0 ≤ j ∧ j ≤ (n : ℤ)
    · rw [uniformHammingEigenspace_of_mem hi.1 hi.2] at hf₁
      rw [uniformHammingEigenspace_of_mem hj.1 hj.2] at hf₂
      rw [uniformHammingEigenspace_of_mem (add_nonneg hi.1 hj.1) (by omega),
        uniformHammingEigenvalue_add]
      exact uniformHammingTensorFun_mem_eigenspace hf₁ hf₂
    · rw [uniformHammingEigenspace_of_notMem hj, Submodule.mem_bot] at hf₂
      have hzero : uniformHammingTensorFun f₁ f₂ = 0 := by
        ext x; simp [hf₂]
      rw [hzero]
      exact Submodule.zero_mem _
  · rw [uniformHammingEigenspace_of_notMem hi, Submodule.mem_bot] at hf₁
    have hzero : uniformHammingTensorFun f₁ f₂ = 0 := by
      ext x; simp [hf₁]
    rw [hzero]
    exact Submodule.zero_mem _

/-- The direct-sum band subspace `U_{[i, j]}(n, q) = ⨆ k ∈ Finset.Icc i j, U_k(n, q)` for
`i, j : ℤ`. -/
@[expose]
noncomputable def uniformHammingEigenspaceSum (n q : ℕ) (i j : ℤ) :
    Submodule ℝ ((Fin n → Fin q) → ℝ) :=
  ⨆ k ∈ Finset.Icc i j, uniformHammingEigenspace n q k

/-- Definitional expansion of `SimpleGraph.uniformHammingEigenspaceSum`. -/
theorem uniformHammingEigenspaceSum_def (n q : ℕ) (i j : ℤ) :
    uniformHammingEigenspaceSum n q i j =
      ⨆ k ∈ Finset.Icc i j, uniformHammingEigenspace n q k := rfl

@[simp]
theorem uniformHammingEigenspaceSum_self (n q : ℕ) (i : ℤ) :
    uniformHammingEigenspaceSum n q i i = uniformHammingEigenspace n q i := by
  simp [uniformHammingEigenspaceSum_def]

@[simp]
theorem uniformHammingEigenspaceSum_of_lt (n q : ℕ) {i j : ℤ} (hij : j < i) :
    uniformHammingEigenspaceSum n q i j = ⊥ := by
  rw [uniformHammingEigenspaceSum_def, Finset.Icc_eq_empty_of_lt hij]
  simp

theorem uniformHammingEigenspace_le_uniformHammingEigenspaceSum {n q : ℕ} {i j k : ℤ}
    (hik : i ≤ k) (hkj : k ≤ j) :
    uniformHammingEigenspace n q k ≤ uniformHammingEigenspaceSum n q i j :=
  le_iSup₂ (f := fun s _ ↦ uniformHammingEigenspace n q s) k (Finset.mem_Icc.mpr ⟨hik, hkj⟩)

theorem mem_uniformHammingEigenspaceSum_of_mem {n q : ℕ} {i j k : ℤ} (hik : i ≤ k)
    (hkj : k ≤ j) {f : (Fin n → Fin q) → ℝ} (hf : f ∈ uniformHammingEigenspace n q k) :
    f ∈ uniformHammingEigenspaceSum n q i j :=
  uniformHammingEigenspace_le_uniformHammingEigenspaceSum hik hkj hf

theorem uniformHammingEigenspaceSum_mono {n q : ℕ} {i₁ j₁ i₂ j₂ : ℤ}
    (hi : i₂ ≤ i₁) (hj : j₁ ≤ j₂) :
    uniformHammingEigenspaceSum n q i₁ j₁ ≤ uniformHammingEigenspaceSum n q i₂ j₂ :=
  iSup₂_mono' fun k hk ↦
    ⟨k, Finset.mem_Icc.mpr ⟨hi.trans (Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans hj⟩, le_rfl⟩

/-- Decomposition of an element of `U_{[i, j]}(n, q)` as a finite sum over `k ∈ Finset.Icc i j`
of elements in `U_k(n, q)`. -/
theorem mem_uniformHammingEigenspaceSum_iff_exists_sum {n q : ℕ} {i j : ℤ}
    (f : (Fin n → Fin q) → ℝ) :
    f ∈ uniformHammingEigenspaceSum n q i j ↔
      ∃ g : ℤ → (Fin n → Fin q) → ℝ,
        (∀ k ∈ Finset.Icc i j, g k ∈ uniformHammingEigenspace n q k) ∧
          f = ∑ k ∈ Finset.Icc i j, g k := by
  rw [uniformHammingEigenspaceSum_def]
  have haux : ∀ s : Finset ℤ,
      f ∈ (⨆ k ∈ s, uniformHammingEigenspace n q k) ↔
        ∃ g : ℤ → (Fin n → Fin q) → ℝ,
          (∀ k ∈ s, g k ∈ uniformHammingEigenspace n q k) ∧ f = ∑ k ∈ s, g k := by
    intro s
    induction s using Finset.induction_on generalizing f with
    | empty =>
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot,
        Finset.sum_empty]
      exact ⟨fun hf ↦ ⟨fun _ ↦ 0, fun _ hk ↦ False.elim hk, hf⟩, fun ⟨_, _, hf⟩ ↦ hf⟩
    | @insert a s has ih =>
      rw [Finset.iSup_insert, Submodule.mem_sup]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨g, hg, rfl⟩ := ih v |>.mp hv
        refine ⟨fun k ↦ if k = a then u else g k, fun k hk ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hk with rfl | hks
          · simpa using hu
          · have hka : k ≠ a := fun h ↦ has (h ▸ hks)
            simpa [hka] using hg k hks
        · rw [Finset.sum_insert has]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun k hks ↦ ?_
          have hka : k ≠ a := fun h ↦ has (h ▸ hks)
          simp [hka]
      · rintro ⟨g, hg, rfl⟩
        refine ⟨g a, hg a (Finset.mem_insert_self a s), ∑ k ∈ s, g k,
          (ih (∑ k ∈ s, g k)).mpr ⟨g, fun k hk ↦ hg k (Finset.mem_insert_of_mem hk), rfl⟩,
          (Finset.sum_insert has).symm⟩
  exact haux (Finset.Icc i j)

/-- Tensor product of functions in `U_{[i₁, j₁]}(m, q)` and `U_{[i₂, j₂]}(n, q)` lies in
`U_{[i₁ + i₂, j₁ + j₂]}(m + n, q)`. -/
theorem uniformHammingTensorFun_mem_uniformHammingEigenspaceSum {m n q : ℕ}
    {i₁ j₁ i₂ j₂ : ℤ} {f₁ : (Fin m → Fin q) → ℝ} {f₂ : (Fin n → Fin q) → ℝ}
    (hf₁ : f₁ ∈ uniformHammingEigenspaceSum m q i₁ j₁)
    (hf₂ : f₂ ∈ uniformHammingEigenspaceSum n q i₂ j₂) :
    uniformHammingTensorFun f₁ f₂ ∈
      uniformHammingEigenspaceSum (m + n) q (i₁ + i₂) (j₁ + j₂) := by
  obtain ⟨g₁, hg₁, rfl⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum f₁).mp hf₁
  obtain ⟨g₂, hg₂, rfl⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum f₂).mp hf₂
  have hsum :
      uniformHammingTensorFun (∑ k₁ ∈ Finset.Icc i₁ j₁, g₁ k₁)
          (∑ k₂ ∈ Finset.Icc i₂ j₂, g₂ k₂) =
        ∑ k₁ ∈ Finset.Icc i₁ j₁, ∑ k₂ ∈ Finset.Icc i₂ j₂,
          uniformHammingTensorFun (g₁ k₁) (g₂ k₂) := by
    ext x
    simp only [uniformHammingTensorFun_def, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  refine Submodule.sum_mem _ fun k₁ hk₁ ↦ Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
  have hk₁' := Finset.mem_Icc.mp hk₁
  have hk₂' := Finset.mem_Icc.mp hk₂
  exact mem_uniformHammingEigenspaceSum_of_mem (add_le_add hk₁'.1 hk₂'.1)
    (add_le_add hk₁'.2 hk₂'.2)
    (uniformHammingTensorFun_mem_uniformHammingEigenspace (hg₁ k₁ hk₁) (hg₂ k₂ hk₂))

end EigenvaluesAndEigenspaces

/-! ### 3. Spectral Completeness, Orthogonality, and Band Intersections -/

section SpectralCompleteness

private lemma eigenspace_uniformHamming_one_eq_sup {q : ℕ} (hq : 1 ≤ q) :
    uniformHammingEigenspace 1 q 0 ⊔ uniformHammingEigenspace 1 q 1 = ⊤ := by
  rw [eq_top_iff]
  intro f _
  let c : ℝ := (∑ x : Fin 1 → Fin q, f x) / (q : ℝ)
  let f₀ : (Fin 1 → Fin q) → ℝ := fun _ ↦ c
  let f₁ : (Fin 1 → Fin q) → ℝ := fun x ↦ f x - c
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hf₀ : f₀ ∈ uniformHammingEigenspace 1 q 0 := by
    rw [uniformHammingEigenspace_of_mem (by decide) (by decide),
      mem_eigenspace_iff_sum_neighborFinset]
    intro x
    have hdeg : ((uniformHammingGraph 1 q).neighborFinset x).card = q - 1 := by
      rw [card_neighborFinset_eq_degree, degree_uniformHammingGraph, mul_one]
    simp only [f₀, Finset.sum_const, hdeg, nsmul_eq_mul, uniformHammingEigenvalue_def,
      Nat.cast_one, one_mul, Int.cast_zero, mul_zero, sub_zero]
    rw [Nat.cast_sub hq, Nat.cast_one, mul_comm]
  have hf₁_sum : ∑ y : Fin 1 → Fin q, f₁ y = 0 := by
    have hcard : Fintype.card (Fin 1 → Fin q) = q := by simp
    simp only [f₁, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, c]
    rw [mul_div_cancel₀ _ hq0, sub_self]
  have hf₁ : f₁ ∈ uniformHammingEigenspace 1 q 1 := by
    rw [uniformHammingEigenspace_of_mem (by decide) (by decide),
      mem_eigenspace_iff_sum_neighborFinset]
    intro x
    have hcompl : (uniformHammingGraph 1 q).neighborFinset x = Finset.univ.erase x := by
      ext y
      simp only [mem_neighborFinset, uniformHammingGraph_adj, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_comm]
      refine ⟨fun ⟨_, hne, _⟩ h ↦ hne (congrFun h _), fun hne ↦ ?_⟩
      refine ⟨0, fun h ↦ hne (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h),
        fun j hj ↦ (hj (Fin.fin_one_eq_zero j).symm).elim⟩
    rw [hcompl]
    have hadd := Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ x)
    rw [hf₁_sum] at hadd
    simp only [uniformHammingEigenvalue_def, Nat.cast_one, one_mul, Int.cast_one, mul_one]
    linarith
  have hsum : f = f₀ + f₁ := by ext x; simp [f₀, f₁]
  rw [hsum]
  exact Submodule.add_mem_sup hf₀ hf₁

/-- For `1 ≤ q`, the eigenspaces `U_k(n, q)` for `0 ≤ k ≤ n` span the entire function space
`(Fin n → Fin q) → ℝ`. -/
theorem iSup_uniformHammingEigenspace_eq_top (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (⨆ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), uniformHammingEigenspace n q k) = ⊤ := by
  induction n with
  | zero =>
    rw [eq_top_iff]
    intro f _
    refine le_iSup₂ (f := fun s _ ↦ uniformHammingEigenspace 0 q s) (0 : ℤ)
      (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) ?_
    rw [uniformHammingEigenspace_of_mem le_rfl le_rfl, mem_eigenspace_iff_sum_neighborFinset]
    intro x
    simp
  | succ n ih =>
    rw [eq_top_iff]
    intro f _
    let ind : Fin q → (Fin 1 → Fin q) → ℝ := fun a y ↦ if y 0 = a then 1 else 0
    let slice : Fin q → (Fin n → Fin q) → ℝ :=
      fun a x ↦ f (Fin.snoc x a)
    have hdec : f = ∑ a : Fin q,
        uniformHammingTensorFun (slice a) (ind a) := by
      ext x
      simp only [Finset.sum_apply, uniformHammingTensorFun_def, slice, ind]
      have hcast : (fun i : Fin n ↦ x (Fin.castAdd 1 i)) = Fin.init x := rfl
      have hnat : (Fin.natAdd n (0 : Fin 1)) = Fin.last n := Fin.ext rfl
      rw [hcast]
      have h0 : x (Fin.natAdd n 0) = x (Fin.last n) := congrArg x hnat
      simp_rw [h0]
      rw [Finset.sum_eq_single (x (Fin.last n))]
      · simp [Fin.snoc_init_self]
      · intro b _ hba
        simp [hba.symm]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hdec]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    have hsl : slice a ∈ uniformHammingEigenspaceSum n q 0 (n : ℤ) := by
      rw [uniformHammingEigenspaceSum_def, ih]
      trivial
    have hind : ind a ∈ uniformHammingEigenspaceSum 1 q 0 1 := by
      have h01 : (Finset.Icc (0 : ℤ) 1) = {0, 1} := by decide
      rw [uniformHammingEigenspaceSum_def, h01, Finset.iSup_insert, Finset.iSup_singleton,
        eigenspace_uniformHamming_one_eq_sup hq]
      trivial
    have hten := uniformHammingTensorFun_mem_uniformHammingEigenspaceSum hsl hind
    have hle : uniformHammingEigenspaceSum (n + 1) q (0 + 0) ((n : ℤ) + 1) ≤
        ⨆ k ∈ Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ), uniformHammingEigenspace (n + 1) q k := by
      rw [uniformHammingEigenspaceSum_def]
      simp [Nat.cast_add]
    exact hle hten

private lemma dotProduct_eq_zero_of_mem_eigenspace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    {u v : V → ℝ} (hu : u ∈ G.eigenspace μ₁) (hv : v ∈ G.eigenspace μ₂) :
    u ⬝ᵥ v = 0 := by
  have hu' := (G.mem_eigenspace_iff μ₁ u).mp hu
  have hv' := (G.mem_eigenspace_iff μ₂ v).mp hv
  have hcomm : (G.adjMatrix ℝ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (G.isSymm_adjMatrix (α := ℝ)).eq, dotProduct_comm]
  rw [hu', hv', dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hcomm
  by_contra h0
  exact hne (mul_right_cancel₀ h0 hcomm)

/-- For `1 ≤ q` and any `i : ℤ` outside `[0, n]`, the adjacency eigenspace of `H(n, q)` for
`uniformHammingEigenvalue n q i` is trivial (`⊥`). -/
theorem eigenspace_uniformHammingEigenvalue_eq_bot_of_notMem (n : ℕ) {q : ℕ} (hq : 1 ≤ q)
    {i : ℤ} (hi : ¬ (0 ≤ i ∧ i ≤ (n : ℤ))) :
    (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv_top : v ∈ (⨆ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), uniformHammingEigenspace n q k) := by
    rw [iSup_uniformHammingEigenspace_eq_top n hq]
    trivial
  rw [← uniformHammingEigenspaceSum_def] at hv_top
  obtain ⟨g, hg, hsum⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum v).mp hv_top
  have hdot : (∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), g k) ⬝ᵥ v = 0 := by
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hki : k ≠ i := fun h ↦ hi (h ▸ hk')
    have hne := (uniformHammingEigenvalue_injective n hq).ne hki
    have hgk : g k ∈ (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q k) := by
      simpa [uniformHammingEigenspace_of_mem hk'.1 hk'.2] using hg k hk
    exact dotProduct_eq_zero_of_mem_eigenspace (uniformHammingGraph n q) hne hgk hv
  rw [← hsum] at hdot
  exact funext fun x ↦ by
    have hsq : v x * v x = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ mul_self_nonneg (v y)) |>.mp hdot x
        (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hsq

/-- For `1 ≤ q`, `uniformHammingEigenspace n q i` coincides with
`(uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i)` for every `i : ℤ`. -/
theorem uniformHammingEigenspace_eq_eigenspace (n : ℕ) {q : ℕ} (hq : 1 ≤ q) (i : ℤ) :
    uniformHammingEigenspace n q i =
      (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i) := by
  by_cases hi : 0 ≤ i ∧ i ≤ (n : ℤ)
  · exact uniformHammingEigenspace_of_mem hi.1 hi.2
  · rw [uniformHammingEigenspace_of_notMem hi,
      eigenspace_uniformHammingEigenvalue_eq_bot_of_notMem n hq hi]

/-- Distinct Hamming eigenspaces `U_i(n, q)` and `U_k(n, q)` (`i ≠ k`) are orthogonal under the
standard dot product. -/
theorem dotProduct_eq_zero_of_mem_uniformHammingEigenspace (n q : ℕ) {i k : ℤ} (hik : i ≠ k)
    {u v : (Fin n → Fin q) → ℝ}
    (hu : u ∈ uniformHammingEigenspace n q i) (hv : v ∈ uniformHammingEigenspace n q k) :
    u ⬝ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : ¬ (0 ≤ i ∧ i ≤ (0 : ℤ)) ∨ ¬ (0 ≤ k ∧ k ≤ (0 : ℤ)) := by omega
      rcases this with hi | hk
      · rw [uniformHammingEigenspace_of_notMem hi, Submodule.mem_bot] at hu; simp [hu]
      · rw [uniformHammingEigenspace_of_notMem hk, Submodule.mem_bot] at hv; simp [hv]
    · have : IsEmpty (Fin n → Fin 0) :=
        ⟨fun x ↦ Fin.elim0 (x ⟨0, hn⟩)⟩
      have hu0 : u = 0 := Subsingleton.elim u 0
      simp [hu0]
  · rw [uniformHammingEigenspace_eq_eigenspace n hq] at hu hv
    exact dotProduct_eq_zero_of_mem_eigenspace (uniformHammingGraph n q)
      ((uniformHammingEigenvalue_injective n hq).ne hik) hu hv

/-- The family `uniformHammingEigenspace n q : ℤ → Submodule ℝ ((Fin n → Fin q) → ℝ)` is
linearly independent (`iSupIndep`). -/
theorem iSupIndep_uniformHammingEigenspace (n q : ℕ) :
    iSupIndep (uniformHammingEigenspace n q) := by
  rw [iSupIndep_iff_forall_dfinsupp]
  intro i x v hv
  have hsum : (x : (Fin n → Fin q) → ℝ) ⬝ᵥ
      (DFinsupp.lsum ℕ (fun j ↦ (uniformHammingEigenspace n q j).subtype)
        (v.erase i)) =
      (x : (Fin n → Fin q) → ℝ) ⬝ᵥ (x : (Fin n → Fin q) → ℝ) :=
    congrArg (dotProduct (x : (Fin n → Fin q) → ℝ)) hv
  have hlhs : (x : (Fin n → Fin q) → ℝ) ⬝ᵥ
      (DFinsupp.lsum ℕ (fun j ↦ (uniformHammingEigenspace n q j).subtype)
        (v.erase i)) = 0 := by
    rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, DFinsupp.erase_apply, hji,
        ↓reduceIte]
      exact dotProduct_eq_zero_of_mem_uniformHammingEigenspace n q (Ne.symm hji) x.property
          (v j).property
  rw [hlhs] at hsum
  exact Subtype.ext <| funext fun y ↦ mul_self_eq_zero.mp <|
    Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ mul_self_nonneg ((x : (Fin n → Fin q) → ℝ) z)) |>.mp
      hsum.symm y (Finset.mem_univ y)

/-- Exact intersection of two Hamming eigenvalue-band subspaces:
`U_{[i₁, j₁]}(n, q) ⊓ U_{[i₂, j₂]}(n, q) = U_{[max i₁ i₂, min j₁ j₂]}(n, q)`. -/
theorem uniformHammingEigenspaceSum_inf (n q : ℕ) (i₁ j₁ i₂ j₂ : ℤ) :
    uniformHammingEigenspaceSum n q i₁ j₁ ⊓ uniformHammingEigenspaceSum n q i₂ j₂ =
      uniformHammingEigenspaceSum n q (max i₁ i₂) (min j₁ j₂) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [Submodule.mem_inf] at hf
    obtain ⟨g₁, hg₁, hf₁⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum f).mp hf.1
    obtain ⟨g₂, hg₂, hf₂⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum f).mp hf.2
    let s₁ := Finset.Icc i₁ j₁
    let s₂ := Finset.Icc i₂ j₂
    let d : ℤ → (Fin n → Fin q) → ℝ :=
      fun k ↦ (if k ∈ s₁ then g₁ k else 0) - (if k ∈ s₂ then g₂ k else 0)
    have hd_mem : ∀ k, d k ∈ uniformHammingEigenspace n q k := fun k ↦ by
      refine Submodule.sub_mem _ ?_ ?_
      · split_ifs with hk
        · exact hg₁ k hk
        · exact Submodule.zero_mem _
      · split_ifs with hk
        · exact hg₂ k hk
        · exact Submodule.zero_mem _
    have hsum_d : ∑ k ∈ s₁ ∪ s₂, d k = 0 := by
      have h1 : ∑ k ∈ s₁ ∪ s₂, (if k ∈ s₁ then g₁ k else 0) = ∑ k ∈ s₁, g₁ k := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp
      have h2 : ∑ k ∈ s₁ ∪ s₂, (if k ∈ s₂ then g₂ k else 0) = ∑ k ∈ s₂, g₂ k := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp
      simp only [d, Finset.sum_sub_distrib, h1, h2]
      rw [← hf₁, ← hf₂, sub_self]
    have hcoeff : ∀ k ∈ s₁ ∪ s₂, d k = 0 := fun k hk ↦ by
      let df : DFinsupp (fun k ↦ uniformHammingEigenspace n q k) :=
        DFinsupp.mk (s₁ ∪ s₂) (fun k ↦ ⟨d k, hd_mem k⟩)
      have hdf : DFinsupp.lsum ℕ (fun j ↦ (uniformHammingEigenspace n q j).subtype) df = 0 := by
        rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
        simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype]
        calc
          ∑ j ∈ df.support, (df j : (Fin n → Fin q) → ℝ)
              = ∑ j ∈ s₁ ∪ s₂, (df j : (Fin n → Fin q) → ℝ) := by
                  have hsub : df.support ⊆ s₁ ∪ s₂ := DFinsupp.support_mk_subset
                  exact Finset.sum_subset (f := fun j ↦ (df j : (Fin n → Fin q) → ℝ)) hsub
                    fun j _ hj_not ↦ by
                      have hval := DFinsupp.notMem_support_iff.mp hj_not
                      exact congrArg Subtype.val hval
          _ = ∑ j ∈ s₁ ∪ s₂, d j := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                simp [df, DFinsupp.mk_apply, hj]
          _ = 0 := hsum_d
      have hinj := (iSupIndep_uniformHammingEigenspace n q).dfinsupp_lsum_injective
      have hdf0 : df = 0 := hinj (hdf.trans (map_zero _).symm)
      have hk0 := DFunLike.congr_fun hdf0 k
      simpa [df, DFinsupp.mk_apply, hk] using congrArg Subtype.val hk0
    rw [mem_uniformHammingEigenspaceSum_iff_exists_sum]
    refine ⟨g₁, fun k hk ↦ hg₁ k (Finset.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _) hk),
      ?_⟩
    rw [hf₁]
    have hsub : Finset.Icc (max i₁ i₂) (min j₁ j₂) = s₁ ∩ s₂ := by
      ext k; simp [s₁, s₂, Finset.mem_Icc, max_le_iff, le_min_iff]; omega
    rw [hsub]
    refine (Finset.sum_subset Finset.inter_subset_left fun k hk₁ hk_not ↦ ?_).symm
    have hk₂ : k ∉ s₂ := fun h ↦ hk_not (Finset.mem_inter.mpr ⟨hk₁, h⟩)
    have hdk := hcoeff k (Finset.mem_union_left s₂ hk₁)
    dsimp [d] at hdk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk₁ h), ite_eq_right_iff.mpr (fun h ↦ absurd h hk₂),
      sub_zero] at hdk
    exact hdk
  · exact le_inf
      (uniformHammingEigenspaceSum_mono (le_max_left _ _) (min_le_left _ _))
      (uniformHammingEigenspaceSum_mono (le_max_right _ _) (min_le_right _ _))

end SpectralCompleteness

/-! ### 4. Coordinate Permutations, Slices, and Spectral Reduction -/

section PermutationsAndSlices

/-- Permutes the coordinates of `f : (Fin n → Fin q) → ℝ` by `σ : Equiv.Perm (Fin n)`:
`f_σ(x) = f(x ∘ σ)`. -/
@[expose]
def uniformHammingPerm {n q : ℕ} (f : (Fin n → Fin q) → ℝ) (σ : Equiv.Perm (Fin n)) :
    (Fin n → Fin q) → ℝ :=
  fun x ↦ f (fun i ↦ x (σ i))

/-- Definitional expansion of `SimpleGraph.uniformHammingPerm`. -/
theorem uniformHammingPerm_def {n q : ℕ} (f : (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    uniformHammingPerm f σ = fun x ↦ f (fun i ↦ x (σ i)) := rfl

@[simp, grind =]
theorem uniformHammingPerm_apply {n q : ℕ} (f : (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin q) :
    uniformHammingPerm f σ x = f (fun i ↦ x (σ i)) := rfl

@[simp]
theorem uniformHammingPerm_id {n q : ℕ} (f : (Fin n → Fin q) → ℝ) :
    uniformHammingPerm f 1 = f := rfl

theorem uniformHammingPerm_mul {n q : ℕ} (f : (Fin n → Fin q) → ℝ)
    (σ τ : Equiv.Perm (Fin n)) :
    uniformHammingPerm (uniformHammingPerm f σ) τ = uniformHammingPerm f (τ * σ) := rfl

/-- Support cardinality is invariant under `SimpleGraph.uniformHammingPerm`. -/
@[simp]
theorem ncard_support_uniformHammingPerm {n q : ℕ} (f : (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (Function.support (uniformHammingPerm f σ)).ncard = (Function.support f).ncard := by
  let e : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.arrowCongr σ.symm (Equiv.refl (Fin q))
  have hpre : Function.support (uniformHammingPerm f σ) = e ⁻¹' Function.support f := by
    ext x
    have he : e x = fun i ↦ x (σ i) := by ext i; simp [e]
    simp [Function.mem_support, he]
  rw [hpre]
  exact Set.ncard_congr (fun x _ ↦ e x) (fun _ hx ↦ hx)
    (fun _ _ _ _ h ↦ e.injective h)
    fun y hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩

@[simp]
theorem uniformHammingPerm_eq_zero_iff {n q : ℕ} (f : (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    uniformHammingPerm f σ = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    have := congrFun h (fun i ↦ x (σ.symm i))
    simpa [uniformHammingPerm_def] using this
  · rintro rfl; rfl

theorem uniformHammingPerm_mem_eigenspace_iff {n q : ℕ} (f : (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) (θ : ℝ) :
    uniformHammingPerm f σ ∈ (uniformHammingGraph n q).eigenspace θ ↔
      f ∈ (uniformHammingGraph n q).eigenspace θ := by
  let e : uniformHammingGraph n q ≃g uniformHammingGraph n q :=
    hammingGraphCongr σ.symm (Equiv.refl (Fin q))
  have hcomp : uniformHammingPerm f σ = f ∘ e := by
    ext x
    have he : e x = fun i ↦ x (σ i) := funext fun i ↦ by
      change hammingGraphCongr σ.symm (Equiv.refl (Fin q)) x i = x (σ i)
      rw [hammingGraphCongr_apply]
      rfl
    rw [uniformHammingPerm_apply, Function.comp_apply, he]
  rw [hcomp]
  exact e.mem_eigenspace_comp_iff θ f

@[simp]
theorem uniformHammingPerm_mem_uniformHammingEigenspace_iff {n q : ℕ}
    (f : (Fin n → Fin q) → ℝ) (σ : Equiv.Perm (Fin n)) (i : ℤ) :
    uniformHammingPerm f σ ∈ uniformHammingEigenspace n q i ↔
      f ∈ uniformHammingEigenspace n q i := by
  by_cases hi : 0 ≤ i ∧ i ≤ (n : ℤ)
  · rw [uniformHammingEigenspace_of_mem hi.1 hi.2, uniformHammingPerm_mem_eigenspace_iff]
  · simp [uniformHammingEigenspace_of_notMem hi]

@[simp]
theorem uniformHammingPerm_mem_uniformHammingEigenspaceSum_iff {n q : ℕ}
    (f : (Fin n → Fin q) → ℝ) (σ : Equiv.Perm (Fin n)) (i j : ℤ) :
    uniformHammingPerm f σ ∈ uniformHammingEigenspaceSum n q i j ↔
      f ∈ uniformHammingEigenspaceSum n q i j := by
  have himp : ∀ g σ', g ∈ uniformHammingEigenspaceSum n q i j →
      uniformHammingPerm g σ' ∈ uniformHammingEigenspaceSum n q i j := by
    intro g σ' hg
    obtain ⟨c, hc, rfl⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum g).mp hg
    rw [mem_uniformHammingEigenspaceSum_iff_exists_sum]
    refine ⟨fun k ↦ uniformHammingPerm (c k) σ', fun k hk ↦ ?_, ?_⟩
    · exact (uniformHammingPerm_mem_uniformHammingEigenspace_iff _ _ _).mpr (hc k hk)
    · ext x; simp [uniformHammingPerm_def]
  refine ⟨fun h ↦ ?_, himp f σ⟩
  have h1 := himp (uniformHammingPerm f σ) σ⁻¹ h
  rwa [uniformHammingPerm_mul, inv_mul_cancel, uniformHammingPerm_id] at h1

/-- The `(r, k)`-coordinate slice `f_k^r(y) = f(Fin.insertNth r k y)` of a function
`f : (Fin (n + 1) → Fin q) → ℝ`. -/
@[expose]
def uniformHammingSlice {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ) (r : Fin (n + 1))
    (k : Fin q) : (Fin n → Fin q) → ℝ :=
  fun y ↦ f (Fin.insertNth r k y)

/-- Definitional expansion of `SimpleGraph.uniformHammingSlice`. -/
theorem uniformHammingSlice_def {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k : Fin q) :
    uniformHammingSlice f r k = fun y ↦ f (Fin.insertNth r k y) := rfl

@[simp, grind =]
theorem uniformHammingSlice_apply {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k : Fin q) (y : Fin n → Fin q) :
    uniformHammingSlice f r k y = f (Fin.insertNth r k y) := rfl

@[simp]
theorem uniformHammingSlice_zero {n q : ℕ} (r : Fin (n + 1)) (k : Fin q) :
    uniformHammingSlice (0 : (Fin (n + 1) → Fin q) → ℝ) r k = 0 := rfl

@[simp]
theorem uniformHammingSlice_add {n q : ℕ} (f g : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k : Fin q) :
    uniformHammingSlice (f + g) r k =
      uniformHammingSlice f r k + uniformHammingSlice g r k := rfl

@[simp]
theorem uniformHammingSlice_sub {n q : ℕ} (f g : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k : Fin q) :
    uniformHammingSlice (f - g) r k =
      uniformHammingSlice f r k - uniformHammingSlice g r k := rfl

@[simp]
theorem uniformHammingSlice_smul {n q : ℕ} (c : ℝ) (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k : Fin q) :
    uniformHammingSlice (c • f) r k = c • uniformHammingSlice f r k := rfl

theorem uniformHammingSlice_eq_zero_iff {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) :
    f = 0 ↔ ∀ k : Fin q, uniformHammingSlice f r k = 0 := by
  constructor
  · rintro rfl k; rfl
  · intro h
    ext x
    have hx : x = Fin.insertNth r (x r) (Fin.removeNth r x) :=
      (Fin.insertNth_self_removeNth r x).symm
    rw [hx]
    exact congrFun (h (x r)) (Fin.removeNth r x)

/-- The support cardinality of `f : (Fin (n + 1) → Fin q) → ℝ` equals the sum of the support
cardinalities of its coordinate slices `uniformHammingSlice f r k` over `k : Fin q`. -/
theorem sum_ncard_support_uniformHammingSlice {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) :
    (Function.support f).ncard =
      ∑ k : Fin q, (Function.support (uniformHammingSlice f r k)).ncard := by
  classical
  let ins : Fin q → (Fin n → Fin q) → (Fin (n + 1) → Fin q) :=
    fun k y ↦ Fin.insertNth r k y
  have hins_inj : ∀ k, Function.Injective (ins k) := fun k y₁ y₂ h ↦ funext fun j ↦ by
    have hj := congrFun h (r.succAbove j)
    simpa [ins] using hj
  have hpart : (Function.support f).toFinset =
      Finset.univ.biUnion fun k : Fin q ↦
        (Function.support (uniformHammingSlice f r k)).toFinset.image (ins k) := by
    ext x
    simp only [Set.mem_toFinset, Function.mem_support, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_image, true_and, uniformHammingSlice_apply, ins]
    constructor
    · intro hx
      refine ⟨x r, Fin.removeNth r x, ?_, Fin.insertNth_self_removeNth r x⟩
      rwa [Fin.insertNth_self_removeNth]
    · rintro ⟨k, y, hy, rfl⟩
      exact hy
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) fun k ↦
      (Function.support (uniformHammingSlice f r k)).toFinset.image (ins k) := by
    intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    simp only [Finset.mem_image, Set.mem_toFinset] at hx₁ hx₂
    rcases hx₁ with ⟨y₁, _, rfl⟩
    rcases hx₂ with ⟨y₂, _, h₂⟩
    have hkr := congrFun h₂ r
    simp only [ins, Fin.insertNth_apply_same] at hkr
    exact hne hkr.symm
  rw [Set.ncard_eq_toFinset_card', hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.card_image_of_injective _ (hins_inj k), Set.ncard_eq_toFinset_card']

private lemma sum_neighborFinset_insertNth {n q : ℕ} (f : (Fin (n + 1) → Fin q) → ℝ)
    (r : Fin (n + 1)) (k : Fin q) (y : Fin n → Fin q) :
    ∑ z ∈ (uniformHammingGraph (n + 1) q).neighborFinset (Fin.insertNth r k y), f z =
      ((∑ b : Fin q, uniformHammingSlice f r b y) - uniformHammingSlice f r k y) +
        ((uniformHammingGraph n q).adjMatrix ℝ *ᵥ uniformHammingSlice f r k) y := by
  classical
  let insB : Fin q → (Fin (n + 1) → Fin q) := fun b ↦ Fin.insertNth r b y
  let insY : (Fin n → Fin q) → (Fin (n + 1) → Fin q) := fun y' ↦ Fin.insertNth r k y'
  have hinsB_inj : Function.Injective insB := fun b₁ b₂ h ↦ by
    have hr := congrFun h r
    simpa [insB] using hr
  have hinsY_inj : Function.Injective insY := fun y₁ y₂ h ↦ funext fun j ↦ by
    have hj := congrFun h (r.succAbove j)
    simpa [insY] using hj
  let s₁ : Finset (Fin (n + 1) → Fin q) := (Finset.univ.erase k).image insB
  let s₂ : Finset (Fin (n + 1) → Fin q) := ((uniformHammingGraph n q).neighborFinset y).image insY
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [s₁, Finset.mem_image, Finset.mem_erase] at hz₁
    simp only [s₂, Finset.mem_image, mem_neighborFinset] at hz₂
    rcases hz₁ with ⟨b, ⟨hbk, _⟩, rfl⟩
    rcases hz₂ with ⟨y', _, hy'⟩
    have hkr := congrFun hy' r
    simp only [insB, insY, Fin.insertNth_apply_same] at hkr
    exact hbk hkr.symm
  have hunion :
      (uniformHammingGraph (n + 1) q).neighborFinset (Fin.insertNth r k y) = s₁ ∪ s₂ := by
    ext z
    simp only [mem_neighborFinset, uniformHammingGraph_adj, Finset.mem_union, s₁, s₂,
      Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hne, heq⟩
      rcases Fin.eq_self_or_eq_succAbove r i with hri | ⟨s, his⟩
      · left
        refine ⟨z r, ?_, ?_⟩
        · simpa [hri] using hne.symm
        · refine funext fun j ↦ ?_
          rcases Fin.eq_self_or_eq_succAbove r j with hrj | ⟨t, hjt⟩
          · simp [insB, hrj]
          · simp only [insB, hjt, Fin.insertNth_apply_succAbove]
            have h := heq (r.succAbove t) (hri ▸ Fin.succAbove_ne r t)
            simpa [Fin.insertNth_apply_succAbove] using h
      · right
        refine ⟨Fin.removeNth r z, ⟨s, ?_, ?_⟩, ?_⟩
        · simpa [Fin.removeNth, his] using hne
        · intro t hts
          have hne_s : r.succAbove t ≠ i := his ▸ (Fin.succAbove_right_injective).ne hts
          simpa [Fin.removeNth] using heq (r.succAbove t) hne_s
        · refine funext fun j ↦ ?_
          rcases Fin.eq_self_or_eq_succAbove r j with hrj | ⟨t, hjt⟩
          · have hneq : r ≠ i := his ▸ (Fin.succAbove_ne r s).symm
            simpa [insY, hrj] using heq r hneq
          · simp [insY, hjt, Fin.removeNth]
    · rintro (⟨b, hbk, rfl⟩ | ⟨y', ⟨s, hne, heq⟩, rfl⟩)
      · refine ⟨r, by simpa [insB] using hbk.symm, fun j hj ↦ ?_⟩
        rcases Fin.eq_self_or_eq_succAbove r j with hrj | ⟨t, hjt⟩
        · exact (hj hrj).elim
        · simp [insB, hjt]
      · refine ⟨r.succAbove s, by simpa [insY] using hne, fun j hj ↦ ?_⟩
        rcases Fin.eq_self_or_eq_succAbove r j with hrj | ⟨t, hjt⟩
        · simp [insY, hrj]
        · have hts : t ≠ s := fun h ↦ hj (hjt.trans (congrArg (Fin.succAbove r) h))
          simpa [insY, hjt] using heq t hts
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun b₁ _ b₂ _ h ↦ hinsB_inj h),
    Finset.sum_image (fun y₁ _ y₂ _ h ↦ hinsY_inj h)]
  have hs₁ : ∑ b ∈ Finset.univ.erase k, f (insB b) =
      (∑ b : Fin q, uniformHammingSlice f r b y) - uniformHammingSlice f r k y := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun b : Fin q ↦ uniformHammingSlice f r b y) (Finset.mem_univ k)
    dsimp [insB]
    simp only [uniformHammingSlice_def] at hadd ⊢
    linarith
  have hs₂ : ∑ y' ∈ (uniformHammingGraph n q).neighborFinset y, f (insY y') =
      ((uniformHammingGraph n q).adjMatrix ℝ *ᵥ uniformHammingSlice f r k) y := by
    rw [adjMatrix_mulVec_apply]
    rfl
  rw [hs₁, hs₂]

/-- Coordinate-slice difference reduction: if `f ∈ U_i(n + 1, q)`, then
`f_k^r - f_m^r ∈ U_{i - 1}(n, q)`. -/
theorem uniformHammingSlice_sub_mem_eigenspace {n q : ℕ} {i : ℤ}
    {f : (Fin (n + 1) → Fin q) → ℝ} (hf : f ∈ uniformHammingEigenspace (n + 1) q i)
    (r : Fin (n + 1)) (k m : Fin q) :
    uniformHammingSlice f r k - uniformHammingSlice f r m ∈
      uniformHammingEigenspace n q (i - 1) := by
  by_cases hi : 0 ≤ i ∧ i ≤ ((n + 1 : ℕ) : ℤ)
  · rw [uniformHammingEigenspace_of_mem hi.1 hi.2, mem_eigenspace_iff_sum_neighborFinset] at hf
    by_cases him : 0 ≤ i - 1 ∧ i - 1 ≤ (n : ℤ)
    · rw [uniformHammingEigenspace_of_mem him.1 him.2, mem_eigenspace_iff_sum_neighborFinset]
      intro y
      have hk := hf (Fin.insertNth r k y)
      have hm := hf (Fin.insertNth r m y)
      rw [sum_neighborFinset_insertNth, adjMatrix_mulVec_apply] at hk hm
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, uniformHammingSlice_apply] at hk hm ⊢
      have heig : uniformHammingEigenvalue (n + 1) q i + 1 =
          uniformHammingEigenvalue n q (i - 1) := by
        simp only [uniformHammingEigenvalue_def, Nat.cast_add, Nat.cast_one, Int.cast_sub,
          Int.cast_one]
        ring
      rw [← heig]
      linarith
    · have hi0 : i = 0 := by omega
      subst hi0
      have hq : 1 ≤ q := Nat.succ_le_of_lt (Fin.pos k)
      have hsub : uniformHammingSlice f r k - uniformHammingSlice f r m ∈
          (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q (-1)) := by
        rw [mem_eigenspace_iff_sum_neighborFinset]
        intro y
        have hk := hf (Fin.insertNth r k y)
        have hm := hf (Fin.insertNth r m y)
        rw [sum_neighborFinset_insertNth, adjMatrix_mulVec_apply] at hk hm
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, uniformHammingSlice_apply] at hk hm ⊢
        have heig : uniformHammingEigenvalue (n + 1) q 0 + 1 =
            uniformHammingEigenvalue n q (-1) := by
          simp only [uniformHammingEigenvalue_def, Nat.cast_add, Nat.cast_one, Int.cast_zero,
            Int.cast_neg, Int.cast_one]
          ring
        rw [← heig]
        linarith
      rw [eigenspace_uniformHammingEigenvalue_eq_bot_of_notMem n hq (by omega),
        Submodule.mem_bot] at hsub
      rw [hsub]
      exact Submodule.zero_mem _
  · rw [uniformHammingEigenspace_of_notMem hi, Submodule.mem_bot] at hf
    simp [hf]

/-- Coordinate-slice sum reduction: if `f ∈ U_i(n + 1, q)`, then
`∑ k : Fin q, f_k^r ∈ U_i(n, q)`. -/
theorem sum_uniformHammingSlice_mem_eigenspace {n q : ℕ} {i : ℤ}
    {f : (Fin (n + 1) → Fin q) → ℝ} (hf : f ∈ uniformHammingEigenspace (n + 1) q i)
    (r : Fin (n + 1)) :
    ∑ k : Fin q, uniformHammingSlice f r k ∈ uniformHammingEigenspace n q i := by
  by_cases hi : 0 ≤ i ∧ i ≤ ((n + 1 : ℕ) : ℤ)
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · rw [uniformHammingEigenspace_of_mem hi.1 hi.2, mem_eigenspace_iff_sum_neighborFinset] at hf
      have heig_mem : ∑ k : Fin q, uniformHammingSlice f r k ∈
          (uniformHammingGraph n q).eigenspace (uniformHammingEigenvalue n q i) := by
        rw [mem_eigenspace_iff_sum_neighborFinset]
        intro y
        have hsum_k :
            ∑ k : Fin q, uniformHammingEigenvalue (n + 1) q i * uniformHammingSlice f r k y =
              ∑ k : Fin q,
                ∑ z ∈ (uniformHammingGraph (n + 1) q).neighborFinset (Fin.insertNth r k y),
                  f z := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact (hf (Fin.insertNth r k y)).symm
        simp_rw [sum_neighborFinset_insertNth, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum] at hsum_k
        have hswap :
            ∑ k : Fin q, ((uniformHammingGraph n q).adjMatrix ℝ *ᵥ uniformHammingSlice f r k) y =
              ∑ z ∈ (uniformHammingGraph n q).neighborFinset y,
                (∑ k : Fin q, uniformHammingSlice f r k) z := by
          simp_rw [adjMatrix_mulVec_apply]
          simp only [Finset.sum_apply]
          exact Finset.sum_comm
        rw [hswap] at hsum_k
        have heig : uniformHammingEigenvalue (n + 1) q i - ((q : ℝ) - 1) =
            uniformHammingEigenvalue n q i := by
          simp only [uniformHammingEigenvalue_def, Nat.cast_add, Nat.cast_one]; ring
        simp only [Finset.sum_apply, uniformHammingSlice_apply] at hsum_k ⊢
        rw [← heig]
        linarith
      rwa [uniformHammingEigenspace_eq_eigenspace n hq]
  · rw [uniformHammingEigenspace_of_notMem hi, Submodule.mem_bot] at hf
    simp [hf]

/-- Coordinate-slice reduction: if `f ∈ U_i(n + 1, q)`, then
`f_k^r ∈ U_{i - 1}(n, q) ⊔ U_i(n, q)` for every `k : Fin q`. -/
theorem uniformHammingSlice_mem_eigenspace_sup {n q : ℕ} {i : ℤ}
    {f : (Fin (n + 1) → Fin q) → ℝ} (hf : f ∈ uniformHammingEigenspace (n + 1) q i)
    (r : Fin (n + 1)) (k : Fin q) :
    uniformHammingSlice f r k ∈
      uniformHammingEigenspace n q (i - 1) ⊔ uniformHammingEigenspace n q i := by
  have hq : (q : ℝ) ≠ 0 := by
    have : 0 < q := Fin.pos k
    positivity
  have hsum : ∑ m : Fin q, uniformHammingSlice f r m ∈ uniformHammingEigenspace n q i :=
    sum_uniformHammingSlice_mem_eigenspace hf r
  have hdiff : ∑ m : Fin q, (uniformHammingSlice f r k - uniformHammingSlice f r m) ∈
      uniformHammingEigenspace n q (i - 1) :=
    Submodule.sum_mem _ fun m _ ↦ uniformHammingSlice_sub_mem_eigenspace hf r k m
  have hid : (q : ℝ) • uniformHammingSlice f r k =
      (∑ m : Fin q, (uniformHammingSlice f r k - uniformHammingSlice f r m)) +
        ∑ m : Fin q, uniformHammingSlice f r m := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ext y; simp [Pi.smul_apply, smul_eq_mul]
  have hq_mem : (q : ℝ) • uniformHammingSlice f r k ∈
      uniformHammingEigenspace n q (i - 1) ⊔ uniformHammingEigenspace n q i := by
    rw [hid]
    exact Submodule.add_mem_sup hdiff hsum
  have hinv := Submodule.smul_mem _ (q : ℝ)⁻¹ hq_mem
  rwa [smul_smul, inv_mul_cancel₀ hq, one_smul] at hinv

/-- Band-subspace slice difference reduction: if `f ∈ U_{[i, j]}(n + 1, q)`, then
`f_k^r - f_m^r ∈ U_{[i - 1, j - 1]}(n, q)`. -/
theorem uniformHammingSlice_sub_mem_eigenspaceSum {n q : ℕ} {i j : ℤ}
    {f : (Fin (n + 1) → Fin q) → ℝ} (hf : f ∈ uniformHammingEigenspaceSum (n + 1) q i j)
    (r : Fin (n + 1)) (k m : Fin q) :
    uniformHammingSlice f r k - uniformHammingSlice f r m ∈
      uniformHammingEigenspaceSum n q (i - 1) (j - 1) := by
  obtain ⟨g, hg, rfl⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum f).mp hf
  have hsplit :
      uniformHammingSlice (∑ s ∈ Finset.Icc i j, g s) r k -
          uniformHammingSlice (∑ s ∈ Finset.Icc i j, g s) r m =
        ∑ s ∈ Finset.Icc i j,
          (uniformHammingSlice (g s) r k - uniformHammingSlice (g s) r m) := by
    ext y; simp [uniformHammingSlice_def, Finset.sum_sub_distrib]
  rw [hsplit]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hs' := Finset.mem_Icc.mp hs
  exact mem_uniformHammingEigenspaceSum_of_mem (sub_le_sub_right hs'.1 1)
    (sub_le_sub_right hs'.2 1) (uniformHammingSlice_sub_mem_eigenspace (hg s hs) r k m)

/-- Band-subspace slice sum reduction: if `f ∈ U_{[i, j]}(n + 1, q)`, then
`∑ k : Fin q, f_k^r ∈ U_{[i, j]}(n, q)`. -/
theorem sum_uniformHammingSlice_mem_eigenspaceSum {n q : ℕ} {i j : ℤ}
    {f : (Fin (n + 1) → Fin q) → ℝ} (hf : f ∈ uniformHammingEigenspaceSum (n + 1) q i j)
    (r : Fin (n + 1)) :
    ∑ k : Fin q, uniformHammingSlice f r k ∈ uniformHammingEigenspaceSum n q i j := by
  obtain ⟨g, hg, rfl⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum f).mp hf
  have hsplit :
      ∑ k : Fin q, uniformHammingSlice (∑ s ∈ Finset.Icc i j, g s) r k =
        ∑ s ∈ Finset.Icc i j, ∑ k : Fin q, uniformHammingSlice (g s) r k := by
    ext y
    simp only [Finset.sum_apply, uniformHammingSlice_apply]
    exact Finset.sum_comm
  rw [hsplit]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hs' := Finset.mem_Icc.mp hs
  exact mem_uniformHammingEigenspaceSum_of_mem hs'.1 hs'.2
    (sum_uniformHammingSlice_mem_eigenspace (hg s hs) r)

/-- Band-subspace slice reduction: if `f ∈ U_{[i, j]}(n + 1, q)`, then
`f_k^r ∈ U_{[i - 1, j]}(n, q)` for every `k : Fin q`. -/
theorem uniformHammingSlice_mem_eigenspaceSum {n q : ℕ} {i j : ℤ}
    {f : (Fin (n + 1) → Fin q) → ℝ} (hf : f ∈ uniformHammingEigenspaceSum (n + 1) q i j)
    (r : Fin (n + 1)) (k : Fin q) :
    uniformHammingSlice f r k ∈ uniformHammingEigenspaceSum n q (i - 1) j := by
  obtain ⟨g, hg, rfl⟩ := (mem_uniformHammingEigenspaceSum_iff_exists_sum f).mp hf
  have hsplit :
      uniformHammingSlice (∑ s ∈ Finset.Icc i j, g s) r k =
        ∑ s ∈ Finset.Icc i j, uniformHammingSlice (g s) r k := by
    ext y; simp [uniformHammingSlice_def]
  rw [hsplit]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hs' := Finset.mem_Icc.mp hs
  have hmem := uniformHammingSlice_mem_eigenspace_sup (hg s hs) r k
  have hle : uniformHammingEigenspace n q (s - 1) ⊔ uniformHammingEigenspace n q s ≤
      uniformHammingEigenspaceSum n q (i - 1) j :=
    sup_le
      (uniformHammingEigenspace_le_uniformHammingEigenspaceSum (sub_le_sub_right hs'.1 1)
        (by omega))
      (uniformHammingEigenspace_le_uniformHammingEigenspaceSum (by omega) hs'.2)
  exact hle hmem

end PermutationsAndSlices

/-! ### 5. Concrete Witnesses on $H(2, 3)$ -/

section Witnesses

/-- Witness eigenfunction on `H(2, 3)` belonging to `U_1(2, 3)` with support size `4`. -/
@[expose]
def hammingTwoThreeWitness : (Fin 2 → Fin 3) → ℝ :=
  fun x ↦ if x 0 = 0 ∧ x 1 ≠ 0 then 1 else if x 1 = 0 ∧ x 0 ≠ 0 then -1 else 0

/-- Definitional expansion of `SimpleGraph.hammingTwoThreeWitness`. -/
theorem hammingTwoThreeWitness_def :
    hammingTwoThreeWitness =
      fun x ↦ if x 0 = 0 ∧ x 1 ≠ 0 then 1 else if x 1 = 0 ∧ x 0 ≠ 0 then -1 else 0 := rfl

@[simp, grind =]
theorem hammingTwoThreeWitness_apply (x : Fin 2 → Fin 3) :
    hammingTwoThreeWitness x =
      if x 0 = 0 ∧ x 1 ≠ 0 then 1 else if x 1 = 0 ∧ x 0 ≠ 0 then -1 else 0 := rfl

/-- `SimpleGraph.hammingTwoThreeWitness` belongs to `U_1(2, 3)` and is nonzero. -/
theorem hammingTwoThreeWitness_mem_eigenspace :
    hammingTwoThreeWitness ∈ uniformHammingEigenspace 2 3 1 ∧
      hammingTwoThreeWitness ≠ 0 := by
  refine ⟨?_, fun h ↦ by
    have h01 := congrFun h ![0, 1]
    simp [hammingTwoThreeWitness_def] at h01⟩
  rw [uniformHammingEigenspace_of_mem (by decide) (by decide),
    mem_eigenspace_iff_sum_neighborFinset]
  intro x
  have h0 : ∃ a : Fin 3, x 0 = a := ⟨x 0, rfl⟩
  have h1 : ∃ b : Fin 3, x 1 = b := ⟨x 1, rfl⟩
  rcases h0 with ⟨a, ha⟩; rcases h1 with ⟨b, hb⟩
  have hx : x = ![a, b] := by
    ext i; fin_cases i
    · simpa using congrArg Fin.val ha
    · simpa using congrArg Fin.val hb
  subst hx
  have heig : uniformHammingEigenvalue 2 3 1 = 1 := by
    simp [uniformHammingEigenvalue_def]; norm_num
  rw [heig, one_mul]
  have hnbr : (uniformHammingGraph 2 3).neighborFinset ![a, b] =
      ((Finset.univ.erase a).image fun a' ↦ ![a', b]) ∪
        ((Finset.univ.erase b).image fun b' ↦ ![a, b']) := by
    ext y
    simp only [mem_neighborFinset, uniformHammingGraph_adj, Finset.mem_union, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hne, heq⟩
      fin_cases i
      · left
        refine ⟨y 0, hne.symm, funext fun j ↦ ?_⟩
        fin_cases j
        · rfl
        · simpa using heq 1 (by decide)
      · right
        refine ⟨y 1, hne.symm, funext fun j ↦ ?_⟩
        fin_cases j
        · simpa using heq 0 (by decide)
        · rfl
    · rintro (⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩)
      · refine ⟨0, ha'.symm, fun j hj ↦ ?_⟩
        fin_cases j
        · exact (hj rfl).elim
        · rfl
      · refine ⟨1, hb'.symm, fun j hj ↦ ?_⟩
        fin_cases j
        · rfl
        · exact (hj rfl).elim
  have hdisj : Disjoint
      ((Finset.univ.erase a).image fun a' ↦ ![a', b])
      ((Finset.univ.erase b).image fun b' ↦ ![a, b']) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_image, Finset.mem_erase] at hy₁ hy₂
    rcases hy₁ with ⟨a', ⟨ha', _⟩, rfl⟩
    rcases hy₂ with ⟨b', ⟨_, _⟩, hy₂⟩
    have h0 := congrFun hy₂ 0
    exact ha' h0.symm
  rw [hnbr, Finset.sum_union hdisj,
    Finset.sum_image (fun a₁ _ a₂ _ h ↦ congrFun h 0),
    Finset.sum_image (fun b₁ _ b₂ _ h ↦ congrFun h 1)]
  simp only [hammingTwoThreeWitness_def]
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_three]

/-- `SimpleGraph.hammingTwoThreeWitness` has support cardinality `4`. -/
theorem ncard_support_hammingTwoThreeWitness :
    (Function.support hammingTwoThreeWitness).ncard = 4 := by
  have hsupp : Function.support hammingTwoThreeWitness =
      ({![0, 1], ![0, 2], ![1, 0], ![2, 0]} : Finset (Fin 2 → Fin 3)) := by
    ext x
    simp only [Function.mem_support, hammingTwoThreeWitness_def, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hx]
    have hveq : ∀ a b c d : Fin 3, (![a, b] = ![c, d]) ↔ (a = c ∧ b = d) := fun a b c d ↦
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
    simp only [hveq]
    have hfin : ∀ a b : Fin 3,
        (¬ (if a = 0 ∧ b ≠ 0 then (1 : ℝ) else if b = 0 ∧ a ≠ 0 then -1 else 0) = 0) ↔
          (a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 0 ∨ a = 2 ∧ b = 0) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp
    exact hfin (x 0) (x 1)
  rw [hsupp, Set.ncard_coe_finset]
  decide

/-- Outside `[0, 2]`, the eigenspace of `H(2, 3)` at `uniformHammingEigenvalue 2 3 (-1)` is `⊥`. -/
theorem eigenspace_uniformHammingEigenvalue_two_three_neg_one :
    (uniformHammingGraph 2 3).eigenspace (uniformHammingEigenvalue 2 3 (-1)) = ⊥ :=
  eigenspace_uniformHammingEigenvalue_eq_bot_of_notMem 2 (by decide) (by omega)

/-- Distinct Hamming eigenspaces `U_1(2, 3)` and `U_2(2, 3)` have trivial intersection. -/
theorem uniformHammingEigenspace_two_three_one_inf_two :
    uniformHammingEigenspace 2 3 1 ⊓ uniformHammingEigenspace 2 3 2 = ⊥ := by
  rw [← uniformHammingEigenspaceSum_self 2 3 1, ← uniformHammingEigenspaceSum_self 2 3 2,
    uniformHammingEigenspaceSum_inf]
  norm_num

end Witnesses

end SimpleGraph
