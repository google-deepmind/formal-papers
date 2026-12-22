module

public import PaperLib.Analysis.Matrix.BlockSparse
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Graph-Block-Banded Matrices, Spatial Exponential Decay, and Banded Neumann Inverses

This module develops graph-block-banded matrices (`Matrix.IsGraphBlockBanded`), spatial exponential
decay (`Matrix.HasSpatialExpDecay`) in the Euclidean spectral operator norm, closed-ball volume
growth on bounded-outdegree digraphs (`Matrix.digraphClosedBall`), and network-size-independent
Neumann-series off-diagonal exponential decay for inverses of graph-banded positive-definite and
uniformly well-conditioned matrices:

1. **Graph-block-banded matrices and spatial exponential decay (`IsGraphBlockBanded`,
   `HasSpatialExpDecay`)**: block-bandedness with respect to `Digraph.edist`, closure under ring
   operations and transposition on symmetric digraphs, `HasSpatialExpDecay` in
   `Matrix.Norms.L2Operator`, closure under linear combinations, transposition, and entrywise
   limits (`HasSpatialExpDecay.of_tendsto`).
2. **Closed-ball volume growth, banded-SED products, and Neumann inverse decay**:
   degree-based exponential closed-ball bound `(Δ + 1) ^ r`, banded-times-SED multiplication
   without decay-rate loss (`IsGraphBlockBanded.mul_hasSpatialExpDecay`,
   `HasSpatialExpDecay.mul_isGraphBlockBanded`), convergent banded power-series decay
   (`IsGraphBlockBanded.hasSpatialExpDecay_tsum_pow`), positive-definite Neumann contraction
   (`posDef_inv_eq_neumann_tsum`), and network-size-independent spatial exponential decay of `S⁻¹`
   (`IsGraphBlockBanded.hasSpatialExpDecay_inv_of_posDef`) and of `H⁻¹ = (Hᵀ * H)⁻¹ * Hᵀ` for
   uniformly well-conditioned banded square matrices
   (`IsGraphBlockBanded.hasSpatialExpDecay_inv_of_norm_bounds`), plus Loewner monotonicity of the
   Euclidean spectral operator norm and Schur power-norm bounds.
3. **Concrete non-vacuity and sharpness witnesses**: `Fin 3` path-graph positive and negative
   witnesses for `IsGraphBlockBanded` and `HasSpatialExpDecay` (including disconnected
   unreachable-block vanishing).

## Main declarations

- `Matrix.IsGraphBlockBanded`, `Matrix.isGraphBlockBanded_def`, `Matrix.isGraphBlockBanded_iff`,
  `Matrix.sigmaBlock_mul`, `Matrix.IsGraphBlockBanded.mul`, `Matrix.IsGraphBlockBanded.pow`
- `Matrix.HasSpatialExpDecay`, `Matrix.hasSpatialExpDecay_def`, `Matrix.hasSpatialExpDecay_iff`,
  `Matrix.HasSpatialExpDecay.of_tendsto`
- `Matrix.digraphClosedBall`, `Matrix.card_digraphClosedBall_le_pow`,
  `Matrix.IsGraphBlockBanded.mul_hasSpatialExpDecay`,
  `Matrix.HasSpatialExpDecay.mul_isGraphBlockBanded`,
  `Matrix.IsGraphBlockBanded.hasSpatialExpDecay_tsum_pow`, `Matrix.posDef_inv_eq_neumann_tsum`,
  `Matrix.IsGraphBlockBanded.hasSpatialExpDecay_inv_of_posDef`,
  `Matrix.IsGraphBlockBanded.hasSpatialExpDecay_inv_of_norm_bounds`
- `Matrix.PosSemidef.l2_opNorm_le_of_posSemidef_sub`,
  `Matrix.IsSchurStable.exists_l2_opNorm_pow_bound`
- `Matrix.exists_isGraphBlockBanded_and_not_fin_three`,
  `Matrix.exists_hasSpatialExpDecay_and_not_fin_three`

## References

* Mario Sperl, Luca Saluzzi, Dante Kalise, Lars Grüne, *Separable Approximations of Optimal
  Value Functions and Their Representation by Neural Networks*, arXiv:2502.08559 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Matrix

/-! ### 1. Graph-block-banded matrices and spatial exponential decay (`SED`) -/

section GraphBlockBandedAndSED

variable {V : Type*}

/-- A dependent block-partitioned matrix `M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R` is
**`b`-block-banded** with respect to `D : Digraph V` if every block `(i, j)` at directed distance
`b < D.edist i j` (including unreachable pairs `D.edist i j = ⊤`) vanishes. -/
def IsGraphBlockBanded {R : Type*} [Zero R] {ι κ : V → Type*}
    (D : Digraph V) (b : ℕ) (M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R) : Prop :=
  ∀ i j : V, (b : ENat) < D.edist i j → sigmaBlock M i j = 0

/-- Definitional unfolding of `Matrix.IsGraphBlockBanded`. -/
theorem isGraphBlockBanded_def {R : Type*} [Zero R] {ι κ : V → Type*}
    (D : Digraph V) (b : ℕ) (M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R) :
    IsGraphBlockBanded D b M = ∀ i j : V, (b : ENat) < D.edist i j → sigmaBlock M i j = 0 := rfl

/-- Characterization of `Matrix.IsGraphBlockBanded`. -/
@[simp, grind =]
theorem isGraphBlockBanded_iff {R : Type*} [Zero R] {ι κ : V → Type*}
    {D : Digraph V} {b : ℕ} {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R} :
    IsGraphBlockBanded D b M ↔ ∀ i j : V, (b : ENat) < D.edist i j → sigmaBlock M i j = 0 := .rfl

/-- Zero matrix is `b`-block-banded on every digraph `D` for every bandwidth `b`. -/
theorem isGraphBlockBanded_zero {R : Type*} [Zero R] {ι κ : V → Type*} (D : Digraph V) (b : ℕ) :
    IsGraphBlockBanded D b (0 : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R) := fun _ _ _ ↦ rfl

/-- Identity matrix `1` is `b`-block-banded for every `b : ℕ` on every digraph `D`. -/
theorem isGraphBlockBanded_one {R : Type*} [Zero R] [One R] {ι : V → Type*}
    [DecidableEq V] [∀ i, DecidableEq (ι i)] (D : Digraph V) (b : ℕ) :
    IsGraphBlockBanded D b (1 : Matrix (Σ i : V, ι i) (Σ j : V, ι j) R) := by
  intro i j hgt; have hij : i ≠ j := by rintro rfl; simp at hgt
  ext a c; exact Matrix.one_apply_ne fun h ↦ hij (congrArg Sigma.fst h)

/-- Bandwidth monotonicity of `Matrix.IsGraphBlockBanded`. -/
theorem IsGraphBlockBanded.mono {R : Type*} [Zero R] {ι κ : V → Type*} {D : Digraph V}
    {b₁ b₂ : ℕ} {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R}
    (h : IsGraphBlockBanded D b₁ M) (hb : b₁ ≤ b₂) : IsGraphBlockBanded D b₂ M :=
  fun i j hgt ↦ h i j ((Nat.cast_le.mpr hb).trans_lt hgt)

/-- Closure of `Matrix.IsGraphBlockBanded` under negation. -/
theorem IsGraphBlockBanded.neg {R : Type*} [AddGroup R] {ι κ : V → Type*} {D : Digraph V} {b : ℕ}
    {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R} (hM : IsGraphBlockBanded D b M) :
    IsGraphBlockBanded D b (-M) := fun i j hgt ↦ by rw [sigmaBlock_neg, hM i j hgt, neg_zero]

/-- Closure of `Matrix.IsGraphBlockBanded` under scalar multiplication. -/
theorem IsGraphBlockBanded.smul {S R : Type*} [Zero R] [SMulZeroClass S R] {ι κ : V → Type*}
    {D : Digraph V} {b : ℕ} (c : S) {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R}
    (hM : IsGraphBlockBanded D b M) : IsGraphBlockBanded D b (c • M) := by
  intro i j hgt; rw [sigmaBlock_smul, hM i j hgt]; ext; simp

/-- Addition of `b₁`- and `b₂`-block-banded matrices is `max b₁ b₂`-block-banded. -/
theorem IsGraphBlockBanded.add_max {R : Type*} [AddZeroClass R] {ι κ : V → Type*} {D : Digraph V}
    {b₁ b₂ : ℕ} {M₁ M₂ : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R}
    (h₁ : IsGraphBlockBanded D b₁ M₁) (h₂ : IsGraphBlockBanded D b₂ M₂) :
    IsGraphBlockBanded D (max b₁ b₂) (M₁ + M₂) := fun i j hgt ↦ by
  rw [sigmaBlock_add, h₁.mono (le_max_left b₁ b₂) i j hgt,
    h₂.mono (le_max_right b₁ b₂) i j hgt, add_zero]

/-- Closure of `Matrix.IsGraphBlockBanded` with common bandwidth `b` under addition. -/
theorem IsGraphBlockBanded.add {R : Type*} [AddZeroClass R] {ι κ : V → Type*} {D : Digraph V}
    {b : ℕ} {M₁ M₂ : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R}
    (h₁ : IsGraphBlockBanded D b M₁) (h₂ : IsGraphBlockBanded D b M₂) :
    IsGraphBlockBanded D b (M₁ + M₂) := by simpa using h₁.add_max h₂

/-- Closure of `Matrix.IsGraphBlockBanded` with common bandwidth `b` under subtraction. -/
theorem IsGraphBlockBanded.sub {R : Type*} [AddGroup R] {ι κ : V → Type*} {D : Digraph V}
    {b : ℕ} {M₁ M₂ : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R}
    (h₁ : IsGraphBlockBanded D b M₁) (h₂ : IsGraphBlockBanded D b M₂) :
    IsGraphBlockBanded D b (M₁ - M₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Dependent block multiplication formula:
`sigmaBlock (M * N) i k = ∑ j, sigmaBlock M i j * sigmaBlock N j k`. -/
theorem sigmaBlock_mul {R : Type*} [Semiring R] [Fintype V] {ι κ μ : V → Type*}
    [∀ j, Fintype (κ j)]
    (M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R)
    (N : Matrix (Σ j : V, κ j) (Σ k : V, μ k) R) (i k : V) :
    sigmaBlock (M * N) i k = ∑ j : V, sigmaBlock M i j * sigmaBlock N j k := by
  ext a c; simp [sigmaBlock_apply, Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]

/-- Subadditivity of graph-block bandwidth under matrix multiplication. -/
theorem IsGraphBlockBanded.mul {R : Type*} [Semiring R] [Fintype V] {ι κ μ : V → Type*}
    [∀ j, Fintype (κ j)] {D : Digraph V} {b₁ b₂ : ℕ}
    {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R}
    {N : Matrix (Σ j : V, κ j) (Σ k : V, μ k) R}
    (hM : IsGraphBlockBanded D b₁ M) (hN : IsGraphBlockBanded D b₂ N) :
    IsGraphBlockBanded D (b₁ + b₂) (M * N) := by
  intro i k hgt; rw [sigmaBlock_mul]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : (b₁ : ENat) < D.edist i j
  · rw [hM i j hij, Matrix.zero_mul]
  · have hjk : (b₂ : ENat) < D.edist j k := by
      by_contra! hle
      exact not_le_of_gt hgt ((D.edist_triangle i j k).trans
        (by exact_mod_cast add_le_add (le_of_not_gt hij) hle))
    rw [hN j k hjk, Matrix.mul_zero]

/-- Powers of a `b`-block-banded square matrix: `M ^ k` is `(k * b)`-block-banded on `D`. -/
theorem IsGraphBlockBanded.pow {R : Type*} [Semiring R] [Fintype V] [DecidableEq V]
    {ι : V → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {D : Digraph V} {b : ℕ} {M : Matrix (Σ i : V, ι i) (Σ j : V, ι j) R}
    (hM : IsGraphBlockBanded D b M) (k : ℕ) :
    IsGraphBlockBanded D (k * b) (M ^ k) := by
  induction k with
  | zero => simpa using isGraphBlockBanded_one D 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hM

end GraphBlockBandedAndSED

end Matrix

namespace Digraph.IsSymmetric

/-- On a symmetric digraph `D`, directed distance is symmetric: `D.edist i j = D.edist j i`. -/
theorem edist_comm {V : Type*} {D : Digraph V} (hsymm : D.IsSymmetric)
    (i j : V) : D.edist i j = D.edist j i := by
  rw [← D.edist_reverse j i, Digraph.isSymmetric_iff_reverse_eq.mp hsymm]

end Digraph.IsSymmetric

namespace Matrix

section GraphBlockBandedAndSED

variable {V : Type*}

/-- On a symmetric digraph `D`, `IsGraphBlockBanded D b` is preserved by transposition. -/
theorem IsGraphBlockBanded.transpose {R : Type*} [Zero R] {ι κ : V → Type*}
    {D : Digraph V} (hsymm : D.IsSymmetric) {b : ℕ}
    {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) R} (hM : IsGraphBlockBanded D b M) :
    IsGraphBlockBanded D b Mᵀ := fun j i hgt ↦ by
  rw [sigmaBlock_transpose, hM i j (hsymm.edist_comm i j ▸ hgt), transpose_zero]

/-- **Spatial exponential decay (`SED`)** of a dependent block-partitioned matrix `M` over
`[RCLike 𝕜]` with respect to `D : Digraph V`, amplitude `C : ℝ`, and decay rate `ρ : ℝ`:
every unreachable pair `D.edist i j = ⊤` has `sigmaBlock M i j = 0`, and every reachable pair
`D.edist i j = (d : ENat)` satisfies `‖sigmaBlock M i j‖ ≤ C * ρ ^ d` in
`Matrix.Norms.L2Operator`. -/
def HasSpatialExpDecay {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (D : Digraph V) (C ρ : ℝ) (M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜) : Prop :=
  0 ≤ C ∧ ρ ∈ Set.Ioo 0 1 ∧
    (∀ i j : V, D.edist i j = ⊤ → sigmaBlock M i j = 0) ∧
    ∀ (i j : V) (d : ℕ), D.edist i j = d → ‖sigmaBlock M i j‖ ≤ C * ρ ^ d

/-- Definitional unfolding of `Matrix.HasSpatialExpDecay`. -/
theorem hasSpatialExpDecay_def {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (D : Digraph V) (C ρ : ℝ) (M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜) :
    HasSpatialExpDecay D C ρ M =
      (0 ≤ C ∧ ρ ∈ Set.Ioo 0 1 ∧
        (∀ i j : V, D.edist i j = ⊤ → sigmaBlock M i j = 0) ∧
        ∀ (i j : V) (d : ℕ), D.edist i j = d → ‖sigmaBlock M i j‖ ≤ C * ρ ^ d) := rfl

/-- Characterization of `Matrix.HasSpatialExpDecay`. -/
@[simp, grind =]
theorem hasSpatialExpDecay_iff {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {D : Digraph V} {C ρ : ℝ} {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜} :
    HasSpatialExpDecay D C ρ M ↔
      0 ≤ C ∧ ρ ∈ Set.Ioo 0 1 ∧
        (∀ i j : V, D.edist i j = ⊤ → sigmaBlock M i j = 0) ∧
        ∀ (i j : V) (d : ℕ), D.edist i j = d → ‖sigmaBlock M i j‖ ≤ C * ρ ^ d := .rfl

/-- Parameter monotonicity of `Matrix.HasSpatialExpDecay`. -/
theorem HasSpatialExpDecay.mono {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {D : Digraph V} {C₁ C₂ ρ₁ ρ₂ : ℝ} {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    (h : HasSpatialExpDecay D C₁ ρ₁ M) (hC : C₁ ≤ C₂) (hρ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    HasSpatialExpDecay D C₂ ρ₂ M := by
  obtain ⟨hC₁, hρ₁, htop, hfin⟩ := h
  exact ⟨hC₁.trans hC, ⟨hρ₁.1.trans_le hρ, hρ₂⟩, htop, fun i j d hed ↦
    (hfin i j d hed).trans (mul_le_mul hC (pow_le_pow_left₀ hρ₁.1.le hρ d)
      (pow_nonneg hρ₁.1.le d) (hC₁.trans hC))⟩

/-- Zero matrix satisfies `HasSpatialExpDecay D 0 ρ` for every `ρ ∈ (0, 1)`. -/
theorem hasSpatialExpDecay_zero {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (D : Digraph V) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    HasSpatialExpDecay D 0 ρ (0 : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜) :=
  ⟨le_rfl, hρ, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp⟩

/-- Closure of `Matrix.HasSpatialExpDecay` under negation. -/
theorem HasSpatialExpDecay.neg {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {D : Digraph V} {C ρ : ℝ} {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    (h : HasSpatialExpDecay D C ρ M) : HasSpatialExpDecay D C ρ (-M) :=
  ⟨h.1, h.2.1, fun i j hij ↦ by rw [sigmaBlock_neg, h.2.2.1 i j hij, neg_zero],
    fun i j d hed ↦ by rw [sigmaBlock_neg, norm_neg]; exact h.2.2.2 i j d hed⟩

/-- Closure of `Matrix.HasSpatialExpDecay` under scalar multiplication. -/
theorem HasSpatialExpDecay.smul {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {D : Digraph V} {C ρ : ℝ} (c : 𝕜) {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    (h : HasSpatialExpDecay D C ρ M) : HasSpatialExpDecay D (‖c‖ * C) ρ (c • M) :=
  ⟨mul_nonneg (norm_nonneg c) h.1, h.2.1,
    fun i j hij ↦ by rw [sigmaBlock_smul, h.2.2.1 i j hij, smul_zero],
    fun i j d hed ↦ by
      rw [sigmaBlock_smul, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.2.2.2 i j d hed) (norm_nonneg c)⟩

/-- Closure of `Matrix.HasSpatialExpDecay` under addition. -/
theorem HasSpatialExpDecay.add {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {D : Digraph V} {C₁ C₂ ρ₁ ρ₂ : ℝ} {M₁ M₂ : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    (h₁ : HasSpatialExpDecay D C₁ ρ₁ M₁) (h₂ : HasSpatialExpDecay D C₂ ρ₂ M₂) :
    HasSpatialExpDecay D (C₁ + C₂) (max ρ₁ ρ₂) (M₁ + M₂) := by
  have hmax := max_lt h₁.2.1.2 h₂.2.1.2
  have h₁' := h₁.mono le_rfl (le_max_left ρ₁ ρ₂) hmax
  have h₂' := h₂.mono le_rfl (le_max_right ρ₁ ρ₂) hmax
  refine ⟨add_nonneg h₁'.1 h₂'.1, h₁'.2.1,
    fun i j hij ↦ by rw [sigmaBlock_add, h₁'.2.2.1 i j hij, h₂'.2.2.1 i j hij, add_zero],
    fun i j d hed ↦ ?_⟩
  rw [sigmaBlock_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁'.2.2.2 i j d hed) (h₂'.2.2.2 i j d hed))

/-- Closure of `Matrix.HasSpatialExpDecay` under subtraction. -/
theorem HasSpatialExpDecay.sub {𝕜 : Type*} [RCLike 𝕜] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {D : Digraph V} {C₁ C₂ ρ₁ ρ₂ : ℝ} {M₁ M₂ : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    (h₁ : HasSpatialExpDecay D C₁ ρ₁ M₁) (h₂ : HasSpatialExpDecay D C₂ ρ₂ M₂) :
    HasSpatialExpDecay D (C₁ + C₂) (max ρ₁ ρ₂) (M₁ - M₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

private lemma l2_opNorm_transpose_real {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

/-- On a symmetric digraph `D`, `Matrix.HasSpatialExpDecay` for real matrices is preserved by
transposition. -/
theorem HasSpatialExpDecay.transpose {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {D : Digraph V} (hsymm : D.IsSymmetric) {C ρ : ℝ}
    {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) ℝ} (h : HasSpatialExpDecay D C ρ M) :
    HasSpatialExpDecay D C ρ Mᵀ :=
  ⟨h.1, h.2.1, fun j i hji ↦ by
      rw [sigmaBlock_transpose, h.2.2.1 i j (hsymm.edist_comm i j ▸ hji), transpose_zero],
    fun j i d hji ↦ by
      rw [sigmaBlock_transpose, l2_opNorm_transpose_real]
      exact h.2.2.2 i j d (hsymm.edist_comm i j ▸ hji)⟩

/-- Every `b`-block-banded matrix with `‖M‖ ≤ L` (`0 ≤ L`) satisfies
`HasSpatialExpDecay D (L * (ρ⁻¹) ^ b) ρ M` for any `ρ ∈ (0, 1)`. -/
theorem IsGraphBlockBanded.hasSpatialExpDecay {𝕜 : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    {ι κ : V → Type*} [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {D : Digraph V} {b : ℕ} {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    (hband : IsGraphBlockBanded D b M) {L ρ : ℝ} (hL : 0 ≤ L) (hnorm : ‖M‖ ≤ L)
    (hρ : ρ ∈ Set.Ioo 0 1) :
    HasSpatialExpDecay D (L * (ρ⁻¹) ^ b) ρ M := by
  have hρ_pos : 0 < ρ := hρ.1
  refine ⟨by positivity, hρ, fun i j htop ↦ hband i j (htop ▸ ENat.natCast_lt_top b), ?_⟩
  intro i j d hed
  by_cases hdb : d ≤ b
  · have hpow : 1 ≤ (ρ⁻¹) ^ b * ρ ^ d := by
      calc (1 : ℝ) = (ρ⁻¹) ^ d * ρ ^ d := by rw [← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow]
        _ ≤ (ρ⁻¹) ^ b * ρ ^ d := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ ((one_le_inv₀ hρ_pos).mpr hρ.2.le) hdb) (by positivity)
    calc ‖sigmaBlock M i j‖
        ≤ L * 1 := by rw [mul_one]; exact (l2_opNorm_sigmaBlock_le M i j).trans hnorm
      _ ≤ (L * (ρ⁻¹) ^ b) * ρ ^ d := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hL
  · rw [hband i j (hed ▸ Nat.cast_lt.mpr (Nat.lt_of_not_ge hdb)), norm_zero]; positivity

/-- **Closedness of `Matrix.HasSpatialExpDecay` under entrywise limits**. -/
theorem HasSpatialExpDecay.of_tendsto {α 𝕜 : Type*} [RCLike 𝕜] [Finite V] {ι κ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    {l : Filter α} [l.NeBot] {D : Digraph V} {C ρ : ℝ}
    {M : α → Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    {Mstar : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    (hlim : Tendsto M l (𝓝 Mstar))
    (hSED : ∀ k : α, HasSpatialExpDecay D C ρ (M k)) :
    HasSpatialExpDecay D C ρ Mstar := by
  have := Fintype.ofFinite V
  obtain ⟨k₀⟩ : Nonempty α := l.nonempty_of_neBot
  have hblk_lim : ∀ i j : V,
      Tendsto (fun k : α ↦ sigmaBlock (M k) i j) l (𝓝 (sigmaBlock Mstar i j)) := fun i j ↦ by
    let φ : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜 →ₗ[𝕜] Matrix (ι i) (κ j) 𝕜 :=
      { toFun := fun X ↦ sigmaBlock X i j
        map_add' := fun X Y ↦ sigmaBlock_add X Y i j
        map_smul' := fun r X ↦ sigmaBlock_smul r X i j }
    exact (φ.continuous_of_finiteDimensional.tendsto Mstar).comp hlim
  exact ⟨(hSED k₀).1, (hSED k₀).2.1,
    fun i j hij ↦ tendsto_nhds_unique (hblk_lim i j)
      (tendsto_const_nhds.congr fun k ↦ ((hSED k).2.2.1 i j hij).symm),
    fun i j d hed ↦ le_of_tendsto ((continuous_norm.tendsto _).comp (hblk_lim i j))
      (Eventually.of_forall fun k ↦ (hSED k).2.2.2 i j d hed)⟩

end GraphBlockBandedAndSED

/-! ### 2. Closed-ball volume growth, banded-SED products, and Neumann inverse decay -/

section BallGrowthAndNeumannDecay

/-- Closed directed metric ball `{j : V | D.edist i j ≤ r}` of radius `r : ℕ` around `i : V`. -/
noncomputable def digraphClosedBall {V : Type*} [Fintype V] (D : Digraph V) (i : V) (r : ℕ) :
    Finset V := (Set.toFinite {j : V | D.edist i j ≤ r}).toFinset

/-- Definitional unfolding of `Matrix.digraphClosedBall`. -/
theorem digraphClosedBall_def {V : Type*} [Fintype V] (D : Digraph V) (i : V) (r : ℕ) :
    digraphClosedBall D i r = (Set.toFinite {j : V | D.edist i j ≤ r}).toFinset := rfl

/-- Membership characterization for `Matrix.digraphClosedBall`. -/
@[simp, grind =]
theorem mem_digraphClosedBall_iff {V : Type*} [Fintype V] {D : Digraph V} {i j : V} {r : ℕ} :
    j ∈ digraphClosedBall D i r ↔ D.edist i j ≤ r := by simp [digraphClosedBall_def]

/-- Exact radius-`0` closed ball: `digraphClosedBall D i 0 = {i}`. -/
@[simp]
theorem digraphClosedBall_zero {V : Type*} [Fintype V] (D : Digraph V) (i : V) :
    digraphClosedBall D i 0 = {i} := by ext j; simp [mem_digraphClosedBall_iff, eq_comm]

/-- Exponential closed-ball volume bound: `(digraphClosedBall D i r).card ≤ (Δ + 1) ^ r`. -/
theorem card_digraphClosedBall_le_pow {V : Type*} [Fintype V]
    {D : Digraph V} {Δ : ℕ} (hΔ : ∀ v : V, D.outDegree v ≤ Δ) (i : V) (r : ℕ) :
    (digraphClosedBall D i r).card ≤ (Δ + 1) ^ r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    have hsub : digraphClosedBall D i (r + 1) ⊆
        (digraphClosedBall D i r).biUnion
          (fun u ↦ insert u (Set.toFinite (D.outNeighborSet u)).toFinset) := by
      intro w hw; rw [mem_digraphClosedBall_iff, D.edist_le_iff_exists_arrowWalk] at hw
      rcases hw with ⟨_ | @⟨u, _, q, e⟩, hp⟩
      · exact Finset.mem_biUnion.mpr ⟨i, by simp, Finset.mem_insert_self i _⟩
      · have hq : TauCeti.ArrowWalk.length q ≤ r := by
          have : TauCeti.ArrowWalk.length q + 1 ≤ r + 1 := hp; omega
        exact Finset.mem_biUnion.mpr ⟨u,
          mem_digraphClosedBall_iff.mpr ((D.edist_le_length q).trans (Nat.cast_le.mpr hq)),
          Finset.mem_insert_of_mem (by simp [e.down])⟩
    have hstep : ∀ u : V, (insert u (Set.toFinite (D.outNeighborSet u)).toFinset).card ≤ Δ + 1 :=
      fun u ↦ by
        have hnc : (Set.toFinite (D.outNeighborSet u)).toFinset.card = D.outDegree u := by
          rw [D.outDegree_eq_ncard, ← Set.ncard_coe_finset]; congr 1; ext; simp
        exact (Finset.card_insert_le _ _).trans (hnc ▸ Nat.add_le_add_right (hΔ u) 1)
    calc (digraphClosedBall D i (r + 1)).card
        ≤ ∑ u ∈ digraphClosedBall D i r,
            (insert u (Set.toFinite (D.outNeighborSet u)).toFinset).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ digraphClosedBall D i r, (Δ + 1) := Finset.sum_le_sum fun u _ ↦ hstep u
      _ = (digraphClosedBall D i r).card * (Δ + 1) := by simp
      _ ≤ (Δ + 1) ^ (r + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right (Δ + 1) ih

/-- Multiplication of a `b`-block-banded matrix on the left of an SED matrix preserves the exact
decay rate `ρ` with dimension-free amplitude `Bb * L * C * (ρ⁻¹) ^ b`. -/
theorem IsGraphBlockBanded.mul_hasSpatialExpDecay {V 𝕜 : Type*} [RCLike 𝕜] [Fintype V]
    [DecidableEq V] {ι κ μ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    [∀ k, Fintype (μ k)] [∀ k, DecidableEq (μ k)]
    {D : Digraph V} {b : ℕ} {L C ρ Bb : ℝ}
    {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    {N : Matrix (Σ j : V, κ j) (Σ k : V, μ k) 𝕜}
    (hM : IsGraphBlockBanded D b M) (hL : 0 ≤ L) (hM_norm : ‖M‖ ≤ L)
    (hN : HasSpatialExpDecay D C ρ N) (hBb : 0 ≤ Bb)
    (hball : ∀ i : V, ((digraphClosedBall D i b).card : ℝ) ≤ Bb) :
    HasSpatialExpDecay D (Bb * L * C * (ρ⁻¹) ^ b) ρ (M * N) := by
  obtain ⟨hC, hρ, hN_top, hN_fin⟩ := hN; have hρ_pos : 0 < ρ := hρ.1
  refine ⟨by positivity, hρ, ?_, ?_⟩
  · intro i k hik_top; rw [sigmaBlock_mul]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (b : ENat) < D.edist i j
    · rw [hM i j hij, Matrix.zero_mul]
    · have hjk : D.edist j k = ⊤ := by
        by_contra hjk_ne
        exact ((D.edist_triangle i j k).trans_lt (ENat.add_lt_top.mpr
          ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ENat.natCast_ne_top b) (le_of_not_gt hij)),
            lt_top_iff_ne_top.mpr hjk_ne⟩)).ne hik_top
      rw [hN_top j k hjk, Matrix.mul_zero]
  · intro i k d hik_d; rw [sigmaBlock_mul]
    have hsum_eq : (∑ j : V, sigmaBlock M i j * sigmaBlock N j k) =
        ∑ j ∈ digraphClosedBall D i b, sigmaBlock M i j * sigmaBlock N j k :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        rw [mem_digraphClosedBall_iff, not_le] at hj; rw [hM i j hj, Matrix.zero_mul]).symm
    rw [hsum_eq]
    have hterm : ∀ j ∈ digraphClosedBall D i b,
        ‖sigmaBlock M i j * sigmaBlock N j k‖ ≤ L * C * (ρ⁻¹) ^ b * ρ ^ d := fun j hj ↦ by
      rw [mem_digraphClosedBall_iff] at hj
      have hm : ‖sigmaBlock M i j‖ ≤ L := (l2_opNorm_sigmaBlock_le M i j).trans hM_norm
      cases hjk : D.edist j k with
      | top => rw [hN_top j k hjk, Matrix.mul_zero, norm_zero]; positivity
      | coe d₂ =>
        have hd_le : d ≤ b + d₂ := Nat.cast_le.mp
          (((hik_d ▸ hjk ▸ D.edist_triangle i j k) : (d : ENat) ≤ _).trans
            (add_le_add_left hj (d₂ : ENat)))
        have hpow : ρ ^ d₂ ≤ (ρ⁻¹) ^ b * ρ ^ d := by
          calc ρ ^ d₂ = (ρ⁻¹ * ρ) ^ b * ρ ^ d₂ := by
                rw [inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
            _ = (ρ⁻¹) ^ b * ρ ^ (b + d₂) := by rw [mul_pow, mul_assoc, ← pow_add]
            _ ≤ (ρ⁻¹) ^ b * ρ ^ d := mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hρ_pos.le hρ.2.le hd_le) (by positivity)
        calc ‖sigmaBlock M i j * sigmaBlock N j k‖
            ≤ L * (C * ρ ^ d₂) := (l2_opNorm_mul _ _).trans
                (mul_le_mul hm (hN_fin j k d₂ hjk) (norm_nonneg _) hL)
          _ ≤ L * (C * ((ρ⁻¹) ^ b * ρ ^ d)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC) hL
          _ = L * C * (ρ⁻¹) ^ b * ρ ^ d := by ring
    calc ‖∑ j ∈ digraphClosedBall D i b, sigmaBlock M i j * sigmaBlock N j k‖
        ≤ ∑ _j ∈ digraphClosedBall D i b, (L * C * (ρ⁻¹) ^ b * ρ ^ d) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = ((digraphClosedBall D i b).card : ℝ) * (L * C * (ρ⁻¹) ^ b * ρ ^ d) := by simp
      _ ≤ (Bb * L * C * (ρ⁻¹) ^ b) * ρ ^ d := by
          have := mul_le_mul_of_nonneg_right (hball i)
            (by positivity : 0 ≤ L * C * (ρ⁻¹) ^ b * ρ ^ d); linarith

/-- Multiplication of an SED matrix on the left of a `b`-block-banded matrix preserves the exact
decay rate `ρ` with dimension-free amplitude `Bb * C * L * (ρ⁻¹) ^ b`. -/
theorem HasSpatialExpDecay.mul_isGraphBlockBanded {V 𝕜 : Type*} [RCLike 𝕜] [Fintype V]
    [DecidableEq V] {ι κ μ : V → Type*}
    [∀ i, Fintype (ι i)] [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    [∀ k, Fintype (μ k)] [∀ k, DecidableEq (μ k)]
    {D : Digraph V} {b : ℕ} {C L ρ Bb : ℝ}
    {M : Matrix (Σ i : V, ι i) (Σ j : V, κ j) 𝕜}
    {N : Matrix (Σ j : V, κ j) (Σ k : V, μ k) 𝕜}
    (hM : HasSpatialExpDecay D C ρ M)
    (hN : IsGraphBlockBanded D b N) (hL : 0 ≤ L) (hN_norm : ‖N‖ ≤ L)
    (hBb : 0 ≤ Bb) (hball_in : ∀ k : V, ((digraphClosedBall D.reverse k b).card : ℝ) ≤ Bb) :
    HasSpatialExpDecay D (Bb * C * L * (ρ⁻¹) ^ b) ρ (M * N) := by
  obtain ⟨hC, hρ, hM_top, hM_fin⟩ := hM; have hρ_pos : 0 < ρ := hρ.1
  refine ⟨by positivity, hρ, ?_, ?_⟩
  · intro i k hik_top; rw [sigmaBlock_mul]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : (b : ENat) < D.edist j k
    · rw [hN j k hjk, Matrix.mul_zero]
    · have hij : D.edist i j = ⊤ := by
        by_contra hij_ne
        exact ((D.edist_triangle i j k).trans_lt (ENat.add_lt_top.mpr
          ⟨lt_top_iff_ne_top.mpr hij_ne, lt_top_iff_ne_top.mpr
            (ne_top_of_le_ne_top (ENat.natCast_ne_top b) (le_of_not_gt hjk))⟩)).ne hik_top
      rw [hM_top i j hij, Matrix.zero_mul]
  · intro i k d hik_d; rw [sigmaBlock_mul]
    have hsum_eq : (∑ j : V, sigmaBlock M i j * sigmaBlock N j k) =
        ∑ j ∈ digraphClosedBall D.reverse k b, sigmaBlock M i j * sigmaBlock N j k :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        rw [mem_digraphClosedBall_iff, D.edist_reverse, not_le] at hj
        rw [hN j k hj, Matrix.mul_zero]).symm
    rw [hsum_eq]
    have hterm : ∀ j ∈ digraphClosedBall D.reverse k b,
        ‖sigmaBlock M i j * sigmaBlock N j k‖ ≤ C * L * (ρ⁻¹) ^ b * ρ ^ d := fun j hj ↦ by
      rw [mem_digraphClosedBall_iff, D.edist_reverse] at hj
      have hn : ‖sigmaBlock N j k‖ ≤ L := (l2_opNorm_sigmaBlock_le N j k).trans hN_norm
      cases hij : D.edist i j with
      | top => rw [hM_top i j hij, Matrix.zero_mul, norm_zero]; positivity
      | coe d₁ =>
        have hd_le : d ≤ d₁ + b := Nat.cast_le.mp
          (((hik_d ▸ hij ▸ D.edist_triangle i j k) : (d : ENat) ≤ _).trans
            (add_le_add_right hj (d₁ : ENat)))
        have hpow : ρ ^ d₁ ≤ (ρ⁻¹) ^ b * ρ ^ d := by
          calc ρ ^ d₁ = (ρ⁻¹ * ρ) ^ b * ρ ^ d₁ := by
                rw [inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
            _ = (ρ⁻¹) ^ b * ρ ^ (b + d₁) := by rw [mul_pow, mul_assoc, ← pow_add]
            _ ≤ (ρ⁻¹) ^ b * ρ ^ d := mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hρ_pos.le hρ.2.le (by omega)) (by positivity)
        calc ‖sigmaBlock M i j * sigmaBlock N j k‖
            ≤ (C * ρ ^ d₁) * L := (l2_opNorm_mul _ _).trans
                (mul_le_mul (hM_fin i j d₁ hij) hn (norm_nonneg _) (by positivity))
          _ = C * L * ρ ^ d₁ := by ring
          _ ≤ C * L * ((ρ⁻¹) ^ b * ρ ^ d) := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hL)
          _ = C * L * (ρ⁻¹) ^ b * ρ ^ d := by ring
    calc ‖∑ j ∈ digraphClosedBall D.reverse k b, sigmaBlock M i j * sigmaBlock N j k‖
        ≤ ∑ _j ∈ digraphClosedBall D.reverse k b, (C * L * (ρ⁻¹) ^ b * ρ ^ d) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = ((digraphClosedBall D.reverse k b).card : ℝ) * (C * L * (ρ⁻¹) ^ b * ρ ^ d) := by simp
      _ ≤ (Bb * C * L * (ρ⁻¹) ^ b) * ρ ^ d := by
          have := mul_le_mul_of_nonneg_right (hball_in k)
            (by positivity : 0 ≤ C * L * (ρ⁻¹) ^ b * ρ ^ d); linarith

/-- **Spatial exponential decay of convergent power series of a banded matrix**: if `M` is
`b`-block-banded (`1 ≤ b`) and `‖c k • M ^ k‖ ≤ κ * μ ^ k` (`0 ≤ κ`, `μ ∈ (0, 1)`), then
`∑' k, c k • M ^ k` satisfies `HasSpatialExpDecay D (κ / (1 - μ)) (μ ^ (1 / b))`. -/
theorem IsGraphBlockBanded.hasSpatialExpDecay_tsum_pow {V 𝕜 : Type*} [RCLike 𝕜] [Fintype V]
    [DecidableEq V] {ι : V → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {D : Digraph V} {b : ℕ} (hb : 1 ≤ b) {M : Matrix (Σ i : V, ι i) (Σ j : V, ι j) 𝕜}
    (hband : IsGraphBlockBanded D b M) (c : ℕ → 𝕜) {κ μ : ℝ}
    (hκ : 0 ≤ κ) (hμ : μ ∈ Set.Ioo 0 1) (hterm : ∀ k : ℕ, ‖c k • M ^ k‖ ≤ κ * μ ^ k) :
    HasSpatialExpDecay D (κ / (1 - μ)) (μ ^ ((1 : ℝ) / (b : ℝ))) (∑' k : ℕ, c k • M ^ k) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hμ_pos : 0 < μ := hμ.1; have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  set ρ : ℝ := μ ^ ((1 : ℝ) / (b : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hμ_pos _
  have hρ_lt_one : ρ < 1 := Real.rpow_lt_one hμ_pos.le hμ.2 (div_pos zero_lt_one hb_pos)
  have hρ_pow_b : ρ ^ b = μ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ_pos.le, one_div_mul_cancel hb_pos.ne',
      Real.rpow_one]
  have hgeom : Summable (fun k : ℕ ↦ κ * μ ^ k) :=
    (summable_geometric_of_lt_one hμ_pos.le hμ.2).mul_left κ
  have hsum_mat : Summable (fun k : ℕ ↦ c k • M ^ k) := Summable.of_norm_bounded hgeom hterm
  let S := ∑' k : ℕ, c k • M ^ k
  have hhasSum_blk : ∀ i j : V,
      HasSum (fun k : ℕ ↦ sigmaBlock (c k • M ^ k) i j) (sigmaBlock S i j) := fun i j ↦ by
    let φ : Matrix (Σ i : V, ι i) (Σ j : V, ι j) 𝕜 →ₗ[𝕜] Matrix (ι i) (ι j) 𝕜 :=
      { toFun := fun X ↦ sigmaBlock X i j, map_add' := fun X Y ↦ sigmaBlock_add X Y i j,
        map_smul' := fun r X ↦ sigmaBlock_smul r X i j }
    exact hsum_mat.hasSum.map φ φ.continuous_of_finiteDimensional
  refine ⟨div_nonneg hκ h1μ_pos.le, ⟨hρ_pos, hρ_lt_one⟩, fun i j hij_top ↦ ?_, fun i j d hed ↦ ?_⟩
  · exact (hhasSum_blk i j).unique (hasSum_zero.congr_fun fun k ↦ by
      rw [sigmaBlock_smul, (hband.pow k) i j (hij_top ▸ ENat.natCast_lt_top (k * b)), smul_zero])
  · let k₀ : ℕ := (d + b - 1) / b
    have hk₀_mul : d ≤ k₀ * b := by
      dsimp only [k₀]; have := Nat.div_add_mod (d + b - 1) b; have := Nat.mod_lt (d + b - 1) hb
      have := Nat.mul_comm b ((d + b - 1) / b); omega
    have hvanish : ∀ k < k₀, sigmaBlock (c k • M ^ k) i j = 0 := fun k hk ↦ by
      have hkb_lt : k * b < d := by
        dsimp only [k₀] at hk; have := Nat.mul_le_mul_right b hk
        have : ((d + b - 1) / b) * b ≤ d + b - 1 := by rw [mul_comm]; exact Nat.mul_div_le _ _
        have := Nat.succ_mul k b; omega
      rw [sigmaBlock_smul, (hband.pow k) i j (hed ▸ Nat.cast_lt.mpr hkb_lt), smul_zero]
    have hblk_norm_le : ∀ k : ℕ, ‖sigmaBlock (c k • M ^ k) i j‖ ≤ κ * μ ^ k := fun k ↦
      (l2_opNorm_sigmaBlock_le (c k • M ^ k) i j).trans (hterm k)
    have hshift :
        HasSum (fun m : ℕ ↦ sigmaBlock (c (m + k₀) • M ^ (m + k₀)) i j) (sigmaBlock S i j) := by
      have hinit : (∑ k ∈ Finset.range k₀, sigmaBlock (c k • M ^ k) i j) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hvanish k (Finset.mem_range.mp hk)
      have hshift_sum := (_root_.hasSum_nat_add_iff' k₀).mpr (hhasSum_blk i j)
      rwa [hinit, sub_zero] at hshift_sum
    have hshift_summable : Summable (fun m : ℕ ↦ ‖sigmaBlock (c (m + k₀) • M ^ (m + k₀)) i j‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ hblk_norm_le (m + k₀)) (hgeom.comp_injective (add_left_injective k₀))
    have hμ_k0_le : μ ^ k₀ ≤ ρ ^ d := by
      rw [← hρ_pow_b, ← pow_mul, mul_comm b k₀]
      exact pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le hk₀_mul
    calc ‖sigmaBlock S i j‖
        ≤ ∑' m : ℕ, κ * μ ^ (m + k₀) := by
          rw [← hshift.tsum_eq]
          exact (norm_tsum_le_tsum_norm hshift_summable).trans
            (Summable.tsum_le_tsum (fun m ↦ hblk_norm_le (m + k₀)) hshift_summable
              (hgeom.comp_injective (add_left_injective k₀)))
      _ = (κ * μ ^ k₀) * ∑' m : ℕ, μ ^ m := by
          rw [show (fun m : ℕ ↦ κ * μ ^ (m + k₀)) = fun m ↦ (κ * μ ^ k₀) * μ ^ m from
            funext fun m ↦ by rw [pow_add]; ring, tsum_mul_left]
      _ = (κ / (1 - μ)) * μ ^ k₀ := by
          rw [tsum_geometric_of_lt_one hμ_pos.le hμ.2, div_eq_mul_inv]; ring
      _ ≤ (κ / (1 - μ)) * ρ ^ d := mul_le_mul_of_nonneg_left hμ_k0_le (div_nonneg hκ h1μ_pos.le)

/-- **Uniform Neumann contraction and inverse series for a real positive-definite matrix**. -/
theorem posDef_inv_eq_neumann_tsum {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} {η M : ℝ}
    (hS : S.PosSemidef) (hlo : (S - η • (1 : Matrix n n ℝ)).PosSemidef)
    (hη : 0 < η) (hM : ‖S‖ ≤ M) :
    let hm : ℝ := max M η
    let c : ℝ := (hm + η)⁻¹
    0 < c ∧ ‖(1 : Matrix n n ℝ) - c • S‖ ≤ hm / (hm + η) ∧ hm / (hm + η) < 1 ∧
      S⁻¹ = c • ∑' k : ℕ, ((1 : Matrix n n ℝ) - c • S) ^ k := by
  intro hm c
  have hhm_pos : 0 < hm := hη.trans_le (le_max_right M η)
  have hS_le_hm : ‖S‖ ≤ hm := hM.trans (le_max_left M η)
  have hden_pos : 0 < hm + η := by linarith
  have hc_pos : 0 < c := inv_pos.mpr hden_pos
  have hratio_lt : hm / (hm + η) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  set T : Matrix n n ℝ := 1 - c • S
  have hT_herm : T.IsHermitian :=
    isHermitian_one.sub (isHermitian_iff_isSymm.mpr (hS.isHermitian.isSymm.smul c))
  have hnorm_T : ‖T‖ ≤ hm / (hm + η) := by
    rw [hT_herm.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hhm_pos.le hden_pos.le)).mpr fun i ↦ ?_
    let v : EuclideanSpace ℝ n := hT_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hT_herm.eigenvectorBasis.norm_eq_one i
    have hTv : T.toEuclideanLin v = hT_herm.eigenvalues i • v :=
      WithLp.ofLp_injective 2 (by simpa [toLpLin_apply, v] using hT_herm.mulVec_eigenvectorBasis i)
    have hinner_T : ⟪v, T.toEuclideanLin v⟫_ℝ = hT_herm.eigenvalues i := by
      rw [hTv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have hinner_one : ⟪v, (1 : Matrix n n ℝ).toEuclideanLin v⟫_ℝ = 1 := by
      have h1v : (1 : Matrix n n ℝ).toEuclideanLin v = v := WithLp.ofLp_injective 2 (by simp)
      rw [h1v, real_inner_self_eq_norm_sq, hv_norm, one_pow]
    have hinner_decomp : ⟪v, T.toEuclideanLin v⟫_ℝ = 1 - c * ⟪v, S.toEuclideanLin v⟫_ℝ := by
      dsimp only [T]
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, hinner_one, map_smul,
        LinearMap.smul_apply, real_inner_smul_right]
    have hSv_le : ⟪v, S.toEuclideanLin v⟫_ℝ ≤ hm := by
      calc ⟪v, S.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖S.toEuclideanLin v‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖v‖ * (‖S‖ * ‖v‖) := mul_le_mul_of_nonneg_left (S.l2_opNorm_mulVec v) (norm_nonneg _)
        _ ≤ hm := by rw [hv_norm, one_mul, mul_one]; exact hS_le_hm
    have hSv_ge : η ≤ ⟪v, S.toEuclideanLin v⟫_ℝ := by
      have hdot : 0 ≤ v.ofLp ⬝ᵥ ((S - η • 1) *ᵥ v.ofLp) := by
        simpa using hlo.dotProduct_mulVec_nonneg v.ofLp
      have hdot_S : v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) = ⟪v, S.toEuclideanLin v⟫_ℝ := by
        simp [PiLp.inner_apply, dotProduct, mul_comm]
      have hdot_one : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq v; rw [hv_norm, one_pow] at hsq
        simpa [dotProduct, Real.norm_eq_abs, sq] using hsq.symm
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hdot_S, hdot_one, mul_one, sub_nonneg] at hdot; exact hdot
    rw [Real.norm_eq_abs, hinner_T.symm.trans hinner_decomp, abs_le]
    have hc_mul_hm : c * hm = hm / (hm + η) := by dsimp only [c]; ring
    have hc_mul_η : 1 - c * η = hm / (hm + η) := by dsimp only [c]; field_simp [hden_pos.ne']; ring
    have := mul_le_mul_of_nonneg_left hSv_ge hc_pos.le
    have := mul_le_mul_of_nonneg_left hSv_le hc_pos.le
    have : hm / (hm + η) + η / (hm + η) = 1 := by field_simp [hden_pos.ne']
    have : 0 ≤ η / (hm + η) := div_nonneg hη.le hden_pos.le
    exact ⟨by linarith, by linarith⟩
  have hT_lt_one : ‖T‖ < 1 := hnorm_T.trans_lt hratio_lt
  have hgeom_inv : ∑' k : ℕ, T ^ k = (1 - T)⁻¹ := by
    rw [geom_series_eq_inverse T hT_lt_one, nonsing_inv_eq_ringInverse]
  have h1subT : 1 - T = c • S := by dsimp only [T]; abel
  have hS_det_unit : IsUnit S.det := (isUnit_iff_isUnit_det S).mp
    (posDef_of_posDef_of_posSemidef_sub (PosDef.one.smul hη) hlo).isUnit
  have hsmul_inv : (c • S)⁻¹ = c⁻¹ • S⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul,
      Matrix.mul_nonsing_inv S hS_det_unit])
  exact ⟨hc_pos, hnorm_T, hratio_lt, by
    rw [hgeom_inv, h1subT, hsmul_inv, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩

/-- **Spatial exponential decay of the inverse of a graph-block-banded positive-definite
matrix**. -/
theorem IsGraphBlockBanded.hasSpatialExpDecay_inv_of_posDef {V : Type*} [Fintype V]
    [DecidableEq V] {ι : V → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {D : Digraph V} {b : ℕ} (hb : 1 ≤ b) {S : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ} {η M : ℝ}
    (hband : IsGraphBlockBanded D b S)
    (hS : S.PosSemidef) (hlo : (S - η • (1 : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ)).PosSemidef)
    (hη : 0 < η) (hM : ‖S‖ ≤ M) :
    let hm : ℝ := max M η
    let μ : ℝ := hm / (hm + η)
    HasSpatialExpDecay D (η⁻¹) (μ ^ ((1 : ℝ) / (b : ℝ))) S⁻¹ := by
  intro hm μ
  obtain ⟨hc_pos, hnorm_T, hμ_lt_one, hinv_eq⟩ := posDef_inv_eq_neumann_tsum hS hlo hη hM
  set c : ℝ := (hm + η)⁻¹
  have hden_pos : 0 < hm + η := by linarith [hη.trans_le (le_max_right M η)]
  have hμ_pos : 0 < μ := div_pos (hη.trans_le (le_max_right M η)) hden_pos
  set T : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ := 1 - c • S
  have hterm' : ∀ k : ℕ, ‖(fun _ : ℕ ↦ c) k • T ^ k‖ ≤ c * μ ^ k := fun k ↦ by
    cases k with
    | zero =>
      rw [pow_zero, pow_zero, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      exact mul_le_of_le_one_right hc_pos.le l2_opNorm_one_le
    | succ k =>
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left ((norm_pow_le' T (Nat.succ_pos k)).trans
        (pow_le_pow_left₀ (norm_nonneg T) hnorm_T (k + 1))) hc_pos.le
  have htsum_sed := ((isGraphBlockBanded_one D b).sub (hband.smul c)).hasSpatialExpDecay_tsum_pow
    hb (fun _ ↦ c) hc_pos.le ⟨hμ_pos, hμ_lt_one⟩ hterm'
  have htsum_eq : S⁻¹ = ∑' k : ℕ, c • T ^ k := by
    rw [hinv_eq]
    exact ((summable_geometric_of_norm_lt_one (hnorm_T.trans_lt hμ_lt_one)).hasSum.const_smul
      c).tsum_eq.symm
  have hamp : c / (1 - μ) = η⁻¹ := by
    dsimp only [c, μ]
    have h1sub : 1 - hm / (hm + η) = η / (hm + η) := by field_simp [hden_pos.ne']; ring
    rw [h1sub]; field_simp [hden_pos.ne', hη.ne']
  rwa [← htsum_eq, hamp] at htsum_sed

/-- **Spatial exponential decay of the inverse of a general graph-block-banded square matrix via
normal equations `H⁻¹ = (Hᵀ H)⁻¹ Hᵀ`** with network-size-independent constants. -/
theorem IsGraphBlockBanded.hasSpatialExpDecay_inv_of_norm_bounds {V : Type*} [Fintype V]
    [DecidableEq V] {ι : V → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {D : Digraph V} (hsymm : D.IsSymmetric) {Δ : ℕ} (hΔ : ∀ v : V, D.outDegree v ≤ Δ)
    {b : ℕ} (hb : 1 ≤ b) {H : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ}
    (hband : IsGraphBlockBanded D b H)
    {α M_hi : ℝ} (hα : 0 < α) (hαM : α ≤ M_hi) (hupper : ‖H‖ ≤ M_hi)
    (hcoerc : ∀ x : EuclideanSpace ℝ (Σ i : V, ι i), α * ‖x‖ ≤ ‖H.toEuclideanLin x‖) :
    let μ : ℝ := M_hi ^ 2 / (M_hi ^ 2 + α ^ 2)
    let ρ : ℝ := μ ^ ((1 : ℝ) / ((2 * b : ℕ) : ℝ))
    let Bb : ℝ := ((Δ : ℝ) + 1) ^ b
    IsUnit H ∧ HasSpatialExpDecay D (Bb * (α ^ 2)⁻¹ * M_hi * (ρ⁻¹) ^ b) ρ H⁻¹ := by
  intro μ ρ Bb
  have hM_pos : 0 < M_hi := hα.trans_le hαM
  set G : Matrix (Σ i : V, ι i) (Σ j : V, ι j) ℝ := Hᵀ * H
  have hHt_band : IsGraphBlockBanded D b Hᵀ := hband.transpose hsymm
  have hG_band : IsGraphBlockBanded D (2 * b) G := by rw [two_mul]; exact hHt_band.mul hband
  have hG_psd : G.PosSemidef := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self H
  have hG_lo : (G - (α ^ 2) • 1).PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hG_psd.isHermitian.isSymm.sub (isSymm_one.smul (α ^ 2))))
      fun x ↦ by
        let xE : EuclideanSpace ℝ (Σ i : V, ι i) := WithLp.toLp 2 x
        have hx_sq : ‖xE‖ ^ 2 = x ⬝ᵥ x := by
          simpa [dotProduct, Real.norm_eq_abs, sq, xE] using EuclideanSpace.norm_sq_eq xE
        have hHx_sq : ‖H.toEuclideanLin xE‖ ^ 2 = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
          simpa [dotProduct, Real.norm_eq_abs, sq, toLpLin_apply, xE] using
            EuclideanSpace.norm_sq_eq (H.toEuclideanLin xE)
        have hGx : x ⬝ᵥ (G *ᵥ x) = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
          dsimp only [G]; rw [← mulVec_mulVec, dotProduct_mulVec x Hᵀ (H *ᵥ x), vecMul_transpose]
        have hle : α ^ 2 * ‖xE‖ ^ 2 ≤ ‖H.toEuclideanLin xE‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg xE)) (hcoerc xE) 2
        simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, sub_nonneg, hGx, ← hHx_sq, ← hx_sq] using hle
  have hG_norm : ‖G‖ ≤ M_hi ^ 2 := by
    calc ‖Hᵀ * H‖ ≤ ‖Hᵀ‖ * ‖H‖ := l2_opNorm_mul _ _
      _ ≤ M_hi ^ 2 := by
          rw [l2_opNorm_transpose_real, sq]
          exact mul_le_mul hupper hupper (norm_nonneg _) hM_pos.le
  have hGinv_sed : HasSpatialExpDecay D ((α ^ 2)⁻¹) ρ G⁻¹ := by
    simpa only [max_eq_left (pow_le_pow_left₀ hα.le hαM 2), μ, ρ] using
      hG_band.hasSpatialExpDecay_inv_of_posDef (by omega : 1 ≤ 2 * b) hG_psd hG_lo
        (sq_pos_of_pos hα) hG_norm
  have hG_det_unit : IsUnit G.det := (isUnit_iff_isUnit_det G).mp
    (posDef_of_posDef_of_posSemidef_sub (PosDef.one.smul (sq_pos_of_pos hα)) hG_lo).isUnit
  have hleft_inv : (G⁻¹ * Hᵀ) * H = 1 := by
    rw [Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul G hG_det_unit
  have hH_unit : IsUnit H := (isUnit_iff_isUnit_det H).mpr
    (IsUnit.of_mul_eq_one_right _ (by rw [← Matrix.det_mul, hleft_inv, Matrix.det_one]))
  have hball_in : ∀ k : V, ((digraphClosedBall D.reverse k b).card : ℝ) ≤ Bb := fun k ↦ by
    rw [Digraph.isSymmetric_iff_reverse_eq.mp hsymm]; dsimp only [Bb]
    exact_mod_cast card_digraphClosedBall_le_pow hΔ k b
  refine ⟨hH_unit, ?_⟩
  rw [Matrix.inv_eq_left_inv hleft_inv]
  exact hGinv_sed.mul_isGraphBlockBanded hHt_band hM_pos.le
    ((l2_opNorm_transpose_real H).trans_le hupper) (by positivity) hball_in

/-- Loewner monotonicity of the Euclidean spectral operator norm on positive-semidefinite real
matrices: if `P.PosSemidef` and `(M - P).PosSemidef`, then `‖P‖ ≤ ‖M‖`. -/
theorem PosSemidef.l2_opNorm_le_of_posSemidef_sub {n : Type*} [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℝ} (hP : P.PosSemidef) (hMP : (M - P).PosSemidef) :
    ‖P‖ ≤ ‖M‖ := by
  have hHP := hP.isHermitian
  rw [hHP.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hP.eigenvalues_nonneg i)]
  let v : EuclideanSpace ℝ n := hHP.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hHP.eigenvectorBasis.norm_eq_one i
  have hPv : P.toEuclideanLin v = hHP.eigenvalues i • v :=
    WithLp.ofLp_injective 2 (by simpa [toLpLin_apply, v] using hHP.mulVec_eigenvectorBasis i)
  have heig : hHP.eigenvalues i = v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) := by
    have h1 : ⟪v, P.toEuclideanLin v⟫_ℝ = hHP.eigenvalues i := by
      rw [hPv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have h2 : v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) = ⟪v, P.toEuclideanLin v⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    exact h1.symm.trans h2.symm
  have hdot_le : v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) ≤ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
    simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
      hMP.dotProduct_mulVec_nonneg v.ofLp
  have hM_inner : v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ⟪v, M.toEuclideanLin v⟫_ℝ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  calc hHP.eigenvalues i ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := (heig ▸ hdot_le).trans_eq hM_inner
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec v) (norm_nonneg _)))
    _ = ‖M‖ := by rw [hv_norm, one_mul, mul_one]

/-- Every Schur-stable matrix `A : Matrix n n ℝ` admits an exponential power-norm bound
`∃ κ ≥ 1, ∃ μ ∈ Set.Ioo 0 1, ∀ k : ℕ, ‖A ^ k‖ ≤ κ * μ ^ k` in `Matrix.Norms.L2Operator`. -/
theorem IsSchurStable.exists_l2_opNorm_pow_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖A ^ k‖ ≤ κ * μ ^ k := by
  obtain ⟨M, _, γ, hγ, hvec⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hA
  refine ⟨max M 1, le_max_right M 1, γ, hγ, fun k ↦ ?_⟩
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (zero_le_one.trans (le_max_right M 1)) (pow_nonneg hγ.1.le k)) fun x ↦
    (hvec k x.ofLp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left M 1) (pow_nonneg hγ.1.le k)) (norm_nonneg x))

end BallGrowthAndNeumannDecay

/-! ### 3. Concrete non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

/-- Undirected `3`-vertex path digraph `0 ↔ 1 ↔ 2` on `Fin 3`. -/
def pathDigraphFinThree : Digraph (Fin 3) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)

/-- Definitional formula for `Matrix.pathDigraphFinThree`. -/
theorem pathDigraphFinThree_def :
    pathDigraphFinThree = { Adj := fun u v ↦ (u.val + 1 = v.val) ∨ (v.val + 1 = u.val) } := rfl

/-- Adjacency characterization on `Matrix.pathDigraphFinThree`. -/
@[simp, grind =]
lemma pathDigraphFinThree_adj_iff (u v : Fin 3) :
    pathDigraphFinThree.Adj u v ↔ (u.val + 1 = v.val) ∨ (v.val + 1 = u.val) := Iff.rfl

/-- Decidable adjacency on `Matrix.pathDigraphFinThree`. -/
instance : DecidableRel pathDigraphFinThree.Adj :=
  fun u v ↦ instDecidableOr (p := u.val + 1 = v.val) (q := v.val + 1 = u.val)

/-- Symmetry of `Matrix.pathDigraphFinThree`. -/
theorem isSymmetric_pathDigraphFinThree : pathDigraphFinThree.IsSymmetric :=
  fun _ _ h ↦ h.symm

/-- Exact directed distance `edist 0 2 = 2` on `Matrix.pathDigraphFinThree`. -/
theorem edist_zero_two_pathDigraphFinThree :
    pathDigraphFinThree.edist 0 2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [show (2 : ENat) = ((2 : ℕ) : ENat) from rfl,
      pathDigraphFinThree.edist_le_iff_exists_arrowWalk]
    refine ⟨TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (0 : Fin 3))
        (t := (0 : Fin 3)) (x := (1 : Fin 3)) (PLift.up (Or.inl rfl)))
      (t := (1 : Fin 3)) (x := (2 : Fin 3)) (PLift.up (Or.inl rfl)), le_rfl⟩
  · rw [show (2 : ENat) = (1 : ENat) + 1 from rfl]
    by_contra! hlt
    have hle1 : pathDigraphFinThree.edist 0 2 ≤ ((1 : ℕ) : ENat) := Order.le_of_lt_add_one hlt
    rw [pathDigraphFinThree.edist_le_iff_exists_arrowWalk] at hle1
    obtain ⟨p, hp⟩ := hle1
    cases p with
    | @cons u _ q e =>
      cases q with
      | nil => rcases e.down with h | h <;> simp at h
      | cons _ _ => simp [TauCeti.ArrowWalk.length] at hp

/-- Positive and negative `[Nontrivial]` witnesses for `Matrix.IsGraphBlockBanded` on `Fin 3`:
`1` is `1`-block-banded on `pathDigraphFinThree`, whereas the matrix with a `1` at `(0, 2)` is
not `1`-block-banded. -/
theorem exists_isGraphBlockBanded_and_not_fin_three :
    ∃ (M_pos M_neg : Matrix (Σ _ : Fin 3, Unit) (Σ _ : Fin 3, Unit) ℝ),
      IsGraphBlockBanded pathDigraphFinThree 1 M_pos ∧
        ¬ IsGraphBlockBanded pathDigraphFinThree 1 M_neg := by
  refine ⟨1, Matrix.of (fun p q ↦ if p.1 = 0 ∧ q.1 = 2 then 1 else 0),
    isGraphBlockBanded_one pathDigraphFinThree 1, fun hbad ↦ ?_⟩
  have hgt : (1 : ENat) < pathDigraphFinThree.edist 0 2 := by
    rw [edist_zero_two_pathDigraphFinThree]; decide
  have hblk := congrFun (congrFun (hbad 0 2 hgt) ()) ()
  simp [sigmaBlock_apply] at hblk

/-- Positive and negative `[Nontrivial]` witnesses for `Matrix.HasSpatialExpDecay` on `Fin 3`:
on the edgeless (`⊥`) digraph on `Fin 3`, the identity `1` satisfies
`HasSpatialExpDecay ⊥ 1 (1 / 2) 1` (since `‖1‖ ≤ 1` on `Unit` blocks and off-diagonal blocks
vanish at `edist = ⊤`), while a matrix with a nonzero `(0, 1)` block violates
`HasSpatialExpDecay ⊥ C ρ` for **every** `C, ρ : ℝ`. -/
theorem exists_hasSpatialExpDecay_and_not_fin_three :
    ∃ (M_pos M_neg : Matrix (Σ _ : Fin 3, Unit) (Σ _ : Fin 3, Unit) ℝ),
      HasSpatialExpDecay (⊥ : Digraph (Fin 3)) 1 (1 / 2) M_pos ∧
        ∀ C ρ : ℝ, ¬ HasSpatialExpDecay (⊥ : Digraph (Fin 3)) C ρ M_neg := by
  refine ⟨1, Matrix.of (fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then 1 else 0), ?_, ?_⟩
  · have h1 : IsGraphBlockBanded (⊥ : Digraph (Fin 3)) 0
        (1 : Matrix (Σ _ : Fin 3, Unit) (Σ _ : Fin 3, Unit) ℝ) := isGraphBlockBanded_one ⊥ 0
    have hsed := h1.hasSpatialExpDecay zero_le_one l2_opNorm_one_le
      (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩
    simpa using hsed
  · intro C ρ hsed
    have htop01 : (⊥ : Digraph (Fin 3)).edist 0 1 = ⊤ := by
      by_contra hne
      obtain ⟨d', hd'⟩ := ENat.ne_top_iff_exists.mp hne
      have hle : (⊥ : Digraph (Fin 3)).edist 0 1 ≤ d' := hd'.symm.le
      rw [Digraph.edist_le_iff_exists_arrowWalk] at hle
      obtain ⟨p, _⟩ := hle
      cases p with
      | cons _ e => exact e.down
    have h0 := congrFun (congrFun (hsed.2.2.1 0 1 htop01) ()) ()
    simp [sigmaBlock_apply] at h0

end Witnesses

section KKTBoundaryOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {ι κ : V → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- Per-node fiber `(Fin N × κ i) ⊕ (Fin N × ι i) ⊕ (Fin N × ι i)` for the horizon-`N`
graph-partitioned LQR Karush–Kuhn–Tucker (KKT) saddle-point matrix, grouping local controls
`u(0), …, u(N - 1)`, shifted states `x(1), …, x(N)`, and costates `λ(0), …, λ(N - 1)`. -/
abbrev lqrKKTFiber {V : Type*} (ι κ : V → Type*) (N : ℕ) (i : V) : Type _ :=
  (Fin N × κ i) ⊕ (Fin N × ι i) ⊕ (Fin N × ι i)

/-- Embedding of the initial costate `λ(0)` slot `(0, a)` into `Σ i : V, lqrKKTFiber ι κ (N + 1) i`:
`⟨i, a⟩ ↦ ⟨i, Sum.inr (Sum.inr (0, a))⟩`. -/
def lqrKKTInitCostateEmb (N : ℕ) :
    Matrix (Σ i : V, lqrKKTFiber ι κ (N + 1) i) (Σ j : V, ι j) ℝ :=
  Matrix.of fun r c ↦ if r = ⟨c.1, Sum.inr (Sum.inr (0, c.2))⟩ then 1 else 0

omit [Fintype V] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] in
/-- Definitional formula for `Matrix.lqrKKTInitCostateEmb`. -/
theorem lqrKKTInitCostateEmb_def (N : ℕ) :
    lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N =
      Matrix.of fun r c ↦ if r = ⟨c.1, Sum.inr (Sum.inr (0, c.2))⟩ then 1 else 0 := rfl

omit [Fintype V] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] in
/-- Entrywise evaluation of `Matrix.lqrKKTInitCostateEmb`. -/
@[simp, grind =]
lemma lqrKKTInitCostateEmb_apply (N : ℕ)
    (r : Σ i : V, lqrKKTFiber ι κ (N + 1) i) (c : Σ j : V, ι j) :
    lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N r c =
      if r = ⟨c.1, Sum.inr (Sum.inr (0, c.2))⟩ then 1 else 0 := rfl

/-- Projection from `Σ i : V, lqrKKTFiber ι κ (N + 1) i` onto the initial control `u(0)` slot
`⟨i, Sum.inl (0, a)⟩`. -/
def lqrKKTInitControlProj (N : ℕ) :
    Matrix (Σ i : V, κ i) (Σ j : V, lqrKKTFiber ι κ (N + 1) j) ℝ :=
  Matrix.of fun r c ↦ if c = ⟨r.1, Sum.inl (0, r.2)⟩ then 1 else 0

omit [Fintype V] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] in
/-- Definitional formula for `Matrix.lqrKKTInitControlProj`. -/
theorem lqrKKTInitControlProj_def (N : ℕ) :
    lqrKKTInitControlProj (V := V) (ι := ι) (κ := κ) N =
      Matrix.of fun r c ↦ if c = ⟨r.1, Sum.inl (0, r.2)⟩ then 1 else 0 := rfl

omit [Fintype V] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] in
/-- Entrywise evaluation of `Matrix.lqrKKTInitControlProj`. -/
@[simp, grind =]
lemma lqrKKTInitControlProj_apply (N : ℕ)
    (r : Σ i : V, κ i) (c : Σ j : V, lqrKKTFiber ι κ (N + 1) j) :
    lqrKKTInitControlProj (V := V) (ι := ι) (κ := κ) N r c =
      if c = ⟨r.1, Sum.inl (0, r.2)⟩ then 1 else 0 := rfl

/-- Projection from `Σ i : V, lqrKKTFiber ι κ (N + 1) i` onto the initial costate `λ(0)` slot
`⟨i, Sum.inr (Sum.inr (0, a))⟩`. -/
def lqrKKTInitCostateProj (N : ℕ) :
    Matrix (Σ i : V, ι i) (Σ j : V, lqrKKTFiber ι κ (N + 1) j) ℝ :=
  Matrix.of fun r c ↦ if c = ⟨r.1, Sum.inr (Sum.inr (0, r.2))⟩ then 1 else 0

omit [Fintype V] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] in
/-- Definitional formula for `Matrix.lqrKKTInitCostateProj`. -/
theorem lqrKKTInitCostateProj_def (N : ℕ) :
    lqrKKTInitCostateProj (V := V) (ι := ι) (κ := κ) N =
      Matrix.of fun r c ↦ if c = ⟨r.1, Sum.inr (Sum.inr (0, r.2))⟩ then 1 else 0 := rfl

omit [Fintype V] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] in
/-- Entrywise evaluation of `Matrix.lqrKKTInitCostateProj`. -/
@[simp, grind =]
lemma lqrKKTInitCostateProj_apply (N : ℕ)
    (r : Σ i : V, ι i) (c : Σ j : V, lqrKKTFiber ι κ (N + 1) j) :
    lqrKKTInitCostateProj (V := V) (ι := ι) (κ := κ) N r c =
      if c = ⟨r.1, Sum.inr (Sum.inr (0, r.2))⟩ then 1 else 0 := rfl

omit [Fintype V] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] in
/-- `lqrKKTInitCostateEmb N` is `0`-block-banded (hence `b`-block-banded for every `b : ℕ`) on every
digraph `D`. -/
theorem isGraphBlockBanded_lqrKKTInitCostateEmb (D : Digraph V) (b N : ℕ) :
    IsGraphBlockBanded (V := V) D b (lqrKKTInitCostateEmb (ι := ι) (κ := κ) N) := by
  intro i j hgt; have hij : i ≠ j := by rintro rfl; simp at hgt
  ext r c; simp only [sigmaBlock_apply, lqrKKTInitCostateEmb, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hij (congrArg Sigma.fst h)).elim

/-- Operator spectral norm bound `‖lqrKKTInitCostateEmb N‖ ≤ 1`. -/
theorem l2_opNorm_lqrKKTInitCostateEmb_le_one (N : ℕ) :
    ‖lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖(lqrKKTInitCostateEmb (V := V) (ι := ι) (κ := κ) N).toEuclideanLin x‖ ^ 2 =
      ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h01 : ∀ (k : Fin (N + 1)) (a : κ i),
        ((lqrKKTInitCostateEmb N *ᵥ x.ofLp) ⟨i, Sum.inl (k, a)⟩) = 0 := fun k a ↦ by
      simp only [lqrKKTInitCostateEmb, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul,
        zero_mul]
      refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      have hij : i = p.1 := congrArg Sigma.fst h
      rcases p with ⟨j, c⟩; dsimp at hij; subst hij; simp at h
    have h02 : ∀ (k : Fin (N + 1)) (a : ι i),
        ((lqrKKTInitCostateEmb (κ := κ) N *ᵥ x.ofLp) ⟨i, Sum.inr (Sum.inl (k, a))⟩) = 0 :=
      fun k a ↦ by
        simp only [lqrKKTInitCostateEmb, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul,
          zero_mul]
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
        have hij : i = p.1 := congrArg Sigma.fst h
        rcases p with ⟨j, c⟩; dsimp at hij; subst hij; simp at h
    have h03 : ∀ (k : Fin (N + 1)) (a : ι i),
        ((lqrKKTInitCostateEmb (κ := κ) N *ᵥ x.ofLp) ⟨i, Sum.inr (Sum.inr (k, a))⟩) =
          if k = 0 then x.ofLp ⟨i, a⟩ else 0 := fun k a ↦ by
      simp only [lqrKKTInitCostateEmb, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul,
        zero_mul]
      by_cases hk : k = 0
      · subst hk
        have heq_single : ∀ p : Σ j : V, ι j,
            (⟨i, Sum.inr (Sum.inr (0, a))⟩ : Σ j, lqrKKTFiber ι κ (N + 1) j) =
              ⟨p.1, Sum.inr (Sum.inr (0, p.2))⟩ → p = ⟨i, a⟩ := fun ⟨j, c⟩ h ↦ by
          have h1 : i = j := congrArg Sigma.fst h
          subst h1
          have h2 : a = c := by simpa using h
          subst h2; rfl
        rw [Fintype.sum_eq_single (⟨i, a⟩ : Σ j, ι j)]
        · simp
        · intro p hp; exact ite_eq_right_iff.mpr fun h ↦ (hp (heq_single p h)).elim
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
        have h1 : i = p.1 := congrArg Sigma.fst h
        rcases p with ⟨j, c⟩; dsimp at h1; subst h1; simp [hk] at h
    change (∑ k : Fin (N + 1), ∑ a : κ i,
          ((lqrKKTInitCostateEmb N *ᵥ x.ofLp) ⟨i, Sum.inl (k, a)⟩) ^ 2) +
        ((∑ k : Fin (N + 1), ∑ a : ι i,
          ((lqrKKTInitCostateEmb N *ᵥ x.ofLp) ⟨i, Sum.inr (Sum.inl (k, a))⟩) ^ 2) +
        ∑ k : Fin (N + 1), ∑ a : ι i,
          ((lqrKKTInitCostateEmb N *ᵥ x.ofLp) ⟨i, Sum.inr (Sum.inr (k, a))⟩) ^ 2) = _
    simp [h01, h02, h03]
  rw [one_mul]; exact le_of_sq_le_sq hsq.le (norm_nonneg x)

/-- Left multiplication by `lqrKKTInitControlProj N` preserves `HasSpatialExpDecay`. -/
theorem HasSpatialExpDecay.lqrKKTInitControlProj_mul {D : Digraph V} {C ρ : ℝ} {N : ℕ}
    {M : Matrix (Σ i : V, lqrKKTFiber ι κ (N + 1) i) (Σ j : V, ι j) ℝ}
    (hM : HasSpatialExpDecay D C ρ M) :
    HasSpatialExpDecay D C ρ (lqrKKTInitControlProj N * M) := by
  refine ⟨hM.1, hM.2.1, fun i j hij ↦ ?_, fun i j d hed ↦ ?_⟩
  · ext a c
    simp only [sigmaBlock_apply, Matrix.mul_apply, lqrKKTInitControlProj, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hp
    · subst hp; exact congrFun (congrFun (hM.2.2.1 i j hij) (Sum.inl (0, a))) c
    · rfl
  · let E : Matrix (κ i) (lqrKKTFiber ι κ (N + 1) i) ℝ :=
      Matrix.of fun a c ↦ if c = Sum.inl (0, a) then 1 else 0
    have hblk_eq : sigmaBlock (lqrKKTInitControlProj N * M) i j = E * sigmaBlock M i j := by
      ext a c
      simp only [sigmaBlock_apply, Matrix.mul_apply, lqrKKTInitControlProj, E, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r = Sum.inl (0, a)
        · subst hr; simp
        · have hne : (⟨i, r⟩ : Σ w, lqrKKTFiber ι κ (N + 1) w) ≠ ⟨i, Sum.inl (0, a)⟩ :=
            fun h ↦ hr (by simpa using h)
          simp [hr, hne]
      · intro v _ hvi
        refine Finset.sum_eq_zero fun r _ ↦
          ite_eq_right_iff.mpr fun h ↦ (hvi (congrArg Sigma.fst h)).elim
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hE_norm : ‖E‖ ≤ 1 := by
      rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      have hsq : ‖E.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        have hEy : ∀ a : κ i, (E *ᵥ y.ofLp) a = y.ofLp (Sum.inl (0, a)) := fun a ↦ by
          simp [E, mulVec, dotProduct]
        change (∑ a : κ i, ((E *ᵥ y.ofLp) a) ^ 2) ≤ _
        simp_rw [hEy]
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        exact Finset.single_le_sum
          (f := fun k : Fin (N + 1) ↦ ∑ a : κ i, (y.ofLp (Sum.inl (k, a))) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      rw [one_mul]; exact le_of_sq_le_sq hsq (norm_nonneg y)
    rw [hblk_eq]
    exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hE_norm (norm_nonneg _))).trans
      ((one_mul _).trans_le (hM.2.2.2 i j d hed))

/-- Left multiplication by `lqrKKTInitCostateProj N` preserves `HasSpatialExpDecay`. -/
theorem HasSpatialExpDecay.lqrKKTInitCostateProj_mul {D : Digraph V} {C ρ : ℝ} {N : ℕ}
    {M : Matrix (Σ i : V, lqrKKTFiber ι κ (N + 1) i) (Σ j : V, ι j) ℝ}
    (hM : HasSpatialExpDecay D C ρ M) :
    HasSpatialExpDecay D C ρ (lqrKKTInitCostateProj N * M) := by
  refine ⟨hM.1, hM.2.1, fun i j hij ↦ ?_, fun i j d hed ↦ ?_⟩
  · ext a c
    simp only [sigmaBlock_apply, Matrix.mul_apply, lqrKKTInitCostateProj, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hp
    · subst hp; exact congrFun (congrFun (hM.2.2.1 i j hij) (Sum.inr (Sum.inr (0, a)))) c
    · rfl
  · let E : Matrix (ι i) (lqrKKTFiber ι κ (N + 1) i) ℝ :=
      Matrix.of fun a c ↦ if c = Sum.inr (Sum.inr (0, a)) then 1 else 0
    have hblk_eq : sigmaBlock (lqrKKTInitCostateProj N * M) i j = E * sigmaBlock M i j := by
      ext a c
      simp only [sigmaBlock_apply, Matrix.mul_apply, lqrKKTInitCostateProj, E, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r = Sum.inr (Sum.inr (0, a))
        · subst hr; simp
        · have hne : (⟨i, r⟩ : Σ w, lqrKKTFiber ι κ (N + 1) w) ≠ ⟨i, Sum.inr (Sum.inr (0, a))⟩ :=
            fun h ↦ hr (by simpa using h)
          simp [hr, hne]
      · intro v _ hvi
        refine Finset.sum_eq_zero fun r _ ↦
          ite_eq_right_iff.mpr fun h ↦ (hvi (congrArg Sigma.fst h)).elim
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hE_norm : ‖E‖ ≤ 1 := by
      rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      have hsq : ‖E.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        have hEy : ∀ a : ι i, (E *ᵥ y.ofLp) a = y.ofLp (Sum.inr (Sum.inr (0, a))) := fun a ↦ by
          simp [E, mulVec, dotProduct]
        change (∑ a : ι i, ((E *ᵥ y.ofLp) a) ^ 2) ≤ _
        simp_rw [hEy]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum
          (f := fun k : Fin (N + 1) ↦ ∑ a : ι i, (y.ofLp (Sum.inr (Sum.inr (k, a)))) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      rw [one_mul]; exact le_of_sq_le_sq hsq (norm_nonneg y)
    rw [hblk_eq]
    exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hE_norm (norm_nonneg _))).trans
      ((one_mul _).trans_le (hM.2.2.2 i j d hed))

end KKTBoundaryOperators

section DiscreteGeometricConvolution

/-- Causal discrete geometric convolution `ℓ²` bound (Schur test). -/
theorem sum_sq_le_of_causal_geom_conv {N : ℕ} {a b : Fin N → ℝ} {κ μ : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hconv : ∀ k : Fin N,
      a k ≤ ∑ j : Fin N, if j.val ≤ k.val then κ * μ ^ (k.val - j.val) * b j else 0) :
    (∑ k : Fin N, (a k) ^ 2) ≤ (κ / (1 - μ)) ^ 2 * ∑ j : Fin N, (b j) ^ 2 := by
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hrow : ∀ k : Fin N, (∑ j : Fin N, if j.val ≤ k.val then μ ^ (k.val - j.val) else 0) ≤
      1 / (1 - μ) :=
    fun k ↦ by
      have hinj : ∀ j₁ ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ k.val),
          ∀ j₂ ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ k.val),
          k.val - j₁.val = k.val - j₂.val → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      rw [← Finset.sum_filter, ← Finset.sum_image hinj, one_div]
      exact (Summable.sum_le_tsum _ (fun d _ ↦ pow_nonneg hμ.1.le d)
        (summable_geometric_of_lt_one hμ.1.le hμ.2)).trans_eq
        (tsum_geometric_of_lt_one hμ.1.le hμ.2)
  have hcol : ∀ j : Fin N, (∑ k : Fin N, if j.val ≤ k.val then μ ^ (k.val - j.val) else 0) ≤
      1 / (1 - μ) :=
    fun j ↦ by
      have hinj : ∀ k₁ ∈ Finset.univ.filter (fun k : Fin N ↦ j.val ≤ k.val),
          ∀ k₂ ∈ Finset.univ.filter (fun k : Fin N ↦ j.val ≤ k.val),
          k₁.val - j.val = k₂.val - j.val → k₁ = k₂ := fun k₁ hk₁ k₂ hk₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        exact Fin.ext (by omega)
      rw [← Finset.sum_filter, ← Finset.sum_image hinj, one_div]
      exact (Summable.sum_le_tsum _ (fun d _ ↦ pow_nonneg hμ.1.le d)
        (summable_geometric_of_lt_one hμ.1.le hμ.2)).trans_eq
        (tsum_geometric_of_lt_one hμ.1.le hμ.2)
  have hcs : ∀ k : Fin N, (a k) ^ 2 ≤ (κ ^ 2 / (1 - μ)) *
      ∑ j : Fin N, (if j.val ≤ k.val then μ ^ (k.val - j.val) else 0) * (b j) ^ 2 := fun k ↦ by
    let w : Fin N → ℝ := fun j ↦ if j.val ≤ k.val then μ ^ (k.val - j.val) else 0
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
      dsimp [w]; split_ifs <;> [exact pow_nonneg hμ.1.le _; exact le_rfl]
    have hak_le : a k ≤ κ * ∑ j : Fin N, √(w j) * (√(w j) * b j) := (hconv k).trans_eq (by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [w]; split_ifs
      · rw [← mul_assoc (√_), Real.mul_self_sqrt (pow_nonneg hμ.1.le _)]; ring
      · simp)
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ √(w j)) (fun j ↦ √(w j) * b j)
    have hsum_w : (∑ j : Fin N, (√(w j)) ^ 2) = ∑ j : Fin N, w j :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hw_nn j)
    have hsum_wb : (∑ j : Fin N, (√(w j) * b j) ^ 2) = ∑ j : Fin N, w j * (b j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn j)]
    rw [hsum_w, hsum_wb] at hsq_cs
    have hstep1 : (a k) ^ 2 ≤ κ ^ 2 * (∑ j : Fin N, √(w j) * (√(w j) * b j)) ^ 2 := by
      have := pow_le_pow_left₀ (ha k) hak_le 2; rwa [mul_pow] at this
    calc (a k) ^ 2 ≤ κ ^ 2 * ((∑ j : Fin N, w j) * ∑ j : Fin N, w j * (b j) ^ 2) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hsq_cs (sq_nonneg κ))
      _ ≤ κ ^ 2 * ((1 / (1 - μ)) * ∑ j : Fin N, w j * (b j) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow k)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (sq_nonneg _))) (sq_nonneg κ)
      _ = (κ ^ 2 / (1 - μ)) * ∑ j : Fin N, w j * (b j) ^ 2 := by ring
  calc (∑ k : Fin N, (a k) ^ 2)
      ≤ (κ ^ 2 / (1 - μ)) *
          ∑ j : Fin N, (∑ k : Fin N, if j.val ≤
              k.val then μ ^ (k.val - j.val) else 0) * (b j) ^ 2 := by
        refine (Finset.sum_le_sum fun k _ ↦ hcs k).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ (κ ^ 2 / (1 - μ)) * ∑ j : Fin N, (1 / (1 - μ)) * (b j) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))
          (div_nonneg (sq_nonneg κ) h1μ.le)
    _ = (κ / (1 - μ)) ^ 2 * ∑ j : Fin N, (b j) ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Anticausal discrete geometric convolution `ℓ²` bound (via `Fin.revPerm` time reversal). -/
theorem sum_sq_le_of_anticausal_geom_conv {N : ℕ} {a b : Fin N → ℝ} {κ μ : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hconv : ∀ k : Fin N,
      a k ≤ ∑ j : Fin N, if k.val ≤ j.val then κ * μ ^ (j.val - k.val) * b j else 0) :
    (∑ k : Fin N, (a k) ^ 2) ≤ (κ / (1 - μ)) ^ 2 * ∑ j : Fin N, (b j) ^ 2 := by
  let a' : Fin N → ℝ := fun k ↦ a (Fin.rev k)
  let b' : Fin N → ℝ := fun j ↦ b (Fin.rev j)
  have hconv' : ∀ k : Fin N,
      a' k ≤ ∑ j : Fin N, if j.val ≤ k.val then κ * μ ^ (k.val - j.val) * b' j else 0 := fun k ↦ by
    refine (hconv (Fin.rev k)).trans_eq
      ((Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_))
    have hk_rev : (Fin.rev k).val = N - (k.val + 1) := Fin.val_rev k
    have hj_rev : (Fin.revPerm j).val = N - (j.val + 1) := Fin.val_rev j
    have := k.isLt; have := j.isLt
    by_cases hjk : j.val ≤ k.val
    · have hjk' : (Fin.rev k).val ≤ (Fin.revPerm j).val := by omega
      have hsub : (Fin.revPerm j).val - (Fin.rev k).val = k.val - j.val := by omega
      simp only [hjk, hjk', ↓reduceIte, hsub]; rfl
    · have hjk' : ¬ (Fin.rev k).val ≤ (Fin.revPerm j).val := by omega
      simp only [hjk, hjk', ↓reduceIte]
  have hres := sum_sq_le_of_causal_geom_conv (fun k ↦ ha _) hμ hconv'
  have hsum_a : (∑ k : Fin N, (a' k) ^ 2) = ∑ k : Fin N, (a k) ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun k ↦ (a k) ^ 2)
  have hsum_b : (∑ j : Fin N, (b' j) ^ 2) = ∑ j : Fin N, (b j) ^ 2 :=
    Equiv.sum_comp Fin.revPerm (fun j ↦ (b j) ^ 2)
  rwa [hsum_a, hsum_b] at hres

/-- Pointwise Euclidean norm bound for a causal forward linear recurrence on `Fin N`. -/
theorem norm_le_sum_of_forward_recurrence {n : Type*} [Fintype n] [DecidableEq n]
    {N : ℕ} (F : Matrix n n ℝ) {κf μ : ℝ}
    (hFpow : ∀ m : ℕ, ‖F ^ m‖ ≤ κf * μ ^ m) (x w : Fin N → n → ℝ)
    (hrec : ∀ k : Fin N,
      x k = w k + if hk0 : 0 < k.val then F *ᵥ x ⟨k.val - 1, by omega⟩ else 0) :
    ∀ k : Fin N,
      ‖WithLp.toLp 2 (x k)‖ ≤
        ∑ j : Fin N, if j.val ≤
            k.val then κf * μ ^ (k.val - j.val) * ‖WithLp.toLp 2 (w j)‖ else 0 := by
  have hsol : ∀ (m : ℕ) (hm : m < N),
      x ⟨m, hm⟩ = ∑ j : Fin N, if j.val ≤ m then (F ^ (m - j.val)) *ᵥ w j else 0 := by
    intro m; induction m with
    | zero =>
      intro hm; rw [hrec ⟨0, hm⟩]
      simp only [lt_self_iff_false, ↓reduceDIte, add_zero]
      have hfin : ∀ j : Fin N, j.val ≤ 0 ↔ j = ⟨0, hm⟩ := fun j ↦
        ⟨fun h ↦ Fin.ext (by dsimp; omega),
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      simp [hfin]
    | succ m ih =>
      intro hm; have hm_lt : m < N := Nat.lt_of_succ_lt hm
      rw [hrec ⟨m + 1, hm⟩]
      have hpos : 0 < (⟨m + 1, hm⟩ : Fin N).val := Nat.succ_pos m
      simp only [hpos, ↓reduceDIte]
      have hidx : (⟨(⟨m + 1, hm⟩ : Fin N).val - 1, by omega⟩ : Fin N) = ⟨m, hm_lt⟩ := rfl
      rw [hidx, ih hm_lt, mulVec_sum]
      have hsplit : ∀ j : Fin N,
          (if j.val ≤ m + 1 then (F ^ (m + 1 - j.val)) *ᵥ w j else 0) =
            (if j = ⟨m + 1, hm⟩ then w j else 0) +
              F *ᵥ (if j.val ≤ m then (F ^ (m - j.val)) *ᵥ w j else 0) := fun j ↦ by
        rcases lt_trichotomy j.val (m + 1) with hlt | heq | hgt
        · have hj_le_m : j.val ≤ m := Nat.lt_succ_iff.mp hlt
          have hj_le_m1 : j.val ≤ m + 1 := Nat.le_of_lt hlt
          have hj_ne : j ≠ ⟨m + 1, hm⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hexp : m + 1 - j.val = (m - j.val) + 1 := by omega
          simp only [hj_le_m1, hj_ne, hj_le_m, ↓reduceIte, zero_add, hexp, pow_succ',
            mulVec_mulVec]
        · have hj_eq : j = ⟨m + 1, hm⟩ := Fin.ext heq
          subst hj_eq
          have hj_not : ¬ m + 1 ≤ m := by omega
          simp [hj_not]
        · have hj_not1 : ¬ j.val ≤ m + 1 := by omega
          have hj_not0 : ¬ j.val ≤ m := by omega
          have hj_ne : j ≠ ⟨m + 1, hm⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hj_not1, hj_not0, hj_ne]
      simp_rw [hsplit, Finset.sum_add_distrib]; simp
  intro k; rw [show k = ⟨k.val, k.isLt⟩ from rfl, hsol k.val k.isLt]
  have htoLp : WithLp.toLp 2 (∑ j : Fin N, if j.val ≤
      k.val then (F ^ (k.val - j.val)) *ᵥ w j else 0) =
      ∑ j : Fin N, WithLp.toLp 2 (if j.val ≤ k.val then (F ^ (k.val - j.val)) *ᵥ w j else 0) :=
    WithLp.ofLp_injective 2 (by simp)
  rw [htoLp]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hjk : j.val ≤ k.val
  · simp only [hjk, ↓reduceIte]
    exact ((F ^ (k.val - j.val)).l2_opNorm_mulVec (WithLp.toLp 2 (w j))).trans
      (mul_le_mul_of_nonneg_right (hFpow (k.val - j.val)) (norm_nonneg _))
  · simp [hjk]

/-- Pointwise Euclidean norm bound for an anticausal backward linear recurrence on `Fin N`. -/
theorem norm_le_sum_of_backward_recurrence {n : Type*} [Fintype n] [DecidableEq n]
    {N : ℕ} (F : Matrix n n ℝ) {κf μ : ℝ}
    (hFpow : ∀ m : ℕ, ‖F ^ m‖ ≤ κf * μ ^ m) (lam v : Fin N → n → ℝ)
    (hrec : ∀ k : Fin N,
      lam k = v k + if hk : k.val + 1 < N then F *ᵥ lam ⟨k.val + 1, hk⟩ else 0) :
    ∀ k : Fin N,
      ‖WithLp.toLp 2 (lam k)‖ ≤
        ∑ j : Fin N, if k.val ≤
            j.val then κf * μ ^ (j.val - k.val) * ‖WithLp.toLp 2 (v j)‖ else 0 := by
  let x : Fin N → n → ℝ := fun k ↦ lam (Fin.rev k)
  let w : Fin N → n → ℝ := fun k ↦ v (Fin.rev k)
  have hrec' : ∀ k : Fin N,
      x k = w k + if hk0 : 0 < k.val then F *ᵥ x ⟨k.val - 1, by omega⟩ else 0 := fun k ↦ by
    dsimp only [x, w]
    rw [hrec (Fin.rev k)]
    congr 1
    have hk_rev : (Fin.rev k).val = N - (k.val + 1) := Fin.val_rev k
    have := k.isLt
    by_cases hk0 : 0 < k.val
    · have hlt : (Fin.rev k).val + 1 < N := by omega
      simp only [hk0, hlt, ↓reduceDIte]
      congr 1
      have heq : (⟨(Fin.rev k).val + 1, hlt⟩ : Fin N) = Fin.rev ⟨k.val - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]
    · have hnlt : ¬ (Fin.rev k).val + 1 < N := by omega
      simp only [hk0, hnlt, ↓reduceDIte]
  have hfwd := norm_le_sum_of_forward_recurrence F hFpow x w hrec'
  intro k
  have hk_eq : lam k = x (Fin.rev k) := by dsimp [x]; rw [Fin.rev_rev]
  rw [hk_eq]
  refine (hfwd (Fin.rev k)).trans_eq ?_
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hk_rev : (Fin.rev k).val = N - (k.val + 1) := Fin.val_rev k
  have hj_rev : (Fin.revPerm j).val = N - (j.val + 1) := Fin.val_rev j
  have := k.isLt; have := j.isLt
  by_cases hkj : k.val ≤ j.val
  · have hkj' : (Fin.revPerm j).val ≤ (Fin.rev k).val := by omega
    have hsub : (Fin.rev k).val - (Fin.revPerm j).val = j.val - k.val := by omega
    have hwj : w (Fin.revPerm j) = v j := by dsimp [w, Fin.revPerm]; rw [Fin.rev_rev]
    simp only [hkj, hkj', ↓reduceIte, hsub, hwj]
  · have hkj' : ¬ (Fin.revPerm j).val ≤ (Fin.rev k).val := by omega
    simp only [hkj, hkj', ↓reduceIte]

end DiscreteGeometricConvolution

end Matrix
