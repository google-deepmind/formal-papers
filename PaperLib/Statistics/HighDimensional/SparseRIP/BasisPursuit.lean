module

public import PaperLib.Statistics.HighDimensional.BasisPursuit
public import PaperLib.Statistics.HighDimensional.SparseRIP.NormSpread
public import PaperLib.Statistics.HighDimensional.SparseRIP.RestrictedOrthogonality

/-!
# Constrained $\ell_1$ Minimization, Compactness Existence, and Shifted Block-Tail Bounds

This module formalizes the general set-constrained $\ell_1$ minimization program $(P_{\mathcal{B}})$
and its noisy specializations—$\ell_2$-bounded Basis Pursuit Denoising and the
$\ell_\infty$-bounded Dantzig Selector (bridging to `Matrix.IsBasisPursuitMinimizer` from
`PaperLib.Statistics.HighDimensional.BasisPursuit`)—proves global minimizer existence on closed
residual constraint sets by Heine–Borel compactness, and establishes the Cai–Wang–Xu shifted
block-tail decomposition and inner-product lower bounds under standard Lean axioms:

1. **Constrained $\ell_1$ programs**: `PaperLib.Matrix.IsConstrainedL1Minimizer`,
   `PaperLib.Matrix.IsBasisPursuitDenoising`, and `PaperLib.Matrix.IsDantzigSelector`, together
   with equivalence bridges to `Matrix.IsBasisPursuitMinimizer`.
2. **Compactness existence and sparse cone property**:
   `PaperLib.Matrix.exists_isConstrainedL1Minimizer_of_isClosed`,
   `PaperLib.Matrix.exists_isBasisPursuitMinimizer`,
   `PaperLib.Matrix.exists_isBasisPursuitDenoising`,
   `PaperLib.Matrix.exists_isDantzigSelector`,
   `PaperLib.Matrix.vecL1NormCompl_sub_le_vecL1NormOn_sub_of_support_subset`, and
   `PaperLib.Matrix.vecL1NormCompl_sub_le_vecL1NormOn_top_subset`.
3. **Shifted block-tail decomposition and restricted orthogonality lower bound**:
   `PaperLib.Matrix.exists_shifted_block_tail_decomposition`,
   `PaperLib.Matrix.exists_singleton_block_tail_decomposition`, and
   `PaperLib.Matrix.one_sub_mul_vecL2NormSq_le_abs_dotProduct_of_block_tail`.

## Main definitions

- `PaperLib.Matrix.IsConstrainedL1Minimizer`: general $\mathcal{B}$-constrained $\ell_1$ minimizer
  $(P_{\mathcal{B}})$.
- `PaperLib.Matrix.IsBasisPursuitDenoising`: $\ell_2$-constrained Basis Pursuit Denoising
  ($\|\Phi \hat{\beta} - y\|_2 \le \varepsilon$).
- `PaperLib.Matrix.IsDantzigSelector`: $\ell_\infty$-constrained Dantzig Selector
  ($\|\Phi^\top (y - \Phi \hat{\beta})\|_\infty \le \lambda$).

## Main results

- `PaperLib.Matrix.isBasisPursuitMinimizer_iff_isConstrainedL1Minimizer`,
  `PaperLib.Matrix.isBasisPursuitDenoising_zero_iff_isBasisPursuitMinimizer`,
  `PaperLib.Matrix.isBasisPursuitDenoising_iff_isConstrainedL1Minimizer`,
  `PaperLib.Matrix.isDantzigSelector_iff_isConstrainedL1Minimizer`: equivalence bridges between
  $(P_{\mathcal{B}})$ and its specializations.
- `PaperLib.Matrix.exists_isConstrainedL1Minimizer_of_isClosed`,
  `PaperLib.Matrix.exists_isBasisPursuitMinimizer`,
  `PaperLib.Matrix.exists_isBasisPursuitDenoising`,
  `PaperLib.Matrix.exists_isDantzigSelector`: compactness existence of global $\ell_1$ minimizers.
- `PaperLib.Matrix.vecL1NormCompl_sub_le_vecL1NormOn_sub_of_support_subset`,
  `PaperLib.Matrix.vecL1NormCompl_sub_le_vecL1NormOn_top_subset`: sparse null-space $\ell_1$ cone
  inequalities on support sets and top-$k$ coordinate subsets.
- `PaperLib.Matrix.exists_shifted_block_tail_decomposition`,
  `PaperLib.Matrix.exists_singleton_block_tail_decomposition`,
  `PaperLib.Matrix.one_sub_mul_vecL2NormSq_le_abs_dotProduct_of_block_tail`: Cai–Wang–Xu shifted
  block-tail decomposition and restricted orthogonality inner-product lower bound.

## References

- Simon Foucart and Holger Rauhut (2013), *A Mathematical Introduction to Compressive Sensing*,
  Springer, New York, ISBN `978-0-8176-4947-0`, `doi:10.1007/978-0-8176-4948-7`.
- Stephen P. Boyd and Lieven Vandenberghe (2004), *Convex Optimization*,
  Cambridge University Press, ISBN `978-0-521-83378-3`, `doi:10.1017/cbo9780511804441`.
- Scott Shaobing Chen, David L. Donoho, and Michael A. Saunders (1998), *Atomic Decomposition by
  Basis Pursuit*, SIAM J. Sci. Comput. **20**(1), 33–61, `doi:10.1137/s1064827596304010`.
- Emmanuel J. Candès and Terence Tao (2005), *Decoding by Linear Programming*,
  IEEE Trans. Inform. Theory **51**(12), 4203–4215, `doi:10.1109/tit.2005.858979`.
- Emmanuel Candès and Terence Tao (2007), *The Dantzig selector: Statistical estimation when $p$ is
  much larger than $n$*, Ann. Statist. **35**(6), 2313–2351, `doi:10.1214/009053606000001523`.
- T. Tony Cai, Lie Wang, and Guangwu Xu (2010), *Shifting Inequality and Recovery of Sparse
  Signals*, IEEE Trans. Signal Process. **58**(3), 1300–1308, `doi:10.1109/tsp.2009.2034936`.

## Tags

basis pursuit, basis pursuit denoising, Dantzig selector, constrained l1 minimization,
compressed sensing, sparse recovery, shifting inequality
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Constrained $\ell_1$ Programs -/

section SetAndBasisPursuitDefs

variable {m n : Type*} [Fintype n]

/-- Set-constrained $\ell_1$ minimizer $(P_{\mathcal{B}})$: $\hat{\beta} \in \mathbb{R}^n$ satisfies
$y - \Phi \hat{\beta} \in \mathcal{B}$ and minimizes $\|\gamma\|_1$ among all feasible vectors
$\gamma \in \mathbb{R}^n$ with $y - \Phi \gamma \in \mathcal{B}$. -/
def IsConstrainedL1Minimizer (Φ : Matrix m n ℝ) (y : m → ℝ) (B : Set (m → ℝ))
    (βHat : n → ℝ) : Prop :=
  y - Φ *ᵥ βHat ∈ B ∧ ∀ γ : n → ℝ, y - Φ *ᵥ γ ∈ B → vecL1Norm βHat ≤ vecL1Norm γ

/-- Definitional unfolding of `PaperLib.Matrix.IsConstrainedL1Minimizer`. -/
lemma isConstrainedL1Minimizer_def (Φ : Matrix m n ℝ) (y : m → ℝ) (B : Set (m → ℝ))
    (βHat : n → ℝ) :
    IsConstrainedL1Minimizer Φ y B βHat =
      (y - Φ *ᵥ βHat ∈ B ∧
        ∀ γ : n → ℝ, y - Φ *ᵥ γ ∈ B → vecL1Norm βHat ≤ vecL1Norm γ) := by rfl

@[grind =] lemma isConstrainedL1Minimizer_iff {Φ : Matrix m n ℝ} {y : m → ℝ}
    {B : Set (m → ℝ)} {βHat : n → ℝ} :
    IsConstrainedL1Minimizer Φ y B βHat ↔
      y - Φ *ᵥ βHat ∈ B ∧
        ∀ γ : n → ℝ, y - Φ *ᵥ γ ∈ B → vecL1Norm βHat ≤ vecL1Norm γ := by rfl

lemma IsConstrainedL1Minimizer.mem_constraint {Φ : Matrix m n ℝ} {y : m → ℝ}
    {B : Set (m → ℝ)} {βHat : n → ℝ} (h : IsConstrainedL1Minimizer Φ y B βHat) :
    y - Φ *ᵥ βHat ∈ B := h.1

lemma IsConstrainedL1Minimizer.vecL1Norm_le {Φ : Matrix m n ℝ} {y : m → ℝ}
    {B : Set (m → ℝ)} {βHat γ : n → ℝ} (h : IsConstrainedL1Minimizer Φ y B βHat)
    (hγ : y - Φ *ᵥ γ ∈ B) : vecL1Norm βHat ≤ vecL1Norm γ := h.2 γ hγ

/-- Equivalence between `Matrix.IsBasisPursuitMinimizer` and
`PaperLib.Matrix.IsConstrainedL1Minimizer` for $\mathcal{B} = \{0\}$. -/
theorem isBasisPursuitMinimizer_iff_isConstrainedL1Minimizer (Φ : Matrix m n ℝ) (y : m → ℝ)
    (βHat : n → ℝ) :
    IsBasisPursuitMinimizer Φ y βHat ↔ IsConstrainedL1Minimizer Φ y {0} βHat := by
  simp only [isBasisPursuitMinimizer_iff, isConstrainedL1Minimizer_iff, Set.mem_singleton_iff,
    sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun γ hγ ↦ h2 γ hγ.symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun γ hγ ↦ h2 γ hγ.symm⟩⟩

end SetAndBasisPursuitDefs

section NoisyProgramDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Basis Pursuit Denoising** ($\ell_2$-constrained $\ell_1$ minimizer):
$\|\Phi \hat{\beta} - y\|_2 \le \varepsilon$ and $\|\hat{\beta}\|_1 \le \|\gamma\|_1$ whenever
$\|\Phi \gamma - y\|_2 \le \varepsilon$. -/
def IsBasisPursuitDenoising (Φ : Matrix m n ℝ) (y : m → ℝ) (ε : ℝ) (βHat : n → ℝ) : Prop :=
  vecL2Norm (Φ *ᵥ βHat - y) ≤ ε ∧
    ∀ γ : n → ℝ, vecL2Norm (Φ *ᵥ γ - y) ≤ ε → vecL1Norm βHat ≤ vecL1Norm γ

/-- Definitional unfolding of `PaperLib.Matrix.IsBasisPursuitDenoising`. -/
lemma isBasisPursuitDenoising_def (Φ : Matrix m n ℝ) (y : m → ℝ) (ε : ℝ) (βHat : n → ℝ) :
    IsBasisPursuitDenoising Φ y ε βHat =
      (vecL2Norm (Φ *ᵥ βHat - y) ≤ ε ∧
        ∀ γ : n → ℝ, vecL2Norm (Φ *ᵥ γ - y) ≤ ε → vecL1Norm βHat ≤ vecL1Norm γ) := by rfl

@[grind =] lemma isBasisPursuitDenoising_iff {Φ : Matrix m n ℝ} {y : m → ℝ} {ε : ℝ}
    {βHat : n → ℝ} :
    IsBasisPursuitDenoising Φ y ε βHat ↔
      vecL2Norm (Φ *ᵥ βHat - y) ≤ ε ∧
        ∀ γ : n → ℝ, vecL2Norm (Φ *ᵥ γ - y) ≤ ε → vecL1Norm βHat ≤ vecL1Norm γ := by rfl

lemma IsBasisPursuitDenoising.residual_le {Φ : Matrix m n ℝ} {y : m → ℝ} {ε : ℝ} {βHat : n → ℝ}
    (h : IsBasisPursuitDenoising Φ y ε βHat) : vecL2Norm (Φ *ᵥ βHat - y) ≤ ε := h.1

lemma IsBasisPursuitDenoising.vecL1Norm_le {Φ : Matrix m n ℝ} {y : m → ℝ} {ε : ℝ}
    {βHat γ : n → ℝ} (h : IsBasisPursuitDenoising Φ y ε βHat)
    (hγ : vecL2Norm (Φ *ᵥ γ - y) ≤ ε) : vecL1Norm βHat ≤ vecL1Norm γ := h.2 γ hγ

/-- At zero noise tolerance $\varepsilon = 0$, Basis Pursuit Denoising coincides with noiseless
Basis Pursuit. -/
theorem isBasisPursuitDenoising_zero_iff_isBasisPursuitMinimizer (Φ : Matrix m n ℝ) (y : m → ℝ)
    (βHat : n → ℝ) :
    IsBasisPursuitDenoising Φ y 0 βHat ↔ IsBasisPursuitMinimizer Φ y βHat := by
  have h0 : ∀ γ : n → ℝ, vecL2Norm (Φ *ᵥ γ - y) ≤ 0 ↔ Φ *ᵥ γ = y := fun γ ↦
    ⟨fun h ↦ sub_eq_zero.mp (vecL2Norm_eq_zero_iff.mp
      (le_antisymm h (vecL2Norm_nonneg _))),
      fun h ↦ by simp [h]⟩
  simp [isBasisPursuitDenoising_iff, isBasisPursuitMinimizer_iff, h0]

/-- Equivalence between `PaperLib.Matrix.IsBasisPursuitDenoising` and
`PaperLib.Matrix.IsConstrainedL1Minimizer` for the Euclidean ball
$\mathcal{B} = \{z : \|z\|_2 \le \varepsilon\}$. -/
theorem isBasisPursuitDenoising_iff_isConstrainedL1Minimizer (Φ : Matrix m n ℝ) (y : m → ℝ)
    (ε : ℝ) (βHat : n → ℝ) :
    IsBasisPursuitDenoising Φ y ε βHat ↔
      IsConstrainedL1Minimizer Φ y {z : m → ℝ | vecL2Norm z ≤ ε} βHat := by
  simp only [isBasisPursuitDenoising_iff, isConstrainedL1Minimizer_iff, Set.mem_ofPred_eq,
    vecL2Norm_sub_comm y]

/-- **Dantzig Selector** minimizer: $\|\Phi^\top (y - \Phi \hat{\beta})\|_\infty \le \lambda$ and
$\|\hat{\beta}\|_1 \le \|\gamma\|_1$ whenever $\|\Phi^\top (y - \Phi \gamma)\|_\infty \le \lambda$.
-/
def IsDantzigSelector (Φ : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) (βHat : n → ℝ) : Prop :=
  vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ βHat)) ≤ lam ∧
    ∀ γ : n → ℝ, vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ γ)) ≤ lam → vecL1Norm βHat ≤ vecL1Norm γ

/-- Definitional unfolding of `PaperLib.Matrix.IsDantzigSelector`. -/
lemma isDantzigSelector_def (Φ : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ) (βHat : n → ℝ) :
    IsDantzigSelector Φ y lam βHat =
      (vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ βHat)) ≤ lam ∧
        ∀ γ : n → ℝ,
          vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ γ)) ≤ lam → vecL1Norm βHat ≤ vecL1Norm γ) := by rfl

@[grind =] lemma isDantzigSelector_iff {Φ : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ}
    {βHat : n → ℝ} :
    IsDantzigSelector Φ y lam βHat ↔
      vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ βHat)) ≤ lam ∧
        ∀ γ : n → ℝ, vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ γ)) ≤ lam → vecL1Norm βHat ≤ vecL1Norm γ := by
  rfl

lemma IsDantzigSelector.residual_le {Φ : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ} {βHat : n → ℝ}
    (h : IsDantzigSelector Φ y lam βHat) :
    vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ βHat)) ≤ lam := h.1

lemma IsDantzigSelector.vecL1Norm_le {Φ : Matrix m n ℝ} {y : m → ℝ} {lam : ℝ} {βHat γ : n → ℝ}
    (h : IsDantzigSelector Φ y lam βHat)
    (hγ : vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ γ)) ≤ lam) : vecL1Norm βHat ≤ vecL1Norm γ := h.2 γ hγ

/-- Equivalence between `PaperLib.Matrix.IsDantzigSelector` and
`PaperLib.Matrix.IsConstrainedL1Minimizer` for
$\mathcal{B}^{\mathrm{DS}} = \{z : \|\Phi^\top z\|_\infty \le \lambda\}$. -/
theorem isDantzigSelector_iff_isConstrainedL1Minimizer (Φ : Matrix m n ℝ) (y : m → ℝ)
    (lam : ℝ) (βHat : n → ℝ) :
    IsDantzigSelector Φ y lam βHat ↔
      IsConstrainedL1Minimizer Φ y {z : m → ℝ | vecLInfNorm (Φᵀ *ᵥ z) ≤ lam} βHat := by rfl

end NoisyProgramDefs

/-! ### 2. Compactness Existence and Sparse Null-Space Cone Property -/

section GeneralExistenceAndCone

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] (S : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ S, Continuous (f b)) :
    Continuous (fun a : α ↦ ∑ b ∈ S, f b a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert b₀ s hb₀ ih =>
      have h1 : Continuous (f b₀) := hf b₀ (Finset.mem_insert_self b₀ s)
      have h2 : Continuous (fun a : α ↦ ∑ b ∈ s, f b a) :=
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      have hadd := h1.add h2
      have hfun : (f b₀ + fun a : α ↦ ∑ b ∈ s, f b a) =
          fun a : α ↦ ∑ b ∈ insert b₀ s, f b a := by
        ext a; simp [Finset.sum_insert hb₀]
      rwa [hfun] at hadd

private lemma continuous_vecL1Norm {J : Type*} [Fintype J] :
    Continuous (vecL1Norm : (J → ℝ) → ℝ) := by
  have heq : (vecL1Norm : (J → ℝ) → ℝ) = fun v ↦ ∑ j : J, |v j| := funext vecL1Norm_def
  rw [heq]
  exact continuous_sum_finset Finset.univ fun j _ ↦ (continuous_apply j).abs

private lemma continuous_mulVec_map {I J : Type*} [Fintype J] (A : Matrix I J ℝ) :
    Continuous (fun v : J → ℝ ↦ A *ᵥ v) :=
  continuous_pi fun _ ↦
    continuous_sum_finset Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)

variable {m n : Type*} [Fintype n]

/-- **Compactness existence of constrained $\ell_1$ minimizers**: if $\mathcal{B} \subseteq
\mathbb{R}^m$ is closed and there exists a feasible vector $\beta_0 \in \mathbb{R}^n$ with
$y - \Phi \beta_0 \in \mathcal{B}$, then a global $\mathcal{B}$-constrained $\ell_1$ minimizer
exists. -/
theorem exists_isConstrainedL1Minimizer_of_isClosed (Φ : Matrix m n ℝ) (y : m → ℝ)
    {B : Set (m → ℝ)} (hB : IsClosed B) {β₀ : n → ℝ} (hβ₀ : y - Φ *ᵥ β₀ ∈ B) :
    ∃ βHat : n → ℝ, IsConstrainedL1Minimizer Φ y B βHat := by
  set K : Set (n → ℝ) := {γ | y - Φ *ᵥ γ ∈ B} ∩ {γ | vecL1Norm γ ≤ vecL1Norm β₀}
  have hcont_res : Continuous (fun γ : n → ℝ ↦ y - Φ *ᵥ γ) :=
    continuous_const.sub (continuous_mulVec_map Φ)
  have hK_closed : IsClosed K :=
    (hB.preimage hcont_res).inter (isClosed_le continuous_vecL1Norm continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨vecL1Norm β₀, fun γ hγ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (vecL1Norm_nonneg β₀)).mpr fun j ↦ by
      rw [Real.norm_eq_abs]
      have hsingle : |γ j| ≤ vecL1Norm γ := by
        rw [vecL1Norm_def]
        exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (γ k)) (Finset.mem_univ j)
      exact hsingle.trans hγ.2
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨β₀, hβ₀, le_refl (vecL1Norm β₀)⟩
  obtain ⟨βHat, hβHat_K, hmin⟩ :=
    hK_compact.exists_isMinOn hK_ne continuous_vecL1Norm.continuousOn
  refine ⟨βHat, hβHat_K.1, fun γ hγ ↦ ?_⟩
  by_cases hle : vecL1Norm γ ≤ vecL1Norm β₀
  · exact hmin ⟨hγ, hle⟩
  · exact hβHat_K.2.trans (le_of_not_ge hle)

/-- Existence of a noiseless Basis Pursuit minimizer whenever $y$ lies in the column space of
$\Phi$. -/
theorem exists_isBasisPursuitMinimizer (Φ : Matrix m n ℝ) (y : m → ℝ)
    {β₀ : n → ℝ} (hβ₀ : Φ *ᵥ β₀ = y) :
    ∃ βHat : n → ℝ, IsBasisPursuitMinimizer Φ y βHat := by
  obtain ⟨βHat, h⟩ := exists_isConstrainedL1Minimizer_of_isClosed Φ y isClosed_singleton
    (show y - Φ *ᵥ β₀ ∈ ({0} : Set (m → ℝ)) by simp [hβ₀])
  exact ⟨βHat, (isBasisPursuitMinimizer_iff_isConstrainedL1Minimizer Φ y βHat).mpr h⟩

/-- **Sparse null-space cone bound**: if $\|\hat{\beta}\|_1 \le \|\beta\|_1$ and $\beta$ vanishes
outside $\Omega \subseteq n$, then $h := \hat{\beta} - \beta$ satisfies
$\|h_{\Omega^{\mathsf{c}}}\|_1 \le \|h_\Omega\|_1$. -/
theorem vecL1NormCompl_sub_le_vecL1NormOn_sub_of_support_subset {Ω : Finset n}
    {β βHat : n → ℝ} (hl1 : vecL1Norm βHat ≤ vecL1Norm β) (hsupp : ∀ j ∉ Ω, β j = 0) :
    vecL1NormCompl Ω (βHat - β) ≤ vecL1NormOn Ω (βHat - β) := by
  have hβ_compl : vecL1NormCompl Ω β = 0 := vecL1NormCompl_eq_zero_of_support_subset hsupp
  have hβHat_compl : vecL1NormCompl Ω (βHat - β) = vecL1NormCompl Ω βHat :=
    vecL1NormCompl_sub_eq_of_support_subset hsupp
  have hdiff := vecL1NormOn_sub_le Ω β βHat
  have hneg : vecL1NormOn Ω (β - βHat) = vecL1NormOn Ω (βHat - β) := by
    simpa only [neg_sub] using (vecL1NormOn_neg Ω (β - βHat)).symm
  rw [hneg] at hdiff
  have hsplit_β := vecL1NormOn_add_vecL1NormCompl Ω β
  have hsplit_βHat := vecL1NormOn_add_vecL1NormCompl Ω βHat
  linarith

private lemma sum_abs_le_top_subset {J : Type*} [Fintype J] [DecidableEq J] {s : ℕ} {v : J → ℝ}
    {T : Finset J} (hT_card : T.card = min s (Fintype.card J))
    (hT_dom : ∀ i ∈ T, ∀ j ∈ Finset.univ \ T, |v j| ≤ |v i|)
    {Ω : Finset J} (hΩ : Ω.card ≤ s) :
    vecL1NormOn Ω v ≤ vecL1NormOn T v := by
  by_cases hfull : Fintype.card J ≤ s
  · have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by omega)
    rw [hTu, vecL1NormOn_def, vecL1NormOn_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ω) fun _ _ _ ↦ abs_nonneg _
  · push Not at hfull
    have hTc : T.card = s := by omega
    have hsdiff_le : (Ω \ T).card ≤ (T \ Ω).card := by
      have h1 := Finset.card_sdiff_add_card_inter Ω T
      have h2 := Finset.card_sdiff_add_card_inter T Ω
      rw [Finset.inter_comm] at h2; omega
    have hsum_sdiff : ∑ j ∈ Ω \ T, |v j| ≤ ∑ i ∈ T \ Ω, |v i| := by
      by_cases hemp : Ω \ T = ∅
      · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Ω \ T) (fun j ↦ |v j|)
        (Finset.ne_empty_iff_nonempty.mp hemp)
      have hj₀_not : j₀ ∈ Finset.univ \ T :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, (Finset.mem_sdiff.mp hj₀).2⟩
      calc ∑ j ∈ Ω \ T, |v j|
        _ ≤ (Ω \ T).card • |v j₀| := Finset.sum_le_card_nsmul _ _ _ hmax
        _ ≤ (T \ Ω).card • |v j₀| := nsmul_le_nsmul_left (abs_nonneg _) hsdiff_le
        _ ≤ ∑ i ∈ T \ Ω, |v i| := Finset.card_nsmul_le_sum _ _ _ fun i hi ↦
            hT_dom i (Finset.mem_sdiff.mp hi).1 j₀ hj₀_not
    rw [vecL1NormOn_def, vecL1NormOn_def]
    have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter Ω T) (f := fun j ↦ |v j|)).symm
    have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter T Ω) (f := fun j ↦ |v j|)).symm
    rw [Finset.sdiff_union_inter] at h1 h2
    rw [Finset.inter_comm T Ω] at h2
    linarith

/-- **Top-$k$ sparse null-space cone bound**: if $\|\hat{\beta}\|_1 \le \|\beta\|_1$, $\beta$
vanishes outside $\Omega \subseteq n$ with $|\Omega| \le k$, and $T \subseteq n$ has cardinality
$\min(k, |n|)$ dominating $|(\hat{\beta} - \beta)_j|$ outside $T$, then
$\|(\hat{\beta} - \beta)_{T^{\mathsf{c}}}\|_1 \le \|(\hat{\beta} - \beta)_T\|_1$. -/
theorem vecL1NormCompl_sub_le_vecL1NormOn_top_subset [DecidableEq n] {k : ℕ} {Ω T : Finset n}
    {β βHat : n → ℝ} (hl1 : vecL1Norm βHat ≤ vecL1Norm β) (hsupp : ∀ j ∉ Ω, β j = 0)
    (hΩ : Ω.card ≤ k) (hT_card : T.card = min k (Fintype.card n))
    (hT_dom : ∀ i ∈ T, ∀ j ∈ Finset.univ \ T, |(βHat - β) j| ≤ |(βHat - β) i|) :
    vecL1NormCompl T (βHat - β) ≤ vecL1NormOn T (βHat - β) := by
  have hcone_Ω := vecL1NormCompl_sub_le_vecL1NormOn_sub_of_support_subset hl1 hsupp
  have hΩ_le_T := sum_abs_le_top_subset hT_card hT_dom hΩ
  have h1 := vecL1NormOn_add_vecL1NormCompl Ω (βHat - β)
  have h2 := vecL1NormOn_add_vecL1NormCompl T (βHat - β)
  linarith

end GeneralExistenceAndCone

section NoisyExistence

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Existence of a Basis Pursuit Denoising minimizer whenever the $\varepsilon$-residual ball is
feasible. -/
theorem exists_isBasisPursuitDenoising (Φ : Matrix m n ℝ) (y : m → ℝ) (ε : ℝ)
    {β₀ : n → ℝ} (hβ₀ : vecL2Norm (Φ *ᵥ β₀ - y) ≤ ε) :
    ∃ βHat : n → ℝ, IsBasisPursuitDenoising Φ y ε βHat := by
  have hcont_l2 : Continuous (vecL2Norm : (m → ℝ) → ℝ) := by
    have heq : (vecL2Norm : (m → ℝ) → ℝ) =
        fun z ↦ Real.sqrt (∑ i : m, z i ^ 2) := funext fun z ↦ by
      rw [vecL2Norm_def, vecL2NormSq_def]
    rw [heq]
    exact Real.continuous_sqrt.comp
      (continuous_sum_finset Finset.univ fun i _ ↦ (continuous_apply i).pow 2)
  have hclosed : IsClosed {z : m → ℝ | vecL2Norm z ≤ ε} :=
    isClosed_le hcont_l2 continuous_const
  obtain ⟨βHat, h⟩ := exists_isConstrainedL1Minimizer_of_isClosed Φ y hclosed
    (by simpa only [Set.mem_ofPred_eq, vecL2Norm_sub_comm y] using hβ₀)
  exact ⟨βHat, (isBasisPursuitDenoising_iff_isConstrainedL1Minimizer Φ y ε βHat).mpr h⟩

/-- Existence of a Dantzig Selector minimizer whenever the correlation constraint is feasible. -/
theorem exists_isDantzigSelector (Φ : Matrix m n ℝ) (y : m → ℝ) (lam : ℝ)
    {β₀ : n → ℝ} (hβ₀ : vecLInfNorm (Φᵀ *ᵥ (y - Φ *ᵥ β₀)) ≤ lam) :
    ∃ βHat : n → ℝ, IsDantzigSelector Φ y lam βHat := by
  have hcont : Continuous (fun z : m → ℝ ↦ vecLInfNorm (Φᵀ *ᵥ z)) := by
    have heq : (fun z : m → ℝ ↦ vecLInfNorm (Φᵀ *ᵥ z)) = fun z ↦ ‖Φᵀ *ᵥ z‖ :=
      funext fun z ↦ vecLInfNorm_def _
    rw [heq]
    exact continuous_norm.comp (continuous_mulVec_map Φᵀ)
  have hclosed : IsClosed {z : m → ℝ | vecLInfNorm (Φᵀ *ᵥ z) ≤ lam} :=
    isClosed_le hcont continuous_const
  exact exists_isConstrainedL1Minimizer_of_isClosed Φ y hclosed hβ₀

end NoisyExistence

/-! ### 3. Shifted Block-Tail Decomposition and Restricted Orthogonality Lower Bound -/

section ShiftedBlockTailHelpers

private lemma exists_top_subset_of {J : Type*} [DecidableEq J] (s : ℕ) (v : J → ℝ)
    (R : Finset J) :
    ∃ B : Finset J, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |v j| ≤ |v i| := by
  induction s generalizing R with
  | zero => exact ⟨∅, Finset.empty_subset R, by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ s ih =>
      by_cases hR : R = ∅
      · exact ⟨∅, by simp [hR], by simp [hR], fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      obtain ⟨i₀, hi₀, hmax⟩ :=
        Finset.exists_max_image R (fun i ↦ |v i|) (Finset.ne_empty_iff_nonempty.mp hR)
      obtain ⟨B', hB'_sub, hB'_card, hB'_dom⟩ := ih (R.erase i₀)
      have hi₀_not : i₀ ∉ B' := fun hm ↦ (Finset.mem_erase.mp (hB'_sub hm)).1 rfl
      refine ⟨insert i₀ B', Finset.insert_subset hi₀ (hB'_sub.trans (Finset.erase_subset i₀ R)),
        ?_, fun i hi j hj ↦ ?_⟩
      · have hpos : 0 < R.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        rw [Finset.card_insert_of_notMem hi₀_not, hB'_card, Finset.card_erase_of_mem hi₀]
        omega
      · rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjIns⟩
        have hjErase : j ∈ R.erase i₀ \ B' := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, hjR⟩, ?_⟩
          · exact fun hjeq ↦ hjIns (hjeq ▸ Finset.mem_insert_self i₀ B')
          · exact fun hjB' ↦ hjIns (Finset.mem_insert_of_mem hjB')
        rcases Finset.mem_insert.mp hi with rfl | hiB'
        · exact hmax j hjR
        · exact hB'_dom i hiB' j hjErase

private lemma exists_monotone_tail_blocks {J : Type*} [Fintype J] [DecidableEq J] {k₂ : ℕ}
    (hk₂ : 0 < k₂) (h : J → ℝ) (R : Finset J) (hR_ne : R.Nonempty) :
    ∃ blocks : List (Finset J),
      (∀ B ∈ blocks, B ⊆ R ∧ B.Nonempty ∧ B.card ≤ k₂) ∧
      blocks.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ B ∈ blocks, j ∈ B) ∧
      (blocks.map fun B ↦ vecL1NormOn B h).sum = vecL1NormOn R h ∧
      (blocks.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
        vecL1NormOn R h / Real.sqrt k₂ +
          (Real.sqrt k₂ / 4) * R.sup' hR_ne (fun j ↦ |h j|) := by
  suffices hrec : ∀ c : ℕ, ∀ (S : Finset J) (hS_ne : S.Nonempty), S.card = c →
      ∃ blocks : List (Finset J),
        (∀ B ∈ blocks, B ⊆ S ∧ B.Nonempty ∧ B.card ≤ k₂) ∧
        blocks.Pairwise Disjoint ∧
        (∀ j ∈ S, ∃ B ∈ blocks, j ∈ B) ∧
        (blocks.map fun B ↦ vecL1NormOn B h).sum = vecL1NormOn S h ∧
        (blocks.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
          vecL1NormOn S h / Real.sqrt k₂ +
            (Real.sqrt k₂ / 4) * S.sup' hS_ne (fun j ↦ |h j|) from
    hrec R.card R hR_ne rfl
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
      intro S hS_ne hcard
      by_cases hlt : S.card ≤ k₂
      · refine ⟨[S], fun B hB ↦ ?_, List.pairwise_singleton _ _,
          fun j hj ↦ ⟨S, List.mem_singleton.mpr rfl, hj⟩, by simp, ?_⟩
        · rcases List.mem_singleton.mp hB with rfl
          exact ⟨Finset.Subset.rfl, hS_ne, hlt⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rcases eq_or_lt_of_le hlt with heq | hstrict
          · have hsp := vecL2Norm_vecRestrict_le_div_sqrt_add_spread hS_ne heq h
            have hinf_nn : 0 ≤ S.inf' hS_ne (fun j ↦ |h j|) := by
              obtain ⟨j₀, _, hmin⟩ := Finset.exists_mem_eq_inf' hS_ne (fun j ↦ |h j|)
              rw [hmin]; exact abs_nonneg _
            have hsq_nn : 0 ≤ Real.sqrt k₂ / 4 := by positivity
            nlinarith
          · exact vecL2Norm_vecRestrict_le_div_sqrt_add_sup hS_ne hstrict h
      · push Not at hlt
        obtain ⟨B₁, hB₁_sub, hB₁_card_min, hB₁_dom⟩ := exists_top_subset_of k₂ h S
        have hB₁_card : B₁.card = k₂ := by omega
        have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
        set S' : Finset J := S \ B₁
        have hS'_card_lt : S'.card < c := by
          have hadd := Finset.card_sdiff_add_card_eq_card hB₁_sub
          dsimp only [S']; omega
        have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by
          have hadd := Finset.card_sdiff_add_card_eq_card hB₁_sub
          dsimp only [S']; omega)
        obtain ⟨tail, htail_props, htail_disj, htail_cov, htail_l1, htail_l2⟩ :=
          ih S'.card hS'_card_lt S' hS'_ne rfl
        have hsup_S' : S'.sup' hS'_ne (fun j ↦ |h j|) ≤ B₁.inf' hB₁_ne (fun i ↦ |h i|) :=
          Finset.sup'_le _ _ fun j hj ↦ Finset.le_inf' _ _ fun i hi ↦ hB₁_dom i hi j hj
        have hsup_B₁ : B₁.sup' hB₁_ne (fun i ↦ |h i|) ≤ S.sup' hS_ne (fun j ↦ |h j|) :=
          Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' (fun j ↦ |h j|) (hB₁_sub hi)
        have hB₁_l2 := vecL2Norm_vecRestrict_le_div_sqrt_add_spread hB₁_ne hB₁_card h
        have hl1_split : vecL1NormOn B₁ h + vecL1NormOn S' h = vecL1NormOn S h := by
          rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
            ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
        refine ⟨B₁ :: tail, fun B hB ↦ ?_, ?_, fun j hj ↦ ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hB with rfl | hBt
          · exact ⟨hB₁_sub, hB₁_ne, hB₁_card.le⟩
          · obtain ⟨hs, hne, hc⟩ := htail_props B hBt
            exact ⟨hs.trans Finset.sdiff_subset, hne, hc⟩
        · refine List.pairwise_cons.mpr ⟨fun B hBt ↦ ?_, htail_disj⟩
          exact Disjoint.mono_right (htail_props B hBt).1 Finset.disjoint_sdiff
        · by_cases hjB₁ : j ∈ B₁
          · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
          · obtain ⟨B, hBt, hjB⟩ := htail_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
            exact ⟨B, List.mem_cons_of_mem _ hBt, hjB⟩
        · simp only [List.map_cons, List.sum_cons, htail_l1, hl1_split]
        · simp only [List.map_cons, List.sum_cons]
          have hsq_nn : 0 ≤ Real.sqrt k₂ / 4 := by positivity
          have hdiv_add : vecL1NormOn B₁ h / Real.sqrt k₂ + vecL1NormOn S' h / Real.sqrt k₂ =
              vecL1NormOn S h / Real.sqrt k₂ := by rw [← add_div, hl1_split]
          nlinarith

private lemma vecRestrict_list_sum_eq {J : Type*} [DecidableEq J] (h : J → ℝ)
    {R : Finset J} {blocks : List (Finset J)}
    (hsub : ∀ B ∈ blocks, B ⊆ R) (hdisj : blocks.Pairwise Disjoint)
    (hcov : ∀ j ∈ R, ∃ B ∈ blocks, j ∈ B) :
    (blocks.map fun B ↦ vecRestrict B h).sum = vecRestrict R h := by
  have happly : ∀ (L : List (Finset J)), L.Pairwise Disjoint → ∀ j : J,
      (L.map fun B ↦ vecRestrict B h).sum j =
        if ∃ B ∈ L, j ∈ B then h j else 0 := by
    intro L hLd j
    induction L with
    | nil => simp
    | cons B Bs ih =>
        rw [List.pairwise_cons] at hLd
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih hLd.2]
        by_cases hjB : j ∈ B
        · have hnot : ¬ ∃ B' ∈ Bs, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
            Finset.disjoint_left.mp (hLd.1 B' hB') hjB hjB'
          simp [hjB, hnot]
        · simp [hjB]
  ext j
  rw [happly blocks hdisj j, vecRestrict_apply]
  by_cases hjR : j ∈ R
  · simp [hjR, hcov j hjR]
  · have hnot : ¬ ∃ B ∈ blocks, j ∈ B := fun ⟨B, hB, hjB⟩ ↦ hjR (hsub B hB hjB)
    simp [hjR, hnot]

end ShiftedBlockTailHelpers

section ShiftedBlockTailTheorems

variable {n : Type*} [Fintype n]

/-- **Cai–Wang–Xu Shifted Block-Tail Decomposition**: if $\beta$ is $k$-sparse, $\|\hat{\beta}\|_1
\le \|\beta\|_1$, $1 \le k_1$, $1 \le k_2$, $k \le k_1$, and $8(k_1 - k) \le k_2$, then
$h := \hat{\beta} - \beta$ decomposes into a top-magnitude $k_1$-sparse block $S_0$ and pairwise
disjoint $k_2$-sparse tail blocks $S_1, \dots, S_r$ satisfying $\|h\|_2 \le \sqrt{2}\,\|h_{S_0}\|_2$
and $\sum_{i = 1}^r \|h_{S_i}\|_2 \le t\,\|h_{S_0}\|_2$. -/
theorem exists_shifted_block_tail_decomposition [DecidableEq n] {k k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hkk₁ : k ≤ k₁) (h8 : 8 * (k₁ - k) ≤ k₂)
    {β βHat : n → ℝ} (hβ : IsSparseVec k β) (hl1 : vecL1Norm βHat ≤ vecL1Norm β) :
    let h := βHat - β
    let t := Real.sqrt ((k₁ : ℝ) / (k₂ : ℝ)) + (1 / 4 : ℝ) * Real.sqrt ((k₂ : ℝ) / (k₁ : ℝ)) -
      2 * ((k₁ : ℝ) - (k : ℝ)) / Real.sqrt ((k₁ : ℝ) * (k₂ : ℝ))
    ∃ (S₀ : Finset n) (blocks : List (Finset n)),
      S₀.card ≤ k₁ ∧
      (∀ B ∈ blocks, B.card ≤ k₂ ∧ Disjoint S₀ B) ∧
      blocks.Pairwise Disjoint ∧
      h = vecRestrict S₀ h + (blocks.map fun B ↦ vecRestrict B h).sum ∧
      vecL2Norm h ≤ Real.sqrt 2 * vecL2Norm (vecRestrict S₀ h) ∧
      (blocks.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
        t * vecL2Norm (vecRestrict S₀ h) := by
  intro h t
  have ht_pos : 0 < t := by
    have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
    have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr hk₂
    have h8_real : 8 * ((k₁ : ℝ) - (k : ℝ)) ≤ (k₂ : ℝ) := by
      have hc : ((8 * (k₁ - k) : ℕ) : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr h8
      rw [Nat.cast_mul, Nat.cast_sub hkk₁] at hc; exact hc
    have h1 : Real.sqrt ((k₁ : ℝ) / (k₂ : ℝ)) =
        (k₁ : ℝ) / Real.sqrt ((k₁ : ℝ) * (k₂ : ℝ)) := by
      rw [Real.sqrt_div hk₁_pos.le, Real.sqrt_mul hk₁_pos.le]
      field_simp [(Real.sqrt_pos.mpr hk₁_pos).ne', (Real.sqrt_pos.mpr hk₂_pos).ne']
      exact Real.sq_sqrt hk₁_pos.le
    have h2 : Real.sqrt ((k₂ : ℝ) / (k₁ : ℝ)) =
        (k₂ : ℝ) / Real.sqrt ((k₁ : ℝ) * (k₂ : ℝ)) := by
      rw [Real.sqrt_div hk₂_pos.le, Real.sqrt_mul hk₁_pos.le]
      field_simp [(Real.sqrt_pos.mpr hk₁_pos).ne', (Real.sqrt_pos.mpr hk₂_pos).ne']
      exact Real.sq_sqrt hk₂_pos.le
    have hden_pos : 0 < Real.sqrt ((k₁ : ℝ) * (k₂ : ℝ)) := by positivity
    dsimp only [t]
    rw [h1, h2]
    have hcomb : (k₁ : ℝ) / Real.sqrt ((k₁ : ℝ) * (k₂ : ℝ)) +
        (1 / 4 : ℝ) * ((k₂ : ℝ) / Real.sqrt ((k₁ : ℝ) * (k₂ : ℝ))) -
        2 * ((k₁ : ℝ) - (k : ℝ)) / Real.sqrt ((k₁ : ℝ) * (k₂ : ℝ)) =
        ((k₁ : ℝ) + ((k₂ : ℝ) - 8 * ((k₁ : ℝ) - (k : ℝ))) / 4) /
          Real.sqrt ((k₁ : ℝ) * (k₂ : ℝ)) := by ring
    rw [hcomb]
    exact div_pos (by linarith) hden_pos
  obtain ⟨Ω, hΩ_card, hΩ_zero⟩ := hβ
  have hcone_Ω : vecL1NormCompl Ω h ≤ vecL1NormOn Ω h :=
    vecL1NormCompl_sub_le_vecL1NormOn_sub_of_support_subset hl1 hΩ_zero
  by_cases hcard_le : Fintype.card n ≤ k₁
  · refine ⟨Finset.univ, [], hcard_le, by simp, List.Pairwise.nil, ?_, ?_, ?_⟩
    · ext j; simp
    · have hres : vecRestrict Finset.univ h = h := by ext j; simp
      rw [hres]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      exact le_mul_of_one_le_left (vecL2Norm_nonneg h) hsq2
    · simp only [List.map_nil, List.sum_nil]
      exact mul_nonneg ht_pos.le (vecL2Norm_nonneg _)
  · push Not at hcard_le
    obtain ⟨S₀, _, hS₀_card_min, hS₀_dom⟩ := exists_top_subset_of k₁ h Finset.univ
    have hS₀_card : S₀.card = k₁ := by rw [Finset.card_univ] at hS₀_card_min; omega
    obtain ⟨T, hT_sub_S₀, hT_card_min, hT_dom_S₀⟩ := exists_top_subset_of k h S₀
    have hT_card : T.card = k := by omega
    have hT_dom_univ : ∀ i ∈ T, ∀ j ∈ Finset.univ \ T, |h j| ≤ |h i| := by
      intro i hi j hj
      have hj_not_T : j ∉ T := (Finset.mem_sdiff.mp hj).2
      by_cases hjS₀ : j ∈ S₀
      · exact hT_dom_S₀ i hi j (Finset.mem_sdiff.mpr ⟨hjS₀, hj_not_T⟩)
      · exact hS₀_dom i (hT_sub_S₀ hi) j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS₀⟩)
    have hΩ_le_T : vecL1NormOn Ω h ≤ vecL1NormOn T h :=
      sum_abs_le_top_subset (by omega) hT_dom_univ hΩ_card
    have hcone_T : vecL1NormCompl T h ≤ vecL1NormOn T h := by
      have h1 := vecL1NormOn_add_vecL1NormCompl Ω h
      have h2 := vecL1NormOn_add_vecL1NormCompl T h
      linarith
    set R : Finset n := S₀ᶜ
    have hR_ne : R.Nonempty := Finset.card_pos.mp (by
      have := Finset.card_compl S₀; dsimp only [R]; omega)
    set m₁ : ℝ := R.sup' hR_ne (fun j ↦ |h j|)
    have hm₁_le_S₀ : ∀ i ∈ S₀, m₁ ≤ |h i| := fun i hi ↦
      Finset.sup'_le _ _ fun j hj ↦
        hS₀_dom i hi j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.mem_compl.mp hj⟩)
    have hsum_S₀_ge : (k₁ : ℝ) * m₁ ≤ vecL1NormOn S₀ h := by
      rw [vecL1NormOn_def]
      calc (k₁ : ℝ) * m₁
        _ = S₀.card • m₁ := by rw [hS₀_card, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S₀, |h i| := Finset.card_nsmul_le_sum S₀ (fun i ↦ |h i|) m₁ hm₁_le_S₀
    have hl1_S₀_le_l2 : vecL1NormOn S₀ h ≤ Real.sqrt k₁ * vecL2Norm (vecRestrict S₀ h) := by
      have hl := vecL1NormOn_le_sqrt_card_mul_vecL2Norm S₀ (vecRestrict S₀ h)
      rwa [vecL1NormOn_vecRestrict, hS₀_card] at hl
    have hm₁_le_l2 : m₁ ≤ vecL2Norm (vecRestrict S₀ h) / Real.sqrt k₁ := by
      have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
      have hsqk₁_pos : (0 : ℝ) < Real.sqrt k₁ := Real.sqrt_pos.mpr hk₁_pos
      rw [le_div_iff₀ hsqk₁_pos]
      have hmul := mul_le_mul_of_nonneg_left (hsum_S₀_ge.trans hl1_S₀_le_l2) hsqk₁_pos.le
      have hrhs : Real.sqrt k₁ * (Real.sqrt k₁ * vecL2Norm (vecRestrict S₀ h)) =
          (k₁ : ℝ) * vecL2Norm (vecRestrict S₀ h) := by
        rw [← mul_assoc, Real.mul_self_sqrt hk₁_pos.le]
      nlinarith
    have hnorm_total : vecL2Norm h ≤ Real.sqrt 2 * vecL2Norm (vecRestrict S₀ h) := by
      have hR_l1_le : vecL1NormOn R h ≤ vecL1NormOn S₀ h := by
        have hRc : vecL1NormOn R h ≤ vecL1NormCompl T h := by
          rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def, vecL1NormOn_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.compl_subset_compl.mpr hT_sub_S₀) fun _ _ _ ↦ abs_nonneg _
        have hTS₀ : vecL1NormOn T h ≤ vecL1NormOn S₀ h := by
          rw [vecL1NormOn_def, vecL1NormOn_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hT_sub_S₀ fun _ _ _ ↦ abs_nonneg _
        linarith
      have hR_l2_sq : vecL2NormSq (vecRestrict R h) ≤ vecL2NormSq (vecRestrict S₀ h) := by
        have h1 : vecL2NormSq (vecRestrict R h) ≤ m₁ * vecL1NormOn R h := by
          rw [vecL2NormSq_vecRestrict, vecL1NormOn_def, Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : |h j| ≤ m₁ := Finset.le_sup' (fun k ↦ |h k|) hj
          nlinarith [abs_nonneg (h j), sq_abs (h j)]
        have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
        have h2 : m₁ * vecL1NormOn R h ≤ (vecL1NormOn S₀ h) ^ 2 / (k₁ : ℝ) := by
          rw [le_div_iff₀ hk₁_pos]
          have hm : (k₁ : ℝ) * m₁ * vecL1NormOn R h ≤
              vecL1NormOn S₀ h * vecL1NormOn S₀ h :=
            mul_le_mul hsum_S₀_ge hR_l1_le (vecL1NormOn_nonneg R h)
              (vecL1NormOn_nonneg S₀ h)
          linarith
        have h3 : (vecL1NormOn S₀ h) ^ 2 / (k₁ : ℝ) ≤ vecL2NormSq (vecRestrict S₀ h) := by
          rw [div_le_iff₀ hk₁_pos]
          have hcs := sq_vecL1NormOn_le_card_mul_vecL2NormSq S₀ (vecRestrict S₀ h)
          rwa [vecL1NormOn_vecRestrict, hS₀_card, mul_comm] at hcs
        exact h1.trans (h2.trans h3)
      have hpyth := vecL2NormSq_vecRestrict_add_compl S₀ h
      have hsq_le : vecL2Norm h ^ 2 ≤ (Real.sqrt 2 * vecL2Norm (vecRestrict S₀ h)) ^ 2 := by
        rw [sq_vecL2Norm, mul_pow, Real.sq_sqrt zero_le_two, sq_vecL2Norm]
        dsimp only [R] at hR_l2_sq
        linarith
      exact (abs_le_of_sq_le_sq' hsq_le
        (mul_nonneg (Real.sqrt_nonneg 2) (vecL2Norm_nonneg _))).2
    obtain ⟨blocks, hblocks_props, hblocks_disj, hblocks_cov, _, hblocks_l2⟩ :=
      exists_monotone_tail_blocks hk₂ h R hR_ne
    have hR_l1_shift : vecL1NormOn R h ≤
        vecL1NormOn S₀ h - 2 * ((k₁ : ℝ) - (k : ℝ)) * m₁ := by
      set D : Finset n := S₀ \ T
      have hD_card : D.card = k₁ - k := by
        have hadd := Finset.card_sdiff_add_card_eq_card hT_sub_S₀
        dsimp only [D]; omega
      have hD_ge : ((k₁ : ℝ) - (k : ℝ)) * m₁ ≤ vecL1NormOn D h := by
        rw [vecL1NormOn_def, ← Nat.cast_sub hkk₁, ← hD_card]
        simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum D (fun i ↦ |h i|) m₁
          fun i hi ↦ hm₁_le_S₀ i (Finset.mem_sdiff.mp hi).1
      have hS₀_split : vecL1NormOn T h + vecL1NormOn D h = vecL1NormOn S₀ h := by
        rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def]
        have hdisj_TD : Disjoint T D :=
          Finset.disjoint_right.mpr fun j hjD hjT ↦ (Finset.mem_sdiff.mp hjD).2 hjT
        have hunion_TD : T ∪ D = S₀ := by
          ext j; simp only [D, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun hjT ↦ hT_sub_S₀ hjT) (fun hjD ↦ hjD.1),
            fun hjS₀ ↦ if hjT : j ∈ T then Or.inl hjT else Or.inr ⟨hjS₀, hjT⟩⟩
        rw [← Finset.sum_union hdisj_TD, hunion_TD]
      have hTc_split : vecL1NormOn D h + vecL1NormOn R h = vecL1NormCompl T h := by
        rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def, vecL1NormOn_def,
          vecL1NormOn_def]
        have hdisj_DR : Disjoint D R :=
          Finset.disjoint_right.mpr fun j hjR hjD ↦
            (Finset.mem_compl.mp hjR) (Finset.mem_sdiff.mp hjD).1
        have hunion_DR : D ∪ R = Tᶜ := by
          ext j; simp only [D, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
          by_cases hjS₀ : j ∈ S₀ <;> by_cases hjT : j ∈ T
          · exact ⟨fun h ↦ h.elim (fun h1 ↦ False.elim (h1.2 hjT))
              (fun h2 ↦ False.elim (h2 hjS₀)), fun h ↦ (h hjT).elim⟩
          · exact ⟨fun _ ↦ hjT, fun _ ↦ Or.inl ⟨hjS₀, hjT⟩⟩
          · exact ⟨fun _ ↦ fun h ↦ hjS₀ (hT_sub_S₀ h), fun _ ↦ Or.inr hjS₀⟩
          · exact ⟨fun _ ↦ hjT, fun _ ↦ Or.inr hjS₀⟩
        rw [← Finset.sum_union hdisj_DR, hunion_DR]
      linarith
    have htail_bound : (blocks.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
        t * vecL2Norm (vecRestrict S₀ h) := by
      have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
      have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr hk₂
      have hsqk₂_pos : (0 : ℝ) < Real.sqrt k₂ := Real.sqrt_pos.mpr hk₂_pos
      have h8_real : 8 * ((k₁ : ℝ) - (k : ℝ)) ≤ (k₂ : ℝ) := by
        have hc : ((8 * (k₁ - k) : ℕ) : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr h8
        rw [Nat.cast_mul, Nat.cast_sub hkk₁] at hc; exact hc
      have hcoef_nn : 0 ≤ Real.sqrt k₂ / 4 - 2 * ((k₁ : ℝ) - (k : ℝ)) / Real.sqrt k₂ := by
        have heq : Real.sqrt k₂ / 4 - 2 * ((k₁ : ℝ) - (k : ℝ)) / Real.sqrt k₂ =
            ((k₂ : ℝ) - 8 * ((k₁ : ℝ) - (k : ℝ))) / (4 * Real.sqrt k₂) := by
          field_simp [hsqk₂_pos.ne']
          rw [Real.sq_sqrt hk₂_pos.le]; ring
        rw [heq]; exact div_nonneg (by linarith) (by positivity)
      have hstep1 : vecL1NormOn R h / Real.sqrt k₂ + (Real.sqrt k₂ / 4) * m₁ ≤
          vecL1NormOn S₀ h / Real.sqrt k₂ +
            (Real.sqrt k₂ / 4 - 2 * ((k₁ : ℝ) - (k : ℝ)) / Real.sqrt k₂) * m₁ := by
        have hdiv := div_le_div_of_nonneg_right hR_l1_shift hsqk₂_pos.le
        linarith [show (vecL1NormOn S₀ h - 2 * ((k₁ : ℝ) - (k : ℝ)) * m₁) / Real.sqrt k₂ +
            (Real.sqrt k₂ / 4) * m₁ =
            vecL1NormOn S₀ h / Real.sqrt k₂ +
              (Real.sqrt k₂ / 4 - 2 * ((k₁ : ℝ) - (k : ℝ)) / Real.sqrt k₂) * m₁ by ring]
      have hstep2 : vecL1NormOn S₀ h / Real.sqrt k₂ +
            (Real.sqrt k₂ / 4 - 2 * ((k₁ : ℝ) - (k : ℝ)) / Real.sqrt k₂) * m₁ ≤
          t * vecL2Norm (vecRestrict S₀ h) := by
        have hl1_div := div_le_div_of_nonneg_right hl1_S₀_le_l2 hsqk₂_pos.le
        have hm₁_mul := mul_le_mul_of_nonneg_left hm₁_le_l2 hcoef_nn
        have halg : (Real.sqrt k₁ * vecL2Norm (vecRestrict S₀ h)) / Real.sqrt k₂ +
            (Real.sqrt k₂ / 4 - 2 * ((k₁ : ℝ) - (k : ℝ)) / Real.sqrt k₂) *
              (vecL2Norm (vecRestrict S₀ h) / Real.sqrt k₁) =
            t * vecL2Norm (vecRestrict S₀ h) := by
          dsimp only [t]
          rw [Real.sqrt_div hk₁_pos.le, Real.sqrt_div hk₂_pos.le,
            Real.sqrt_mul hk₁_pos.le]
          ring
        linarith
      exact hblocks_l2.trans (hstep1.trans hstep2)
    refine ⟨S₀, blocks, hS₀_card.le, fun B hB ↦ ⟨(hblocks_props B hB).2.2, ?_⟩,
      hblocks_disj, ?_, hnorm_total, htail_bound⟩
    · exact Finset.disjoint_left.mpr fun j hjS₀ hjB ↦
        (Finset.mem_compl.mp ((hblocks_props B hB).1 hjB)) hjS₀
    · rw [vecRestrict_list_sum_eq h (fun B hB ↦ (hblocks_props B hB).1) hblocks_disj hblocks_cov]
      exact (vecRestrict_add_compl S₀ h).symm

/-- **Singleton-block tail decomposition** ($k_1 = k$, $k_2 = 1$): when each tail block is a
singleton, the $\sqrt{k_2} / 4$ spread term vanishes identically, yielding the sharper constant
$\sqrt{k}$. -/
theorem exists_singleton_block_tail_decomposition [DecidableEq n] {k : ℕ} (hk : 0 < k)
    {β βHat : n → ℝ} (hβ : IsSparseVec k β) (hl1 : vecL1Norm βHat ≤ vecL1Norm β) :
    let h := βHat - β
    ∃ (S₀ : Finset n) (blocks : List (Finset n)),
      S₀.card ≤ k ∧
      (∀ B ∈ blocks, B.card ≤ 1 ∧ Disjoint S₀ B) ∧
      blocks.Pairwise Disjoint ∧
      h = vecRestrict S₀ h + (blocks.map fun B ↦ vecRestrict B h).sum ∧
      vecL2Norm h ≤ Real.sqrt 2 * vecL2Norm (vecRestrict S₀ h) ∧
      (blocks.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
        Real.sqrt k * vecL2Norm (vecRestrict S₀ h) := by
  intro h
  obtain ⟨Ω, hΩ_card, hΩ_zero⟩ := hβ
  have hcone_Ω : vecL1NormCompl Ω h ≤ vecL1NormOn Ω h :=
    vecL1NormCompl_sub_le_vecL1NormOn_sub_of_support_subset hl1 hΩ_zero
  obtain ⟨S₀, _, hS₀_card_min, hS₀_dom⟩ := exists_top_subset_of k h Finset.univ
  have hS₀_card_min' : S₀.card = min k (Fintype.card n) := by
    rwa [Finset.card_univ] at hS₀_card_min
  have hΩ_le_S₀ : vecL1NormOn Ω h ≤ vecL1NormOn S₀ h :=
    sum_abs_le_top_subset hS₀_card_min' hS₀_dom hΩ_card
  have hcone_S₀ : vecL1NormCompl S₀ h ≤ vecL1NormOn S₀ h := by
    have h1 := vecL1NormOn_add_vecL1NormCompl Ω h
    have h2 := vecL1NormOn_add_vecL1NormCompl S₀ h
    linarith
  set R : Finset n := S₀ᶜ
  set blocks : List (Finset n) := R.toList.map fun j ↦ {j}
  have hblocks_sub : ∀ B ∈ blocks, B ⊆ R := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨j, hj, rfl⟩
    exact Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp hj)
  have hblocks_card : ∀ B ∈ blocks, B.card ≤ 1 ∧ Disjoint S₀ B := by
    intro B hB
    rcases List.mem_map.mp hB with ⟨j, hj, rfl⟩
    exact ⟨by simp, Finset.disjoint_singleton_right.mpr
      (Finset.mem_compl.mp (Finset.mem_toList.mp hj))⟩
  have hblocks_disj : blocks.Pairwise Disjoint := by
    dsimp only [blocks]
    rw [List.pairwise_map]
    exact R.nodup_toList.imp fun hab ↦ Finset.disjoint_singleton.mpr hab
  have hblocks_cov : ∀ j ∈ R, ∃ B ∈ blocks, j ∈ B := fun j hj ↦
    ⟨{j}, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩, Finset.mem_singleton_self j⟩
  have hsum_eq : h = vecRestrict S₀ h + (blocks.map fun B ↦ vecRestrict B h).sum := by
    rw [vecRestrict_list_sum_eq h hblocks_sub hblocks_disj hblocks_cov]
    exact (vecRestrict_add_compl S₀ h).symm
  have htail_sum : (blocks.map fun B ↦ vecL2Norm (vecRestrict B h)).sum =
      vecL1NormCompl S₀ h := by
    dsimp only [blocks, R]
    rw [List.map_map]
    have hsingle : ∀ j : n, vecL2Norm (vecRestrict {j} h) = |h j| := fun j ↦ by
      rw [vecL2Norm_def, vecL2NormSq_vecRestrict, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    have hmap_eq : (S₀ᶜ.toList.map ((fun B ↦ vecL2Norm (vecRestrict B h)) ∘ fun j ↦ {j})) =
        S₀ᶜ.toList.map (fun j ↦ |h j|) := List.map_congr_left fun j _ ↦ hsingle j
    rw [hmap_eq, Finset.sum_map_toList, vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def]
  have hS₀_card_le : S₀.card ≤ k := hS₀_card_min'.le.trans (min_le_left _ _)
  have hl1_le_l2 : vecL1NormOn S₀ h ≤ Real.sqrt k * vecL2Norm (vecRestrict S₀ h) := by
    calc vecL1NormOn S₀ h
      _ = vecL1NormOn S₀ (vecRestrict S₀ h) := (vecL1NormOn_vecRestrict S₀ h).symm
      _ ≤ Real.sqrt S₀.card * vecL2Norm (vecRestrict S₀ h) :=
          vecL1NormOn_le_sqrt_card_mul_vecL2Norm S₀ _
      _ ≤ Real.sqrt k * vecL2Norm (vecRestrict S₀ h) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hS₀_card_le))
            (vecL2Norm_nonneg _)
  have hnorm_total : vecL2Norm h ≤ Real.sqrt 2 * vecL2Norm (vecRestrict S₀ h) := by
    by_cases hR_emp : R = ∅
    · have hres : vecRestrict S₀ h = h := by
        have hS₀_u : S₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦ by
          by_contra hj
          have hm : j ∈ R := Finset.mem_compl.mpr hj
          rw [hR_emp] at hm
          exact Finset.notMem_empty j hm
        ext j; simp [hS₀_u]
      rw [hres]
      exact le_mul_of_one_le_left (vecL2Norm_nonneg h) (Real.one_le_sqrt.mpr (by norm_num))
    · have hR_ne : R.Nonempty := Finset.ne_empty_iff_nonempty.mp hR_emp
      have hS₀_eq_k : S₀.card = k := by
        by_contra hne
        have hS₀_u : S₀ = Finset.univ := Finset.eq_univ_of_card S₀ (by omega)
        exact hR_emp (by simp [R, hS₀_u])
      set m₁ : ℝ := R.sup' hR_ne (fun j ↦ |h j|)
      have hm₁_le_S₀ : ∀ i ∈ S₀, m₁ ≤ |h i| := fun i hi ↦
        Finset.sup'_le _ _ fun j hj ↦
          hS₀_dom i hi j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.mem_compl.mp hj⟩)
      have hsum_ge : (k : ℝ) * m₁ ≤ vecL1NormOn S₀ h := by
        rw [vecL1NormOn_def]
        simpa [hS₀_eq_k, nsmul_eq_mul] using
          Finset.card_nsmul_le_sum S₀ (fun i ↦ |h i|) m₁ hm₁_le_S₀
      have hR_l2_sq : vecL2NormSq (vecRestrict R h) ≤ vecL2NormSq (vecRestrict S₀ h) := by
        have h1 : vecL2NormSq (vecRestrict R h) ≤ m₁ * vecL1NormCompl S₀ h := by
          rw [vecL2NormSq_vecRestrict, vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn_def,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : |h j| ≤ m₁ := Finset.le_sup' (fun i ↦ |h i|) hj
          nlinarith [abs_nonneg (h j), sq_abs (h j)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have h2 : m₁ * vecL1NormCompl S₀ h ≤ (vecL1NormOn S₀ h) ^ 2 / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          have hm := mul_le_mul hsum_ge hcone_S₀ (vecL1NormCompl_nonneg S₀ h)
            (vecL1NormOn_nonneg S₀ h)
          linarith
        have h3 : (vecL1NormOn S₀ h) ^ 2 / (k : ℝ) ≤ vecL2NormSq (vecRestrict S₀ h) := by
          rw [div_le_iff₀ hk_pos]
          have hcs := sq_vecL1NormOn_le_card_mul_vecL2NormSq S₀ (vecRestrict S₀ h)
          rwa [vecL1NormOn_vecRestrict, hS₀_eq_k, mul_comm] at hcs
        exact h1.trans (h2.trans h3)
      have hpyth := vecL2NormSq_vecRestrict_add_compl S₀ h
      have hsq_le : vecL2Norm h ^ 2 ≤ (Real.sqrt 2 * vecL2Norm (vecRestrict S₀ h)) ^ 2 := by
        rw [sq_vecL2Norm, mul_pow, Real.sq_sqrt zero_le_two, sq_vecL2Norm]
        dsimp only [R] at hR_l2_sq
        linarith
      exact (abs_le_of_sq_le_sq' hsq_le
        (mul_nonneg (Real.sqrt_nonneg 2) (vecL2Norm_nonneg _))).2
  refine ⟨S₀, blocks, hS₀_card_le, hblocks_card, hblocks_disj, hsum_eq, hnorm_total, ?_⟩
  rw [htail_sum]
  exact hcone_S₀.trans hl1_le_l2

end ShiftedBlockTailTheorems

section ShiftedBlockDotProduct

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Block-tail restricted orthogonality lower bound**: if $h = h_{S_0} + \sum_{B \in \mathcal{L}}
h_B$ with $|S_0| \le k_1$, $|B| \le k_2$, $S_0 \cap B = \emptyset$, and $\sum_{B \in \mathcal{L}}
\|h_B\|_2 \le c\,\|h_{S_0}\|_2$, then
$$(1 - \delta_{k_1}(\Phi) - c\,\theta_{k_1, k_2}(\Phi))\,\|h_{S_0}\|_2^2 \le
\bigl|(\Phi h) \cdot (\Phi h_{S_0})\bigr|.$$ -/
theorem one_sub_mul_vecL2NormSq_le_abs_dotProduct_of_block_tail [DecidableEq n]
    (Φ : Matrix m n ℝ) {k₁ k₂ : ℕ} {c : ℝ} {h : n → ℝ} {S₀ : Finset n}
    {blocks : List (Finset n)} (hS₀ : S₀.card ≤ k₁)
    (hblocks : ∀ B ∈ blocks, B.card ≤ k₂ ∧ Disjoint S₀ B)
    (hdecomp : h = vecRestrict S₀ h + (blocks.map fun B ↦ vecRestrict B h).sum)
    (htail : (blocks.map fun B ↦ vecL2Norm (vecRestrict B h)).sum ≤
      c * vecL2Norm (vecRestrict S₀ h)) :
    (1 - restrictedIsometryConst Φ k₁ - c * restrictedOrthogonalityConst Φ k₁ k₂) *
        vecL2NormSq (vecRestrict S₀ h) ≤
      |dotProduct (Φ *ᵥ h) (Φ *ᵥ vecRestrict S₀ h)| := by
  have hmulVec_list : ∀ L : List (n → ℝ),
      dotProduct (Φ *ᵥ L.sum) (Φ *ᵥ vecRestrict S₀ h) =
        (L.map fun v ↦ dotProduct (Φ *ᵥ v) (Φ *ᵥ vecRestrict S₀ h)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons v vs ih => simp [mulVec_add, add_dotProduct, ih]
  have habs_list : ∀ L : List ℝ, |L.sum| ≤ (L.map abs).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
        simp only [List.sum_cons, List.map_cons]
        exact (abs_add_le a as.sum).trans (add_le_add le_rfl ih)
  have hlist_le : ∀ (L : List (Finset n)), (∀ B ∈ L, B.card ≤ k₂ ∧ Disjoint S₀ B) →
      (L.map fun B ↦ |dotProduct (Φ *ᵥ vecRestrict B h) (Φ *ᵥ vecRestrict S₀ h)|).sum ≤
        restrictedOrthogonalityConst Φ k₁ k₂ * vecL2Norm (vecRestrict S₀ h) *
          (L.map fun B ↦ vecL2Norm (vecRestrict B h)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons B Bs ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hB := hL B (List.mem_cons_self ..)
        have hsp0 : IsSparseVec k₁ (vecRestrict S₀ h) :=
          (isSparseVec_vecRestrict S₀ h).mono hS₀
        have hspB : IsSparseVec k₂ (vecRestrict B h) :=
          (isSparseVec_vecRestrict B h).mono hB.1
        have hd : Disjoint (sparseSupport (vecRestrict S₀ h))
            (sparseSupport (vecRestrict B h)) := by
          refine Finset.disjoint_left.mpr fun j hj0 hjB ↦ ?_
          have hm0 : j ∈ S₀ := by
            by_contra hnot; exact (mem_sparseSupport_iff.mp hj0) (by simp [hnot])
          have hmB : j ∈ B := by
            by_contra hnot; exact (mem_sparseSupport_iff.mp hjB) (by simp [hnot])
          exact Finset.disjoint_left.mp hB.2 hm0 hmB
        have hroc :=
          (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k₁ k₂).abs_dotProduct_le
            hsp0 hspB hd
        rw [dotProduct_comm] at hroc
        exact add_le_add hroc (ih fun B' hB' ↦ hL B' (List.mem_cons_of_mem _ hB'))
  have hsplit_dot : dotProduct (Φ *ᵥ h) (Φ *ᵥ vecRestrict S₀ h) =
      vecL2NormSq (Φ *ᵥ vecRestrict S₀ h) +
        dotProduct (Φ *ᵥ (blocks.map fun B ↦ vecRestrict B h).sum)
          (Φ *ᵥ vecRestrict S₀ h) := by
    conv_lhs => arg 1; rw [hdecomp]
    rw [mulVec_add, add_dotProduct, ← vecL2NormSq_eq_dotProduct]
  have hlow_S₀ : (1 - restrictedIsometryConst Φ k₁) * vecL2NormSq (vecRestrict S₀ h) ≤
      vecL2NormSq (Φ *ᵥ vecRestrict S₀ h) :=
    (isRestrictedIsometry_restrictedIsometryConst Φ k₁).lower_bound
      ((isSparseVec_vecRestrict S₀ h).mono hS₀)
  have hcross_abs : |dotProduct (Φ *ᵥ (blocks.map fun B ↦ vecRestrict B h).sum)
        (Φ *ᵥ vecRestrict S₀ h)| ≤
      c * restrictedOrthogonalityConst Φ k₁ k₂ * vecL2NormSq (vecRestrict S₀ h) := by
    calc |dotProduct (Φ *ᵥ (blocks.map fun B ↦ vecRestrict B h).sum)
          (Φ *ᵥ vecRestrict S₀ h)|
      _ = |((blocks.map fun B ↦ vecRestrict B h).map
            fun v ↦ dotProduct (Φ *ᵥ v) (Φ *ᵥ vecRestrict S₀ h)).sum| := by
          rw [hmulVec_list]
      _ ≤ (((blocks.map fun B ↦ vecRestrict B h).map
            fun v ↦ dotProduct (Φ *ᵥ v) (Φ *ᵥ vecRestrict S₀ h)).map abs).sum := habs_list _
      _ = (blocks.map fun B ↦
            |dotProduct (Φ *ᵥ vecRestrict B h) (Φ *ᵥ vecRestrict S₀ h)|).sum := by
          simp only [List.map_map, Function.comp_def]
      _ ≤ restrictedOrthogonalityConst Φ k₁ k₂ * vecL2Norm (vecRestrict S₀ h) *
            (blocks.map fun B ↦ vecL2Norm (vecRestrict B h)).sum := hlist_le blocks hblocks
      _ ≤ restrictedOrthogonalityConst Φ k₁ k₂ * vecL2Norm (vecRestrict S₀ h) *
            (c * vecL2Norm (vecRestrict S₀ h)) :=
          mul_le_mul_of_nonneg_left htail
            (mul_nonneg (restrictedOrthogonalityConst_nonneg Φ k₁ k₂) (vecL2Norm_nonneg _))
      _ = c * restrictedOrthogonalityConst Φ k₁ k₂ * vecL2NormSq (vecRestrict S₀ h) := by
          rw [← sq_vecL2Norm]; ring
  have htri : vecL2NormSq (Φ *ᵥ vecRestrict S₀ h) -
      |dotProduct (Φ *ᵥ (blocks.map fun B ↦ vecRestrict B h).sum)
        (Φ *ᵥ vecRestrict S₀ h)| ≤
      |dotProduct (Φ *ᵥ h) (Φ *ᵥ vecRestrict S₀ h)| := by
    rw [hsplit_dot]
    have hab := abs_sub_abs_le_abs_sub (vecL2NormSq (Φ *ᵥ vecRestrict S₀ h))
      (-dotProduct (Φ *ᵥ (blocks.map fun B ↦ vecRestrict B h).sum)
        (Φ *ᵥ vecRestrict S₀ h))
    rw [abs_of_nonneg (vecL2NormSq_nonneg _), abs_neg, sub_neg_eq_add] at hab
    exact hab
  linarith

end ShiftedBlockDotProduct

end PaperLib.Matrix
