module

public import PaperLib.Analysis.Approximation.WronskianTaylor
public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Accuracy and Design Order of Function-Space Summation-by-Parts Operators

Reusable accuracy and design-order theory for diagonal-norm function-space summation-by-parts
(FSBP) operators and flux-differencing volume terms on canonical Mathlib carriers:

1. **Single-element truncation error bound**:
   interval supremum seminorm `supNormOn`, pointwise truncation bound
   `abs_mulVec_sub_deriv_le`, interval supremum bound `abs_mulVec_sub_deriv_le_supNormOn`,
   and the sharp infimum estimate `abs_mulVec_sub_deriv_le_sInf`.
2. **Norm-bounded families, truncation order, and design order**:
   filter-based asymptotic definitions `IsNormBoundedFamily`, `HasTruncationOrder`, and
   `HasDesignOrder` over arbitrary mesh-refinement index types `ι` and filters `l: Filter ι`,
   with linearity and order-monotonicity APIs.
3. **Reduction to polynomials**:
   uniform-derivative truncation bound `uniform_truncation_bound_of_monomial`, exact
   characterizations `hasDesignOrder_iff_monomial` and `hasDesignOrder_iff_polynomial`, and
   downward order monotonicity `HasDesignOrder.of_le`.
4. **Wronskian design-order criterion and classical spaces**
:
   uniform polynomial approximation `exists_approx_polynomial_of_wronskian`, the Wronskian
   design-order theorem `hasDesignOrder_of_wronskian`, uniform inverse-Wronskian boundedness
   `exists_uniform_wronskian_inv_bound` for fixed smooth bases, `hasDesignOrder_of_fixed_basis`,
   and concrete specializations for monomial (`hasDesignOrder_of_monomialBasis`),
   exponential-polynomial (`hasDesignOrder_of_expPolyBasis`), and trigonometric
   (`hasDesignOrder_of_trigBasis`) spaces.
5. **Flux-differencing volume accuracy and multi-element varying spaces**
:
   algebraic sum representation `mulVec_nodalEval_two_mul_flux_eq_sum`, uniform single-element
   volume accuracy `volumeTerm_accuracy` and `volumeTerm_sum_accuracy`, and multi-element minimum
   design-order inheritance `multiElement_volumeTerm_accuracy`.
6. **Concrete examples and counterexamples**:
   explicit rescaled two-node trapezoidal SBP family (`scaledTrapezoidalStep`,
   `scaledTrapezoidalGrid`, `scaledTrapezoidalWeights`, `scaledTrapezoidalDiff`) satisfying
   `IsNormBoundedFamily` and `HasDesignOrder... 1`, while refuting `HasDesignOrder... 2` and
   exhibiting a non-norm-bounded operator family.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `supNormOn`, `supNormOn_nonneg`,
  `abs_le_supNormOn_of_continuousOn`, `supNormOn_le_of_forall_le`, `abs_mulVec_sub_deriv_le`,
  `abs_mulVec_sub_deriv_le_supNormOn`, `abs_mulVec_sub_deriv_le_sInf`, `IsNormBoundedFamily`,
  `HasTruncationOrder`, `HasTruncationOrder.zero`, `HasTruncationOrder.add`,
  `HasTruncationOrder.smul`, `HasTruncationOrder.sum`, `HasTruncationOrder.of_le`,
  `HasDesignOrder`, `uniform_truncation_bound_of_monomial`, `hasDesignOrder_iff_monomial`,
  `hasDesignOrder_iff_polynomial`, `HasDesignOrder.of_le`,
  `exists_approx_polynomial_of_wronskian`, `hasDesignOrder_of_wronskian`,
  `exists_uniform_wronskian_inv_bound`, `hasDesignOrder_of_fixed_basis`,
  `hasDesignOrder_of_monomialBasis`, `hasDesignOrder_of_expPolyBasis`,
  `hasDesignOrder_of_trigBasis`, `mulVec_nodalEval_two_mul_flux_eq_sum`, `volumeTerm_accuracy`,
  `volumeTerm_sum_accuracy`, `multiElement_volumeTerm_accuracy`, `scaledTrapezoidalStep`,
  `scaledTrapezoidalGrid`, `scaledTrapezoidalWeights`, `scaledTrapezoidalDiff`,
  `isClosedGrid_scaledTrapezoidalGrid`, `isFSBPOperator_scaledTrapezoidal`,
  `isNormBoundedFamily_scaledTrapezoidal`, `hasDesignOrder_scaledTrapezoidal_one`,
  `not_hasDesignOrder_scaledTrapezoidal_two`, `not_isNormBoundedFamily_sq_trapezoidal`.
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open Filter Set
open scoped ContDiff Matrix Nat Topology

/-! ### 1. Single-Element Truncation Error Bound -/

section TruncationBound

/-- Supremum norm $\|g\|_{L^\infty(s)} = \sup_{t \in s} |g(t)|$ of a real-valued function $g$ on
a subset $s \subseteq \mathbb{R}$. -/
noncomputable def supNormOn (s : Set ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |g t|) '' s)

theorem supNormOn_def (s : Set ℝ) (g : ℝ → ℝ) :
    supNormOn s g = sSup ((fun t ↦ |g t|) '' s) := rfl

/-- The supremum norm on any subset of $\mathbb{R}$ is non-negative. -/
theorem supNormOn_nonneg (s : Set ℝ) (g : ℝ → ℝ) : 0 ≤ supNormOn s g := by
  rw [supNormOn_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, _, rfl⟩
  exact abs_nonneg (g t)

/-- On a compact interval $[a, b]$, every value $|g(x)|$ of a continuous function is bounded by
`supNormOn (Set.Icc a b) g`. -/
theorem abs_le_supNormOn_of_continuousOn {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |g x| ≤ supNormOn (Set.Icc a b) g := by
  rw [supNormOn_def]
  have hbdd : BddAbove ((fun t ↦ |g t|) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- If $|g(x)| \le M$ on $s$ with $M \ge 0$, then `supNormOn s g ≤ M`. -/
theorem supNormOn_le_of_forall_le {s : Set ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x ∈ s, |g x| ≤ M) : supNormOn s g ≤ M := by
  rw [supNormOn_def]
  refine Real.sSup_le ?_ hM
  rintro _ ⟨x, hx, rfl⟩
  exact hg x hx

/-- Single-element pointwise truncation error bound for an $\mathcal{F}$-exact FSBP operator:
if $f \in \mathcal{F}$ approximates $g$ within $M_0 \ge 0$ at all grid nodes and $f'(x_i)$
approximates $g'(x_i)$ within $M_1$, then
$|(D \mathbf{g})_i - g'(x_i)| \le \|D\|_\infty M_0 + M_1$. -/
theorem abs_mulVec_sub_deriv_le {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hFSBP : IsFSBPOperator F x p D)
    {g f : ℝ → ℝ} (hf : f ∈ F) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀)
    (hgf : ∀ j : Fin N, |g (x j) - f (x j)| ≤ M₀)
    (i : Fin N) (hd : |deriv g (x i) - deriv f (x i)| ≤ M₁) :
    |(D *ᵥ nodalEval x g) i - deriv g (x i)| ≤ matrixLinftyNorm D * M₀ + M₁ := by
  have hDf : (D *ᵥ nodalEval x f) i = deriv f (x i) := by
    have h := congr_fun (hFSBP.exact hf) i
    simpa only [nodalDeriv_apply] using h
  have hsplit : (D *ᵥ nodalEval x g) i - deriv g (x i) =
      (D *ᵥ nodalEval x (g - f)) i - (deriv g (x i) - deriv f (x i)) := by
    have hsub : (D *ᵥ nodalEval x (g - f)) i = (D *ᵥ nodalEval x g) i - (D *ᵥ nodalEval x f) i := by
      rw [nodalEval_sub, Matrix.mulVec_sub, Pi.sub_apply]
    linarith
  rw [hsplit]
  have h1 : |(D *ᵥ nodalEval x (g - f)) i| ≤ matrixLinftyNorm D * M₀ :=
    abs_mulVec_le_matrixLinftyNorm D hM₀
      (fun j ↦ by simpa only [nodalEval_apply, Pi.sub_apply] using hgf j) i
  calc
    |(D *ᵥ nodalEval x (g - f)) i - (deriv g (x i) - deriv f (x i))|
      ≤ |(D *ᵥ nodalEval x (g - f)) i| + |deriv g (x i) - deriv f (x i)| := abs_sub _ _
    _ ≤ matrixLinftyNorm D * M₀ + M₁ := add_le_add h1 hd

/-- Interval supremum form of the single-element truncation error bound for a fixed approximant
$f \in \mathcal{F}$. -/
theorem abs_mulVec_sub_deriv_le_supNormOn {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {xL xR : ℝ} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsClosedGrid xL xR x) (hFSBP : IsFSBPOperator F x p D)
    {g f : ℝ → ℝ} (hf : f ∈ F)
    (hg : ContinuousOn g (Set.Icc xL xR)) (hdg : ContinuousOn (deriv g) (Set.Icc xL xR))
    (hfc : ContinuousOn f (Set.Icc xL xR)) (hdf : ContinuousOn (deriv f) (Set.Icc xL xR))
    (i : Fin N) :
    |(D *ᵥ nodalEval x g) i - deriv g (x i)| ≤
      matrixLinftyNorm D * supNormOn (Set.Icc xL xR) (g - f) +
        supNormOn (Set.Icc xL xR) (deriv g - deriv f) := by
  refine abs_mulVec_sub_deriv_le hFSBP hf (supNormOn_nonneg _ _) ?_ i ?_
  · intro j
    exact abs_le_supNormOn_of_continuousOn (hg.sub hfc) (hG.mem_Icc j)
  · exact abs_le_supNormOn_of_continuousOn (hdg.sub hdf) (hG.mem_Icc i)

/-- Sharp infimum truncation error bound: for an $\mathcal{F}$-exact FSBP operator $D$ on a closed
grid spanning $[x_L, x_R]$ and $g$ with `g` and `deriv g` continuous on $[x_L, x_R]$, the
pointwise error $|(D \mathbf{g})_i - g'(x_i)|$ is bounded by the infimum of
$\|D\|_\infty \|g - f\|_{L^\infty} + \|g' - f'\|_{L^\infty}$ over all $f \in \mathcal{F}$ with
`f` and `deriv f` continuous on $[x_L, x_R]$. -/
theorem abs_mulVec_sub_deriv_le_sInf {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {xL xR : ℝ} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsClosedGrid xL xR x) (hFSBP : IsFSBPOperator F x p D)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc xL xR))
    (hdg : ContinuousOn (deriv g) (Set.Icc xL xR)) (i : Fin N) :
    |(D *ᵥ nodalEval x g) i - deriv g (x i)| ≤
      sInf {r : ℝ | ∃ f ∈ F, ContinuousOn f (Set.Icc xL xR) ∧
        ContinuousOn (deriv f) (Set.Icc xL xR) ∧
        r = matrixLinftyNorm D * supNormOn (Set.Icc xL xR) (g - f) +
          supNormOn (Set.Icc xL xR) (deriv g - deriv f)} := by
  refine le_csInf ?_ ?_
  · refine ⟨matrixLinftyNorm D * supNormOn (Set.Icc xL xR) (g - 0) +
        supNormOn (Set.Icc xL xR) (deriv g - deriv 0),
      0, F.zero_mem, continuousOn_const, ?_, rfl⟩
    have hderiv0 : deriv (0 : ℝ → ℝ) = 0 := funext fun t ↦ deriv_const t (0 : ℝ)
    rw [hderiv0]
    exact continuousOn_const
  · rintro r ⟨f, hf, hfc, hdf, rfl⟩
    exact abs_mulVec_sub_deriv_le_supNormOn hG hFSBP hf hg hdg hfc hdf i

end TruncationBound

/-! ### 2. Norm-Bounded Families, Truncation Order, and Design Order -/

section DesignOrderDefs

variable {ι : Type*}

/-- A family of differentiation matrices $D_n \in \mathbb{R}^{N_n \times N_n}$ is norm-bounded with
respect to mesh parameter $h_n$ along filter $l$ if there exists $C_D \ge 0$ such that eventually
$h_n > 0$ and $\|D_n\|_\infty \le C_D h_n^{-1}$. -/
def IsNormBoundedFamily (l : Filter ι) (N : ι → ℕ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) : Prop :=
  ∃ C_D ≥ 0, ∀ᶠ n in l, 0 < h n ∧ matrixLinftyNorm (D n) ≤ C_D * (h n)⁻¹

theorem isNormBoundedFamily_def (l : Filter ι) (N : ι → ℕ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) :
    IsNormBoundedFamily l N D h =
      (∃ C_D ≥ 0, ∀ᶠ n in l, 0 < h n ∧ matrixLinftyNorm (D n) ≤ C_D * (h n)⁻¹) := rfl

theorem isNormBoundedFamily_iff (l : Filter ι) (N : ι → ℕ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) :
    IsNormBoundedFamily l N D h ↔
      ∃ C_D ≥ 0, ∀ᶠ n in l, 0 < h n ∧ matrixLinftyNorm (D n) ≤ C_D * (h n)⁻¹ := Iff.rfl

/-- A family of operators $(x_n, D_n)$ differentiates $g : \mathbb{R} \to \mathbb{R}$ with
truncation error $\mathcal{O}(|h_n|^p)$ along filter $l$ if there exists $C \ge 0$ such that
eventually $|(D_n \mathbf{g}_n)_i - g'(x_{n,i})| \le C |h_n|^p$ for all nodes $i$. -/
def HasTruncationOrder (l : Filter ι) (N : ι → ℕ) (x : ∀ n, Fin (N n) → ℝ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
    |(D n *ᵥ nodalEval (x n) g) i - deriv g (x n i)| ≤ C * |h n| ^ p

theorem hasTruncationOrder_def (l : Filter ι) (N : ι → ℕ) (x : ∀ n, Fin (N n) → ℝ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) (g : ℝ → ℝ) :
    HasTruncationOrder l N x D h p g =
      (∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
        |(D n *ᵥ nodalEval (x n) g) i - deriv g (x n i)| ≤ C * |h n| ^ p) := rfl

theorem hasTruncationOrder_iff (l : Filter ι) (N : ι → ℕ) (x : ∀ n, Fin (N n) → ℝ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) (g : ℝ → ℝ) :
    HasTruncationOrder l N x D h p g ↔
      ∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
        |(D n *ᵥ nodalEval (x n) g) i - deriv g (x n i)| ≤ C * |h n| ^ p := Iff.rfl

namespace HasTruncationOrder

variable {l : Filter ι} {N : ι → ℕ} {x : ∀ n, Fin (N n) → ℝ}
  {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ} {h : ι → ℝ} {p : ℕ}

/-- The zero function has truncation order $p$ for every operator family. -/
theorem zero : HasTruncationOrder l N x D h p (0 : ℝ → ℝ) := by
  refine ⟨0, le_rfl, Eventually.of_forall fun n i ↦ ?_⟩
  have hderiv0 : deriv (0 : ℝ → ℝ) (x n i) = 0 := deriv_const (x n i) (0 : ℝ)
  simp [hderiv0]

/-- Additivity of `HasTruncationOrder` for differentiable functions. -/
theorem add {g₁ g₂ : ℝ → ℝ} (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (h₁ : HasTruncationOrder l N x D h p g₁) (h₂ : HasTruncationOrder l N x D h p g₂) :
    HasTruncationOrder l N x D h p (g₁ + g₂) := by
  rcases h₁ with ⟨C₁, hC₁, hev₁⟩
  rcases h₂ with ⟨C₂, hC₂, hev₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, (hev₁.and hev₂).mono fun n ⟨hn₁, hn₂⟩ i ↦ ?_⟩
  have hd : deriv (g₁ + g₂) (x n i) = deriv g₁ (x n i) + deriv g₂ (x n i) :=
    deriv_add (hg₁ (x n i)) (hg₂ (x n i))
  have hmul : (D n *ᵥ nodalEval (x n) (g₁ + g₂)) i =
      (D n *ᵥ nodalEval (x n) g₁) i + (D n *ᵥ nodalEval (x n) g₂) i := by
    rw [nodalEval_add, Matrix.mulVec_add, Pi.add_apply]
  rw [hmul, hd]
  have hsplit : ((D n *ᵥ nodalEval (x n) g₁) i + (D n *ᵥ nodalEval (x n) g₂) i) -
      (deriv g₁ (x n i) + deriv g₂ (x n i)) =
      ((D n *ᵥ nodalEval (x n) g₁) i - deriv g₁ (x n i)) +
        ((D n *ᵥ nodalEval (x n) g₂) i - deriv g₂ (x n i)) := by ring
  rw [hsplit]
  calc
    |((D n *ᵥ nodalEval (x n) g₁) i - deriv g₁ (x n i)) +
        ((D n *ᵥ nodalEval (x n) g₂) i - deriv g₂ (x n i))|
      ≤ |(D n *ᵥ nodalEval (x n) g₁) i - deriv g₁ (x n i)| +
          |(D n *ᵥ nodalEval (x n) g₂) i - deriv g₂ (x n i)| := abs_add_le _ _
    _ ≤ C₁ * |h n| ^ p + C₂ * |h n| ^ p := add_le_add (hn₁ i) (hn₂ i)
    _ = (C₁ + C₂) * |h n| ^ p := by ring

/-- Scalar homogeneity of `HasTruncationOrder` over $\mathbb{R}$. -/
theorem smul {g : ℝ → ℝ} (c : ℝ) (hord : HasTruncationOrder l N x D h p g) :
    HasTruncationOrder l N x D h p (c • g) := by
  rcases hord with ⟨C, hC, hev⟩
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, hev.mono fun n hn i ↦ ?_⟩
  have hd : deriv (c • g) (x n i) = c * deriv g (x n i) := by
    simp [Pi.smul_def, smul_eq_mul]
  have hmul : (D n *ᵥ nodalEval (x n) (c • g)) i = c * (D n *ᵥ nodalEval (x n) g) i := by
    rw [nodalEval_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hmul, hd, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn i) (abs_nonneg c)

/-- Finite-sum closure of `HasTruncationOrder` for differentiable functions. -/
theorem sum {κ : Type*} (s : Finset κ) {g : κ → ℝ → ℝ}
    (hd : ∀ k ∈ s, Differentiable ℝ (g k))
    (hord : ∀ k ∈ s, HasTruncationOrder l N x D h p (g k)) :
    HasTruncationOrder l N x D h p (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using zero (l := l) (N := N) (x := x) (D := D) (h := h) (p := p)
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    have hdk : Differentiable ℝ (g k) := hd k (Finset.mem_insert_self k s)
    have hds : Differentiable ℝ (∑ j ∈ s, g j) :=
      Differentiable.sum fun j hj ↦ hd j (Finset.mem_insert_of_mem hj)
    exact (hord k (Finset.mem_insert_self k s)).add hdk hds
      (ih (fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hord j (Finset.mem_insert_of_mem hj)))

/-- Downward order monotonicity of `HasTruncationOrder` when eventually $|h_n| \le 1$. -/
theorem of_le {p' : ℕ} {g : ℝ → ℝ} (hp : p' ≤ p) (hh1 : ∀ᶠ n in l, |h n| ≤ 1)
    (hord : HasTruncationOrder l N x D h p g) :
    HasTruncationOrder l N x D h p' g := by
  rcases hord with ⟨C, hC, hev⟩
  refine ⟨C, hC, (hev.and hh1).mono fun n ⟨hn, h1⟩ i ↦ ?_⟩
  exact (hn i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (abs_nonneg _) h1 hp) hC)

end HasTruncationOrder

/-- A family of operators $(x_n, D_n)$ has design order $p$ along filter $l$ with respect to mesh
parameter $h_n$ if it differentiates every $C^{p+1}$ scalar function $g : \mathbb{R} \to \mathbb{R}$
with truncation error $\mathcal{O}(|h_n|^p)$. -/
def HasDesignOrder (l : Filter ι) (N : ι → ℕ) (x : ∀ n, Fin (N n) → ℝ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ (p + 1) g → HasTruncationOrder l N x D h p g

theorem hasDesignOrder_def (l : Filter ι) (N : ι → ℕ) (x : ∀ n, Fin (N n) → ℝ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) :
    HasDesignOrder l N x D h p =
      (∀ g : ℝ → ℝ, ContDiff ℝ (p + 1) g → HasTruncationOrder l N x D h p g) := rfl

theorem hasDesignOrder_iff (l : Filter ι) (N : ι → ℕ) (x : ∀ n, Fin (N n) → ℝ)
    (D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (h : ι → ℝ) (p : ℕ) :
    HasDesignOrder l N x D h p ↔
      ∀ g : ℝ → ℝ, ContDiff ℝ (p + 1) g → HasTruncationOrder l N x D h p g := Iff.rfl

end DesignOrderDefs

/-! ### 3. Reduction to Polynomials -/

section PolynomialReduction

private lemma exists_bound_abs_continuousOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ M ≥ 0, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  refine ⟨supNormOn (Set.Icc a b) f, supNormOn_nonneg _ _, fun x hx ↦ ?_⟩
  exact abs_le_supNormOn_of_continuousOn hf hx

private lemma exists_bound_iteratedDeriv_Icc {a b : ℝ} {p : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (p + 1) g) :
    ∃ B : ℕ → ℝ, (∀ j ≤ p + 1, 0 ≤ B j) ∧
      ∀ j ≤ p + 1, ∀ y ∈ Set.Icc a b, |iteratedDeriv j g y| ≤ B j := by
  have hbound : ∀ j : ℕ, ∃ M ≥ 0, j ≤ p + 1 → ∀ y ∈ Set.Icc a b, |iteratedDeriv j g y| ≤ M := by
    intro j
    by_cases hj : j ≤ p + 1
    · have hcont : Continuous (iteratedDeriv j g) :=
        hg.continuous_iteratedDeriv j (by exact_mod_cast hj)
      obtain ⟨M, hM0, hM⟩ := exists_bound_abs_continuousOn_Icc (a := a) (b := b) hcont.continuousOn
      exact ⟨M, hM0, fun _ ↦ hM⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose B hB0 hB using hbound
  exact ⟨B, fun j _ ↦ hB0 j, fun j hj ↦ hB j hj⟩

private lemma taylorPolyAt_expand_monomial (g : ℝ → ℝ) (p : ℕ) (xBar : ℝ) :
    Real.taylorPolyAt g p xBar =
      ∑ j ∈ Finset.range (p + 1), ∑ m ∈ Finset.range (j + 1),
        (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) •
          (fun t : ℝ ↦ t ^ m) := by
  ext t
  rw [Real.taylorPolyAt_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (t - xBar) ^ j =
      ∑ m ∈ Finset.range (j + 1), t ^ m * (-xBar) ^ (j - m) * (j.choose m : ℝ) := by
    rw [sub_eq_add_neg, add_pow]
  rw [hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma deriv_taylorPolyAt_expand_monomial (g : ℝ → ℝ) (p : ℕ) (xBar x : ℝ) :
    deriv (Real.taylorPolyAt g p xBar) x =
      ∑ j ∈ Finset.range (p + 1), ∑ m ∈ Finset.range (j + 1),
        (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) *
          deriv (fun t : ℝ ↦ t ^ m) x := by
  rw [taylorPolyAt_expand_monomial g p xBar]
  have hdiff_inner : ∀ j ∈ Finset.range (p + 1),
      DifferentiableAt ℝ
        (∑ m ∈ Finset.range (j + 1),
          (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) •
            (fun t : ℝ ↦ t ^ m)) x := fun j _ ↦ by
    have hfun : (∑ m ∈ Finset.range (j + 1),
        (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) •
          (fun t : ℝ ↦ t ^ m)) =
        fun t ↦ ∑ m ∈ Finset.range (j + 1),
          (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) * t ^ m := by
      ext t; simp [Finset.sum_apply]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun m _ ↦
      ((differentiableAt_id.pow m).const_mul _)
  have hsum_outer : (∑ j ∈ Finset.range (p + 1), ∑ m ∈ Finset.range (j + 1),
        (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) •
          (fun t : ℝ ↦ t ^ m)) =
      fun t ↦ ∑ j ∈ Finset.range (p + 1),
        (∑ m ∈ Finset.range (j + 1),
          (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) •
            (fun s : ℝ ↦ s ^ m)) t := by
    ext t; simp [Finset.sum_apply]
  rw [hsum_outer, deriv_fun_sum hdiff_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : (∑ m ∈ Finset.range (j + 1),
      (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) •
        (fun s : ℝ ↦ s ^ m)) =
      fun t ↦ ∑ m ∈ Finset.range (j + 1),
        (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) * t ^ m := by
    ext t; simp [Finset.sum_apply]
  rw [hinner, deriv_fun_sum fun m _ ↦ (differentiableAt_id.pow m).const_mul _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact deriv_const_mul _ (differentiableAt_id.pow m)

private lemma mulVec_nodalEval_taylorPolyAt {N : ℕ} (x : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (g : ℝ → ℝ) (p : ℕ) (xBar : ℝ) (i : Fin N) :
    (D *ᵥ nodalEval x (Real.taylorPolyAt g p xBar)) i =
      ∑ j ∈ Finset.range (p + 1), ∑ m ∈ Finset.range (j + 1),
        (iteratedDeriv j g xBar / (j ! : ℝ) * (j.choose m : ℝ) * (-xBar) ^ (j - m)) *
          (D *ᵥ nodalEval x (fun t : ℝ ↦ t ^ m)) i := by
  rw [taylorPolyAt_expand_monomial g p xBar]
  simp only [Matrix.mulVec, dotProduct, nodalEval_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma differentiableAt_taylorPolyAt (g : ℝ → ℝ) (p : ℕ) (xBar x : ℝ) :
    DifferentiableAt ℝ (Real.taylorPolyAt g p xBar) x := by
  cases p with
  | zero =>
    have h0 : Real.taylorPolyAt g 0 xBar = fun _ ↦ g xBar :=
      funext fun t ↦ Real.taylorPolyAt_zero g xBar t
    rw [h0]
    exact differentiableAt_const _
  | succ m =>
    exact (Real.hasDerivAt_taylorPolyAt_succ g m xBar x).differentiableAt

/-- Uniform truncation error bound driven solely by monomial truncation bounds and norm-boundedness:
if $(x_n, D_n)$ is norm-bounded on closed grids inside $[a, b]$ with element lengths $\le h_n$ and
differentiates every monomial $t^m$ ($0 \le m \le p$) to order $\mathcal{O}(|h_n|^p)$, then there
is a single constant $C \ge 0$ (independent of $n$, the node $i$, and the function $g$) such that
eventually every function $g$ with derivatives up to order $p + 1$ bounded by $B_j$ on
$[x_{L,n}, x_{R,n}]$ satisfies $|(D_n \mathbf{g})_i - g'(x_{n,i})| \le C |h_n|^p$. -/
theorem uniform_truncation_bound_of_monomial {ι : Type*} {l : Filter ι} {p : ℕ} {a b : ℝ}
    {N : ι → ℕ} {xL xR h : ι → ℝ} {x : ∀ n, Fin (N n) → ℝ}
    {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h)
    (hmon : ∀ m ≤ p, HasTruncationOrder l N x D h p (fun t ↦ t ^ m))
    (B : ℕ → ℝ) (hB : ∀ j ≤ p + 1, 0 ≤ B j) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ g : ℝ → ℝ,
      (∀ y ∈ Set.Icc (xL n) (xR n), ContDiffAt ℝ (p + 1) g y) →
      (∀ j ≤ p, |iteratedDeriv j g (xL n)| ≤ B j) →
      (∀ y ∈ Set.Icc (xL n) (xR n), |iteratedDeriv (p + 1) g y| ≤ B (p + 1)) →
      ∀ i : Fin (N n),
        |(D n *ᵥ nodalEval (x n) g) i - deriv g (x n i)| ≤ C * |h n| ^ p := by
  rcases hNB with ⟨C_D, hCD0, hCD_ev⟩
  have hmon_ex : ∀ m : ℕ, ∃ Cm ≥ 0, m ≤ p → ∀ᶠ n in l, ∀ i : Fin (N n),
      |(D n *ᵥ nodalEval (x n) (fun t ↦ t ^ m)) i - deriv (fun t ↦ t ^ m) (x n i)| ≤
        Cm * |h n| ^ p := by
    intro m
    by_cases hm : m ≤ p
    · obtain ⟨Cm, hCm0, hCm⟩ := hmon m hm
      exact ⟨Cm, hCm0, fun _ ↦ hCm⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hm⟩
  choose Cm hCm0 hCm_ev using hmon_ex
  have hmon_all : ∀ᶠ n in l, ∀ m ∈ Finset.range (p + 1), ∀ i : Fin (N n),
      |(D n *ᵥ nodalEval (x n) (fun t ↦ t ^ m)) i - deriv (fun t ↦ t ^ m) (x n i)| ≤
        Cm m * |h n| ^ p := by
    rw [Filter.eventually_all_finset]
    intro m hm
    exact hCm_ev m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  let R : ℝ := max |a| |b|
  have hR0 : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  let C_poly : ℝ :=
    ∑ j ∈ Finset.range (p + 1), ∑ m ∈ Finset.range (j + 1),
      (B j / (j ! : ℝ) * (j.choose m : ℝ) * R ^ (j - m)) * Cm m
  let C_rem : ℝ := C_D * (B (p + 1) / ((p + 1)! : ℝ)) + B (p + 1) / (p ! : ℝ)
  have hC_poly0 : 0 ≤ C_poly := by
    refine Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun m _ ↦ ?_
    have hBj : 0 ≤ B j := hB j (Nat.le_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hBj (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (pow_nonneg hR0 _)) (hCm0 m)
  have hC_rem0 : 0 ≤ C_rem :=
    add_nonneg (mul_nonneg hCD0 (div_nonneg (hB (p + 1) le_rfl) (Nat.cast_nonneg _)))
      (div_nonneg (hB (p + 1) le_rfl) (Nat.cast_nonneg _))
  refine ⟨C_poly + C_rem, add_nonneg hC_poly0 hC_rem0,
    ((hgeom.and hCD_ev).and hmon_all).mono fun n ⟨⟨⟨hG, hxL, hxR, hlen⟩, hhpos, hDbound⟩, hmon_n⟩
      g hg_cd hg_pt hg_rem i ↦ ?_⟩
  have hxL_mem : xL n ∈ Set.Icc (xL n) (xR n) := ⟨le_rfl, hG.lt_endpoints.le⟩
  have hxi_mem : x n i ∈ Set.Icc (xL n) (xR n) := hG.mem_Icc i
  have habs_xL : |xL n| ≤ R := by
    rw [abs_le]
    have ha : -R ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ R := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨ha.trans hxL.1, hxL.2.trans hb⟩
  have hlen0 : 0 ≤ xR n - xL n := sub_nonneg.mpr hG.lt_endpoints.le
  have hh_abs : |h n| = h n := abs_of_pos hhpos
  let π : ℝ → ℝ := Real.taylorPolyAt g p (xL n)
  let r : ℝ → ℝ := g - π
  have hdiff_g : DifferentiableAt ℝ g (x n i) :=
    ((hg_cd (x n i) hxi_mem).of_le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))).differentiableAt one_ne_zero
  have hdiff_π : DifferentiableAt ℝ π (x n i) := differentiableAt_taylorPolyAt g p (xL n) (x n i)
  have hderiv_r : deriv r (x n i) = deriv g (x n i) - deriv π (x n i) :=
    deriv_sub hdiff_g hdiff_π
  have hsplit : (D n *ᵥ nodalEval (x n) g) i - deriv g (x n i) =
      ((D n *ᵥ nodalEval (x n) π) i - deriv π (x n i)) +
        ((D n *ᵥ nodalEval (x n) r) i - deriv r (x n i)) := by
    have hmul : (D n *ᵥ nodalEval (x n) g) i =
        (D n *ᵥ nodalEval (x n) π) i + (D n *ᵥ nodalEval (x n) r) i := by
      have hg_eq : g = π + r := by ext t; simp [r]
      rw [hg_eq, nodalEval_add, Matrix.mulVec_add, Pi.add_apply]
    linarith
  have hπ_bound : |(D n *ᵥ nodalEval (x n) π) i - deriv π (x n i)| ≤ C_poly * |h n| ^ p := by
    rw [mulVec_nodalEval_taylorPolyAt, deriv_taylorPolyAt_expand_monomial,
      ← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ Finset.range (p + 1),
          ((∑ m ∈ Finset.range (j + 1),
              (iteratedDeriv j g (xL n) / (j ! : ℝ) * (j.choose m : ℝ) * (-xL n) ^ (j - m)) *
                (D n *ᵥ nodalEval (x n) (fun t : ℝ ↦ t ^ m)) i) -
            ∑ m ∈ Finset.range (j + 1),
              (iteratedDeriv j g (xL n) / (j ! : ℝ) * (j.choose m : ℝ) * (-xL n) ^ (j - m)) *
                deriv (fun t : ℝ ↦ t ^ m) (x n i))|
        ≤ ∑ j ∈ Finset.range (p + 1),
            |∑ m ∈ Finset.range (j + 1),
              (iteratedDeriv j g (xL n) / (j ! : ℝ) * (j.choose m : ℝ) * (-xL n) ^ (j - m)) *
                ((D n *ᵥ nodalEval (x n) (fun t : ℝ ↦ t ^ m)) i -
                  deriv (fun t : ℝ ↦ t ^ m) (x n i))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            have heq : ∑ m ∈ Finset.range (j + 1),
                ((iteratedDeriv j g (xL n) / (j ! : ℝ) * (j.choose m : ℝ) * (-xL n) ^ (j - m)) *
                    (D n *ᵥ nodalEval (x n) (fun t : ℝ ↦ t ^ m)) i -
                  (iteratedDeriv j g (xL n) / (j ! : ℝ) * (j.choose m : ℝ) * (-xL n) ^ (j - m)) *
                    deriv (fun t : ℝ ↦ t ^ m) (x n i)) =
                ∑ m ∈ Finset.range (j + 1),
                  (iteratedDeriv j g (xL n) / (j ! : ℝ) * (j.choose m : ℝ) * (-xL n) ^ (j - m)) *
                    ((D n *ᵥ nodalEval (x n) (fun t : ℝ ↦ t ^ m)) i -
                      deriv (fun t : ℝ ↦ t ^ m) (x n i)) :=
              Finset.sum_congr rfl fun m _ ↦ (mul_sub _ _ _).symm
            rw [heq]
      _ ≤ ∑ j ∈ Finset.range (p + 1), ∑ m ∈ Finset.range (j + 1),
            ((B j / (j ! : ℝ) * (j.choose m : ℝ) * R ^ (j - m)) * (Cm m * |h n| ^ p)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjp : j ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
            have hmp : m ∈ Finset.range (p + 1) :=
              Finset.mem_range.mpr
                (Nat.lt_succ_of_le ((Nat.le_of_lt_succ (Finset.mem_range.mp hm)).trans hjp))
            rw [abs_mul]
            refine mul_le_mul ?_ (hmon_n m hmp i) (abs_nonneg _) ?_
            · rw [abs_mul, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast, abs_pow, abs_neg]
              have h1 : |iteratedDeriv j g (xL n)| / (j ! : ℝ) ≤ B j / (j ! : ℝ) :=
                div_le_div_of_nonneg_right (hg_pt j hjp) (Nat.cast_nonneg _)
              have h2 : |xL n| ^ (j - m) ≤ R ^ (j - m) :=
                pow_le_pow_left₀ (abs_nonneg _) habs_xL (j - m)
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
                h2 (pow_nonneg (abs_nonneg _) _)
                (mul_nonneg (div_nonneg (hB j (Nat.le_succ_of_le hjp)) (Nat.cast_nonneg _))
                  (Nat.cast_nonneg _))
            · exact mul_nonneg (mul_nonneg (div_nonneg (hB j (Nat.le_succ_of_le hjp))
                (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (pow_nonneg hR0 _)
      _ = C_poly * |h n| ^ p := by
            simp only [C_poly, Finset.sum_mul, mul_assoc]
  have hr_val : ∀ j : Fin (N n), |r (x n j)| ≤ B (p + 1) * (h n) ^ (p + 1) / ((p + 1)! : ℝ) := by
    intro j
    have hrem := Real.abs_sub_taylorPolyAt_le_diam hxL_mem (hG.mem_Icc j) hg_cd hg_rem
    have hpow : (xR n - xL n) ^ (p + 1) ≤ (h n) ^ (p + 1) :=
      pow_le_pow_left₀ hlen0 hlen (p + 1)
    exact hrem.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (hB (p + 1) le_rfl)) (Nat.cast_nonneg _))
  have hr_deriv : |deriv r (x n i)| ≤ B (p + 1) * (h n) ^ p / (p ! : ℝ) := by
    rw [hderiv_r]
    have hrem := Real.abs_deriv_sub_deriv_taylorPolyAt_le_diam hxL_mem hxi_mem hg_cd hg_rem
    have hpow : (xR n - xL n) ^ p ≤ (h n) ^ p := pow_le_pow_left₀ hlen0 hlen p
    exact hrem.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (hB (p + 1) le_rfl)) (Nat.cast_nonneg _))
  have hr_M0 : 0 ≤ B (p + 1) * (h n) ^ (p + 1) / ((p + 1)! : ℝ) :=
    div_nonneg (mul_nonneg (hB (p + 1) le_rfl) (pow_nonneg hhpos.le _)) (Nat.cast_nonneg _)
  have hr_bound : |(D n *ᵥ nodalEval (x n) r) i - deriv r (x n i)| ≤ C_rem * |h n| ^ p := by
    have h1 : |(D n *ᵥ nodalEval (x n) r) i| ≤
        matrixLinftyNorm (D n) * (B (p + 1) * (h n) ^ (p + 1) / ((p + 1)! : ℝ)) :=
      abs_mulVec_le_matrixLinftyNorm (D n) hr_M0
        (fun j ↦ by simpa only [nodalEval_apply] using hr_val j) i
    have h2 : matrixLinftyNorm (D n) * (B (p + 1) * (h n) ^ (p + 1) / ((p + 1)! : ℝ)) ≤
        (C_D * (h n)⁻¹) * (B (p + 1) * (h n) ^ (p + 1) / ((p + 1)! : ℝ)) :=
      mul_le_mul_of_nonneg_right hDbound hr_M0
    have hcancel : (C_D * (h n)⁻¹) * (B (p + 1) * (h n) ^ (p + 1) / ((p + 1)! : ℝ)) =
        C_D * (B (p + 1) / ((p + 1)! : ℝ)) * (h n) ^ p := by
      rw [pow_succ']
      field_simp [hhpos.ne']
    calc
      |(D n *ᵥ nodalEval (x n) r) i - deriv r (x n i)|
        ≤ |(D n *ᵥ nodalEval (x n) r) i| + |deriv r (x n i)| := abs_sub _ _
      _ ≤ (C_D * (h n)⁻¹) * (B (p + 1) * (h n) ^ (p + 1) / ((p + 1)! : ℝ)) +
            B (p + 1) * (h n) ^ p / (p ! : ℝ) := add_le_add (h1.trans h2) hr_deriv
      _ = C_rem * |h n| ^ p := by
            rw [hcancel, hh_abs]
            simp only [C_rem]
            ring
  rw [hsplit]
  calc
    |((D n *ᵥ nodalEval (x n) π) i - deriv π (x n i)) +
        ((D n *ᵥ nodalEval (x n) r) i - deriv r (x n i))|
      ≤ |(D n *ᵥ nodalEval (x n) π) i - deriv π (x n i)| +
          |(D n *ᵥ nodalEval (x n) r) i - deriv r (x n i)| := abs_add_le _ _
    _ ≤ C_poly * |h n| ^ p + C_rem * |h n| ^ p := add_le_add hπ_bound hr_bound
    _ = (C_poly + C_rem) * |h n| ^ p := by ring

/-- Monomial reduction of design order: a norm-bounded family of operators on closed grids inside
$[a, b]$ with element lengths $\le h_n$ has design order $p$ if and only if it differentiates every
monomial $t \mapsto t^m$ ($m \le p$) with truncation error $\mathcal{O}(|h_n|^p)$. -/
theorem hasDesignOrder_iff_monomial {ι : Type*} {l : Filter ι} {p : ℕ} {a b : ℝ}
    {N : ι → ℕ} {xL xR h : ι → ℝ} {x : ∀ n, Fin (N n) → ℝ}
    {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h) :
    HasDesignOrder l N x D h p ↔
      ∀ m ≤ p, HasTruncationOrder l N x D h p (fun t ↦ t ^ m) := by
  constructor
  · intro hord m _
    exact hord (fun t ↦ t ^ m) (contDiff_id.pow m)
  · intro hmon g hg
    obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedDeriv_Icc (a := a) (b := b) hg
    obtain ⟨C, hC0, hev⟩ := uniform_truncation_bound_of_monomial hgeom hNB hmon B hB0
    refine ⟨C, hC0, (hev.and hgeom).mono fun n ⟨hn, _, hxL, hxR, _⟩ i ↦ ?_⟩
    have hsub : Set.Icc (xL n) (xR n) ⊆ Set.Icc a b := Set.Icc_subset_Icc hxL.1 hxR.2
    exact hn g (fun y _ ↦ hg.contDiffAt)
      (fun j hj ↦ hB j (Nat.le_succ_of_le hj) (xL n) hxL)
      (fun y hy ↦ hB (p + 1) le_rfl y (hsub hy)) i

private lemma contDiff_polynomial_eval (q : Polynomial ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ q.eval t) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    have heq : (fun t : ℝ ↦ (p₁ + p₂).eval t) = (fun t ↦ p₁.eval t) + (fun t ↦ p₂.eval t) := by
      ext t; exact Polynomial.eval_add
    rw [heq]
    exact hp₁.add hp₂
  | monomial k a =>
    have heq : (fun t : ℝ ↦ (Polynomial.monomial k a).eval t) = fun t : ℝ ↦ a * t ^ k := by
      ext t; exact Polynomial.eval_monomial
    rw [heq]
    exact contDiff_const.mul (contDiff_id.pow k)

/-- Polynomial reduction of design order: a norm-bounded family of operators on closed grids inside
$[a, b]$ with element lengths $\le h_n$ has design order $p$ if and only if it differentiates every
polynomial of degree at most $p$ with truncation error $\mathcal{O}(|h_n|^p)$. -/
theorem hasDesignOrder_iff_polynomial {ι : Type*} {l : Filter ι} {p : ℕ} {a b : ℝ}
    {N : ι → ℕ} {xL xR h : ι → ℝ} {x : ∀ n, Fin (N n) → ℝ}
    {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h) :
    HasDesignOrder l N x D h p ↔
      ∀ q : Polynomial ℝ, q.natDegree ≤ p →
        HasTruncationOrder l N x D h p (fun t ↦ q.eval t) := by
  constructor
  · intro hord q _
    exact hord (fun t ↦ q.eval t) (contDiff_polynomial_eval q (p + 1))
  · intro hpoly
    rw [hasDesignOrder_iff_monomial hgeom hNB]
    intro m hm
    have hdeg : (Polynomial.X ^ m : Polynomial ℝ).natDegree ≤ p := by
      simpa using hm
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using hpoly (Polynomial.X ^ m) hdeg

/-- Downward monotonicity of design order for norm-bounded operator families on $[a, b]$ when
eventually $|h_n| \le 1$: design order $p$ implies design order $p'$ for all $p' \le p$. -/
theorem HasDesignOrder.of_le {ι : Type*} {l : Filter ι} {p p' : ℕ} {a b : ℝ}
    {N : ι → ℕ} {xL xR h : ι → ℝ} {x : ∀ n, Fin (N n) → ℝ}
    {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h)
    (hh1 : ∀ᶠ n in l, |h n| ≤ 1)
    (hp : p' ≤ p) (hord : HasDesignOrder l N x D h p) :
    HasDesignOrder l N x D h p' := by
  rw [hasDesignOrder_iff_monomial hgeom hNB] at hord ⊢
  intro m hm
  exact (hord m (hm.trans hp)).of_le hp hh1

end PolynomialReduction

/-! ### 4. Wronskian Design-Order Criterion and Classical Function Spaces -/

section WronskianDesignOrder

/-- Part (i) of the Wronskian design-order criterion: if $\mathcal{F}_n = \mathrm{span}\{v_{n,0},
\dots, v_{n,k}\}$ consists of $C^{k+1}$ functions with uniformly bounded $(k + 1)$-th derivatives
and uniformly bounded inverse Wronskian matrix $\|W_n(\bar{x}_n)^{-1}\|_\infty \le C_W$ on elements
$[x_{L,n}, x_{R,n}] \subseteq [a, b]$ of length $\le h_n$, then every polynomial $q$ of degree at
most $k$ is simultaneously approximated to $\mathcal{O}(h_n^{k+1})$ in value and
$\mathcal{O}(h_n^k)$ in derivative by elements $f_n \in \mathcal{F}_n$. -/
theorem exists_approx_polynomial_of_wronskian {ι : Type*} {l : Filter ι} {k : ℕ}
    {a b : ℝ} {xL xR xBar h : ι → ℝ} {v : ι → Fin (k + 1) → ℝ → ℝ}
    {C_W M : ℝ} (hCW0 : 0 ≤ C_W) (hM0 : 0 ≤ M)
    (hgeom : ∀ᶠ n in l, xBar n ∈ Set.Icc (xL n) (xR n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hv : ∀ᶠ n in l, ∀ j, ∀ y ∈ Set.Icc (xL n) (xR n), ContDiffAt ℝ (k + 1) (v n j) y)
    (hM : ∀ᶠ n in l, ∀ j, ∀ y ∈ Set.Icc (xL n) (xR n),
      |iteratedDeriv (k + 1) (v n j) y| ≤ M)
    (hW : ∀ᶠ n in l, Real.smoothWronskian (v n) (xBar n) ≠ 0 ∧
      matrixLinftyNorm (Real.smoothWronskianMatrix (v n) (xBar n))⁻¹ ≤ C_W)
    (q : Polynomial ℝ) (hq : q.natDegree ≤ k) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∀ᶠ n in l, ∃ f ∈ Submodule.span ℝ (Set.range (v n)),
      ∀ y ∈ Set.Icc (xL n) (xR n),
        |q.eval y - f y| ≤ C₀ * (h n) ^ (k + 1) ∧
        |deriv (fun t ↦ q.eval t) y - deriv f y| ≤ C₁ * (h n) ^ k := by
  have hq_cd : ContDiff ℝ (k + 1) (fun t : ℝ ↦ q.eval t) := contDiff_polynomial_eval q (k + 1)
  obtain ⟨Bq, hBq0, hBq⟩ := exists_bound_iteratedDeriv_Icc (a := a) (b := b) hq_cd
  let Q_q : ℝ := ∑ j : Fin (k + 1), Bq (j : ℕ)
  have hQq0 : 0 ≤ Q_q :=
    Finset.sum_nonneg fun j _ ↦ hBq0 (j : ℕ) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt j.isLt))
  have hQq : ∀ j : Fin (k + 1), ∀ y ∈ Set.Icc a b,
      |iteratedDeriv (j : ℕ) (fun t ↦ q.eval t) y| ≤ Q_q := fun j y hy ↦ by
    have hj : (j : ℕ) ≤ k + 1 := Nat.le_of_lt_succ (Nat.lt_succ_of_lt j.isLt)
    exact (hBq (j : ℕ) hj y hy).trans
      (Finset.single_le_sum (f := fun m : Fin (k + 1) ↦ Bq (m : ℕ))
        (fun m _ ↦ hBq0 (m : ℕ) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt m.isLt)))
        (Finset.mem_univ j))
  let C₀ : ℝ := (k + 1 : ℝ) * C_W * Q_q * M / ((k + 1)! : ℝ)
  let C₁ : ℝ := (k + 1 : ℝ) * C_W * Q_q * M / (k ! : ℝ)
  have hC₀0 : 0 ≤ C₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCW0) hQq0) hM0)
      (Nat.cast_nonneg _)
  have hC₁0 : 0 ≤ C₁ :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCW0) hQq0) hM0)
      (Nat.cast_nonneg _)
  refine ⟨C₀, hC₀0, C₁, hC₁0,
    (((hgeom.and hv).and hM).and hW).mono fun n ⟨⟨⟨⟨hxBar, hxL, hxR, hlen⟩, hv_n⟩, hM_n⟩,
      hWne, hWnorm⟩ ↦ ?_⟩
  have hxBar_ab : xBar n ∈ Set.Icc a b := Set.Icc_subset_Icc hxL.1 hxR.2 hxBar
  have hlen0 : 0 ≤ xR n - xL n := sub_nonneg.mpr (hxBar.1.trans hxBar.2)
  have hrows : ∀ j : Fin (k + 1),
      ∑ m : Fin (k + 1), |(Real.smoothWronskianMatrix (v n) (xBar n))⁻¹ j m| ≤ C_W :=
    (matrixLinftyNorm_le_iff hCW0).mp hWnorm
  obtain ⟨f, hf_span, _, hf_est⟩ := Real.exists_mem_span_sub_polynomial_le
    hxBar hv_n hM_n hWne hrows hq (fun j ↦ hQq j (xBar n) hxBar_ab)
  refine ⟨f, hf_span, fun y hy ↦ ?_⟩
  have hpow1 : (xR n - xL n) ^ (k + 1) ≤ (h n) ^ (k + 1) :=
    pow_le_pow_left₀ hlen0 hlen (k + 1)
  have hpow0 : (xR n - xL n) ^ k ≤ (h n) ^ k :=
    pow_le_pow_left₀ hlen0 hlen k
  exact ⟨(hf_est y hy).1.trans (mul_le_mul_of_nonneg_left hpow1 hC₀0),
    (hf_est y hy).2.trans (mul_le_mul_of_nonneg_left hpow0 hC₁0)⟩

/-- Part (ii) of the Wronskian design-order criterion: every norm-bounded family of
$\mathcal{F}_n$-exact FSBP operators whose $(k + 1)$-dimensional function spaces satisfy the
uniform Wronskian invertibility and $(k + 1)$-th derivative bounds has design order $k$. -/
theorem hasDesignOrder_of_wronskian {ι : Type*} {l : Filter ι} {k : ℕ}
    {a b : ℝ} {N : ι → ℕ} {xL xR xBar h : ι → ℝ}
    {x pW : ∀ n, Fin (N n) → ℝ} {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {v : ι → Fin (k + 1) → ℝ → ℝ}
    {C_W M : ℝ} (hCW0 : 0 ≤ C_W) (hM0 : 0 ≤ M)
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧ xBar n ∈ Set.Icc (xL n) (xR n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hFSBP : ∀ᶠ n in l, IsFSBPOperator (Submodule.span ℝ (Set.range (v n))) (x n) (pW n) (D n))
    (hNB : IsNormBoundedFamily l N D h)
    (hv : ∀ᶠ n in l, ∀ j, ∀ y ∈ Set.Icc (xL n) (xR n), ContDiffAt ℝ (k + 1) (v n j) y)
    (hM : ∀ᶠ n in l, ∀ j, ∀ y ∈ Set.Icc (xL n) (xR n),
      |iteratedDeriv (k + 1) (v n j) y| ≤ M)
    (hW : ∀ᶠ n in l, Real.smoothWronskian (v n) (xBar n) ≠ 0 ∧
      matrixLinftyNorm (Real.smoothWronskianMatrix (v n) (xBar n))⁻¹ ≤ C_W) :
    HasDesignOrder l N x D h k := by
  have hgeom' : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n :=
    hgeom.mono fun _ ⟨hG, _, hxL, hxR, hlen⟩ ↦ ⟨hG, hxL, hxR, hlen⟩
  rw [hasDesignOrder_iff_polynomial hgeom' hNB]
  intro q hq
  obtain ⟨C₀, hC₀0, C₁, hC₁0, happrox⟩ := exists_approx_polynomial_of_wronskian hCW0 hM0
    (hgeom.mono fun _ ⟨_, hxBar, hxL, hxR, hlen⟩ ↦ ⟨hxBar, hxL, hxR, hlen⟩) hv hM hW q hq
  rcases hNB with ⟨C_D, hCD0, hCD_ev⟩
  refine ⟨C_D * C₀ + C₁, add_nonneg (mul_nonneg hCD0 hC₀0) hC₁0,
    (((hgeom'.and hFSBP).and hCD_ev).and happrox).mono fun n
      ⟨⟨⟨⟨hG, _, _, _⟩, hF⟩, hhpos, hDbound⟩, f, hf_span, hf_est⟩ i ↦ ?_⟩
  have hM0_nn : 0 ≤ C₀ * (h n) ^ (k + 1) := mul_nonneg hC₀0 (pow_nonneg hhpos.le _)
  have htrunc := abs_mulVec_sub_deriv_le hF hf_span hM0_nn
    (fun j ↦ (hf_est (x n j) (hG.mem_Icc j)).1) i (hf_est (x n i) (hG.mem_Icc i)).2
  have hstep : matrixLinftyNorm (D n) * (C₀ * (h n) ^ (k + 1)) ≤
      (C_D * (h n)⁻¹) * (C₀ * (h n) ^ (k + 1)) :=
    mul_le_mul_of_nonneg_right hDbound hM0_nn
  have hcancel : (C_D * (h n)⁻¹) * (C₀ * (h n) ^ (k + 1)) + C₁ * (h n) ^ k =
      (C_D * C₀ + C₁) * |h n| ^ k := by
    rw [abs_of_pos hhpos, pow_succ']
    field_simp [hhpos.ne']
  exact (htrunc.trans (add_le_add_left hstep _)).trans_eq hcancel

private lemma continuous_matrix_det {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Continuous (fun t ↦ A t i j)) :
    Continuous (fun t ↦ (A t).det) := by
  have hdet : (fun t ↦ (A t).det) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A t (σ i) i := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  fun_prop

private lemma continuousOn_sum_real {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ k ∈ s, ContinuousOn (f k) S) :
    ContinuousOn (fun t ↦ ∑ k ∈ s, f k t) S := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (continuousOn_const (c := (0 : ℝ)))
  | insert k s hk ih =>
    have heq : (fun t ↦ ∑ j ∈ insert k s, f j t) = fun t ↦ f k t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hk
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Uniform inverse-Wronskian bound for a fixed smooth basis: if $v : \mathrm{Fin}(k + 1) \to
\mathbb{R} \to \mathbb{R}$ consists of $C^{k+1}$ functions whose Wronskian is nonvanishing on
$[a, b]$, then $\|W(\bar{x})^{-1}\|_\infty$ is uniformly bounded for $\bar{x} \in [a, b]$. -/
theorem exists_uniform_wronskian_inv_bound {k : ℕ} {a b : ℝ} {v : Fin (k + 1) → ℝ → ℝ}
    (hv : ∀ j, ContDiff ℝ (k + 1) (v j))
    (hW : ∀ xBar ∈ Set.Icc a b, Real.smoothWronskian v xBar ≠ 0) :
    ∃ C_W ≥ 0, ∀ xBar ∈ Set.Icc a b,
      matrixLinftyNorm (Real.smoothWronskianMatrix v xBar)⁻¹ ≤ C_W := by
  have hW_entry : ∀ i j : Fin (k + 1),
      Continuous (fun t ↦ Real.smoothWronskianMatrix v t i j) := fun i j ↦ by
    have hi : (i : ℕ) ≤ k + 1 := Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.isLt)
    simpa only [Real.smoothWronskianMatrix_apply] using
      (hv j).continuous_iteratedDeriv (i : ℕ) (by exact_mod_cast hi)
  have hdet_cont : Continuous (fun t ↦ Real.smoothWronskian v t) := by
    simpa only [Real.smoothWronskian_def] using continuous_matrix_det hW_entry
  have hadj_cont : ∀ i j : Fin (k + 1),
      Continuous (fun t ↦ (Real.smoothWronskianMatrix v t).adjugate i j) := fun i j ↦ by
    have heq : (fun t ↦ (Real.smoothWronskianMatrix v t).adjugate i j) =
        fun t ↦ ((Real.smoothWronskianMatrix v t).updateRow j (Pi.single i 1)).det := by
      ext t
      exact Matrix.adjugate_apply _ i j
    rw [heq]
    refine continuous_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr
      simp only [Matrix.updateRow_self]
      exact continuous_const
    · simp only [Matrix.updateRow_ne hr]
      exact hW_entry r c
  have hinv_cont : ∀ i j : Fin (k + 1),
      ContinuousOn (fun t ↦ (Real.smoothWronskianMatrix v t)⁻¹ i j) (Set.Icc a b) := fun i j ↦ by
    have heq : (fun t ↦ (Real.smoothWronskianMatrix v t)⁻¹ i j) =
        fun t ↦ (Real.smoothWronskian v t)⁻¹ * (Real.smoothWronskianMatrix v t).adjugate i j := by
      ext t
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        ← Real.smoothWronskian_def]
    rw [heq]
    exact (hdet_cont.continuousOn.inv₀ hW).mul (hadj_cont i j).continuousOn
  have hrow_bdd : ∀ i : Fin (k + 1), ∃ Ci ≥ 0, ∀ xBar ∈ Set.Icc a b,
      ∑ j : Fin (k + 1), |(Real.smoothWronskianMatrix v xBar)⁻¹ i j| ≤ Ci := by
    intro i
    have hcont : ContinuousOn
        (fun t ↦ ∑ j : Fin (k + 1), |(Real.smoothWronskianMatrix v t)⁻¹ i j|) (Set.Icc a b) :=
      continuousOn_sum_real Finset.univ fun j _ ↦ (hinv_cont i j).abs
    obtain ⟨Ci, hCi0, hCi⟩ := exists_bound_abs_continuousOn_Icc hcont
    refine ⟨Ci, hCi0, fun xBar hxBar ↦ ?_⟩
    have hnn : 0 ≤ ∑ j : Fin (k + 1), |(Real.smoothWronskianMatrix v xBar)⁻¹ i j| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    simpa only [abs_of_nonneg hnn] using hCi xBar hxBar
  choose Ci hCi0 hCi using hrow_bdd
  refine ⟨∑ i : Fin (k + 1), Ci i, Finset.sum_nonneg fun i _ ↦ hCi0 i, fun xBar hxBar ↦ ?_⟩
  rw [matrixLinftyNorm_le_iff (Finset.sum_nonneg fun i _ ↦ hCi0 i)]
  intro i
  exact (hCi i xBar hxBar).trans
    (Finset.single_le_sum (fun m _ ↦ hCi0 m) (Finset.mem_univ i))

/-- Design-order criterion for a fixed global smooth basis $v : \mathrm{Fin}(k + 1) \to \mathbb{R}
\to \mathbb{R}$ with nonvanishing Wronskian on $[a, b]$. -/
theorem hasDesignOrder_of_fixed_basis {ι : Type*} {l : Filter ι} {k : ℕ}
    {a b : ℝ} {N : ι → ℕ} {xL xR h : ι → ℝ}
    {x pW : ∀ n, Fin (N n) → ℝ} {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {v : Fin (k + 1) → ℝ → ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hFSBP : ∀ᶠ n in l, IsFSBPOperator (Submodule.span ℝ (Set.range v)) (x n) (pW n) (D n))
    (hNB : IsNormBoundedFamily l N D h)
    (hv : ∀ j, ContDiff ℝ (k + 1) (v j))
    (hW : ∀ xBar ∈ Set.Icc a b, Real.smoothWronskian v xBar ≠ 0) :
    HasDesignOrder l N x D h k := by
  obtain ⟨C_W, hCW0, hCW⟩ := exists_uniform_wronskian_inv_bound hv hW
  have hM_ex : ∀ j : Fin (k + 1), ∃ Mj ≥ 0, ∀ y ∈ Set.Icc a b,
      |iteratedDeriv (k + 1) (v j) y| ≤ Mj := fun j ↦
    exists_bound_abs_continuousOn_Icc ((hv j).continuous_iteratedDeriv (k + 1) le_rfl).continuousOn
  choose Mj hMj0 hMj using hM_ex
  let M : ℝ := ∑ j : Fin (k + 1), Mj j
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hMj0 j
  refine hasDesignOrder_of_wronskian (a := a) (b := b) (xL := xL) (xR := xR) (xBar := xL)
    (v := fun _ ↦ v) hCW0 hM0 ?_ hFSBP hNB ?_ ?_ ?_
  · exact hgeom.mono fun n ⟨hG, hxL, hxR, hlen⟩ ↦
      ⟨hG, ⟨le_rfl, hG.lt_endpoints.le⟩, hxL, hxR, hlen⟩
  · exact Eventually.of_forall fun _ j y _ ↦ (hv j).contDiffAt
  · exact hgeom.mono fun n ⟨_, hxL, hxR, _⟩ j y hy ↦
      (hMj j y (Set.Icc_subset_Icc hxL.1 hxR.2 hy)).trans
        (Finset.single_le_sum (fun m _ ↦ hMj0 m) (Finset.mem_univ j))
  · exact hgeom.mono fun n ⟨_, hxL, _, _⟩ ↦ ⟨hW (xL n) hxL, hCW (xL n) hxL⟩

/-- Polynomial space design order: every norm-bounded family of $\mathcal{P}_d$-exact FSBP
operators on closed grids in $[a, b]$ has design order $d$. -/
theorem hasDesignOrder_of_monomialBasis {ι : Type*} {l : Filter ι} {d : ℕ}
    {a b : ℝ} {N : ι → ℕ} {xL xR h : ι → ℝ}
    {x pW : ∀ n, Fin (N n) → ℝ} {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hFSBP : ∀ᶠ n in l,
      IsFSBPOperator (Submodule.span ℝ (Set.range (Real.monomialBasis d))) (x n) (pW n) (D n))
    (hNB : IsNormBoundedFamily l N D h) :
    HasDesignOrder l N x D h d :=
  hasDesignOrder_of_fixed_basis hgeom hFSBP hNB
    (fun j ↦ contDiff_id.pow (j : ℕ))
    (fun xBar _ ↦ (Real.smoothWronskian_monomialBasis_pos d xBar).ne')

/-- Exponential-polynomial space design order: for $\alpha \neq 0$, every norm-bounded family of
$\mathcal{E}_d$-exact FSBP operators on closed grids in $[a, b]$ has design order $d$. -/
theorem hasDesignOrder_of_expPolyBasis {ι : Type*} {l : Filter ι} {d : ℕ} {α : ℝ}
    (hα : α ≠ 0) {a b : ℝ} {N : ι → ℕ} {xL xR h : ι → ℝ}
    {x pW : ∀ n, Fin (N n) → ℝ} {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hFSBP : ∀ᶠ n in l,
      IsFSBPOperator (Submodule.span ℝ (Set.range (Real.expPolyBasis d α))) (x n) (pW n) (D n))
    (hNB : IsNormBoundedFamily l N D h) :
    HasDesignOrder l N x D h d := by
  refine hasDesignOrder_of_fixed_basis hgeom hFSBP hNB ?_
    (fun xBar _ ↦ Real.smoothWronskian_expPolyBasis_ne_zero d hα xBar)
  intro j
  by_cases hj : j.val < d
  · have heq : Real.expPolyBasis d α j = fun t ↦ t ^ (j : ℕ) := by
      ext t; simp [hj]
    rw [heq]
    exact contDiff_id.pow (j : ℕ)
  · have heq : Real.expPolyBasis d α j = fun t ↦ Real.exp (α * t) := by
      ext t; simp [hj]
    rw [heq]
    exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma smoothWronskianMatrix_trigBasis_eq_zero (α xBar : ℝ) :
    Real.smoothWronskianMatrix (Real.trigBasis α xBar) xBar =
      Real.smoothWronskianMatrix (Real.trigBasis α 0) 0 := by
  ext i j
  simp only [Real.smoothWronskianMatrix_apply]
  have hshift : Real.trigBasis α xBar j = fun t ↦ Real.trigBasis α 0 j (t - xBar) := by
    ext t
    fin_cases j <;> simp
  rw [hshift, iteratedDeriv_comp_sub_const]
  simp

private lemma iteratedDeriv_three_trigBasis_le (α xBar : ℝ) (j : Fin 3) (y : ℝ) :
    |iteratedDeriv 3 (Real.trigBasis α xBar j) y| ≤ |α| ^ 3 := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s ↦ α * (s - xBar)) α t := fun t ↦ by
    simpa using ((hasDerivAt_id t).sub_const xBar).const_mul α
  have hdsin : deriv (fun s ↦ Real.sin (α * (s - xBar))) =
      fun s ↦ α * Real.cos (α * (s - xBar)) := by
    ext t; rw [(hlin t).sin.deriv, mul_comm]
  have hdcos : deriv (fun s ↦ Real.cos (α * (s - xBar))) =
      fun s ↦ -α * Real.sin (α * (s - xBar)) := by
    ext t; rw [(hlin t).cos.deriv]; ring
  fin_cases j
  · change |iteratedDeriv 3 (Real.trigBasis α xBar 0) y| ≤ |α| ^ 3
    have h0 : Real.trigBasis α xBar 0 = fun _ ↦ (1 : ℝ) := by ext t; simp
    rw [h0, iteratedDeriv_const]
    simp [pow_nonneg (abs_nonneg α)]
  · change |iteratedDeriv 3 (Real.trigBasis α xBar 1) y| ≤ |α| ^ 3
    have h1 : Real.trigBasis α xBar 1 = fun s ↦ Real.cos (α * (s - xBar)) := by ext t; simp
    have hd2 : deriv (fun s ↦ -α * Real.sin (α * (s - xBar))) =
        fun s ↦ -(α ^ 2) * Real.cos (α * (s - xBar)) := by
      ext t
      rw [deriv_const_mul (-α) (hlin t).sin.differentiableAt, hdsin]
      ring
    have hd3 : deriv (fun s ↦ -(α ^ 2) * Real.cos (α * (s - xBar))) y =
        α ^ 3 * Real.sin (α * (y - xBar)) := by
      rw [deriv_const_mul (-(α ^ 2)) (hlin y).cos.differentiableAt, hdcos]
      ring
    rw [h1, iteratedDeriv_succ', hdcos, iteratedDeriv_succ', hd2, iteratedDeriv_one, hd3,
      abs_mul, abs_pow]
    calc
      |α| ^ 3 * |Real.sin (α * (y - xBar))| ≤ |α| ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg (abs_nonneg α) 3)
      _ = |α| ^ 3 := mul_one _
  · change |iteratedDeriv 3 (Real.trigBasis α xBar 2) y| ≤ |α| ^ 3
    have h2 : Real.trigBasis α xBar 2 = fun s ↦ Real.sin (α * (s - xBar)) := by ext t; simp
    have hd2 : deriv (fun s ↦ α * Real.cos (α * (s - xBar))) =
        fun s ↦ -(α ^ 2) * Real.sin (α * (s - xBar)) := by
      ext t
      rw [deriv_const_mul α (hlin t).cos.differentiableAt, hdcos]
      ring
    have hd3 : deriv (fun s ↦ -(α ^ 2) * Real.sin (α * (s - xBar))) y =
        -(α ^ 3) * Real.cos (α * (y - xBar)) := by
      rw [deriv_const_mul (-(α ^ 2)) (hlin y).sin.differentiableAt, hdsin]
      ring
    rw [h2, iteratedDeriv_succ', hdsin, iteratedDeriv_succ', hd2, iteratedDeriv_one, hd3,
      abs_mul, abs_neg, abs_pow]
    calc
      |α| ^ 3 * |Real.cos (α * (y - xBar))| ≤ |α| ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg (abs_nonneg α) 3)
      _ = |α| ^ 3 := mul_one _

/-- Trigonometric space design order: for $\alpha \neq 0$, every norm-bounded family of FSBP
operators exact on $\mathrm{span}\{1, \cos(\alpha(x - \bar{x}_n)), \sin(\alpha(x - \bar{x}_n))\}$
with $\bar{x}_n \in [x_{L,n}, x_{R,n}] \subseteq [a, b]$ has design order $2$. -/
theorem hasDesignOrder_of_trigBasis {ι : Type*} {l : Filter ι} {α : ℝ} (hα : α ≠ 0)
    {a b : ℝ} {N : ι → ℕ} {xL xR xBar h : ι → ℝ}
    {x pW : ∀ n, Fin (N n) → ℝ} {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧ xBar n ∈ Set.Icc (xL n) (xR n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hFSBP : ∀ᶠ n in l,
      IsFSBPOperator (Submodule.span ℝ (Set.range (Real.trigBasis α (xBar n))))
        (x n) (pW n) (D n))
    (hNB : IsNormBoundedFamily l N D h) :
    HasDesignOrder l N x D h 2 := by
  let C_W : ℝ := matrixLinftyNorm (Real.smoothWronskianMatrix (Real.trigBasis α 0) 0)⁻¹
  refine hasDesignOrder_of_wronskian (k := 2) (a := a) (b := b) (xL := xL) (xR := xR)
    (xBar := xBar) (v := fun n ↦ Real.trigBasis α (xBar n))
    (C_W := C_W) (M := |α| ^ 3)
    (matrixLinftyNorm_nonneg _) (pow_nonneg (abs_nonneg α) 3) hgeom hFSBP hNB ?_ ?_ ?_
  · refine Eventually.of_forall fun n j y _ ↦ ?_
    fin_cases j
    · change ContDiffAt ℝ (2 + 1) (Real.trigBasis α (xBar n) 0) y
      have h0 : Real.trigBasis α (xBar n) 0 = fun _ ↦ (1 : ℝ) := by ext t; simp
      rw [h0]
      exact contDiffAt_const
    · change ContDiffAt ℝ (2 + 1) (Real.trigBasis α (xBar n) 1) y
      have h1 : Real.trigBasis α (xBar n) 1 = fun t ↦ Real.cos (α * (t - xBar n)) := by
        ext t; simp
      rw [h1]
      exact (Real.contDiff_cos.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
    · change ContDiffAt ℝ (2 + 1) (Real.trigBasis α (xBar n) 2) y
      have h2 : Real.trigBasis α (xBar n) 2 = fun t ↦ Real.sin (α * (t - xBar n)) := by
        ext t; simp
      rw [h2]
      exact (Real.contDiff_sin.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
  · exact Eventually.of_forall fun n j y _ ↦ iteratedDeriv_three_trigBasis_le α (xBar n) j y
  · refine Eventually.of_forall fun n ↦ ?_
    refine ⟨Real.smoothWronskian_trigBasis_ne_zero hα (xBar n), ?_⟩
    rw [smoothWronskianMatrix_trigBasis_eq_zero α (xBar n)]

end WronskianDesignOrder

/-! ### 5. Accuracy of the Flux-Differencing Volume Term and Varying Spaces -/

section VolumeAccuracy

/-- Algebraic sum representation of the flux-differencing volume term at node $i$ and component
$c$: $(D \mathbf{g}_i)_i = \sum_j 2 D_{ij} f^{\mathrm{vol}}(u_i, u_j)_c$ where
$g_i(\xi) = 2 f^{\mathrm{vol}}(u_i, u(\xi))_c$. -/
theorem mulVec_nodalEval_two_mul_flux_eq_sum {N m : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin N → ℝ) (u : ℝ → Fin m → ℝ)
    (i : Fin N) (c : Fin m) :
    (D *ᵥ nodalEval x (fun ξ ↦ 2 * fVol (u (x i)) (u ξ) c)) i =
      ∑ j : Fin N, 2 * D i j * fVol (u (x i)) (u (x j)) c := by
  simp only [Matrix.mulVec, dotProduct, nodalEval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma iteratedDeriv_snd_eq_iteratedFDeriv {F : ℝ × ℝ → ℝ} {p : ℕ}
    (hF : ContDiff ℝ (p + 1) F) (j : ℕ) (hj : j ≤ p + 1) (y z : ℝ) :
    iteratedDeriv j (fun ξ ↦ F (y, ξ)) z =
      iteratedFDeriv ℝ j F (y, z) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  have hcomp : (fun ξ : ℝ ↦ F (y, ξ)) =
      (fun q : ℝ × ℝ ↦ F ((y, (0 : ℝ)) + q)) ∘ ContinuousLinearMap.inr ℝ ℝ ℝ := by
    ext ξ
    simp
  have hshift : ContDiff ℝ (p + 1) (fun q : ℝ × ℝ ↦ F ((y, (0 : ℝ)) + q)) :=
    hF.comp (contDiff_const.add contDiff_id)
  rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
    (ContinuousLinearMap.inr ℝ ℝ ℝ).iteratedFDeriv_comp_right hshift z (by exact_mod_cast hj),
    iteratedFDeriv_comp_add_left j ((y, (0 : ℝ)) : ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ z)]
  simp

private lemma exists_uniform_bound_iteratedDeriv_snd {F : ℝ × ℝ → ℝ} {p : ℕ} {a b : ℝ}
    (hF : ContDiff ℝ (p + 1) F) :
    ∃ B : ℕ → ℝ, (∀ j ≤ p + 1, 0 ≤ B j) ∧
      ∀ j ≤ p + 1, ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b,
        |iteratedDeriv j (fun ξ ↦ F (y, ξ)) z| ≤ B j := by
  have hbound : ∀ j : ℕ, ∃ M ≥ 0, j ≤ p + 1 →
      ∀ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, |iteratedDeriv j (fun ξ ↦ F (y, ξ)) z| ≤ M := by
    intro j
    by_cases hj : j ≤ p + 1
    · have hcont : Continuous
          (fun q : ℝ × ℝ ↦ iteratedFDeriv ℝ j F q (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ
          (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).continuous).comp
          (hF.continuous_iteratedFDeriv (by exact_mod_cast hj))
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Set.Icc a b ×ˢ Set.Icc a b) hcont.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun _ y hy z hz ↦ ?_⟩
      rw [iteratedDeriv_snd_eq_iteratedFDeriv hF j hj y z]
      have hnorm := hM (y, z) ⟨hy, hz⟩
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose B hB0 hB using hbound
  exact ⟨B, fun j _ ↦ hB0 j, fun j hj ↦ hB j hj⟩

/-- Uniform single-element accuracy of the flux-differencing volume term: if $(x_n, D_n)$ is a
norm-bounded operator family of design order $p$ on closed grids in $[a, b]$ with element lengths
$\le h_n$, $u \in C^{p+1}$, and $f^{\mathrm{vol}}$ is a consistent, symmetric $C^{p+1}$ two-point
flux on neighborhoods of $u([a, b])$, then
$(D_n \mathbf{g}_{n,i})_i = \partial_x (f \circ u)(x_{n,i}) + \mathcal{O}(|h_n|^p)$
uniformly in all nodes $i$ and components $c$. -/
theorem volumeTerm_accuracy {ι : Type*} {l : Filter ι} {m p : ℕ} {a b : ℝ}
    {N : ι → ℕ} {xL xR h : ι → ℝ} {x : ∀ n, Fin (N n) → ℝ}
    {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → Fin m → ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h)
    (hord : HasDesignOrder l N x D h p)
    (hu : ContDiff ℝ (p + 1) u)
    (hΩ : ∀ y ∈ Set.Icc a b, Ω ∈ 𝓝 (u y))
    (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol)
    (hfVol : ContDiff ℝ (p + 1) (Function.uncurry fVol)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n), ∀ c : Fin m,
      |(D n *ᵥ nodalEval (x n) (fun ξ ↦ 2 * fVol (u (x n i)) (u ξ) c)) i -
        deriv (fun ξ ↦ f (u ξ) c) (x n i)| ≤ C * |h n| ^ p := by
  have hmon : ∀ k ≤ p, HasTruncationOrder l N x D h p (fun t ↦ t ^ k) :=
    (hasDesignOrder_iff_monomial hgeom hNB).mp hord
  have hcomp : ∀ c : Fin m, ∃ Cc ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n),
      |(D n *ᵥ nodalEval (x n) (fun ξ ↦ 2 * fVol (u (x n i)) (u ξ) c)) i -
        deriv (fun ξ ↦ f (u ξ) c) (x n i)| ≤ Cc * |h n| ^ p := by
    intro c
    let Fc : ℝ × ℝ → ℝ := fun q ↦ 2 * fVol (u q.1) (u q.2) c
    have hFc : ContDiff ℝ (p + 1) Fc := by
      have hpair : ContDiff ℝ (p + 1) (fun q : ℝ × ℝ ↦ (u q.1, u q.2)) :=
        (hu.comp contDiff_fst).prodMk (hu.comp contDiff_snd)
      have hcomp_c : ContDiff ℝ (p + 1) (fun q : ℝ × ℝ ↦ fVol (u q.1) (u q.2) c) :=
        contDiff_pi.mp (hfVol.comp hpair) c
      exact contDiff_const.mul hcomp_c
    obtain ⟨B, hB0, hB⟩ := exists_uniform_bound_iteratedDeriv_snd (a := a) (b := b) hFc
    obtain ⟨Cc, hCc0, hev⟩ := uniform_truncation_bound_of_monomial hgeom hNB hmon B hB0
    refine ⟨Cc, hCc0, (hev.and hgeom).mono fun n ⟨hn, hG, hxL, hxR, _⟩ i ↦ ?_⟩
    have hsub : Set.Icc (xL n) (xR n) ⊆ Set.Icc a b := Set.Icc_subset_Icc hxL.1 hxR.2
    have hxi_ab : x n i ∈ Set.Icc a b := hsub (hG.mem_Icc i)
    have hg_cd : ContDiff ℝ (p + 1) (fun ξ ↦ Fc (x n i, ξ)) :=
      hFc.comp (contDiff_const.prodMk contDiff_id)
    have hbound := hn (fun ξ ↦ Fc (x n i, ξ))
      (fun y _ ↦ hg_cd.contDiffAt)
      (fun j hj ↦ hB j (Nat.le_succ_of_le hj) (x n i) hxi_ab (xL n) hxL)
      (fun y hy ↦ hB (p + 1) le_rfl (x n i) hxi_ab y (hsub hy)) i
    have hdiff_u : DifferentiableAt ℝ u (x n i) :=
      (hu.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))).differentiable one_ne_zero
        (x n i)
    have hdiff_fVol : DifferentiableAt ℝ (Function.uncurry fVol) (u (x n i), u (x n i)) :=
      (hfVol.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))).differentiable one_ne_zero
        (u (x n i), u (x n i))
    have hderiv_eq : deriv (fun ξ ↦ 2 * fVol (u (x n i)) (u ξ) c) (x n i) =
        deriv (fun ξ ↦ f (u ξ) c) (x n i) :=
      deriv_two_mul_flux_right_apply_eq_deriv hdiff_u (hΩ (x n i) hxi_ab) hcons hsym hdiff_fVol c
    simpa only [Fc, hderiv_eq] using hbound
  choose Cc hCc0 hCc_ev using hcomp
  have hall : ∀ᶠ n in l, ∀ c : Fin m, ∀ i : Fin (N n),
      |(D n *ᵥ nodalEval (x n) (fun ξ ↦ 2 * fVol (u (x n i)) (u ξ) c)) i -
        deriv (fun ξ ↦ f (u ξ) c) (x n i)| ≤ Cc c * |h n| ^ p :=
    Filter.eventually_all.mpr hCc_ev
  refine ⟨∑ c : Fin m, Cc c, Finset.sum_nonneg fun c _ ↦ hCc0 c,
    hall.mono fun n hn i c ↦ ?_⟩
  exact (hn c i).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun c' _ ↦ hCc0 c') (Finset.mem_univ c))
    (pow_nonneg (abs_nonneg _) _))

/-- Sum form of `volumeTerm_accuracy`, matching the explicit flux-differencing volume sum
$\sum_j 2 D_{ij} f^{\mathrm{vol}}(u(x_i), u(x_j))_c$. -/
theorem volumeTerm_sum_accuracy {ι : Type*} {l : Filter ι} {m p : ℕ} {a b : ℝ}
    {N : ι → ℕ} {xL xR h : ι → ℝ} {x : ∀ n, Fin (N n) → ℝ}
    {D : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → Fin m → ℝ}
    (hgeom : ∀ᶠ n in l, IsClosedGrid (xL n) (xR n) (x n) ∧
      xL n ∈ Set.Icc a b ∧ xR n ∈ Set.Icc a b ∧ xR n - xL n ≤ h n)
    (hNB : IsNormBoundedFamily l N D h)
    (hord : HasDesignOrder l N x D h p)
    (hu : ContDiff ℝ (p + 1) u)
    (hΩ : ∀ y ∈ Set.Icc a b, Ω ∈ 𝓝 (u y))
    (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol)
    (hfVol : ContDiff ℝ (p + 1) (Function.uncurry fVol)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N n), ∀ c : Fin m,
      |(∑ j : Fin (N n), 2 * D n i j * fVol (u (x n i)) (u (x n j)) c) -
        deriv (fun ξ ↦ f (u ξ) c) (x n i)| ≤ C * |h n| ^ p := by
  obtain ⟨C, hC0, hev⟩ := volumeTerm_accuracy hgeom hNB hord hu hΩ hcons hsym hfVol
  refine ⟨C, hC0, hev.mono fun n hn i c ↦ ?_⟩
  rw [← mulVec_nodalEval_two_mul_flux_eq_sum]
  exact hn i c

/-- Multi-element varying-spaces accuracy corollary: on a finite nonempty collection of elements
indexed by `κ`, where element `k` carries a norm-bounded operator family of design order `p k`,
the volume terms across all elements simultaneously achieve accuracy order
$p_{\min} = \min_{k \in \kappa} p_k$. -/
theorem multiElement_volumeTerm_accuracy {ι κ : Type*} [Fintype κ] [Nonempty κ]
    {l : Filter ι} {m : ℕ} {a b : ℝ} {p : κ → ℕ}
    {N : κ → ι → ℕ} {xL xR : κ → ι → ℝ} {h : ι → ℝ}
    {x : ∀ k : κ, ∀ n, Fin (N k n) → ℝ}
    {D : ∀ k : κ, ∀ n, Matrix (Fin (N k n)) (Fin (N k n)) ℝ}
    {Ω : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fVol : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : ℝ → Fin m → ℝ}
    (hgeom : ∀ k : κ, ∀ᶠ n in l, IsClosedGrid (xL k n) (xR k n) (x k n) ∧
      xL k n ∈ Set.Icc a b ∧ xR k n ∈ Set.Icc a b ∧ xR k n - xL k n ≤ h n)
    (hNB : ∀ k : κ, IsNormBoundedFamily l (N k) (D k) h)
    (hord : ∀ k : κ, HasDesignOrder l (N k) (x k) (D k) h (p k))
    (hh1 : ∀ᶠ n in l, |h n| ≤ 1)
    (hu : ContDiff ℝ (Finset.univ.inf' Finset.univ_nonempty p + 1) u)
    (hΩ : ∀ y ∈ Set.Icc a b, Ω ∈ 𝓝 (u y))
    (hcons : IsConsistentFlux Ω f fVol)
    (hsym : IsSymmetricFlux Ω fVol)
    (hfVol : ContDiff ℝ (Finset.univ.inf' Finset.univ_nonempty p + 1) (Function.uncurry fVol)) :
    ∃ C ≥ 0, ∀ᶠ n in l, ∀ k : κ, ∀ i : Fin (N k n), ∀ c : Fin m,
      |(D k n *ᵥ nodalEval (x k n) (fun ξ ↦ 2 * fVol (u (x k n i)) (u ξ) c)) i -
        deriv (fun ξ ↦ f (u ξ) c) (x k n i)| ≤
        C * |h n| ^ (Finset.univ.inf' Finset.univ_nonempty p) := by
  let pMin : ℕ := Finset.univ.inf' Finset.univ_nonempty p
  have helem : ∀ k : κ, ∃ Ck ≥ 0, ∀ᶠ n in l, ∀ i : Fin (N k n), ∀ c : Fin m,
      |(D k n *ᵥ nodalEval (x k n) (fun ξ ↦ 2 * fVol (u (x k n i)) (u ξ) c)) i -
        deriv (fun ξ ↦ f (u ξ) c) (x k n i)| ≤ Ck * |h n| ^ pMin := by
    intro k
    have hpMin_le : pMin ≤ p k := Finset.inf'_le p (Finset.mem_univ k)
    have hord_k : HasDesignOrder l (N k) (x k) (D k) h pMin :=
      (hord k).of_le (hgeom k) (hNB k) hh1 hpMin_le
    exact volumeTerm_accuracy (hgeom k) (hNB k) hord_k hu hΩ hcons hsym hfVol
  choose Ck hCk0 hCk_ev using helem
  have hall : ∀ᶠ n in l, ∀ k : κ, ∀ i : Fin (N k n), ∀ c : Fin m,
      |(D k n *ᵥ nodalEval (x k n) (fun ξ ↦ 2 * fVol (u (x k n i)) (u ξ) c)) i -
        deriv (fun ξ ↦ f (u ξ) c) (x k n i)| ≤ Ck k * |h n| ^ pMin :=
    Filter.eventually_all.mpr hCk_ev
  refine ⟨∑ k : κ, Ck k, Finset.sum_nonneg fun k _ ↦ hCk0 k,
    hall.mono fun n hn k i c ↦ ?_⟩
  exact (hn k i c).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k' _ ↦ hCk0 k') (Finset.mem_univ k))
    (pow_nonneg (abs_nonneg _) _))

end VolumeAccuracy

/-! ### 6. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Mesh step $h_n = (n + 1)^{-1} > 0$ for the rescaled two-node trapezoidal SBP family. -/
noncomputable def scaledTrapezoidalStep (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹

theorem scaledTrapezoidalStep_def (n : ℕ) :
    scaledTrapezoidalStep n = ((n : ℝ) + 1)⁻¹ := rfl

@[simp]
theorem scaledTrapezoidalStep_pos (n : ℕ) : 0 < scaledTrapezoidalStep n := by
  rw [scaledTrapezoidalStep_def]
  positivity

/-- Rescaled two-node trapezoidal grid $[0, (n + 1)^{-1}]^T$. -/
noncomputable def scaledTrapezoidalGrid (n : ℕ) : Fin 2 → ℝ :=
  ![0, scaledTrapezoidalStep n]

theorem scaledTrapezoidalGrid_def (n : ℕ) :
    scaledTrapezoidalGrid n = ![0, scaledTrapezoidalStep n] := rfl

/-- Rescaled trapezoidal quadrature weights $[h_n / 2, h_n / 2]^T$. -/
noncomputable def scaledTrapezoidalWeights (n : ℕ) : Fin 2 → ℝ :=
  ![scaledTrapezoidalStep n / 2, scaledTrapezoidalStep n / 2]

theorem scaledTrapezoidalWeights_def (n : ℕ) :
    scaledTrapezoidalWeights n = ![scaledTrapezoidalStep n / 2, scaledTrapezoidalStep n / 2] := rfl

/-- Rescaled two-node first-order SBP differentiation matrix $h_n^{-1} D_{\mathrm{trap}}$ on
$[0, h_n]$. -/
noncomputable def scaledTrapezoidalDiff (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (scaledTrapezoidalStep n)⁻¹ • trapezoidalDiff

theorem scaledTrapezoidalDiff_def (n : ℕ) :
    scaledTrapezoidalDiff n = (scaledTrapezoidalStep n)⁻¹ • trapezoidalDiff := rfl

/-- Non-vacuity witness: `scaledTrapezoidalGrid n` is a closed grid on
$[0, \mathrm{scaledTrapezoidalStep}\,n]$. -/
theorem isClosedGrid_scaledTrapezoidalGrid (n : ℕ) :
    IsClosedGrid 0 (scaledTrapezoidalStep n) (scaledTrapezoidalGrid n) := by
  refine ⟨le_rfl, ?_, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [scaledTrapezoidalGrid_def]

/-- Non-vacuity witness: the rescaled trapezoidal operator is a $\mathcal{P}_1$-exact FSBP
operator on $[0, h_n]$. -/
theorem isFSBPOperator_scaledTrapezoidal (n : ℕ) :
    IsFSBPOperator (Submodule.span ℝ (Set.range (Real.monomialBasis 1)))
      (scaledTrapezoidalGrid n) (scaledTrapezoidalWeights n) (scaledTrapezoidalDiff n) := by
  have hpos : 0 < scaledTrapezoidalStep n := scaledTrapezoidalStep_pos n
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have hboth : Differentiable ℝ u ∧
        scaledTrapezoidalDiff n *ᵥ nodalEval (scaledTrapezoidalGrid n) u =
          nodalDeriv (scaledTrapezoidalGrid n) u := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩
        fin_cases j
        · have h0 : Real.monomialBasis 1 0 = fun _ : ℝ ↦ (1 : ℝ) := by ext t; simp
          change Differentiable ℝ (Real.monomialBasis 1 0) ∧
            scaledTrapezoidalDiff n *ᵥ
                nodalEval (scaledTrapezoidalGrid n) (Real.monomialBasis 1 0) =
              nodalDeriv (scaledTrapezoidalGrid n) (Real.monomialBasis 1 0)
          rw [h0]
          refine ⟨differentiable_const (1 : ℝ), ?_⟩
          ext i
          fin_cases i <;>
            simp [scaledTrapezoidalDiff_def, trapezoidalDiff_def, scaledTrapezoidalGrid_def,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · have h1 : Real.monomialBasis 1 1 = fun t : ℝ ↦ t := by ext t; simp
          change Differentiable ℝ (Real.monomialBasis 1 1) ∧
            scaledTrapezoidalDiff n *ᵥ
                nodalEval (scaledTrapezoidalGrid n) (Real.monomialBasis 1 1) =
              nodalDeriv (scaledTrapezoidalGrid n) (Real.monomialBasis 1 1)
          rw [h1]
          refine ⟨differentiable_id, ?_⟩
          ext i
          fin_cases i <;>
            simp [scaledTrapezoidalDiff_def, trapezoidalDiff_def, scaledTrapezoidalGrid_def,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two, hpos.ne']
      · refine ⟨differentiable_const (0 : ℝ), ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct]
      · intro v w _ _ hv hw
        refine ⟨hv.1.add hw.1, ?_⟩
        rw [nodalEval_add, Matrix.mulVec_add, hv.2, hw.2]
        ext i
        simp only [Pi.add_apply, nodalDeriv_apply]
        exact (deriv_add (hv.1 (scaledTrapezoidalGrid n i))
          (hw.1 (scaledTrapezoidalGrid n i))).symm
      · intro c v _ hv
        refine ⟨hv.1.const_smul c, ?_⟩
        rw [nodalEval_smul, Matrix.mulVec_smul, hv.2]
        ext i
        simp only [Pi.smul_apply, nodalDeriv_apply, smul_eq_mul]
        exact (deriv_const_mul c (hv.1 (scaledTrapezoidalGrid n i))).symm
    exact hboth.2
  · intro i
    fin_cases i <;> simp [scaledTrapezoidalWeights_def, half_pos hpos]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stiffnessMatrix_apply, scaledTrapezoidalDiff_def, trapezoidalDiff_def,
        scaledTrapezoidalWeights_def, sbpBoundaryOp_apply_of_two_le (N := 2) le_rfl] <;>
      field_simp [hpos.ne'] <;> norm_num

/-- Non-vacuity witness: the rescaled trapezoidal SBP family is norm-bounded with $C_D = 2$. -/
theorem isNormBoundedFamily_scaledTrapezoidal :
    IsNormBoundedFamily Filter.atTop (fun _ ↦ 2) scaledTrapezoidalDiff scaledTrapezoidalStep := by
  refine ⟨2, by norm_num, Eventually.of_forall fun n ↦ ⟨scaledTrapezoidalStep_pos n, ?_⟩⟩
  have hpos := scaledTrapezoidalStep_pos n
  rw [matrixLinftyNorm_le_iff (by positivity)]
  intro i
  fin_cases i <;>
    simp [scaledTrapezoidalDiff_def, trapezoidalDiff_def, Fin.sum_univ_two, abs_of_pos hpos] <;>
    ring_nf <;> rfl

/-- Positive design-order witness: the rescaled trapezoidal SBP family has design order $1$. -/
theorem hasDesignOrder_scaledTrapezoidal_one :
    HasDesignOrder Filter.atTop (fun _ ↦ 2) scaledTrapezoidalGrid
      scaledTrapezoidalDiff scaledTrapezoidalStep 1 := by
  refine hasDesignOrder_of_monomialBasis (d := 1) (a := 0) (b := 1)
    (xL := fun _ ↦ 0) (xR := scaledTrapezoidalStep)
    (pW := scaledTrapezoidalWeights) ?_ ?_ isNormBoundedFamily_scaledTrapezoidal
  · refine Eventually.of_forall fun n ↦ ?_
    have hle1 : scaledTrapezoidalStep n ≤ 1 := by
      rw [scaledTrapezoidalStep_def]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨isClosedGrid_scaledTrapezoidalGrid n, ⟨le_rfl, zero_le_one⟩,
      ⟨(scaledTrapezoidalStep_pos n).le, hle1⟩, by linarith⟩
  · exact Eventually.of_forall fun n ↦ isFSBPOperator_scaledTrapezoidal n

/-- Negative design-order witness: the rescaled trapezoidal SBP family does not have design order
$2$ (tested on $g(t) = t^2$, whose truncation error at node $0$ is
$h_n \notin \mathcal{O}(h_n^2)$). -/
theorem not_hasDesignOrder_scaledTrapezoidal_two :
    ¬ HasDesignOrder Filter.atTop (fun _ ↦ 2) scaledTrapezoidalGrid
      scaledTrapezoidalDiff scaledTrapezoidalStep 2 := by
  intro hord
  obtain ⟨C, _, hev⟩ := hord (fun t : ℝ ↦ t ^ 2) (contDiff_id.pow 2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let n : ℕ := max N₀ m
  have hn : N₀ ≤ n := le_max_left _ _
  have hbound := hN₀ n hn 0
  have hpos := scaledTrapezoidalStep_pos n
  have heval : (scaledTrapezoidalDiff n *ᵥ
      nodalEval (scaledTrapezoidalGrid n) (fun t : ℝ ↦ t ^ 2)) 0 = scaledTrapezoidalStep n := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, scaledTrapezoidalDiff_def,
      Matrix.smul_apply, smul_eq_mul, trapezoidalDiff_def, Matrix.of_apply, nodalEval_apply,
      scaledTrapezoidalGrid_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    field_simp [hpos.ne']
    ring
  have hderiv0 : deriv (fun t : ℝ ↦ t ^ 2) (scaledTrapezoidalGrid n 0) = 0 := by
    have h0 : scaledTrapezoidalGrid n 0 = 0 := rfl
    rw [h0]
    simp
  rw [heval, hderiv0, sub_zero, abs_of_pos hpos] at hbound
  have hmul : (n : ℝ) + 1 ≤ C := by
    have h1 : scaledTrapezoidalStep n * ((n : ℝ) + 1) ^ 2 ≤
        C * (scaledTrapezoidalStep n) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [scaledTrapezoidalStep_def] at h1
    field_simp [hne] at h1
    linarith
  have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right N₀ m)
  linarith

/-- Non-tautology witness for `IsNormBoundedFamily`: scaling `trapezoidalDiff` by $h_n^{-2}$
violates the $\mathcal{O}(h_n^{-1})$ norm bound. -/
theorem not_isNormBoundedFamily_sq_trapezoidal :
    ¬ IsNormBoundedFamily Filter.atTop (fun _ ↦ 2)
      (fun n ↦ ((scaledTrapezoidalStep n)⁻¹) ^ 2 • trapezoidalDiff) scaledTrapezoidalStep := by
  rintro ⟨C_D, _, hev⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨m, hm⟩ := exists_nat_gt C_D
  let n : ℕ := max N₀ m
  have hbound := (hN₀ n (le_max_left _ _)).2
  have hpos := scaledTrapezoidalStep_pos n
  have hrow := sum_abs_row_le_matrixLinftyNorm
    (((scaledTrapezoidalStep n)⁻¹) ^ 2 • trapezoidalDiff) 0
  have hrow_eq : ∑ j : Fin 2, |(((scaledTrapezoidalStep n)⁻¹) ^ 2 • trapezoidalDiff) 0 j| =
      2 * ((scaledTrapezoidalStep n)⁻¹) ^ 2 := by
    simp [trapezoidalDiff_def, Fin.sum_univ_two, abs_of_pos hpos]
    ring
  rw [hrow_eq] at hrow
  have hineq : 2 * ((scaledTrapezoidalStep n)⁻¹) ^ 2 ≤ C_D * (scaledTrapezoidalStep n)⁻¹ :=
    hrow.trans hbound
  have hinv_pos : 0 < (scaledTrapezoidalStep n)⁻¹ := inv_pos.mpr hpos
  have hcancel : 2 * (scaledTrapezoidalStep n)⁻¹ ≤ C_D := by
    nlinarith
  rw [scaledTrapezoidalStep_def, inv_inv] at hcancel
  have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right N₀ m)
  linarith

end Witnesses

end NumericalAnalysis.SummationByParts
