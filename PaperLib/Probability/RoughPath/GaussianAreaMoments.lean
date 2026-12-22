module

public import PaperLib.Probability.Malliavin.IsonormalChaos.Hypercontractivity
public import PaperLib.Probability.RoughPath.CovarianceVariation
public import PaperLib.Probability.RoughPath.RoughDistance

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Anchored Dyadic Stratonovich Matrices, Gaussian Rough Processes, and Off-Diagonal $L^2$ Chaos

Foundational definitions and $L^2(P)$ chaos convergence for the Coutin–Qian / Friz–Victoir
geometric rough path lift of centered $d$-dimensional Gaussian processes in the rough Hurst regime
$1 / 3 < H \le 1 / 2$ on $[0, \infty)$ under standard Lean axioms:

1. **Anchored dyadic Stratonovich matrix sums** (`RoughPath.dyadicAnchoredStratMatrix`): shuffle
   symmetry, exact diagonal evaluation, and matrix linear equivariance.
2. **Predicates** (`RoughPath.IsGaussianRoughProcess`, `RoughPath.IsGaussianRoughPathLift`,
   `RoughPath.IsGaussianRoughProcess.isProbabilityMeasure`,
   `RoughPath.IsGaussianRoughProcess.local_var_bound_of_nonneg`).
3. **Wiener chaos, off-diagonal dyadic $L^2(P)$ Cauchy convergence, and Chasles additivity**
   (`RoughPath.inProcessWienerChaos_dyadicAnchoredStratMatrix`,
   `RoughPath.offDiag_dyadicStrat_L2_convergence`, `RoughPath.offDiag_unanchored_L2_chasles`).

## References

* Zhongmin Qian, Xingcheng Xu, *Lévy Area Analysis and Parameter Estimation for fOU Processes
  via Non-Geometric Rough Path Theory*, arXiv:1803.11039 (2018) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace RoughPath

/-! ### Anchored dyadic Stratonovich matrix sum on `ℝ` -/

section DyadicAnchoredStratMatrix

/-- Level-$N$ anchored trapezoidal (Stratonovich) step-two matrix approximant of a path
$X : \mathbb{R} \to (\mathrm{Fin}\ d \to \mathbb{R})$ on $[s, t]$. -/
noncomputable def dyadicAnchoredStratMatrix (d : ℕ) (X : ℝ → Fin d → ℝ) (s t : ℝ) (N : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ k ∈ Finset.range (2 ^ N),
    (((X (dyadicPt s t N k) i - X s i) + (X (dyadicPt s t N (k + 1)) i - X s i)) / 2) *
      (X (dyadicPt s t N (k + 1)) j - X (dyadicPt s t N k) j)

/-- Explicit equational unfolding of `RoughPath.dyadicAnchoredStratMatrix`. -/
theorem dyadicAnchoredStratMatrix_def (d : ℕ) (X : ℝ → Fin d → ℝ) (s t : ℝ) (N : ℕ) :
    dyadicAnchoredStratMatrix d X s t N = Matrix.of fun i j ↦ ∑ k ∈ Finset.range (2 ^ N),
      (((X (dyadicPt s t N k) i - X s i) + (X (dyadicPt s t N (k + 1)) i - X s i)) / 2) *
        (X (dyadicPt s t N (k + 1)) j - X (dyadicPt s t N k) j) := rfl

/-- Entrywise evaluation of `RoughPath.dyadicAnchoredStratMatrix`. -/
@[simp, grind =]
theorem dyadicAnchoredStratMatrix_apply (d : ℕ) (X : ℝ → Fin d → ℝ) (s t : ℝ) (N : ℕ)
    (i j : Fin d) :
    dyadicAnchoredStratMatrix d X s t N i j = ∑ k ∈ Finset.range (2 ^ N),
      (((X (dyadicPt s t N k) i - X s i) + (X (dyadicPt s t N (k + 1)) i - X s i)) / 2) *
        (X (dyadicPt s t N (k + 1)) j - X (dyadicPt s t N k) j) := rfl

/-- Pathwise geometric shuffle identity: the symmetric part of `dyadicAnchoredStratMatrix` equals
the outer product $(X_t - X_s) \otimes (X_t - X_s)$. -/
theorem dyadicAnchoredStratMatrix_add_transpose (d : ℕ) (X : ℝ → Fin d → ℝ) (s t : ℝ) (N : ℕ) :
    dyadicAnchoredStratMatrix d X s t N + (dyadicAnchoredStratMatrix d X s t N)ᵀ =
      matrixOuterProd (Fin d) (X t - X s) (X t - X s) := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, dyadicAnchoredStratMatrix_apply,
    dyadicAnchoredStratMatrix_apply, matrixOuterProd_apply, Pi.sub_apply, Pi.sub_apply,
    ← Finset.sum_add_distrib]
  let Y : ℕ → ℝ := fun k ↦ (X (dyadicPt s t N k) i - X s i) * (X (dyadicPt s t N k) j - X s j)
  rw [Finset.sum_congr rfl (fun k _ ↦ show _ = Y (k + 1) - Y k by dsimp only [Y]; ring),
    Finset.sum_range_sub]
  simp [Y, dyadicPt_two_pow, dyadicPt_zero]

/-- Exact diagonal evaluation $\mathbb{X}^{(N)}_{s, t; i, i} = \frac{1}{2}(X_t^i - X_s^i)^2$ of
`RoughPath.dyadicAnchoredStratMatrix`. -/
theorem dyadicAnchoredStratMatrix_diag (d : ℕ) (X : ℝ → Fin d → ℝ) (s t : ℝ) (N : ℕ)
    (i : Fin d) :
    dyadicAnchoredStratMatrix d X s t N i i = (1 / 2 : ℝ) * (X t i - X s i) ^ 2 := by
  have h := congrFun (congrFun (dyadicAnchoredStratMatrix_add_transpose d X s t N) i) i
  simp only [Matrix.add_apply, Matrix.transpose_apply, matrixOuterProd_apply, Pi.sub_apply] at h
  linarith [sq (X t i - X s i)]

/-- Matrix linear equivariance of `RoughPath.dyadicAnchoredStratMatrix` under $u \mapsto M X_u$. -/
theorem dyadicAnchoredStratMatrix_mulVec (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ → Fin d → ℝ) (s t : ℝ) (N : ℕ) :
    dyadicAnchoredStratMatrix d (fun u ↦ M.mulVec (X u)) s t N =
      M * dyadicAnchoredStratMatrix d X s t N * Mᵀ := by
  ext i j
  simp only [dyadicAnchoredStratMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  have hL : ∀ k : ℕ,
      (((∑ q : Fin d, M i q * X (dyadicPt s t N k) q) - ∑ q : Fin d, M i q * X s q) +
          ((∑ q : Fin d, M i q * X (dyadicPt s t N (k + 1)) q) - ∑ q : Fin d, M i q * X s q)) / 2 =
        ∑ q : Fin d, M i q *
          (((X (dyadicPt s t N k) q - X s q) + (X (dyadicPt s t N (k + 1)) q - X s q)) / 2) :=
    fun k ↦ by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hR : ∀ k : ℕ, (∑ p : Fin d, M j p * X (dyadicPt s t N (k + 1)) p) -
      ∑ p : Fin d, M j p * X (dyadicPt s t N k) p =
      ∑ p : Fin d, M j p * (X (dyadicPt s t N (k + 1)) p - X (dyadicPt s t N k) p) := fun k ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp_rw [hL, hR, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

end DyadicAnchoredStratMatrix

/-! ### Gaussian rough processes and geometric rough path lifts -/

section Predicates

/-- Centered $d$-dimensional Gaussian stochastic process on $\mathbb{R}$ with orthogonal
coordinates, continuous sample paths, measurable evaluations, and local $2H$-Hölder increment
variance and two-dimensional $1 / (2H)$-variation on compact intervals $[0, T]$ in the rough
Hurst regime $1 / 3 < H \le 1 / 2$. -/
structure IsGaussianRoughProcess {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (H : ℝ)
    (X : ℝ → Ω → Fin d → ℝ) (P : Measure Ω := by volume_tac) : Prop where
  /-- Lower Hurst threshold $1 / 3 < H$ ensuring step-two rough path regularity. -/
  one_third_lt : 1 / 3 < H
  /-- Upper Hurst threshold $H \le 1 / 2$. -/
  le_one_half : H ≤ 1 / 2
  /-- Joint Gaussianity of $X$ under $P$. -/
  isGaussianProcess : IsGaussianProcess X P
  /-- Measurability of point evaluations $X_t$ for all $t \in \mathbb{R}$. -/
  measurable_eval : ∀ t : ℝ, Measurable (X t)
  /-- Everywhere continuity of sample paths $t \mapsto X_t(\omega)$. -/
  continuous_paths : ∀ ω : Ω, Continuous (X · ω)
  /-- Zero mean $\mathbb{E}[X_t^i] = 0$ for all $t \in \mathbb{R}$ and $i < d$. -/
  integral_eval : ∀ (t : ℝ) (i : Fin d), ∫ ω, X t ω i ∂P = 0
  /-- Orthogonal (zero cross-moment) off-diagonal coordinates. -/
  integral_mul_offDiag : ∀ (s t : ℝ) {i j : Fin d}, i ≠ j → ∫ ω, X s ω i * X t ω j ∂P = 0
  /-- Local $2H$-Hölder increment variance and two-dimensional $1 / (2H)$-variation on every
  compact horizon $[0, T]$ ($T > 0$). -/
  local_var_bound : ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
    (∀ (i : Fin d), ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      ∫ ω, (X v ω i - X u ω i) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H)) ∧
    (∀ i : Fin d,
      HasFiniteTwoDimPVar (1 / (2 * H)) (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P)
        0 T 0 T ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        twoDimPVar (1 / (2 * H)) (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P)
          s t s t ^ (1 / (2 * H)) ≤ C * (t - s))

/-- Equational characterization of `RoughPath.IsGaussianRoughProcess`. -/
@[simp, grind =]
theorem isGaussianRoughProcess_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} :
    IsGaussianRoughProcess d H X P ↔
      1 / 3 < H ∧ H ≤ 1 / 2 ∧ IsGaussianProcess X P ∧ (∀ t : ℝ, Measurable (X t)) ∧
        (∀ ω : Ω, Continuous (X · ω)) ∧ (∀ (t : ℝ) (i : Fin d), ∫ ω, X t ω i ∂P = 0) ∧
        (∀ (s t : ℝ) {i j : Fin d}, i ≠ j → ∫ ω, X s ω i * X t ω j ∂P = 0) ∧
        (∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
          (∀ (i : Fin d), ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
            ∫ ω, (X v ω i - X u ω i) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H)) ∧
          (∀ i : Fin d, HasFiniteTwoDimPVar (1 / (2 * H))
              (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P) 0 T 0 T ∧
            ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → twoDimPVar (1 / (2 * H))
              (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P) s t s t ^ (1 / (2 * H)) ≤
              C * (t - s))) :=
  ⟨fun h ↦ ⟨h.one_third_lt, h.le_one_half, h.isGaussianProcess, h.measurable_eval,
      h.continuous_paths, h.integral_eval, h.integral_mul_offDiag, h.local_var_bound⟩, fun h ↦
          ⟨h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩

/-- Any `IsGaussianRoughProcess` lives on a probability space `(Ω, P)`. -/
theorem IsGaussianRoughProcess.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P) : IsProbabilityMeasure P :=
  hX.isGaussianProcess.isProbabilityMeasure

/-- Horizon bound of `IsGaussianRoughProcess` extended to all nonnegative $T \ge 0$. -/
theorem IsGaussianRoughProcess.local_var_bound_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (i : Fin d), ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
        ∫ ω, (X v ω i - X u ω i) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H)) ∧
      (∀ i : Fin d, HasFiniteTwoDimPVar (1 / (2 * H))
          (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P) 0 T 0 T ∧
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → twoDimPVar (1 / (2 * H))
          (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P) s t s t ^ (1 / (2 * H)) ≤
          C * (t - s)) := by
  obtain ⟨C, hC0, hinc, hvar⟩ := hX.local_var_bound (T + 1) (by linarith)
  have hsub : Icc 0 T ⊆ Icc 0 (T + 1) := Icc_subset_Icc le_rfl (by linarith)
  exact ⟨C, hC0, fun i u hu v hv huv ↦ hinc i u (hsub hu) v (hsub hv) huv, fun i ↦
    ⟨(hvar i).1.mono_Icc le_rfl (by linarith) le_rfl (by linarith),
      fun s hs t ht hst ↦ (hvar i).2 s (hsub hs) t (hsub ht) hst⟩⟩

/-- Canonical Coutin–Qian / Friz–Victoir geometric rough path lift $\mathbb{X}$ of a
$d$-dimensional Gaussian process $X$ on $[0, \infty)$ with Hurst exponent $H \in (1 / 3, 1 / 2]$. -/
structure IsGaussianRoughPathLift {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (H : ℝ)
    (X : ℝ → Ω → Fin d → ℝ) (𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- Measurability of $\mathbb{X}(s, t)$ for every $(s, t) \in \mathbb{R}^2$. -/
  measurable_eval : ∀ st : ℝ × ℝ, Measurable (𝕏 st)
  /-- Pathwise Chen multiplicativity on $\mathbb{R}$ for every $\omega \in \Omega$. -/
  isChen : ∀ ω : Ω, IsChenMultiplicativeOn (matrixOuterProd (Fin d))
    (fun st ↦ (chordalIncrement (X · ω) st, 𝕏 st ω)) univ
  /-- Pathwise geometric shuffle symmetry $\mathbb{X}_{s, t} + \mathbb{X}_{s, t}^{\mathsf{T}} =
  X_{s, t} \otimes X_{s, t}$ for every $\omega \in \Omega$ and $s, t \in \mathbb{R}$. -/
  isGeometric : ∀ (ω : Ω) (s t : ℝ),
    𝕏 (s, t) ω + (𝕏 (s, t) ω)ᵀ = matrixOuterProd (Fin d) (X t ω - X s ω) (X t ω - X s ω)
  /-- Exact pathwise diagonal evaluation $\mathbb{X}_{s, t}^{ii} = \frac{1}{2}(X_t^i - X_s^i)^2$. -/
  diag_eq : ∀ (ω : Ω) (s t : ℝ) (i : Fin d), 𝕏 (s, t) ω i i = (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2
  /-- Pathwise joint continuity of $(s, t) \mapsto \mathbb{X}(s, t)(\omega)$ on $\mathbb{R}^2$. -/
  continuous_eval : ∀ ω : Ω, Continuous fun st : ℝ × ℝ ↦ 𝕏 st ω
  /-- Almost-sure $\alpha$-Hölder and $2\alpha$-Hölder step-two bounds on $[0, T]$ for all
  $0 < \alpha < H$. -/
  holder_on_Icc : ∀ T : ℝ, 0 ≤ T → ∀ α : ℝ≥0, 0 < (α : ℝ) → (α : ℝ) < H →
    ∀ᵐ ω ∂P, (∃ C₁ : ℝ≥0, HolderOnWith C₁ α (X · ω) (Icc 0 T)) ∧
      (∃ C₂ : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
        ‖𝕏 (s, t) ω‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ)))
  /-- Almost-sure membership in `IsPRoughPathOn (matrixOuterProdCLM d) p` on $[0, T]$ for all
  $1 / H < p < 3$. -/
  isPRoughPathOn : ∀ (T p : ℝ), 0 ≤ T → 1 / H < p → p < 3 →
    ∀ᵐ ω ∂P, IsPRoughPathOn (matrixOuterProdCLM d) p (X · ω) (𝕏 · ω) 0 T
  /-- Entrywise $L^2(P)$ convergence of `dyadicAnchoredStratMatrix` to $\mathbb{X}(s, t)$ for
  $0 \le s \le t$. -/
  tendsto_dyadic_L2 : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
    Tendsto (fun N ↦ eLpNorm (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N i j -
      𝕏 (s, t) ω i j) 2 P) atTop (𝓝 0)
  /-- Second inhomogeneous Wiener chaos membership of $\mathbb{X}(s, t)^{ij}$ for
  $0 \le s \le t$. -/
  inWienerChaos_two : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
    InWienerChaos P 2 (fun ω ↦ 𝕏 (s, t) ω i j)
  /-- Exact first moment $\mathbb{E}[\mathbb{X}_{s, t}^{ij}] = \frac{1}{2}\delta_{ij}
  \mathbb{E}[(X_t^i - X_s^i)^2]$ for $0 \le s \le t$. -/
  integral_eval : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
    ∫ ω, 𝕏 (s, t) ω i j ∂P = if i = j then (1 / 2 : ℝ) * ∫ ω, (X t ω i - X s ω i) ^ 2 ∂P else 0
  /-- Convergence of `dyadicTwoDimFullTrapSum` of coordinate covariances to the unanchored
  off-diagonal second moment $\mathbb{E}[(X_s^i(X_t^j - X_s^j) + \mathbb{X}_{s, t}^{ij})^2]$ for
  $0 \le s \le t$ and $i \ne j$. -/
  integral_unanchored_offDiag_sq : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
    Tendsto (fun N ↦ dyadicTwoDimFullTrapSum (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P)
      (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω j * X uv.2 ω j ∂P) s t N) atTop
      (𝓝 (∫ ω, (X s ω i * (X t ω j - X s ω j) + 𝕏 (s, t) ω i j) ^ 2 ∂P))

/-- Equational characterization of `RoughPath.IsGaussianRoughPathLift`. -/
@[simp, grind =]
theorem isGaussianRoughPathLift_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {𝕏 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω} :
    IsGaussianRoughPathLift d H X 𝕏 P ↔
      (∀ st : ℝ × ℝ, Measurable (𝕏 st)) ∧
      (∀ ω : Ω, IsChenMultiplicativeOn (matrixOuterProd (Fin d))
        (fun st ↦ (chordalIncrement (X · ω) st, 𝕏 st ω)) univ) ∧
      (∀ (ω : Ω) (s t : ℝ),
        𝕏 (s, t) ω + (𝕏 (s, t) ω)ᵀ = matrixOuterProd (Fin d) (X t ω - X s ω) (X t ω - X s ω)) ∧
      (∀ (ω : Ω) (s t : ℝ) (i : Fin d), 𝕏 (s, t) ω i i = (1 / 2 : ℝ) * (X t ω i - X s ω i) ^ 2) ∧
      (∀ ω : Ω, Continuous fun st : ℝ × ℝ ↦ 𝕏 st ω) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ α : ℝ≥0, 0 < (α : ℝ) → (α : ℝ) < H →
        ∀ᵐ ω ∂P, (∃ C₁ : ℝ≥0, HolderOnWith C₁ α (X · ω) (Icc 0 T)) ∧
          (∃ C₂ : ℝ≥0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
            ‖𝕏 (s, t) ω‖ ≤ (C₂ : ℝ) * (t - s) ^ (2 * (α : ℝ)))) ∧
      (∀ (T p : ℝ), 0 ≤ T → 1 / H < p → p < 3 →
        ∀ᵐ ω ∂P, IsPRoughPathOn (matrixOuterProdCLM d) p (X · ω) (𝕏 · ω) 0 T) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d,
        Tendsto (fun N ↦ eLpNorm (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N i j -
          𝕏 (s, t) ω i j) 2 P) atTop (𝓝 0)) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d, InWienerChaos P 2 (fun ω ↦ 𝕏 (s, t) ω i j)) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ i j : Fin d, ∫ ω, 𝕏 (s, t) ω i j ∂P =
          if i = j then (1 / 2 : ℝ) * ∫ ω, (X t ω i - X s ω i) ^ 2 ∂P else 0) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
        Tendsto (fun N ↦ dyadicTwoDimFullTrapSum (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P)
          (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω j * X uv.2 ω j ∂P) s t N) atTop
          (𝓝 (∫ ω, (X s ω i * (X t ω j - X s ω j) + 𝕏 (s, t) ω i j) ^ 2 ∂P))) :=
  ⟨fun h ↦ ⟨h.measurable_eval, h.isChen, h.isGeometric, h.diag_eq, h.continuous_eval,
      h.holder_on_Icc, h.isPRoughPathOn, h.tendsto_dyadic_L2, h.inWienerChaos_two,
          h.integral_eval, h.integral_unanchored_offDiag_sq⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- Dyadic floor rational approximation $2^{-n}\lfloor x \cdot 2^n\rfloor \to x$ for $x \ge 0$. -/
theorem tendsto_floor_div_two_pow {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (⌊x * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).congr fun n ↦ by rw [one_div_pow]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow0
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (⌊x * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ x * (2 : ℝ) ^ n := Nat.floor_le (by positivity)
  have h2 : x * (2 : ℝ) ^ n < (⌊x * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpos).mpr h1)),
    show x - (⌊x * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n =
      (x * (2 : ℝ) ^ n - ⌊x * (2 : ℝ) ^ n⌋₊) / (2 : ℝ) ^ n by field_simp]
  exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith)

end Predicates

/-! ### Gaussian chaos, off-diagonal $L^2$ convergence, and Chasles additivity -/

section ChaosAndMoments

/-- Coordinate-indexed Gaussian process `(t, i) ↦ X t · i` associated with a vector-valued
Gaussian process $X : \mathbb{R} \to \Omega \to (\mathrm{Fin}\ d \to \mathbb{R})$. -/
theorem isGaussianProcess_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P) :
    IsGaussianProcess (fun ti : ℝ × Fin d ↦ fun ω ↦ X ti.1 ω ti.2) P :=
  hGP.of_isGaussianProcess fun ti ↦ ⟨{ti.1},
    { toFun := fun f ↦ f ⟨ti.1, Finset.mem_singleton_self ti.1⟩ ti.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply ti.2).comp
        (continuous_apply (⟨ti.1, Finset.mem_singleton_self ti.1⟩ : ({ti.1} : Finset ℝ))) },
    fun _ ↦ rfl⟩

private lemma indepFun_coord_tuples {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P)
    (hmean : ∀ (t : ℝ) (i : Fin d), ∫ ω, X t ω i ∂P = 0)
    (hoff : ∀ (s t : ℝ) {i j : Fin d}, i ≠ j → ∫ ω, X s ω i * X t ω j ∂P = 0)
    {i j : Fin d} (hij : i ≠ j) {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    IndepFun (fun ω (a : Fin m) ↦ X (u a) ω i) (fun ω (b : Fin n) ↦ X (v b) ω j) P := by
  classical
  have hW := isGaussianProcess_coord hGP; have := hW.isProbabilityMeasure
  let S : Finset (ℝ × Fin d) :=
    (Finset.univ.image fun a : Fin m ↦ (u a, i)) ∪ (Finset.univ.image fun b : Fin n ↦ (v b, j))
  let L₁ : (S → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun a ↦
    ContinuousLinearMap.proj
      ⟨(u a, i), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))⟩
  let L₂ : (S → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun b ↦
    ContinuousLinearMap.proj
      ⟨(v b, j), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))⟩
  have hjoint : HasGaussianLaw
      (fun ω ↦ (fun a : Fin m ↦ X (u a) ω i, fun b : Fin n ↦ X (v b) ω j)) P := by
    rw [show (fun ω ↦ (fun a : Fin m ↦ X (u a) ω i, fun b : Fin n ↦ X (v b) ω j)) =
      (L₁.prod L₂) ∘ fun ω ↦ S.restrict (fun ti ↦ X ti.1 ω ti.2) by ext ω k <;> rfl]
    exact (hW.hasGaussianLaw S).map (L₁.prod L₂)
  refine HasGaussianLaw.indepFun_of_covariance_eval hjoint fun a b ↦ ?_
  have hcov := covariance_eq_sub (hW.hasGaussianLaw_eval (u a, i)).memLp_two
    (hW.hasGaussianLaw_eval (v b, j)).memLp_two
  simp only [Pi.mul_apply] at hcov
  rw [hcov, hoff (u a) (v b) hij, hmean (u a) i, hmean (v b) j]; ring

/-- Expectation factorization for continuous functions of orthogonal coordinates $X^i, X^j$
($i \ne j$) of a centered Gaussian process. -/
theorem integral_mul_coord_poly_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P)
    (hmeas : ∀ t : ℝ, Measurable (X t)) (hmean : ∀ (t : ℝ) (i : Fin d), ∫ ω, X t ω i ∂P = 0)
    (hoff : ∀ (s t : ℝ) {i j : Fin d}, i ≠ j → ∫ ω, X s ω i * X t ω j ∂P = 0)
    {i j : Fin d} (hij : i ≠ j) {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    {f : (Fin m → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ ω, f (fun a ↦ X (u a) ω i) * g (fun b ↦ X (v b) ω j) ∂P =
      (∫ ω, f (fun a ↦ X (u a) ω i) ∂P) * ∫ ω, g (fun b ↦ X (v b) ω j) ∂P :=
  ((indepFun_coord_tuples hGP hmean hoff hij u v).comp hf.measurable hg.measurable)
    |>.integral_fun_mul_eq_mul_integral
      (hf.measurable.comp (measurable_pi_iff.mpr fun a ↦
        (measurable_pi_apply i).comp (hmeas (u a)))).aestronglyMeasurable
      (hg.measurable.comp (measurable_pi_iff.mpr fun b ↦
        (measurable_pi_apply j).comp (hmeas (v b)))).aestronglyMeasurable

private lemma integral_inc_mul_inc_eq_rectIncrement {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P)
    (i : Fin d) (u₁ u₂ v₁ v₂ : ℝ) :
    ∫ ω, (X u₂ ω i - X u₁ ω i) * (X v₂ ω i - X v₁ ω i) ∂P =
      rectIncrement (fun xy : ℝ × ℝ ↦ ∫ ω, X xy.1 ω i * X xy.2 ω i ∂P) (u₁, u₂) (v₁, v₂) := by
  have hW := isGaussianProcess_coord hGP
  let g : ℝ → ℝ → Ω → ℝ := fun s t ω ↦ X s ω i * X t ω i
  have hm : ∀ s t : ℝ, Integrable (g s t) P := fun s t ↦
    (hW.hasGaussianLaw_eval (s, i)).memLp_two.integrable_mul
      (hW.hasGaussianLaw_eval (t, i)).memLp_two
  have h12 : Integrable (fun ω ↦ g u₂ v₂ ω - g u₁ v₂ ω) P := (hm u₂ v₂).sub (hm u₁ v₂)
  have h123 : Integrable (fun ω ↦ (g u₂ v₂ ω - g u₁ v₂ ω) - g u₂ v₁ ω) P := h12.sub (hm u₂ v₁)
  simp_rw [show ∀ ω, (X u₂ ω i - X u₁ ω i) * (X v₂ ω i - X v₁ ω i) =
    ((g u₂ v₂ ω - g u₁ v₂ ω) - g u₂ v₁ ω) + g u₁ v₁ ω from fun _ ↦ by dsimp only [g]; ring]
  rw [integral_add h123 (hm u₁ v₁), integral_sub h12 (hm u₂ v₁),
    integral_sub (hm u₂ v₂) (hm u₁ v₂), rectIncrement_apply]

private lemma abs_rectIncrement_cov_le_of_var_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P)
    {i : Fin d} {H T C δ : ℝ} (_hH0 : 0 < H) (hC0 : 0 ≤ C)
    (hinc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      ∫ ω, (X v ω i - X u ω i) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H))
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ Icc 0 T) (hu₂ : u₂ ∈ Icc 0 T) (hu : u₁ ≤ u₂) (huδ : u₂ - u₁ ≤ δ)
    (hv₁ : v₁ ∈ Icc 0 T) (hv₂ : v₂ ∈ Icc 0 T) (hv : v₁ ≤ v₂) (hvδ : v₂ - v₁ ≤ δ) :
    |rectIncrement (fun xy : ℝ × ℝ ↦ ∫ ω, X xy.1 ω i * X xy.2 ω i ∂P) (u₁, u₂) (v₁, v₂)| ≤
      C * δ ^ (2 * H) := by
  have hW := isGaussianProcess_coord hGP
  rw [← integral_inc_mul_inc_eq_rectIncrement hGP i u₁ u₂ v₁ v₂]
  have hsq_u : Integrable (fun ω ↦ (X u₂ ω i - X u₁ ω i) ^ 2) P :=
    ((hW.hasGaussianLaw_eval (u₂, i)).memLp_two.sub
      (hW.hasGaussianLaw_eval (u₁, i)).memLp_two).integrable_sq
  have hsq_v : Integrable (fun ω ↦ (X v₂ ω i - X v₁ ω i) ^ 2) P :=
    ((hW.hasGaussianLaw_eval (v₂, i)).memLp_two.sub
      (hW.hasGaussianLaw_eval (v₁, i)).memLp_two).integrable_sq
  have hamgm : ∀ ω : Ω, ‖(X u₂ ω i - X u₁ ω i) * (X v₂ ω i - X v₁ ω i)‖ ≤
      (1 / 2 : ℝ) * ((X u₂ ω i - X u₁ ω i) ^ 2 + (X v₂ ω i - X v₁ ω i) ^ 2) := fun ω ↦ by
    rw [Real.norm_eq_abs, ← sq_abs (X u₂ ω i - X u₁ ω i), ← sq_abs (X v₂ ω i - X v₁ ω i), abs_mul]
    linarith [sq_nonneg (|X u₂ ω i - X u₁ ω i| - |X v₂ ω i - X v₁ ω i|)]
  have hbu := (hinc u₁ hu₁ u₂ hu₂ hu).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hu) huδ (by positivity)) hC0)
  have hbv := (hinc v₁ hv₁ v₂ hv₂ hv).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hv) hvδ (by positivity)) hC0)
  have hnorm_le : |∫ ω, (X u₂ ω i - X u₁ ω i) * (X v₂ ω i - X v₁ ω i) ∂P| ≤
      (1 / 2 : ℝ) * ((∫ ω, (X u₂ ω i - X u₁ ω i) ^ 2 ∂P) + ∫ ω, (X v₂ ω i - X v₁ ω i) ^ 2 ∂P) :=
    calc |∫ ω, (X u₂ ω i - X u₁ ω i) * (X v₂ ω i - X v₁ ω i) ∂P|
        ≤ ∫ ω, ‖(X u₂ ω i - X u₁ ω i) * (X v₂ ω i - X v₁ ω i)‖ ∂P := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun ω ↦
            (X u₂ ω i - X u₁ ω i) * (X v₂ ω i - X v₁ ω i)
      _ ≤ ∫ ω, (1 / 2 : ℝ) * ((X u₂ ω i - X u₁ ω i) ^ 2 + (X v₂ ω i - X v₁ ω i) ^ 2) ∂P :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((hsq_u.add hsq_v).const_mul _) (.of_forall hamgm)
      _ = _ := by rw [integral_const_mul, integral_add hsq_u hsq_v]
  linarith

private lemma sum_inj_le_sum_range' {k k' : ℕ} {φ : ℕ → ℕ} (g : ℕ → ℝ) (hφ : Function.Injective φ)
    (hlt : ∀ r < k', φ r < k) (hg : ∀ r, 0 ≤ g r) :
    (∑ r ∈ Finset.range k', g (φ r)) ≤ ∑ r ∈ Finset.range k, g r := by
  rw [← Finset.sum_image (f := g) (fun _ _ _ _ h ↦ hφ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
    exact Finset.mem_range.mpr (hlt j' (Finset.mem_range.mp hj'))) fun r _ _ ↦ hg r

private def tuple4 (a b c e : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨_ + 3, _⟩ => e

private lemma integral_sq_offDiag_sum_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P) {i j : Fin d} (hij : i ≠ j)
    (m' : ℕ) (z : ℕ → ℝ) (σ₁ σ₂ : ℕ → ℕ) :
    ∫ ω, (∑ r ∈ Finset.range m',
        (X (z (σ₁ r + 1)) ω i - X (z (σ₁ r)) ω i) *
          (X (z (σ₂ r + 1)) ω j - X (z (σ₂ r)) ω j)) ^ 2 ∂P =
      ∑ r ∈ Finset.range m', ∑ q ∈ Finset.range m',
        rectIncrement (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P)
          (z (σ₁ r), z (σ₁ r + 1)) (z (σ₁ q), z (σ₁ q + 1)) *
        rectIncrement (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω j * X uv.2 ω j ∂P)
          (z (σ₂ r), z (σ₂ r + 1)) (z (σ₂ q), z (σ₂ q + 1)) := by
  have hW := isGaussianProcess_coord hX.isGaussianProcess
  have h4 : ∀ (u : ℝ) (k : Fin d), MemLp (fun ω ↦ X u ω k) 4 P := fun u k ↦
    (hW.hasGaussianLaw_eval (u, k)).memLp ENNReal.ofNat_ne_top
  have h4sum : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  let term : ℕ → ℕ → Ω → ℝ := fun r q ω ↦
    ((X (z (σ₁ r + 1)) ω i - X (z (σ₁ r)) ω i) * (X (z (σ₁ q + 1)) ω i - X (z (σ₁ q)) ω i)) *
      ((X (z (σ₂ r + 1)) ω j - X (z (σ₂ r)) ω j) * (X (z (σ₂ q + 1)) ω j - X (z (σ₂ q)) ω j))
  have hterm_int : ∀ r q : ℕ, Integrable (term r q) P := fun r q ↦
    (((h4 _ i).sub (h4 _ i)).mul ((h4 _ i).sub (h4 _ i)) (hpqr := ⟨h4sum⟩)).integrable_mul
      (((h4 _ j).sub (h4 _ j)).mul ((h4 _ j).sub (h4 _ j)) (hpqr := ⟨h4sum⟩))
  let f : (Fin 4 → ℝ) → ℝ :=
    fun x ↦ (x ⟨1, by decide⟩ - x ⟨0, by decide⟩) * (x ⟨3, by decide⟩ - x ⟨2, by decide⟩)
  have hf : Continuous f := by fun_prop
  have hterm_eval : ∀ r q : ℕ, ∫ ω, term r q ω ∂P =
      rectIncrement (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω i * X uv.2 ω i ∂P)
        (z (σ₁ r), z (σ₁ r + 1)) (z (σ₁ q), z (σ₁ q + 1)) *
      rectIncrement (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω j * X uv.2 ω j ∂P)
        (z (σ₂ r), z (σ₂ r + 1)) (z (σ₂ q), z (σ₂ q + 1)) := fun r q ↦ by
    let u := tuple4 (z (σ₁ r)) (z (σ₁ r + 1)) (z (σ₁ q)) (z (σ₁ q + 1))
    let v := tuple4 (z (σ₂ r)) (z (σ₂ r + 1)) (z (σ₂ q)) (z (σ₂ q + 1))
    have hrew : term r q = fun ω ↦ f (fun a ↦ X (u a) ω i) * f (fun b ↦ X (v b) ω j) := rfl
    rw [hrew, integral_mul_coord_poly_eq hX.isGaussianProcess hX.measurable_eval hX.integral_eval
      hX.integral_mul_offDiag hij u v hf hf]
    change (∫ ω, (X (z (σ₁ r + 1)) ω i - X (z (σ₁ r)) ω i) *
        (X (z (σ₁ q + 1)) ω i - X (z (σ₁ q)) ω i) ∂P) *
      (∫ ω, (X (z (σ₂ r + 1)) ω j - X (z (σ₂ r)) ω j) *
        (X (z (σ₂ q + 1)) ω j - X (z (σ₂ q)) ω j) ∂P) = _
    rw [integral_inc_mul_inc_eq_rectIncrement hX.isGaussianProcess i,
      integral_inc_mul_inc_eq_rectIncrement hX.isGaussianProcess j]
  rw [show (fun ω ↦ (∑ r ∈ Finset.range m', (X (z (σ₁ r + 1)) ω i - X (z (σ₁ r)) ω i) *
        (X (z (σ₂ r + 1)) ω j - X (z (σ₂ r)) ω j)) ^ 2) =
      fun ω ↦ ∑ r ∈ Finset.range m', ∑ q ∈ Finset.range m', term r q ω by
    ext ω; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [term]; ring,
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun q _ ↦ hterm_int r q]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hterm_int r q]
  exact Finset.sum_congr rfl fun q _ ↦ hterm_eval r q

private lemma sum_mul_le_of_rpow_bounds {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {ρ M B : ℝ} (_hρ0 : 0 < ρ) (hρ2 : ρ < 2) (hM0 : 0 ≤ M) (hB0 : 0 ≤ B)
    (ha0 : ∀ x ∈ s, 0 ≤ a x) (hb0 : ∀ x ∈ s, 0 ≤ b x)
    (haM : ∀ x ∈ s, a x ≤ M) (hbM : ∀ x ∈ s, b x ≤ M)
    (haB : ∑ x ∈ s, a x ^ ρ ≤ B) (hbB : ∑ x ∈ s, b x ^ ρ ≤ B) :
    ∑ x ∈ s, a x * b x ≤ M ^ (2 - ρ) * B := by
  have hpt : ∀ x ∈ s, a x * b x ≤ M ^ (2 - ρ) * (a x ^ (ρ / 2) * b x ^ (ρ / 2)) := fun x hx ↦ by
    have hax := ha0 x hx; have hbx := hb0 x hx; have hab0 : 0 ≤ a x * b x := mul_nonneg hax hbx
    have hpow : (a x * b x) ^ (1 - ρ / 2) ≤ M ^ (2 - ρ) :=
      calc (a x * b x) ^ (1 - ρ / 2)
          ≤ (M * M) ^ (1 - ρ / 2) :=
            Real.rpow_le_rpow hab0 (mul_le_mul (haM x hx) (hbM x hx) hbx hM0) (by linarith)
        _ = (M ^ (2 : ℝ)) ^ (1 - ρ / 2) := by rw [← sq, ← Real.rpow_natCast M 2, Nat.cast_ofNat]
        _ = M ^ (2 - ρ) := by rw [← Real.rpow_mul hM0]; congr 1; ring
    have hsplit : a x * b x = (a x * b x) ^ (1 - ρ / 2) * (a x ^ (ρ / 2) * b x ^ (ρ / 2)) := by
      rw [← Real.mul_rpow hax hbx, ← Real.rpow_add' hab0 (by linarith),
        show (1 - ρ / 2) + ρ / 2 = 1 by ring, Real.rpow_one]
    rw [hsplit]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hcs : ∑ x ∈ s, a x ^ (ρ / 2) * b x ^ (ρ / 2) ≤ B := by
    refine le_of_sq_le_sq ?_ hB0
    have hsq_a : ∑ x ∈ s, (a x ^ (ρ / 2)) ^ 2 ≤ B := haB.trans_eq' (Finset.sum_congr rfl fun x hx ↦
      by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha0 x hx), Nat.cast_ofNat]; congr 1; ring)
    have hsq_b : ∑ x ∈ s, (b x ^ (ρ / 2)) ^ 2 ≤ B := hbB.trans_eq' (Finset.sum_congr rfl fun x hx ↦
      by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hb0 x hx), Nat.cast_ofNat]; congr 1; ring)
    exact ((Finset.sum_mul_sq_le_sq_mul_sq s (fun x ↦ a x ^ (ρ / 2))
      (fun x ↦ b x ^ (ρ / 2))).trans (mul_le_mul hsq_a hsq_b
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB0)).trans_eq (sq B).symm
  exact (Finset.sum_le_sum hpt).trans ((Finset.mul_sum _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_left hcs (by positivity)))

private lemma integral_sq_offDiag_chain_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hX : IsGaussianRoughProcess d H X P) {T C s t δ : ℝ}
    (hC0 : 0 ≤ C) (hsT : s ∈ Icc 0 T) (htT : t ∈ Icc 0 T) (hst : s ≤ t) (hδ : 0 ≤ δ)
    (hinc : ∀ (k : Fin d), ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      ∫ ω, (X v ω k - X u ω k) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H))
    (hvar : ∀ k : Fin d,
      HasFiniteTwoDimPVar (1 / (2 * H)) (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω k * X uv.2 ω k ∂P)
        0 T 0 T ∧
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
        twoDimPVar (1 / (2 * H)) (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω k * X uv.2 ω k ∂P)
          a b a b ^ (1 / (2 * H)) ≤ C * (b - a))
    {i j : Fin d} (hij : i ≠ j) {m m' : ℕ} {z : ℕ → ℝ} {σ₁ σ₂ : ℕ → ℕ}
    (hz : MonotoneOn z (Iic m)) (hzs : ∀ r ≤ m, z r ∈ Icc s t)
    (hσ₁_inj : Function.Injective σ₁) (hσ₁_lt : ∀ r < m', σ₁ r < m)
    (hσ₂_inj : Function.Injective σ₂) (hσ₂_lt : ∀ r < m', σ₂ r < m)
    (hδ₁ : ∀ r < m', z (σ₁ r + 1) - z (σ₁ r) ≤ δ)
    (hδ₂ : ∀ r < m', z (σ₂ r + 1) - z (σ₂ r) ≤ δ) :
    ∫ ω, (∑ r ∈ Finset.range m',
        (X (z (σ₁ r + 1)) ω i - X (z (σ₁ r)) ω i) *
          (X (z (σ₂ r + 1)) ω j - X (z (σ₂ r)) ω j)) ^ 2 ∂P ≤
      C ^ (3 - 1 / (2 * H)) * (t - s) * δ ^ (4 * H - 1) := by
  have hH3 := hX.one_third_lt; have hH0 : 0 < H := by linarith
  rw [integral_sq_offDiag_sum_eq hX hij m' z σ₁ σ₂]
  set ρ : ℝ := 1 / (2 * H); have hρ0 : 0 < ρ := by positivity
  have hρ2 : ρ < 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hzs_T : ∀ r ≤ m, z r ∈ Icc 0 T := fun r hr ↦ Icc_subset_Icc hsT.1 htT.2 (hzs r hr)
  let R : Fin d → ℝ × ℝ → ℝ := fun k uv ↦ ∫ ω, X uv.1 ω k * X uv.2 ω k ∂P
  let aF : ℕ × ℕ → ℝ := fun rq ↦ |rectIncrement (R i) (z (σ₁ rq.1), z (σ₁ rq.1 + 1))
    (z (σ₁ rq.2), z (σ₁ rq.2 + 1))|
  let bG : ℕ × ℕ → ℝ := fun rq ↦ |rectIncrement (R j) (z (σ₂ rq.1), z (σ₂ rq.1 + 1))
    (z (σ₂ rq.2), z (σ₂ rq.2 + 1))|
  have hmax : ∀ (k : Fin d) (σ : ℕ → ℕ) (_ : ∀ r < m', σ r < m)
      (_ : ∀ r < m', z (σ r + 1) - z (σ r) ≤ δ) (rq : ℕ × ℕ),
      rq ∈ Finset.range m' ×ˢ Finset.range m' →
      |rectIncrement (R k) (z (σ rq.1), z (σ rq.1 + 1)) (z (σ rq.2), z (σ rq.2 + 1))| ≤
        C * δ ^ (2 * H) := fun k σ hσ_lt hδk rq hrq ↦ by
    rcases Finset.mem_product.mp hrq with ⟨hr, hq⟩
    have h1 := hσ_lt rq.1 (Finset.mem_range.mp hr); have h2 := hσ_lt rq.2 (Finset.mem_range.mp hq)
    exact abs_rectIncrement_cov_le_of_var_le hX.isGaussianProcess hH0 hC0 (hinc k)
      (hzs_T _ h1.le) (hzs_T _ h1) (hz h1.le h1 (Nat.le_succ _)) (hδk rq.1 (Finset.mem_range.mp hr))
      (hzs_T _ h2.le) (hzs_T _ h2) (hz h2.le h2 (Nat.le_succ _)) (hδk rq.2 (Finset.mem_range.mp hq))
  have hsum_bd : ∀ (k : Fin d) (σ : ℕ → ℕ), Function.Injective σ → (∀ r < m', σ r < m) →
      (∑ rq ∈ Finset.range m' ×ˢ Finset.range m',
        |rectIncrement (R k) (z (σ rq.1), z (σ rq.1 + 1)) (z (σ rq.2), z (σ rq.2 + 1))| ^ ρ) ≤
      C * (t - s) := fun k σ hσ_inj hσ_lt ↦ by
    have hfin := (hvar k).1.mono_Icc hsT.1 htT.2 hsT.1 htT.2; rw [Finset.sum_product]
    calc ∑ r ∈ Finset.range m', ∑ q ∈ Finset.range m',
            |rectIncrement (R k) (z (σ r), z (σ r + 1)) (z (σ q), z (σ q + 1))| ^ ρ
        ≤ ∑ r ∈ Finset.range m', ∑ q ∈ Finset.range m,
            |rectIncrement (R k) (z (σ r), z (σ r + 1)) (z q, z (q + 1))| ^ ρ :=
          Finset.sum_le_sum fun r _ ↦ sum_inj_le_sum_range'
            (fun q ↦ |rectIncrement (R k) (z (σ r), z (σ r + 1)) (z q, z (q + 1))| ^ ρ)
            hσ_inj hσ_lt fun _ ↦ by positivity
      _ ≤ ∑ r ∈ Finset.range m, ∑ q ∈ Finset.range m,
            |rectIncrement (R k) (z r, z (r + 1)) (z q, z (q + 1))| ^ ρ :=
          sum_inj_le_sum_range' (fun r ↦ ∑ q ∈ Finset.range m,
            |rectIncrement (R k) (z r, z (r + 1)) (z q, z (q + 1))| ^ ρ)
            hσ_inj hσ_lt fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      _ ≤ twoDimPVar ρ (R k) s t s t ^ ρ := by
          simpa only [Real.norm_eq_abs] using hfin.sum_norm_rectIncrement_rpow_le hρ0 hz hzs hz hzs
      _ ≤ C * (t - s) := (hvar k).2 s hsT t htT hst
  have habs : (∑ r ∈ Finset.range m', ∑ q ∈ Finset.range m',
        rectIncrement (R i) (z (σ₁ r), z (σ₁ r + 1)) (z (σ₁ q), z (σ₁ q + 1)) *
        rectIncrement (R j) (z (σ₂ r), z (σ₂ r + 1)) (z (σ₂ q), z (σ₂ q + 1))) ≤
      ∑ rq ∈ Finset.range m' ×ˢ Finset.range m', aF rq * bG rq :=
    (le_abs_self _).trans (((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans_eq
      (by rw [Finset.sum_product]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
  have hmain := sum_mul_le_of_rpow_bounds (Finset.range m' ×ˢ Finset.range m') aF bG
    hρ0 hρ2 (by positivity) (mul_nonneg hC0 (sub_nonneg.mpr hst))
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    (hmax i σ₁ hσ₁_lt hδ₁) (hmax j σ₂ hσ₂_lt hδ₂)
    (hsum_bd i σ₁ hσ₁_inj hσ₁_lt) (hsum_bd j σ₂ hσ₂_inj hσ₂_lt)
  refine habs.trans (hmain.trans_eq ?_)
  rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_mul hδ,
    show 2 * H * (2 - ρ) = 4 * H - 1 by dsimp only [ρ]; field_simp; ring,
    show C ^ (2 - ρ) * δ ^ (4 * H - 1) * (C * (t - s)) =
      (C ^ (2 - ρ) * C) * (t - s) * δ ^ (4 * H - 1) by ring]
  congr 2; nth_rw 2 [← Real.rpow_one C]; rw [← Real.rpow_add' hC0 (by linarith)]; congr 1; ring

/-- Exact identity `(eLpNorm f 2 P).toReal ^ 2 = ∫ ω, (f ω) ^ 2 ∂P` for `f ∈ L^2(P)`. -/
theorem eLpNorm_two_toReal_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) : (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, (f ω) ^ 2 ∂P := by
  have hint0 : 0 ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have heq : eLpNorm f 2 P = ENNReal.ofReal ((∫ ω, (f ω) ^ 2 ∂P) ^ (2 : ℝ)⁻¹) := by
    have h := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at h; rw [h]; congr 2
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
  rw [heq, ENNReal.toReal_ofReal (Real.rpow_nonneg hint0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul hint0, show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Distance bound in `Lp ℝ 2 P` from a second-moment inequality `∫ (f - g)^2 ∂P ≤ B^2`. -/
theorem dist_toLp_two_le_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫ ω, (f ω - g ω) ^ 2 ∂P ≤ B ^ 2) : dist (hf.toLp f) (hg.toLp g) ≤ B := by
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae
    ((Lp.coeFn_sub (hf.toLp f) (hg.toLp g)).trans (hf.coeFn_toLp.sub hg.coeFn_toLp))]
  exact (sq_le_sq₀ ENNReal.toReal_nonneg hB).mp ((eLpNorm_two_toReal_sq (hf.sub hg)).trans_le hle)

/-- Uniform $L^2(P)$ bound on coordinate evaluations $\mathbb{E}[(X_u^k)^2] \le M$ over $[0, T]$. -/
theorem integral_coord_sq_le_of_var_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P)
    {H T C : ℝ} (_hH0 : 0 < H) (hC0 : 0 ≤ C) (hT : 0 ≤ T) (k : Fin d)
    (hinc : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      ∫ ω, (X v ω k - X u ω k) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc 0 T, ∫ ω, (X u ω k) ^ 2 ∂P ≤ M := by
  have hW := isGaussianProcess_coord hGP
  refine ⟨2 * C * T ^ (2 * H) + 2 * ∫ ω, (X 0 ω k) ^ 2 ∂P, by positivity, fun u hu ↦ ?_⟩
  have h1 : ∫ ω, (X u ω k - X 0 ω k) ^ 2 ∂P ≤ C * T ^ (2 * H) :=
    (hinc 0 ⟨le_rfl, hT⟩ u hu hu.1).trans (by
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu.1 hu.2 (by positivity)) hC0)
  have hm1 : Integrable (fun ω ↦ (X u ω k - X 0 ω k) ^ 2) P :=
    ((hW.hasGaussianLaw_eval (u, k)).memLp_two.sub
      (hW.hasGaussianLaw_eval (0, k)).memLp_two).integrable_sq
  have hm2 : Integrable (fun ω ↦ (X 0 ω k) ^ 2) P :=
    (hW.hasGaussianLaw_eval (0, k)).memLp_two.integrable_sq
  have hm3 : Integrable (fun ω ↦ (X u ω k) ^ 2) P :=
    (hW.hasGaussianLaw_eval (u, k)).memLp_two.integrable_sq
  calc ∫ ω, (X u ω k) ^ 2 ∂P
      ≤ ∫ ω, (2 * (X u ω k - X 0 ω k) ^ 2 + 2 * (X 0 ω k) ^ 2) ∂P :=
        integral_mono hm3 ((hm1.const_mul 2).add (hm2.const_mul 2))
          fun ω ↦ by nlinarith [sq_nonneg (X u ω k - 2 * X 0 ω k)]
    _ = 2 * ∫ ω, (X u ω k - X 0 ω k) ^ 2 ∂P + 2 * ∫ ω, (X 0 ω k) ^ 2 ∂P := by
        rw [integral_add (hm1.const_mul 2) (hm2.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * C * T ^ (2 * H) + 2 * ∫ ω, (X 0 ω k) ^ 2 ∂P := by linarith

/-- Nelson–Bonami $L^q(P)$ moment bound for `InWienerChaos P deg Z` from `∫ Z^2 ∂P ≤ B^2`. -/
theorem integral_abs_rpow_le_of_chaos_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {deg : ℕ} {Z : Ω → ℝ} (hZ : InWienerChaos P deg Z)
    {q B : ℝ} (hq2 : 2 ≤ q) (hB0 : 0 ≤ B) (hsq : ∫ ω, (Z ω) ^ 2 ∂P ≤ B ^ 2) :
    ∫ ω, |Z ω| ^ q ∂P ≤ (((deg : ℝ) + 1) * (q - 1) ^ ((deg : ℝ) / 2) * B) ^ q := by
  have hq0 : 0 < q := by linarith
  have hhyp := hZ.rpow_integral_rpow_le_mul_rpow_integral_sq hq2
  have h2eq : ∫ ω, |Z ω| ^ (2 : ℝ) ∂P = ∫ ω, (Z ω) ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
  have hrp : (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) ≤ B := by
    rw [h2eq]
    exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsq (by norm_num)).trans_eq
      (by rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB0, Nat.cast_ofNat]; norm_num)
  have hid : ((∫ ω, |Z ω| ^ q ∂P) ^ (1 / q)) ^ q = ∫ ω, |Z ω| ^ q ∂P := by
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hq0.ne',
      Real.rpow_one]
  rw [← hid]
  refine Real.rpow_le_rpow (by positivity) (hhyp.trans ?_) hq0.le
  exact mul_le_mul_of_nonneg_left hrp
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))

/-- Every entry of `dyadicAnchoredStratMatrix d (X · ω) s t N` belongs to the second
inhomogeneous Gaussian process chaos. -/
theorem inProcessWienerChaos_dyadicAnchoredStratMatrix {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P)
    (s t : ℝ) (N : ℕ) (i j : Fin d) :
    InProcessWienerChaos (fun ti : ℝ × Fin d ↦ fun ω ↦ X ti.1 ω ti.2) P 2
      (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N i j) := by
  have hW := isGaussianProcess_coord hGP
  refine (InProcessWienerChaos.sum hW 2 (Finset.range (2 ^ N))
    (fun k ω ↦ (((X (dyadicPt s t N k) ω i - X s ω i) +
      (X (dyadicPt s t N (k + 1)) ω i - X s ω i)) / 2) *
      (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j)) fun k _ ↦ ?_).congr_ae
    (.of_forall fun ω ↦ by simp only [dyadicAnchoredStratMatrix_apply, Finset.sum_apply])
  let u₁ := dyadicPt s t N k; let u₂ := dyadicPt s t N (k + 1)
  refine ((((((InProcessWienerChaos.mul_eval hW (u₁, i) (u₂, j)).sub
      (InProcessWienerChaos.mul_eval hW (u₁, i) (u₁, j))).add
      ((InProcessWienerChaos.mul_eval hW (u₂, i) (u₂, j)).sub
        (InProcessWienerChaos.mul_eval hW (u₂, i) (u₁, j)))).sub
      ((InProcessWienerChaos.mul_eval hW (s, i) (u₂, j)).const_mul 2)).add
      ((InProcessWienerChaos.mul_eval hW (s, i) (u₁, j)).const_mul 2)).const_mul
      (1 / 2 : ℝ)).congr_ae (.of_forall fun ω ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

private lemma sum_range_mul_add {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i * b + j) =
      ∑ r ∈ Finset.range (a * b), f r := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

private lemma trap_sub_coarse_eq_sum (f g : ℝ → ℝ) (w : ℕ → ℝ) (m : ℕ) :
    (∑ l ∈ Finset.range m, ((f (w l) + f (w (l + 1))) / 2) * (g (w (l + 1)) - g (w l))) -
      ((f (w 0) + f (w m)) / 2) * (g (w m) - g (w 0)) =
    (1 / 2 : ℝ) * ∑ u ∈ Finset.range m, ∑ l ∈ Finset.range m,
      (if u < l then 1 else if l < u then -1 else (0 : ℝ)) *
        (f (w (u + 1)) - f (w u)) * (g (w (l + 1)) - g (w l)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (∑ l ∈ Finset.range (m + 1),
          ((f (w l) + f (w (l + 1))) / 2) * (g (w (l + 1)) - g (w l))) -
        ((f (w 0) + f (w (m + 1))) / 2) * (g (w (m + 1)) - g (w 0)) =
      ((∑ l ∈ Finset.range m, ((f (w l) + f (w (l + 1))) / 2) * (g (w (l + 1)) - g (w l))) -
        ((f (w 0) + f (w m)) / 2) * (g (w m) - g (w 0))) +
      (1 / 2 : ℝ) * ((f (w m) - f (w 0)) * (g (w (m + 1)) - g (w m)) -
        (f (w (m + 1)) - f (w m)) * (g (w m) - g (w 0))) by rw [Finset.sum_range_succ]; ring,
      ih, ← Finset.sum_range_sub (fun u ↦ f (w u)) m, ← Finset.sum_range_sub (fun l ↦ g (w l)) m]
    simp only [Finset.sum_range_succ, lt_irrefl, ↓reduceIte, zero_mul, add_zero]
    have hL : ∀ u ∈ Finset.range m, (if u < m then 1 else if m < u then -1 else (0 : ℝ)) *
        (f (w (u + 1)) - f (w u)) * (g (w (m + 1)) - g (w m)) =
        (f (w (u + 1)) - f (w u)) * (g (w (m + 1)) - g (w m)) := fun u hu ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hu)).elim, one_mul]
    have hR : ∀ l ∈ Finset.range m, (if m < l then 1 else if l < m then -1 else (0 : ℝ)) *
        (f (w (m + 1)) - f (w m)) * (g (w (l + 1)) - g (w l)) =
        -((f (w (m + 1)) - f (w m)) * (g (w (l + 1)) - g (w l))) := fun l hl ↦ by
      have hlt := Finset.mem_range.mp hl; simp only [not_lt.mpr hlt.le, hlt, ↓reduceIte]; ring
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl hL, Finset.sum_congr rfl hR,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring

private lemma step_alg_sq {H A_c Δ : ℝ} (hH : 1 / 3 < H) (hA : 0 ≤ A_c) (hΔ : 0 ≤ Δ) (K : ℕ) :
    A_c * Δ * (Δ / (2 : ℝ) ^ K) ^ (4 * H - 1) =
      (Real.sqrt A_c * Δ ^ (2 * H) * ((2 : ℝ) ^ (-((4 * H - 1) / 2))) ^ K) ^ 2 := by
  have hH0 : 0 < H := by linarith
  set q : ℝ := (2 : ℝ) ^ (-((4 * H - 1) / 2))
  have hq_sq : ((2 : ℝ) ^ K) ^ (-(4 * H - 1)) = (q ^ K) ^ 2 := by
    dsimp only [q]
    rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-((4 * H - 1) / 2))) K, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hpow : Δ * Δ ^ (4 * H - 1) = Δ ^ (2 * H * (2 : ℕ)) := by
    nth_rw 1 [← Real.rpow_one Δ]; rw [← Real.rpow_add' hΔ (by linarith)]; congr 1; push_cast; ring
  rw [Real.div_rpow hΔ (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
    hq_sq, mul_pow, mul_pow, Real.sq_sqrt hA, ← Real.rpow_natCast (Δ ^ (2 * H)) 2,
    ← Real.rpow_mul hΔ, mul_assoc A_c Δ, ← mul_assoc Δ, hpow, mul_assoc, ← mul_assoc]

private lemma dyadicStratLp_step_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P)
    {T C s t : ℝ} (hC0 : 0 ≤ C) (hsT : s ∈ Icc 0 T) (htT : t ∈ Icc 0 T) (hst : s ≤ t)
    (hinc : ∀ (k : Fin d), ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      ∫ ω, (X v ω k - X u ω k) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H))
    (hvar : ∀ k : Fin d,
      HasFiniteTwoDimPVar (1 / (2 * H)) (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω k * X uv.2 ω k ∂P)
        0 T 0 T ∧
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
        twoDimPVar (1 / (2 * H)) (fun uv : ℝ × ℝ ↦ ∫ ω, X uv.1 ω k * X uv.2 ω k ∂P)
          a b a b ^ (1 / (2 * H)) ≤ C * (b - a))
    {i j : Fin d} (hij : i ≠ j) :
    let q : ℝ := (2 : ℝ) ^ (-((4 * H - 1) / 2))
    let B₀ : ℝ := Real.sqrt (C ^ (3 - 1 / (2 * H)))
    let S_fn : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range (2 ^ N),
      (X (dyadicPt s t N k) ω i - X s ω i) *
        (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j)
    ∀ (hS : ∀ N : ℕ, MemLp (S_fn N) 2 P)
      (hStrat : ∀ N : ℕ, MemLp (fun ω ↦ dyadicAnchoredStratMatrix d (X · ω) s t N i j) 2 P),
      (∀ N : ℕ, dist ((hS N).toLp _) ((hS (N + 1)).toLp _) ≤ B₀ * (t - s) ^ (2 * H) * q ^ N) ∧
      (∀ N : ℕ, dist ((hStrat N).toLp _) ((hS N).toLp _) ≤
        (B₀ / 2) * (t - s) ^ (2 * H) * q ^ N) := by
  intro q B₀ S_fn hS hStrat
  have hH3 := hX.one_third_lt; have hH0 : 0 < H := by linarith
  set A_c : ℝ := C ^ (3 - 1 / (2 * H)); have hAc0 : 0 ≤ A_c := Real.rpow_nonneg hC0 _
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨fun N ↦ ?_, fun N ↦ ?_⟩
  · rw [dist_comm]; refine dist_toLp_two_le_of_integral_sq_le (hS (N + 1)) (hS N) (by positivity) ?_
    have htel : ∀ ω : Ω, S_fn (N + 1) ω - S_fn N ω = ∑ k ∈ Finset.range (2 ^ N),
        (X (dyadicPt s t (N + 1) (2 * k + 1)) ω i - X (dyadicPt s t (N + 1) (2 * k)) ω i) *
          (X (dyadicPt s t (N + 1) (2 * k + 2)) ω j -
            X (dyadicPt s t (N + 1) (2 * k + 1)) ω j) := fun ω ↦ by
      dsimp only [S_fn]; rw [show 2 ^ (N + 1) = 2 * 2 ^ N by rw [pow_succ, mul_comm],
        sum_range_two_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← dyadicPt_succ_two_mul s t N k, ← dyadicPt_succ_two_mul_add_two s t N k]; ring
    simp_rw [htel]
    have hbd := (integral_sq_offDiag_chain_le (δ := (t - s) / (2 : ℝ) ^ (N + 1))
      (m := 2 ^ (N + 1)) (m' := 2 ^ N) (σ₁ := fun k ↦ 2 * k) (σ₂ := fun k ↦ 2 * k + 1)
      hX hC0 hsT htT hst (div_nonneg (sub_nonneg.mpr hst) (by positivity)) hinc hvar hij
      ((monotone_dyadicPt hst (N + 1)).monotoneOn _) (fun r hr ↦ dyadicPt_mem_Icc hst (N + 1) hr)
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left zero_lt_two h) (fun r hr ↦ by rw [pow_succ]; linarith)
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left zero_lt_two (Nat.succ.inj h))
      (fun r hr ↦ by rw [pow_succ]; linarith)
      (fun r _ ↦ by rw [dyadicPt_succ_sub]) (fun r _ ↦ by rw [dyadicPt_succ_sub])).trans_eq
      (step_alg_sq hH3 hAc0 (sub_nonneg.mpr hst) (N + 1))
    exact hbd.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ N))
        (by positivity)))
  · refine dist_toLp_two_le_of_integral_sq_le (hStrat N) (hS N) (by positivity) ?_
    have hsub : ∀ ω : Ω, dyadicAnchoredStratMatrix d (X · ω) s t N i j - S_fn N ω =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ N),
          (X (dyadicPt s t N (k + 1)) ω i - X (dyadicPt s t N k) ω i) *
            (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j) := fun ω ↦ by
      simp only [dyadicAnchoredStratMatrix_apply, S_fn, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hsub, mul_pow, integral_const_mul]
    have hbd := integral_sq_offDiag_chain_le (δ := (t - s) / (2 : ℝ) ^ N)
      hX hC0 hsT htT hst (div_nonneg (sub_nonneg.mpr hst) (by positivity)) hinc hvar hij
      ((monotone_dyadicPt hst N).monotoneOn _) (fun r hr ↦ dyadicPt_mem_Icc hst N hr)
      (fun _ _ h ↦ h) (fun _ hr ↦ hr) (fun _ _ h ↦ h) (fun _ hr ↦ hr)
      (fun r _ ↦ by rw [dyadicPt_succ_sub]) (fun r _ ↦ by rw [dyadicPt_succ_sub])
    refine (mul_le_mul_of_nonneg_left hbd (sq_nonneg _)).trans_eq ?_
    rw [step_alg_sq hH3 hAc0 (sub_nonneg.mpr hst) N]; dsimp only [B₀]; ring

/-- Off-diagonal $L^2(P)$ Cauchy convergence of `dyadicAnchoredStratMatrix` on $[0, T]^2$ for
any `IsGaussianRoughProcess`: produces a uniform geometric convergence rate and $(t - s)^{2H}$
$L^2$-norm bound in `Lp ℝ 2 P`. -/
theorem offDiag_dyadicStrat_L2_convergence {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P) :
    ∃ limLp : ℝ → ℝ → Fin d → Fin d → Lp ℝ 2 P,
      ∀ T : ℝ, 0 ≤ T → ∃ B_lim B_tail : ℝ, 0 ≤ B_lim ∧ 0 ≤ B_tail ∧
        ∀ {s t : ℝ}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
          Tendsto (fun N : ℕ ↦
            (inProcessWienerChaos_dyadicAnchoredStratMatrix
              hX.isGaussianProcess s t N i j).2.1.toLp _) atTop (𝓝 (limLp s t i j)) ∧
          ‖limLp s t i j‖ ≤ B_lim * (t - s) ^ (2 * H) ∧
          ∀ N : ℕ, dist ((inProcessWienerChaos_dyadicAnchoredStratMatrix
              hX.isGaussianProcess s t N i j).2.1.toLp _) (limLp s t i j) ≤
            B_tail * (t - s) ^ (2 * H) * ((2 : ℝ) ^ (-((4 * H - 1) / 2))) ^ N := by
  classical
  have := hX.isProbabilityMeasure; have hH3 := hX.one_third_lt; have hH0 : 0 < H := by linarith
  have hW := isGaussianProcess_coord hX.isGaussianProcess
  let StratLp : ℝ → ℝ → Fin d → Fin d → ℕ → Lp ℝ 2 P := fun s t i j N ↦
    (inProcessWienerChaos_dyadicAnchoredStratMatrix hX.isGaussianProcess s t N i j).2.1.toLp _
  let limLp : ℝ → ℝ → Fin d → Fin d → Lp ℝ 2 P := fun s t i j ↦
    if Tendsto (StratLp s t i j) atTop (𝓝 (limUnder atTop (StratLp s t i j))) then
      limUnder atTop (StratLp s t i j) else 0
  let q : ℝ := (2 : ℝ) ^ (-((4 * H - 1) / 2))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨limLp, fun T hT ↦ ?_⟩; obtain ⟨C, hC0, hinc, hvar⟩ := hX.local_var_bound_of_nonneg hT
  let B₀ : ℝ := Real.sqrt (C ^ (3 - 1 / (2 * H)))
  let B_step : ℝ := 2 * B₀; let B_tail : ℝ := B_step / (1 - q) + B₀ / 2
  refine ⟨B_tail, B_tail, by positivity, by positivity, fun {s t} hsT htT hst {i j} hij ↦ ?_⟩
  let S_fn : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range (2 ^ N),
    (X (dyadicPt s t N k) ω i - X s ω i) *
      (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j)
  have hS_chaos : ∀ N : ℕ, InProcessWienerChaos _ P 2 (S_fn N) := fun N ↦
    (InProcessWienerChaos.sum hW 2 (Finset.range (2 ^ N))
      (fun k ω ↦ (X (dyadicPt s t N k) ω i - X s ω i) *
        (X (dyadicPt s t N (k + 1)) ω j - X (dyadicPt s t N k) ω j)) fun k _ ↦
      (((InProcessWienerChaos.mul_eval hW (dyadicPt s t N k, i) (dyadicPt s t N (k + 1), j)).sub
        (InProcessWienerChaos.mul_eval hW (s, i) (dyadicPt s t N (k + 1), j))).sub
        ((InProcessWienerChaos.mul_eval hW (dyadicPt s t N k, i) (dyadicPt s t N k, j)).sub
          (InProcessWienerChaos.mul_eval hW (s, i) (dyadicPt s t N k, j)))).congr_ae
        (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)).congr_ae
      (.of_forall fun ω ↦ by simp only [S_fn, Finset.sum_apply])
  let SLp : ℕ → Lp ℝ 2 P := fun N ↦ (hS_chaos N).2.1.toLp (S_fn N)
  have hSLp0 : SLp 0 = 0 := by
    apply Lp.ext; filter_upwards [(hS_chaos 0).2.1.coeFn_toLp] with ω hω
    rw [hω]; simp [S_fn, dyadicPt_zero]
  obtain ⟨hS_step, hdiff_N⟩ := dyadicStratLp_step_bound hX hC0 hsT htT hst hinc hvar hij
    (fun N ↦ (hS_chaos N).2.1)
    (fun N ↦ (inProcessWienerChaos_dyadicAnchoredStratMatrix hX.isGaussianProcess s t N i j).2.1)
  have hStrat_step : ∀ N : ℕ, dist (StratLp s t i j N) (StratLp s t i j (N + 1)) ≤
      B_step * (t - s) ^ (2 * H) * q ^ N := fun N ↦ by
    have hd3 : dist (SLp (N + 1)) (StratLp s t i j (N + 1)) ≤
        (B₀ / 2) * (t - s) ^ (2 * H) * q ^ (N + 1) := by rw [dist_comm]; exact hdiff_N (N + 1)
    have hle : (B₀ / 2) * (t - s) ^ (2 * H) * q ^ (N + 1) ≤
        (B₀ / 2) * (t - s) ^ (2 * H) * q ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ N)) (by positivity)
    dsimp only [B_step]
    linarith [dist_triangle (StratLp s t i j N) (SLp N) (StratLp s t i j (N + 1)),
      dist_triangle (SLp N) (SLp (N + 1)) (StratLp s t i j (N + 1)),
      hdiff_N N, hS_step N, hd3, hle]
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q (B_step * (t - s) ^ (2 * H)) hq1 hStrat_step)
  have hL_eq : limLp s t i j = L₀ := by
    have hex : Tendsto (StratLp s t i j) atTop (𝓝 (limUnder atTop (StratLp s t i j))) :=
      hL₀.limUnder_eq ▸ hL₀
    dsimp only [limLp]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hex).elim]
    exact tendsto_nhds_unique hex hL₀
  rw [hL_eq]
  have htail_N : ∀ N : ℕ, dist (StratLp s t i j N) L₀ ≤
      (B_step / (1 - q)) * (t - s) ^ (2 * H) * q ^ N := fun N ↦
    (dist_le_of_le_geometric_of_tendsto q (B_step * (t - s) ^ (2 * H)) hq1 hStrat_step
      hL₀ N).trans_eq (by ring)
  have hnorm0 : ‖StratLp s t i j 0‖ ≤ (B₀ / 2) * (t - s) ^ (2 * H) := by
    have h0 := hdiff_N 0; change dist (StratLp s t i j 0) (SLp 0) ≤ _ at h0
    simpa only [hSLp0, dist_zero_right, pow_zero, mul_one] using h0
  have hnorm_lim : ‖L₀‖ ≤ B_tail * (t - s) ^ (2 * H) := by
    have h0 := htail_N 0; rw [pow_zero, mul_one, dist_comm, dist_eq_norm] at h0
    have htri : ‖L₀‖ ≤ ‖L₀ - StratLp s t i j 0‖ + ‖StratLp s t i j 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (L₀ - StratLp s t i j 0) (StratLp s t i j 0)
    dsimp only [B_tail]; linarith
  exact ⟨hL₀, hnorm_lim, fun N ↦ (htail_N N).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    (by positivity))⟩

private lemma trap_term_chaos_mem {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P) (u v : ℝ)
    (i j : Fin d) (N k : ℕ) : InProcessWienerChaos (fun ti : ℝ × Fin d ↦ fun ω ↦ X ti.1 ω ti.2)
      P 2 (fun ω ↦ ((X (dyadicPt u v N k) ω i + X (dyadicPt u v N (k + 1)) ω i) / 2) *
        (X (dyadicPt u v N (k + 1)) ω j - X (dyadicPt u v N k) ω j)) := by
  have hW := isGaussianProcess_coord hGP
  let u₁ := dyadicPt u v N k; let u₂ := dyadicPt u v N (k + 1)
  exact ((((InProcessWienerChaos.mul_eval hW (u₁, i) (u₂, j)).add
    (InProcessWienerChaos.mul_eval hW (u₂, i) (u₂, j))).sub
    ((InProcessWienerChaos.mul_eval hW (u₁, i) (u₁, j)).add
      (InProcessWienerChaos.mul_eval hW (u₂, i) (u₁, j)))).const_mul (1 / 2 : ℝ)).congr_ae
    (.of_forall fun ω ↦ by simp only [Pi.sub_apply, Pi.add_apply]; ring)

private lemma coordMul_eval_sq_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P)
    {T C M_a : ℝ} (hC0 : 0 ≤ C) (hMa0 : 0 ≤ M_a)
    (hinc : ∀ (k : Fin d), ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      ∫ ω, (X v ω k - X u ω k) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H))
    {i j : Fin d} (hij : i ≠ j) {u₁ u₂ v : ℝ} (hu₁ : u₁ ∈ Icc 0 T) (hu₂ : u₂ ∈ Icc 0 T)
    (hMj : ∫ ω, (X v ω j) ^ 2 ∂P ≤ M_a) :
    ∫ ω, (X u₁ ω i * X v ω j - X u₂ ω i * X v ω j) ^ 2 ∂P ≤
      (Real.sqrt (C * M_a) * |u₁ - u₂| ^ H) ^ 2 := by
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - x 1) ^ 2
  let g : (Fin 1 → ℝ) → ℝ := fun y ↦ (y 0) ^ 2
  rw [integral_congr_ae (.of_forall fun ω ↦ show (X u₁ ω i * X v ω j - X u₂ ω i * X v ω j) ^ 2 =
      f (fun a ↦ X (![u₁, u₂] a) ω i) * g (fun b ↦ X (![v] b) ω j) by simp [f, g]; ring),
    integral_mul_coord_poly_eq hX.isGaussianProcess hX.measurable_eval hX.integral_eval
      hX.integral_mul_offDiag hij ![u₁, u₂] ![v] (by fun_prop) (by fun_prop)]
  simp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hinc_abs : ∫ ω, (X u₁ ω i - X u₂ ω i) ^ 2 ∂P ≤ C * |u₁ - u₂| ^ (2 * H) := by
    rcases le_total u₁ u₂ with hle | hge
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      simpa only [sub_sq_comm] using hinc i u₁ hu₁ u₂ hu₂ hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; exact hinc i u₂ hu₂ u₁ hu₁ hge
  calc (∫ ω, (X u₁ ω i - X u₂ ω i) ^ 2 ∂P) * ∫ ω, (X v ω j) ^ 2 ∂P
      ≤ (C * |u₁ - u₂| ^ (2 * H)) * M_a :=
        mul_le_mul hinc_abs hMj (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = (Real.sqrt (C * M_a) * |u₁ - u₂| ^ H) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hC0 hMa0), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]; ring_nf

private lemma coord_prod_lp_tendsto {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P)
    {T C M_i M_j : ℝ} (hC0 : 0 ≤ C) (hMi0 : 0 ≤ M_i) (hMj0 : 0 ≤ M_j)
    (hinc : ∀ (k : Fin d), ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v →
      ∫ ω, (X v ω k - X u ω k) ^ 2 ∂P ≤ C * (v - u) ^ (2 * H))
    {i j : Fin d} (hij : i ≠ j) (hMi : ∀ u ∈ Icc 0 T, ∫ ω, (X u ω i) ^ 2 ∂P ≤ M_i)
    (hMj : ∀ u ∈ Icc 0 T, ∫ ω, (X u ω j) ^ 2 ∂P ≤ M_j) (u_seq v_seq : ℕ → ℝ) (u v : ℝ)
    (hu_mem : ∀ n, u_seq n ∈ Icc 0 T) (hv_mem : ∀ n, v_seq n ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (hv : v ∈ Icc 0 T) (hu_t : Tendsto u_seq atTop (𝓝 u)) (hv_t : Tendsto v_seq atTop (𝓝 v)) :
    let hW := isGaussianProcess_coord hX.isGaussianProcess
    Tendsto (fun n ↦ (InProcessWienerChaos.mul_eval hW (u_seq n, i) (v_seq n, j)).2.1.toLp _)
      atTop (𝓝 ((InProcessWienerChaos.mul_eval hW (u, i) (v, j)).2.1.toLp _)) := by
  intro hW; have hH3 := hX.one_third_lt; have hH0 : 0 < H := by linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : ∀ {s : ℕ → ℝ} {a : ℝ}, Tendsto s atTop (𝓝 a) →
      Tendsto (fun n ↦ |s n - a| ^ H) atTop (𝓝 0) := fun ht ↦ by
    simpa [Real.zero_rpow hH0.ne'] using
      (tendsto_iff_norm_sub_tendsto_zero.mp ht).rpow_const (Or.inr hH0.le)
  have hb_tend : Tendsto (fun n ↦ Real.sqrt (C * M_j) * |u_seq n - u| ^ H +
      Real.sqrt (C * M_i) * |v_seq n - v| ^ H) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((h0 hu_t).const_mul (Real.sqrt (C * M_j))).add ((h0 hv_t).const_mul (Real.sqrt (C * M_i)))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hb_tend; rw [← dist_eq_norm]
  refine (dist_triangle _ ((InProcessWienerChaos.mul_eval hW (u, i) (v_seq n, j)).2.1.toLp _)
    _).trans (add_le_add (dist_toLp_two_le_of_integral_sq_le _ _ (by positivity)
      (coordMul_eval_sq_le hX hC0 hMj0 hinc hij (hu_mem n) hu (hMj _ (hv_mem n))))
    (dist_toLp_two_le_of_integral_sq_le _ _ (by positivity) ?_))
  simpa only [mul_comm (X u _ i)] using
    coordMul_eval_sq_le hX hC0 hMi0 hinc hij.symm (hv_mem n) hv (hMi u hu)

private lemma coordMul_sub_toLp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P) (u v : ℝ)
    (i j : Fin d) :
    let hW := isGaussianProcess_coord hGP
    (((InProcessWienerChaos.mul_eval hW (u, i) (v, j)).sub
      (InProcessWienerChaos.mul_eval hW (u, i) (u, j))).2.1.toLp _) =
    (InProcessWienerChaos.mul_eval hW (u, i) (v, j)).2.1.toLp _ -
      (InProcessWienerChaos.mul_eval hW (u, i) (u, j)).2.1.toLp _ := by
  intro hW; apply Lp.ext
  let hm1 := (InProcessWienerChaos.mul_eval hW (u, i) (v, j)).2.1
  let hm2 := (InProcessWienerChaos.mul_eval hW (u, i) (u, j)).2.1
  let hsub := ((InProcessWienerChaos.mul_eval hW (u, i) (v, j)).sub
    (InProcessWienerChaos.mul_eval hW (u, i) (u, j))).2.1
  filter_upwards [hsub.coeFn_toLp, Lp.coeFn_sub (hm1.toLp _) (hm2.toLp _),
    hm1.coeFn_toLp, hm2.coeFn_toLp] with ω h1 h2 h3 h4
  dsimp only [Pi.sub_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

private noncomputable def uTrapFn {d : ℕ} (X : ℝ → Fin d → ℝ) (s t : ℝ) (N : ℕ)
    (i j : Fin d) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ N), ((X (dyadicPt s t N k) i + X (dyadicPt s t N (k + 1)) i) / 2) *
    (X (dyadicPt s t N (k + 1)) j - X (dyadicPt s t N k) j)

private lemma uTrap_memLp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P)
    (s t : ℝ) (i j : Fin d) (N : ℕ) : MemLp (fun ω ↦ uTrapFn (X · ω) s t N i j) 2 P :=
  (InProcessWienerChaos.sum (isGaussianProcess_coord hGP) 2 (Finset.range (2 ^ N)) _
    fun k _ ↦ trap_term_chaos_mem hGP s t i j N k).2.1.ae_eq
    (.of_forall fun _ ↦ by simp only [uTrapFn, Finset.sum_apply])

private lemma uTrap_toLp_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hGP : IsGaussianProcess X P)
    (u v : ℝ) (i j : Fin d) (N : ℕ) :
    let hW := isGaussianProcess_coord hGP
    (uTrap_memLp hGP u v i j N).toLp (fun ω ↦ uTrapFn (X · ω) u v N i j) =
      (((InProcessWienerChaos.mul_eval hW (u, i) (v, j)).sub
        (InProcessWienerChaos.mul_eval hW (u, i) (u, j))).2.1.toLp _) +
      (inProcessWienerChaos_dyadicAnchoredStratMatrix hGP u v N i j).2.1.toLp _ := by
  intro hW; apply Lp.ext
  let hsub := ((InProcessWienerChaos.mul_eval hW (u, i) (v, j)).sub
    (InProcessWienerChaos.mul_eval hW (u, i) (u, j))).2.1
  filter_upwards [(uTrap_memLp hGP u v i j N).coeFn_toLp,
    Lp.coeFn_add _ ((inProcessWienerChaos_dyadicAnchoredStratMatrix hGP u v N i j).2.1.toLp _),
    hsub.coeFn_toLp,
    (inProcessWienerChaos_dyadicAnchoredStratMatrix hGP u v N i j).2.1.coeFn_toLp] with
    ω h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  dsimp only [Pi.sub_apply, uTrapFn, dyadicAnchoredStratMatrix_apply]
  have htel : X u ω i * X v ω j - X u ω i * X u ω j = ∑ k ∈ Finset.range (2 ^ N),
      X u ω i * (X (dyadicPt u v N (k + 1)) ω j - X (dyadicPt u v N k) ω j) := by
    rw [← mul_sub, ← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ X (dyadicPt u v N k) ω j),
      dyadicPt_two_pow, dyadicPt_zero]
  rw [htel, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma offDiag_trap_subdiv_dist_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P)
    {s δ₀ : ℝ} {m : ℕ} (hs : 0 ≤ s) (hδ₀ : 0 ≤ δ₀) (hm0 : m ≠ 0) {i j : Fin d} (hij : i ≠ j) :
    let T : ℝ := s + (m : ℝ) * δ₀
    let Fine : ℕ → Ω → ℝ := fun N ω ↦ ∑ p ∈ Finset.range m,
      uTrapFn (X · ω) (s + (p : ℝ) * δ₀) (s + ((p + 1 : ℕ) : ℝ) * δ₀) N i j
    ∃ B_m : ℝ, 0 ≤ B_m ∧ ∀ N : ℕ,
      (hFine : MemLp (Fine N) 2 P) → (hCoarse : MemLp (fun ω ↦ uTrapFn (X · ω) s T N i j) 2 P) →
      dist (hFine.toLp _) (hCoarse.toLp _) ≤ B_m * ((2 : ℝ) ^ (-((4 * H - 1) / 2))) ^ N := by
  intro T Fine; have hH3 := hX.one_third_lt; have hH0 : 0 < H := by linarith
  have hW := isGaussianProcess_coord hX.isGaussianProcess
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hsT : s ≤ T := by dsimp only [T]; nlinarith
  obtain ⟨C, hC0, hinc, hvar⟩ := hX.local_var_bound_of_nonneg hT
  set A_c : ℝ := C ^ (3 - 1 / (2 * H)); have hAc0 : 0 ≤ A_c := Real.rpow_nonneg hC0 _
  let q : ℝ := (2 : ℝ) ^ (-((4 * H - 1) / 2))
  let B_m : ℝ := (1 / 2 : ℝ) * ((m : ℝ) ^ 2) * (Real.sqrt A_c * T ^ (2 * H))
  refine ⟨B_m, by positivity, fun N hFine hCoarse ↦ ?_⟩
  let w : ℕ → ℝ := fun r ↦ s + (r : ℝ) * (δ₀ / (2 : ℝ) ^ N)
  have hstep : 0 ≤ δ₀ / (2 : ℝ) ^ N := by positivity
  have hw_mono : MonotoneOn w (Iic (m * 2 ^ N)) := fun a _ b _ hab ↦ by
    dsimp only [w]; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hstep]
  have hw_mem : ∀ r ≤ m * 2 ^ N, w r ∈ Icc s T := fun r hr ↦
    ⟨by dsimp only [w]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) hstep), by
      dsimp only [w, T]; have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hr' : (r : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ N := by exact_mod_cast hr
      calc s + (r : ℝ) * (δ₀ / (2 : ℝ) ^ N)
          ≤ s + ((m : ℝ) * (2 : ℝ) ^ N) * (δ₀ / (2 : ℝ) ^ N) := by
            linarith [mul_le_mul_of_nonneg_right hr' hstep]
        _ = s + (m : ℝ) * δ₀ := by field_simp⟩
  have hw_block : ∀ p l : ℕ,
      dyadicPt (s + (p : ℝ) * δ₀) (s + ((p + 1 : ℕ) : ℝ) * δ₀) N l = w (p * 2 ^ N + l) :=
    fun p l ↦ by simp only [dyadicPt_def, w]; push_cast; field_simp; ring
  have hw_k0 : ∀ k : ℕ, w (k * m) = dyadicPt s T N k := fun k ↦ by
    simp only [dyadicPt_def, w, T]; push_cast; field_simp; ring
  have hw_km : ∀ k : ℕ, w (k * m + m) = dyadicPt s T N (k + 1) := fun k ↦ by
    rw [show w (k * m + m) = w ((k + 1) * m) by congr 1; ring, hw_k0]
  let pairSum : ℕ → ℕ → Ω → ℝ := fun u l ω ↦ ∑ k ∈ Finset.range (2 ^ N),
    (X (w (k * m + (u + 1))) ω i - X (w (k * m + u)) ω i) *
      (X (w (k * m + (l + 1))) ω j - X (w (k * m + l)) ω j)
  have hdiff_eq : ∀ ω : Ω, Fine N ω - uTrapFn (X · ω) s T N i j =
      (1 / 2 : ℝ) * ∑ u ∈ Finset.range m, ∑ l ∈ Finset.range m,
        (if u < l then 1 else if l < u then -1 else (0 : ℝ)) * pairSum u l ω := fun ω ↦ by
    have hFine_grid : Fine N ω = ∑ r ∈ Finset.range (m * 2 ^ N),
        ((X (w r) ω i + X (w (r + 1)) ω i) / 2) * (X (w (r + 1)) ω j - X (w r) ω j) := by
      dsimp only [Fine, uTrapFn]; simp_rw [hw_block, ← Nat.add_assoc]
      exact sum_range_mul_add m (2 ^ N) fun r ↦
        ((X (w r) ω i + X (w (r + 1)) ω i) / 2) * (X (w (r + 1)) ω j - X (w r) ω j)
    have hCoarse_grid : uTrapFn (X · ω) s T N i j = ∑ k ∈ Finset.range (2 ^ N),
        ((X (w (k * m)) ω i + X (w (k * m + m)) ω i) / 2) *
          (X (w (k * m + m)) ω j - X (w (k * m)) ω j) := by
      dsimp only [uTrapFn]; simp_rw [hw_k0, hw_km]
    rw [hFine_grid, hCoarse_grid, Nat.mul_comm m (2 ^ N), ← sum_range_mul_add (2 ^ N) m,
      ← Finset.sum_sub_distrib]
    have hblk : ∀ k : ℕ, (∑ l ∈ Finset.range m,
          ((X (w (k * m + l)) ω i + X (w (k * m + l + 1)) ω i) / 2) *
            (X (w (k * m + l + 1)) ω j - X (w (k * m + l)) ω j)) -
        ((X (w (k * m)) ω i + X (w (k * m + m)) ω i) / 2) *
          (X (w (k * m + m)) ω j - X (w (k * m)) ω j) =
        (1 / 2 : ℝ) * ∑ u ∈ Finset.range m, ∑ l ∈ Finset.range m,
          (if u < l then 1 else if l < u then -1 else (0 : ℝ)) *
            (X (w (k * m + (u + 1))) ω i - X (w (k * m + u)) ω i) *
              (X (w (k * m + (l + 1))) ω j - X (w (k * m + l)) ω j) := fun k ↦ by
      simpa only [Nat.add_zero, Nat.add_assoc] using trap_sub_coarse_eq_sum
        (fun x ↦ X x ω i) (fun x ↦ X x ω j) (fun l ↦ w (k * m + l)) m
    simp_rw [hblk, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpair_mem : ∀ u l : ℕ, MemLp (pairSum u l) 2 P := fun u l ↦
    ((InProcessWienerChaos.sum hW 2 (Finset.range (2 ^ N))
      (fun k ω ↦ (X (w (k * m + (u + 1))) ω i - X (w (k * m + u)) ω i) *
        (X (w (k * m + (l + 1))) ω j - X (w (k * m + l)) ω j)) fun k _ ↦
      (((InProcessWienerChaos.mul_eval hW (w (k * m + (u + 1)), i) (w (k * m + (l + 1)), j)).sub
        (InProcessWienerChaos.mul_eval hW (w (k * m + u), i) (w (k * m + (l + 1)), j))).sub
        ((InProcessWienerChaos.mul_eval hW (w (k * m + (u + 1)), i) (w (k * m + l), j)).sub
          (InProcessWienerChaos.mul_eval hW (w (k * m + u), i) (w (k * m + l), j)))).congr_ae
        (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)).congr_ae
      (.of_forall fun ω ↦ by simp only [pairSum, Finset.sum_apply])).2.1
  have hpair_bd : ∀ u ∈ Finset.range m, ∀ l ∈ Finset.range m,
      ∫ ω, (pairSum u l ω) ^ 2 ∂P ≤ (Real.sqrt A_c * T ^ (2 * H) * q ^ N) ^ 2 := fun u hu l hl ↦ by
    have hu' := Finset.mem_range.mp hu; have hl' := Finset.mem_range.mp hl
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hδ_le : δ₀ / (2 : ℝ) ^ N ≤ T / (2 : ℝ) ^ N :=
      div_le_div_of_nonneg_right (by dsimp only [T]; nlinarith) (by positivity)
    exact (integral_sq_offDiag_chain_le (δ := T / (2 : ℝ) ^ N) (s := s) (t := T)
      (m := m * 2 ^ N) (m' := 2 ^ N) (σ₁ := fun k ↦ k * m + u) (σ₂ := fun k ↦ k * m + l)
      hX hC0 ⟨hs, hsT⟩ ⟨hT, le_rfl⟩ hsT (div_nonneg hT (by positivity)) hinc hvar hij
      hw_mono hw_mem
      (fun a b hab ↦ Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm0) (Nat.add_right_cancel hab))
      (fun k hk ↦ by nlinarith)
      (fun a b hab ↦ Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hm0) (Nat.add_right_cancel hab))
      (fun k hk ↦ by nlinarith)
      (fun k _ ↦ by dsimp only [w]; push_cast; linarith)
      (fun k _ ↦ by dsimp only [w]; push_cast; linarith)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self T hs) (by positivity))
        (by positivity)).trans_eq (step_alg_sq hH3 hAc0 hT N))
  refine dist_toLp_two_le_of_integral_sq_le hFine hCoarse (by positivity) ?_
  let S_m := Finset.range m ×ˢ Finset.range m
  let coeff : ℕ × ℕ → ℝ := fun ul ↦ if ul.1 < ul.2 then 1 else if ul.2 < ul.1 then -1 else 0
  have hpt_sq : ∀ ω : Ω, (Fine N ω - uTrapFn (X · ω) s T N i j) ^ 2 ≤
      (1 / 4 : ℝ) * ((m : ℝ) ^ 2) * ∑ ul ∈ S_m, (pairSum ul.1 ul.2 ω) ^ 2 := fun ω ↦ by
    rw [hdiff_eq, ← Finset.sum_product (Finset.range m) (Finset.range m)
      (fun ul : ℕ × ℕ ↦ coeff ul * pairSum ul.1 ul.2 ω)]
    have hcs : (∑ ul ∈ S_m, coeff ul * pairSum ul.1 ul.2 ω) ^ 2 ≤
        (S_m.card : ℝ) * ∑ ul ∈ S_m, (coeff ul * pairSum ul.1 ul.2 ω) ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq S_m (fun _ ↦ 1) (fun ul ↦ coeff ul * pairSum ul.1 ul.2 ω)
    have hsum_le : ∑ ul ∈ S_m, (coeff ul * pairSum ul.1 ul.2 ω) ^ 2 ≤
        ∑ ul ∈ S_m, (pairSum ul.1 ul.2 ω) ^ 2 := Finset.sum_le_sum fun ul _ ↦ by
      rw [mul_pow]; refine mul_le_of_le_one_left (sq_nonneg _) ?_
      dsimp only [coeff]; split_ifs <;> norm_num
    have hcard : (S_m.card : ℝ) = (m : ℝ) ^ 2 := by simp [S_m, Finset.card_product]; ring
    rw [mul_pow, ← hcard]; nlinarith [hcs, hsum_le]
  exact ((integral_mono ((hFine.sub hCoarse).integrable_sq)
    ((integrable_finsetSum S_m fun ul _ ↦ (hpair_mem ul.1 ul.2).integrable_sq).const_mul _)
    hpt_sq).trans_eq (by rw [integral_const_mul, integral_finsetSum S_m
      fun ul _ ↦ (hpair_mem ul.1 ul.2).integrable_sq])).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ul hul ↦ hpair_bd ul.1
      (Finset.mem_product.mp hul).1 ul.2 (Finset.mem_product.mp hul).2) (by positivity)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_product, Finset.card_range,
        nsmul_eq_mul, Nat.cast_mul]; dsimp only [B_m]; ring))

private lemma dyadicPt_mem_Icc_of_le {u v T : ℝ} {N r : ℕ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hvT : v ≤ T) (hr : r ≤ 2 ^ N) : dyadicPt u v N r ∈ Icc 0 T :=
  ⟨by dsimp only [dyadicPt_def]; positivity, by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hm : (r : ℝ) * ((v - u) / (2 : ℝ) ^ N) ≤ v - u := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right (sub_nonneg.mpr huv)
        ((div_le_one hpos).mpr (by exact_mod_cast hr))
    rw [dyadicPt_def]; linarith⟩

private lemma uTrap_toLp_tendsto {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P)
    {T : ℝ} {i j : Fin d}
    (hprod : ∀ (u_s v_s : ℕ → ℝ) (u v : ℝ), (∀ n, u_s n ∈ Icc 0 T) → (∀ n, v_s n ∈ Icc 0 T) →
      u ∈ Icc 0 T → v ∈ Icc 0 T → Tendsto u_s atTop (𝓝 u) → Tendsto v_s atTop (𝓝 v) →
      Tendsto (fun n ↦ (InProcessWienerChaos.mul_eval (isGaussianProcess_coord hX.isGaussianProcess)
        (u_s n, i) (v_s n, j)).2.1.toLp _) atTop
        (𝓝 ((InProcessWienerChaos.mul_eval (isGaussianProcess_coord hX.isGaussianProcess)
          (u, i) (v, j)).2.1.toLp _)))
    {s_n t_n : ℕ → ℝ} {s t : ℝ} (hs_m : ∀ n, s_n n ∈ Icc 0 T) (ht_m : ∀ n, t_n n ∈ Icc 0 T)
    (hst_n : ∀ n, s_n n ≤ t_n n) (hs_T : s ∈ Icc 0 T) (ht_T : t ∈ Icc 0 T) (hst : s ≤ t)
    (hs_t : Tendsto s_n atTop (𝓝 s)) (ht_t : Tendsto t_n atTop (𝓝 t)) (N : ℕ) :
    Tendsto (fun n ↦ (uTrap_memLp hX.isGaussianProcess (s_n n) (t_n n) i j N).toLp _)
      atTop (𝓝 ((uTrap_memLp hX.isGaussianProcess s t i j N).toLp _)) := by
  have hW := isGaussianProcess_coord hX.isGaussianProcess
  let termLp : ℝ → ℝ → Lp ℝ 2 P := fun u₁ u₂ ↦
    (1 / 2 : ℝ) • (((InProcessWienerChaos.mul_eval hW (u₁, i) (u₂, j)).2.1.toLp _) +
      ((InProcessWienerChaos.mul_eval hW (u₂, i) (u₂, j)).2.1.toLp _) -
      ((InProcessWienerChaos.mul_eval hW (u₁, i) (u₁, j)).2.1.toLp _) -
      ((InProcessWienerChaos.mul_eval hW (u₂, i) (u₁, j)).2.1.toLp _))
  have hUTrap_sum : ∀ u v : ℝ, (uTrap_memLp hX.isGaussianProcess u v i j N).toLp
      (fun ω ↦ uTrapFn (X · ω) u v N i j) = ∑ k ∈ Finset.range (2 ^ N),
        termLp (dyadicPt u v N k) (dyadicPt u v N (k + 1)) := fun u v ↦ by
    apply Lp.ext
    have hcoe : ∀ k : ℕ, (termLp (dyadicPt u v N k) (dyadicPt u v N (k + 1)) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ ((X (dyadicPt u v N k) ω i + X (dyadicPt u v N (k + 1)) ω i) / 2) *
          (X (dyadicPt u v N (k + 1)) ω j - X (dyadicPt u v N k) ω j) := fun k ↦ by
      let m12 := (InProcessWienerChaos.mul_eval hW (dyadicPt u v N k, i)
        (dyadicPt u v N (k + 1), j)).2.1
      let m22 := (InProcessWienerChaos.mul_eval hW (dyadicPt u v N (k + 1), i)
        (dyadicPt u v N (k + 1), j)).2.1
      let m11 := (InProcessWienerChaos.mul_eval hW (dyadicPt u v N k, i)
        (dyadicPt u v N k, j)).2.1
      let m21 := (InProcessWienerChaos.mul_eval hW (dyadicPt u v N (k + 1), i)
        (dyadicPt u v N k, j)).2.1
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (m12.toLp _ + m22.toLp _ - m11.toLp _ - m21.toLp _),
        Lp.coeFn_sub (m12.toLp _ + m22.toLp _ - m11.toLp _) (m21.toLp _),
        Lp.coeFn_sub (m12.toLp _ + m22.toLp _) (m11.toLp _), Lp.coeFn_add (m12.toLp _) (m22.toLp _),
        m12.coeFn_toLp, m22.coeFn_toLp, m11.coeFn_toLp, m21.coeFn_toLp]
        with ω hsm hsb1 hsb2 had h1 h2 h3 h4
      rw [hsm, Pi.smul_apply, hsb1, Pi.sub_apply, hsb2, Pi.sub_apply, had, Pi.add_apply,
        h1, h2, h3, h4, smul_eq_mul]; ring
    filter_upwards [(uTrap_memLp hX.isGaussianProcess u v i j N).coeFn_toLp,
      Lp.coeFn_fun_finsetSum (Finset.range (2 ^ N))
        (fun k ↦ termLp (dyadicPt u v N k) (dyadicPt u v N (k + 1))),
      (ae_ball_iff (Finset.range (2 ^ N)).countable_toSet).mpr fun k _ ↦ hcoe k] with ω h1 h2 h3
    rw [h1, h2]; exact Finset.sum_congr rfl fun k hk ↦ (h3 k hk).symm
  simp_rw [hUTrap_sum]
  have hd_tend : ∀ r : ℕ,
      Tendsto (fun n ↦ dyadicPt (s_n n) (t_n n) N r) atTop (𝓝 (dyadicPt s t N r)) := fun r ↦ by
    simp only [dyadicPt_def]
    exact hs_t.add (tendsto_const_nhds.mul ((ht_t.sub hs_t).div_const _))
  refine tendsto_finsetSum (Finset.range (2 ^ N)) fun k hk ↦ ?_; have hk' := Finset.mem_range.mp hk
  have hA := fun n ↦ dyadicPt_mem_Icc_of_le (hs_m n).1 (hst_n n) (ht_m n).2 hk'.le
  have hB := fun n ↦ dyadicPt_mem_Icc_of_le (hs_m n).1 (hst_n n) (ht_m n).2 hk'
  have hA' := dyadicPt_mem_Icc_of_le hs_T.1 hst ht_T.2 hk'.le
  have hB' := dyadicPt_mem_Icc_of_le hs_T.1 hst ht_T.2 hk'
  exact ((((hprod _ _ _ _ hA hB hA' hB' (hd_tend k) (hd_tend (k + 1))).add
    (hprod _ _ _ _ hB hB hB' hB' (hd_tend (k + 1)) (hd_tend (k + 1)))).sub
    (hprod _ _ _ _ hA hA hA' hA' (hd_tend k) (hd_tend k))).sub
    (hprod _ _ _ _ hB hA hB' hA' (hd_tend (k + 1)) (hd_tend k))).const_smul (1 / 2 : ℝ)

private lemma offDiag_unanchored_L2_cont_floor {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P)
    (limLp : ℝ → ℝ → Fin d → Fin d → Lp ℝ 2 P)
    (hconv : ∀ T : ℝ, 0 ≤ T → ∃ B_lim B_tail : ℝ, 0 ≤ B_lim ∧ 0 ≤ B_tail ∧
      ∀ {s t : ℝ}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
        Tendsto (fun N : ℕ ↦
          (inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.toLp _) atTop (𝓝 (limLp s t i j)) ∧
        ‖limLp s t i j‖ ≤ B_lim * (t - s) ^ (2 * H) ∧
        ∀ N : ℕ, dist ((inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.toLp _) (limLp s t i j) ≤
          B_tail * (t - s) ^ (2 * H) * ((2 : ℝ) ^ (-((4 * H - 1) / 2))) ^ N)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {i j : Fin d} (hij : i ≠ j) :
    let hW := isGaussianProcess_coord hX.isGaussianProcess
    let ULp : ℝ → ℝ → Lp ℝ 2 P := fun u v ↦
      (((InProcessWienerChaos.mul_eval hW (u, i) (v, j)).sub
        (InProcessWienerChaos.mul_eval hW (u, i) (u, j))).2.1.toLp _) + limLp u v i j
    Tendsto (fun n : ℕ ↦ ULp ((⌊s * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n)
      ((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 (ULp s t)) := by
  intro hW ULp
  have := hX.isProbabilityMeasure; have hH3 := hX.one_third_lt; have hH0 : 0 < H := by linarith
  let q : ℝ := (2 : ℝ) ^ (-((4 * H - 1) / 2))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let T : ℝ := t + 1; have hT : 0 < T := by dsimp only [T]; linarith
  obtain ⟨C, hC0, hinc, _⟩ := hX.local_var_bound T hT
  obtain ⟨_, B_tail, _, _, hconv_T⟩ := hconv T hT.le
  obtain ⟨M_i, hMi0, hMi⟩ :=
    integral_coord_sq_le_of_var_le hX.isGaussianProcess hH0 hC0 hT.le i (hinc i)
  obtain ⟨M_j, hMj0, hMj⟩ :=
    integral_coord_sq_le_of_var_le hX.isGaussianProcess hH0 hC0 hT.le j (hinc j)
  let s_n : ℕ → ℝ := fun n ↦ (⌊s * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n
  let t_n : ℕ → ℝ := fun n ↦ (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n
  have hs_n_mem : ∀ n : ℕ, s_n n ∈ Icc 0 T := fun n ↦ ⟨by dsimp only [s_n]; positivity,
    ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))).trans
      (by dsimp only [T]; linarith)⟩
  have ht_n_mem : ∀ n : ℕ, t_n n ∈ Icc 0 T := fun n ↦ ⟨by dsimp only [t_n]; positivity,
    ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg (hs.trans hst)
      (by positivity)))).trans (by dsimp only [T]; linarith)⟩
  have hst_n : ∀ n : ℕ, s_n n ≤ t_n n := fun n ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity))))
    (by positivity)
  have hs_tend := tendsto_floor_div_two_pow hs
  have ht_tend := tendsto_floor_div_two_pow (hs.trans hst)
  have hprod := fun (u_s v_s : ℕ → ℝ) (u v : ℝ) hu_m hv_m hu hv hut hvt ↦
    coord_prod_lp_tendsto hX hC0 hMi0 hMj0 hinc hij hMi hMj u_s v_s u v hu_m hv_m hu hv hut hvt
  have hlim_tend : Tendsto (fun n ↦ limLp (s_n n) (t_n n) i j) atTop (𝓝 (limLp s t i j)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hq_tend : Tendsto (fun N : ℕ ↦ B_tail * T ^ (2 * H) * q ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul (B_tail * T ^ (2 * H))
    obtain ⟨N, hN⟩ := ((tendsto_order.mp hq_tend).2 (ε / 4) (by linarith)).exists
    have hfixN : Tendsto (fun n ↦ (inProcessWienerChaos_dyadicAnchoredStratMatrix
        hX.isGaussianProcess (s_n n) (t_n n) N i j).2.1.toLp _) atTop
        (𝓝 ((inProcessWienerChaos_dyadicAnchoredStratMatrix
          hX.isGaussianProcess s t N i j).2.1.toLp _)) := by
      have hseq_eq : ∀ u v : ℝ, (inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess u v N i j).2.1.toLp _ =
          (uTrap_memLp hX.isGaussianProcess u v i j N).toLp _ -
            ((InProcessWienerChaos.mul_eval hW (u, i) (v, j)).2.1.toLp _ -
              (InProcessWienerChaos.mul_eval hW (u, i) (u, j)).2.1.toLp _) := fun u v ↦ by
        rw [← coordMul_sub_toLp hX.isGaussianProcess u v i j,
          uTrap_toLp_eq hX.isGaussianProcess u v i j N]; abel
      simp_rw [hseq_eq]
      exact (uTrap_toLp_tendsto hX hprod hs_n_mem ht_n_mem hst_n
        ⟨hs, by linarith⟩ ⟨hs.trans hst, by linarith⟩ hst hs_tend ht_tend N).sub
        ((hprod s_n t_n s t hs_n_mem ht_n_mem ⟨hs, by linarith⟩ ⟨hs.trans hst, by linarith⟩
            hs_tend ht_tend).sub
          (hprod s_n s_n s s hs_n_mem hs_n_mem ⟨hs, by linarith⟩ ⟨hs, by linarith⟩
            hs_tend hs_tend))
    filter_upwards [(Metric.tendsto_nhds.mp hfixN) (ε / 4) (by linarith)] with n hn
    obtain ⟨_, _, ht1⟩ := hconv_T (hs_n_mem n) (ht_n_mem n) (hst_n n) hij
    obtain ⟨_, _, ht2⟩ := hconv_T ⟨hs, by linarith⟩ ⟨hs.trans hst, by linarith⟩ hst hij
    have h1 : dist (limLp (s_n n) (t_n n) i j) ((inProcessWienerChaos_dyadicAnchoredStratMatrix
        hX.isGaussianProcess (s_n n) (t_n n) N i j).2.1.toLp _) < ε / 4 := by
      rw [dist_comm]; exact ((ht1 N).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr (hst_n n))
          (by linarith [(hs_n_mem n).1, (ht_n_mem n).2]) (by positivity))
          (by positivity)) (by positivity))).trans_lt hN
    have h2 : dist ((inProcessWienerChaos_dyadicAnchoredStratMatrix
        hX.isGaussianProcess s t N i j).2.1.toLp _) (limLp s t i j) < ε / 4 :=
      ((ht2 N).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr hst) (by linarith) (by positivity)) (by positivity))
        (by positivity))).trans_lt hN
    let midN := (inProcessWienerChaos_dyadicAnchoredStratMatrix
      hX.isGaussianProcess (s_n n) (t_n n) N i j).2.1.toLp _
    let midS := (inProcessWienerChaos_dyadicAnchoredStratMatrix
      hX.isGaussianProcess s t N i j).2.1.toLp _
    linarith [(dist_triangle (limLp (s_n n) (t_n n) i j) midN (limLp s t i j)).trans
      (add_le_add_right (dist_triangle midN midS (limLp s t i j)) _),
      h1, show dist midN midS < ε / 4 from hn, h2]
  have hsub_tend : Tendsto (fun n : ℕ ↦
      (((InProcessWienerChaos.mul_eval hW (s_n n, i) (t_n n, j)).sub
        (InProcessWienerChaos.mul_eval hW (s_n n, i) (s_n n, j))).2.1.toLp _)) atTop
      (𝓝 (((InProcessWienerChaos.mul_eval hW (s, i) (t, j)).sub
        (InProcessWienerChaos.mul_eval hW (s, i) (s, j))).2.1.toLp _)) := by
    simp_rw [fun u v ↦ coordMul_sub_toLp hX.isGaussianProcess u v i j]
    exact (hprod s_n t_n s t hs_n_mem ht_n_mem
      ⟨hs, by linarith⟩ ⟨hs.trans hst, by linarith⟩ hs_tend ht_tend).sub
      (hprod s_n s_n s s hs_n_mem hs_n_mem ⟨hs, by linarith⟩ ⟨hs, by linarith⟩ hs_tend hs_tend)
  exact hsub_tend.add hlim_tend

/-- Unanchored $L^2(P)$ Chasles additivity $U^{ij}_{0, t} = U^{ij}_{0, s} + U^{ij}_{s, t}$
for off-diagonal coordinates $i \ne j$ and $0 \le s \le t$, where
$U^{ij}_{s, t} = X_s^i (X_t^j - X_s^j) + L^{ij}_{s, t}$. -/
theorem offDiag_unanchored_L2_chasles {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {X : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hX : IsGaussianRoughProcess d H X P)
    (limLp : ℝ → ℝ → Fin d → Fin d → Lp ℝ 2 P)
    (hconv : ∀ T : ℝ, 0 ≤ T → ∃ B_lim B_tail : ℝ, 0 ≤ B_lim ∧ 0 ≤ B_tail ∧
      ∀ {s t : ℝ}, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
        Tendsto (fun N : ℕ ↦
          (inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.toLp _) atTop (𝓝 (limLp s t i j)) ∧
        ‖limLp s t i j‖ ≤ B_lim * (t - s) ^ (2 * H) ∧
        ∀ N : ℕ, dist ((inProcessWienerChaos_dyadicAnchoredStratMatrix
            hX.isGaussianProcess s t N i j).2.1.toLp _) (limLp s t i j) ≤
          B_tail * (t - s) ^ (2 * H) * ((2 : ℝ) ^ (-((4 * H - 1) / 2))) ^ N) :
    let hW := isGaussianProcess_coord hX.isGaussianProcess
    let ULp : ℝ → ℝ → Fin d → Fin d → Lp ℝ 2 P := fun s t i j ↦
      (((InProcessWienerChaos.mul_eval hW (s, i) (t, j)).sub
        (InProcessWienerChaos.mul_eval hW (s, i) (s, j))).2.1.toLp _) + limLp s t i j
    ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
      ULp 0 t i j = ULp 0 s i j + ULp s t i j := by
  intro hW ULp
  have := hX.isProbabilityMeasure; have hH3 := hX.one_third_lt; have hH0 : 0 < H := by linarith
  let q : ℝ := (2 : ℝ) ^ (-((4 * H - 1) / 2))
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hULp_tend : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {i j : Fin d}, i ≠ j →
      Tendsto (fun N ↦ (uTrap_memLp hX.isGaussianProcess s t i j N).toLp _)
        atTop (𝓝 (ULp s t i j)) := fun {s t} hs hst {i j} hij ↦ by
    obtain ⟨_, _, _, _, hconv_t⟩ := hconv t (hs.trans hst)
    exact (tendsto_const_nhds.add (hconv_t ⟨hs, hst⟩ ⟨hs.trans hst, le_rfl⟩ hst hij).1).congr
      fun N ↦ (uTrap_toLp_eq hX.isGaussianProcess s t i j N).symm
  have hULp_subdiv : ∀ {s δ₀ : ℝ} (m : ℕ), 0 ≤ s → 0 ≤ δ₀ → ∀ {i j : Fin d}, i ≠ j →
      ULp s (s + (m : ℝ) * δ₀) i j =
        ∑ p ∈ Finset.range m, ULp (s + (p : ℝ) * δ₀) (s + ((p + 1 : ℕ) : ℝ) * δ₀) i j :=
    fun {s δ₀} m hs hδ₀ {i j} hij ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Nat.cast_zero, zero_mul, add_zero, Finset.range_zero, Finset.sum_empty]
        exact tendsto_nhds_unique (hULp_tend hs le_rfl hij) (tendsto_const_nhds.congr fun N ↦ by
          apply Lp.ext
          filter_upwards [(uTrap_memLp hX.isGaussianProcess s s i j N).coeFn_toLp] with ω hω
          rw [hω]; simp [uTrapFn, dyadicPt_def])
      · let a := fun p : ℕ ↦ s + (p : ℝ) * δ₀; let b := fun p : ℕ ↦ s + ((p + 1 : ℕ) : ℝ) * δ₀
        let T : ℝ := s + (m : ℝ) * δ₀
        let Fine : ℕ → Ω → ℝ := fun N ω ↦ ∑ p ∈ Finset.range m, uTrapFn (X · ω) (a p) (b p) N i j
        have hFine_mem : ∀ N : ℕ, MemLp (Fine N) 2 P := fun N ↦
          (memLp_finsetSum' (Finset.range m) fun p _ ↦
            uTrap_memLp hX.isGaussianProcess (a p) (b p) i j N).ae_eq
            (.of_forall fun _ ↦ by simp only [Fine, Finset.sum_apply])
        have hFine_toLp : ∀ N : ℕ, (hFine_mem N).toLp (Fine N) =
            ∑ p ∈ (Finset.range m).attach,
              (uTrap_memLp hX.isGaussianProcess (a p.val) (b p.val) i j N).toLp _ := fun N ↦ by
          apply Lp.ext
          let fLp := fun p : Finset.range m ↦
            (uTrap_memLp hX.isGaussianProcess (a p.val) (b p.val) i j N).toLp _
          have h2 : (fun ω ↦ ∑ p ∈ (Finset.range m).attach, (fLp p : Ω → ℝ) ω) =ᵐ[P] Fine N := by
            filter_upwards [(ae_ball_iff (Finset.range m).attach.countable_toSet).mpr fun p _ ↦
              (uTrap_memLp hX.isGaussianProcess (a p.val) (b p.val) i j N).coeFn_toLp] with ω hω
            simp only [Fine, fLp, Finset.sum_congr rfl fun p hp ↦ hω p hp]
            exact Finset.sum_attach (Finset.range m) fun p ↦ uTrapFn (X · ω) (a p) (b p) N i j
          exact (hFine_mem N).coeFn_toLp.trans
            ((Lp.coeFn_fun_finsetSum (Finset.range m).attach fLp).trans h2).symm
        have hFine_tend₁ : Tendsto (fun N ↦ (hFine_mem N).toLp (Fine N)) atTop
            (𝓝 (∑ p ∈ Finset.range m, ULp (a p) (b p) i j)) := by
          simp_rw [hFine_toLp, ← Finset.sum_attach (Finset.range m) (fun p ↦ ULp (a p) (b p) i j)]
          refine tendsto_finsetSum _ fun p _ ↦ hULp_tend (by dsimp only [a]; positivity) ?_ hij
          have hp1 : (p.val : ℝ) ≤ (p.val + 1 : ℕ) := by exact_mod_cast Nat.le_succ p.val
          dsimp only [a, b]; nlinarith [hδ₀]
        obtain ⟨B_m, _, hsub_bd⟩ := offDiag_trap_subdiv_dist_le hX hs hδ₀ hm0 hij
        have hFine_tend₂ : Tendsto (fun N ↦ (hFine_mem N).toLp (Fine N)) atTop
            (𝓝 (ULp s T i j)) := by
          refine (hULp_tend hs (show s ≤ T by dsimp only [T]; nlinarith [hδ₀]) hij).congr_dist ?_
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by
            simpa only [mul_zero] using
              (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul B_m)
          rw [sub_zero, Real.norm_eq_abs, dist_comm,
            abs_of_nonneg (dist_nonneg (x := (hFine_mem N).toLp (Fine N)))]
          exact hsub_bd N (hFine_mem N) (uTrap_memLp hX.isGaussianProcess s T i j N)
        exact tendsto_nhds_unique hFine_tend₂ hFine_tend₁
  have hULp_dyad : ∀ (n a b : ℕ), a ≤ b → ∀ {i j : Fin d}, i ≠ j →
      ULp 0 ((b : ℝ) / (2 : ℝ) ^ n) i j =
        ULp 0 ((a : ℝ) / (2 : ℝ) ^ n) i j +
          ULp ((a : ℝ) / (2 : ℝ) ^ n) ((b : ℝ) / (2 : ℝ) ^ n) i j := fun n a b hab {i j} hij ↦ by
    let δ₀ : ℝ := 1 / (2 : ℝ) ^ n
    have h1 := hULp_subdiv (s := 0) b le_rfl (by positivity : 0 ≤ δ₀) hij
    have h2 := hULp_subdiv (s := 0) a le_rfl (by positivity : 0 ≤ δ₀) hij
    have h3 := hULp_subdiv (s := (a : ℝ) * δ₀) (b - a) (by positivity) (by positivity : 0 ≤ δ₀) hij
    rw [show (0 : ℝ) + (b : ℝ) * δ₀ = (b : ℝ) / (2 : ℝ) ^ n by dsimp only [δ₀]; ring] at h1
    rw [show (0 : ℝ) + (a : ℝ) * δ₀ = (a : ℝ) / (2 : ℝ) ^ n by dsimp only [δ₀]; ring] at h2
    rw [show (a : ℝ) * δ₀ + ((b - a : ℕ) : ℝ) * δ₀ = (b : ℝ) / (2 : ℝ) ^ n by
        rw [Nat.cast_sub hab]; dsimp only [δ₀]; ring,
      show (a : ℝ) * δ₀ = (a : ℝ) / (2 : ℝ) ^ n by dsimp only [δ₀]; ring] at h3
    rw [h1]; conv_lhs => rw [← Nat.add_sub_of_le hab, Finset.sum_range_add, ← h2]
    rw [h3]; congr 1; exact Finset.sum_congr rfl fun p _ ↦ by congr 1 <;> · push_cast; ring
  intro s t hs hst i j hij
  have h1 := offDiag_unanchored_L2_cont_floor hX limLp hconv le_rfl (hs.trans hst) hij
  have h2 := offDiag_unanchored_L2_cont_floor hX limLp hconv le_rfl hs hij
  have h3 := offDiag_unanchored_L2_cont_floor hX limLp hconv hs hst hij
  have h0_eq : ∀ n : ℕ, ((⌊(0 : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) = 0 := fun n ↦ by simp
  simp_rw [h0_eq] at h1 h2
  refine tendsto_nhds_unique h1 ((h2.add h3).congr fun n ↦ (hULp_dyad n ⌊s * (2 : ℝ) ^ n⌋₊
    ⌊t * (2 : ℝ) ^ n⌋₊ (Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity))) hij).symm)

end ChaosAndMoments

end RoughPath
