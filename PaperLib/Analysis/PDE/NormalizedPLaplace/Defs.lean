module

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.PDE.PlanarLagrangianFlow
public import PaperLib.Analysis.Sobolev.Vector.Basic
public import PaperLib.Analysis.Viscosity.Semijet
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Definitions and Matrix Invariants for Normalized $p(\cdot)$-Laplace Equations

Foundational definitions and matrix/Sobolev APIs for normalized variable-exponent $p(\cdot)$-Laplace
equations on Euclidean spaces and real normed spaces, built on canonical `Curvilinear`,
`TauCeti.PDE`, and `TauCeti` carriers:

* Critical integrability threshold $\beta_\star(n, t) = -1 + \frac{n - 2}{2(n - 1)}(t - 1)$
  (`NormalizedPLaplace.betaStar`) and the subcritical domain $\Omega_n^\ast$
  (`NormalizedPLaplace.subcriticalNormalizedSet`).
* Nonlinear power-weighted gradient map
  $F_{\beta, \varepsilon}(q) = (\|q\|^2 + \varepsilon)^{\beta/2} q$
  (`NormalizedPLaplace.powerGradient`), Hessian-Jacobian and Frobenius-trace identities
  (`NormalizedPLaplace.jacobianMatrix_gradient_eq_hessianMatrix`,
  `NormalizedPLaplace.frobeniusNorm_sq_eq_trace_transpose_mul`), and the signed second elementary
  symmetric matrix invariant $\sigma_2(M)$ (`NormalizedPLaplace.sigma2Matrix`).
* Local scalar second-order Sobolev predicate (`NormalizedPLaplace.MemScalarW2pLoc`) and canonical
  weak Jacobian matrix (`NormalizedPLaplace.weakJacobianMatrix`), complementing
  `PaperLib.MemW1pLoc` and `PaperLib.MemLpLocOn`.

## Main declarations

* `NormalizedPLaplace.betaStar`, `NormalizedPLaplace.subcriticalNormalizedSet`.
* `NormalizedPLaplace.powerGradient`, `NormalizedPLaplace.jacobianMatrix_gradient_eq_hessianMatrix`,
  `NormalizedPLaplace.frobeniusNorm_sq_eq_trace_transpose_mul`, `NormalizedPLaplace.sigma2Matrix`.
* `NormalizedPLaplace.MemScalarW2pLoc`, `NormalizedPLaplace.weakJacobianMatrix`.

## References

* Yuqing Wang, Yuan Zhou, *A quantitative second order Sobolev regularity for (inhmogeneous)
  normalized $p(\cdot)$-Laplace equations*, arXiv:2403.03784 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Bornology PaperLib.Curvilinear Filter InnerProductSpace MeasureTheory Metric Module
open PaperLib Set
  TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace

namespace NormalizedPLaplace

/-! ### Section 1: Critical Threshold $\beta_\star(n, t)$ and Subcritical Domain $\Omega_n^\ast$ -/

section ExponentThreshold

/-- Critical integrability exponent threshold
$\beta_\star(n, t) = -1 + \frac{n - 2}{2(n - 1)}(t - 1)$ for $n$-dimensional normalized
$p(\cdot)$-Laplace second-order regularity. -/
def betaStar (n : ℕ) (t : ℝ) : ℝ :=
  -1 + ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) * (t - 1)

/-- Definitional unfolding of `NormalizedPLaplace.betaStar`. -/
theorem betaStar_def (n : ℕ) (t : ℝ) :
    betaStar n t = -1 + ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) * (t - 1) := by rw [betaStar]

/-- In dimension $n = 2$, the critical exponent threshold is identically $-1$. -/
@[simp, grind =]
theorem betaStar_two (t : ℝ) : betaStar 2 t = -1 := by
  simp [betaStar_def]

/-- For $n \ge 3$, $\beta_\star(n, 3 + 2/(n - 2)) = 0$. -/
theorem betaStar_three_add_div {n : ℕ} (hn : 3 ≤ n) :
    betaStar n (3 + 2 / ((n : ℝ) - 2)) = 0 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [betaStar_def]
  field_simp [hn1, hn2]
  ring

/-- For $n \ge 3$ and $t > 1$, $\beta_\star(n, t) > -1$. -/
theorem neg_one_lt_betaStar {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 1 < t) : -1 < betaStar n t := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hpos : 0 < ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) * (t - 1) := by positivity
  rw [betaStar_def]
  linarith

/-- For $n \ge 2$ and $t > 1$, $-1 \le \beta_\star(n, t)$. -/
theorem neg_one_le_betaStar {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 < t) : -1 ≤ betaStar n t := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp
  · exact (neg_one_lt_betaStar hn3 ht).le

/-- For $n \ge 3$, $t \mapsto \beta_\star(n, t)$ is strictly increasing. -/
theorem betaStar_strictMono {n : ℕ} (hn : 3 ≤ n) : StrictMono (betaStar n) := by
  intro a b hab
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have hc : 0 < ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) := by positivity
  rw [betaStar_def, betaStar_def]
  linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hab 1) hc]

/-- For $n \ge 3$, $\beta_\star(n, t) < 0$ if and only if $t < 3 + 2/(n - 2)$. -/
theorem betaStar_lt_zero_iff {n : ℕ} (hn : 3 ≤ n) (t : ℝ) :
    betaStar n t < 0 ↔ t < 3 + 2 / ((n : ℝ) - 2) := by
  conv_lhs => rw [← betaStar_three_add_div hn]
  exact (betaStar_strictMono hn).lt_iff_lt

/-- For $n \ge 3$, $0 \le \beta_\star(n, t)$ if and only if $3 + 2/(n - 2) \le t$. -/
theorem betaStar_nonneg_iff {n : ℕ} (hn : 3 ≤ n) (t : ℝ) :
    0 ≤ betaStar n t ↔ 3 + 2 / ((n : ℝ) - 2) ≤ t := by
  rw [← not_lt, betaStar_lt_zero_iff hn, not_lt]

/-- The subcritical $W^{2,2}$ locus $\Omega_n^\ast$: equal to $\Omega$ when $n \le 2$, and
$\{x \in \Omega \mid p(x) < 3 + 2/(n - 2)\}$ when $n \ge 3$. -/
def subcriticalNormalizedSet (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  if n ≤ 2 then Ω else {x ∈ Ω | p x < 3 + 2 / ((n : ℝ) - 2)}

/-- Definitional unfolding of `NormalizedPLaplace.subcriticalNormalizedSet`. -/
theorem subcriticalNormalizedSet_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    subcriticalNormalizedSet n Ω p =
      if n ≤ 2 then Ω else {x ∈ Ω | p x < 3 + 2 / ((n : ℝ) - 2)} := by
  rw [subcriticalNormalizedSet]

/-- In dimension $n = 2$, the subcritical set $\Omega_2^\ast$ equals $\Omega$. -/
@[simp, grind =]
theorem subcriticalNormalizedSet_two (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    subcriticalNormalizedSet 2 Ω p = Ω := by
  simp [subcriticalNormalizedSet_def]

/-- For $n \ge 3$, $\Omega_n^\ast = \{x \in \Omega \mid p(x) < 3 + 2/(n - 2)\}$. -/
theorem subcriticalNormalizedSet_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    subcriticalNormalizedSet n Ω p = {x ∈ Ω | p x < 3 + 2 / ((n : ℝ) - 2)} := by
  have hnot : ¬ n ≤ 2 := by omega
  simp [subcriticalNormalizedSet_def, hnot]

/-- The subcritical set $\Omega_n^\ast$ is always a subset of $\Omega$. -/
theorem subcriticalNormalizedSet_subset (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    subcriticalNormalizedSet n Ω p ⊆ Ω := by
  by_cases hn : n ≤ 2
  · simp [subcriticalNormalizedSet_def, hn]
  · simp [subcriticalNormalizedSet_def, hn, Set.sep_subset]

/-- If $\Omega$ is open and $p$ is continuous on $\Omega$, then $\Omega_n^\ast$ is open. -/
theorem isOpen_subcriticalNormalizedSet {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hp : ContinuousOn p Ω) :
    IsOpen (subcriticalNormalizedSet n Ω p) := by
  by_cases hn : n ≤ 2
  · simpa [subcriticalNormalizedSet_def, hn] using hΩ
  · rw [subcriticalNormalizedSet_of_three_le (by omega)]
    exact hp.isOpen_inter_preimage hΩ isOpen_Iio

/-- On any nonempty bounded subset $U$ whose compact closure lies in $\Omega_n^\ast$ ($n \ge 3$),
the supremum $p_+^U$ satisfies $\beta_\star(n, p_+^U) < 0$ when $p$ is continuous on $\Omega$. -/
theorem betaStar_sSup_lt_zero_of_closure_subset {n : ℕ} (hn : 3 ≤ n)
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : ContinuousOn p Ω) (hUne : U.Nonempty) (hUc : IsCompact (closure U))
    (hUsub : closure U ⊆ subcriticalNormalizedSet n Ω p) :
    betaStar n (sSup (p '' U)) < 0 := by
  have hcl_sub : closure U ⊆ Ω := hUsub.trans (subcriticalNormalizedSet_subset n Ω p)
  obtain ⟨x₀, hx₀, hx₀max⟩ := hUc.exists_isMaxOn hUne.closure (hp.mono hcl_sub)
  have hle : sSup (p '' U) ≤ p x₀ :=
    csSup_le (hUne.image p) (by rintro _ ⟨y, hy, rfl⟩; exact hx₀max (subset_closure hy))
  have hx₀_lt : p x₀ < 3 + 2 / ((n : ℝ) - 2) := by
    have hx₀' := hUsub hx₀
    rw [subcriticalNormalizedSet_of_three_le hn] at hx₀'
    exact hx₀'.2
  exact (betaStar_lt_zero_iff hn _).2 (hle.trans_lt hx₀_lt)

end ExponentThreshold

/-! ### Section 2: Nonlinear Power Gradient, Jacobians, Frobenius Norm, and $\sigma_2$ -/

section MatrixAndField

/-- Nonlinear power-weighted gradient field
$F_{\beta, \varepsilon}(q) = (\|q\|^2 + \varepsilon)^{\beta / 2} q$
on a normed real vector space. At $\varepsilon = 0$ this agrees with $\|q\|^\beta q$. -/
def powerGradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β ε : ℝ) (q : E) : E :=
  (‖q‖ ^ 2 + ε) ^ (β / 2) • q

/-- Definitional unfolding of `NormalizedPLaplace.powerGradient`. -/
theorem powerGradient_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β ε : ℝ) (q : E) :
    powerGradient β ε q = (‖q‖ ^ 2 + ε) ^ (β / 2) • q := by rw [powerGradient]

/-- At $\beta = 0$, the power-weighted gradient reduces identically to $q$. -/
@[simp, grind =]
theorem powerGradient_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (q : E) : powerGradient 0 ε q = q := by
  simp [powerGradient_def]

/-- At $q = 0$, the power-weighted gradient vanishes for every $\beta, \varepsilon \in \mathbb{R}$.
-/
@[simp, grind =]
theorem powerGradient_zero_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β ε : ℝ) : powerGradient β ε (0 : E) = 0 := by
  simp [powerGradient_def]

/-- At $\varepsilon = 0$, `powerGradient β 0 q` equals `‖q‖ ^ β • q` for every `β` and `q`. -/
@[simp, grind =]
theorem powerGradient_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (q : E) : powerGradient β 0 q = ‖q‖ ^ β • q := by
  by_cases hq : q = 0
  · simp [hq]
  · have hqp : 0 ≤ ‖q‖ := norm_nonneg q
    rw [powerGradient_def, add_zero, ← Real.rpow_natCast ‖q‖ 2, ← Real.rpow_mul hqp]
    ring_nf

/-- Euclidean norm of `powerGradient β ε q` when `0 ≤ ε`. -/
theorem norm_powerGradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (q : E) :
    ‖powerGradient β ε q‖ = (‖q‖ ^ 2 + ε) ^ (β / 2) * ‖q‖ := by
  rw [powerGradient_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]

/-- For `-1 < β`, `‖powerGradient β 0 q‖ = ‖q‖ ^ (β + 1)`. -/
theorem norm_powerGradient_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ : -1 < β) (q : E) :
    ‖powerGradient β 0 q‖ = ‖q‖ ^ (β + 1) := by
  by_cases hq : q = 0
  · have hpos : β + 1 ≠ 0 := by linarith
    simp [hq, Real.zero_rpow hpos]
  · have hqp : 0 < ‖q‖ := norm_pos_iff.mpr hq
    rw [powerGradient_zero_right, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hqp.le _),
      Real.rpow_add hqp, Real.rpow_one]

/-- When `0 ≤ β`, `(ε, q) ↦ powerGradient β ε q` is continuous on `{ε | 0 ≤ ε} ×ˢ univ`. -/
theorem continuousOn_powerGradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ : 0 ≤ β) :
    ContinuousOn (fun p : ℝ × E ↦ powerGradient β p.1 p.2) ({ε : ℝ | 0 ≤ ε} ×ˢ Set.univ) := by
  by_cases hβ0 : β = 0
  · subst hβ0
    simpa [powerGradient_zero_left] using continuous_snd.continuousOn
  · have hβpos : 0 < β / 2 := div_pos (lt_of_le_of_ne hβ (Ne.symm hβ0)) zero_lt_two
    have hc : Continuous fun x : ℝ ↦ (max x 0) ^ (β / 2) :=
      (Real.continuous_rpow_const hβpos.le).comp (continuous_id.max continuous_const)
    have hc2 : Continuous fun p : ℝ × E ↦ (max (‖p.2‖ ^ 2 + p.1) 0) ^ (β / 2) • p.2 :=
      (hc.comp ((continuous_norm.comp continuous_snd).pow 2 |>.add continuous_fst)).smul
        continuous_snd
    exact hc2.continuousOn.congr fun p hp ↦ by
      have hnn : 0 ≤ ‖p.2‖ ^ 2 + p.1 := add_nonneg (sq_nonneg _) hp.1
      simp [powerGradient_def, max_eq_left hnn]

/-- For `ε > 0` and any `β : ℝ`, `q ↦ powerGradient β ε q` is `C^∞` on `E`. -/
theorem contDiff_powerGradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ⊤ (powerGradient (E := E) β ε) := by
  have hfun : powerGradient (E := E) β ε = fun q : E ↦ (‖q‖ ^ 2 + ε) ^ (β / 2) • q :=
    funext (powerGradient_def β ε)
  rw [hfun]
  have hnorm : ContDiff ℝ ⊤ (fun q : E ↦ ‖q‖ ^ 2) := contDiff_norm_sq (E := E) ℝ
  have hbase : ContDiff ℝ ⊤ (fun q : E ↦ ‖q‖ ^ 2 + ε) := hnorm.add contDiff_const
  exact (hbase.rpow contDiff_const (fun q ↦ by positivity)).smul contDiff_id

/-- For a function $u$ that is $C^2$ at $x$, the coordinate Jacobian matrix of its gradient
$\nabla u$ equals its Hessian matrix `TauCeti.PDE.euclidHessian u x`. -/
theorem jacobianMatrix_gradient_eq_hessianMatrix {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    Curvilinear.jacobianMatrix (∇ u) x = euclidHessian u x := by
  ext i j
  have h1 : (fun y ↦ (∇ u y) i) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := by
    ext y
    rw [← inner_gradient_left, PiLp.inner_apply]
    simp [EuclideanSpace.single]
  rw [Curvilinear.jacobianMatrix_apply, Curvilinear.partialDeriv_eq_fderiv, h1, euclidHessian_apply]
  have hf : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    hu.hasFDerivAt_fderiv le_rfl
  have hL (v : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (fun y ↦ fderiv ℝ u y v) ((fderiv ℝ (fderiv ℝ u) x).flip v) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hf
  rw [(hL (EuclideanSpace.single i 1)).fderiv, (hL (EuclideanSpace.single j 1)).fderiv]
  simp only [ContinuousLinearMap.flip_apply]
  exact hu.isSymmSndFDerivAt (by simp) _ _

/-- Trace formula `frobeniusNorm M ^ 2 = (Mᵀ * M).trace`. -/
theorem frobeniusNorm_sq_eq_trace_transpose_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.PDE.frobeniusNorm M ^ 2 = (Mᵀ * M).trace := by
  rw [TauCeti.PDE.frobeniusNorm_sq, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Signed second elementary symmetric invariant
$\sigma_2(M) = -\sum_{1 \le i < j \le n} (M_{ii} M_{jj} - M_{ij} M_{ji})$.
In dimension $2$ this is $-\det M$, and on symmetric matrices it equals
$-\mathrm{elemSymmMatrix}\ 2\ M$. -/
def sigma2Matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -∑ i : Fin n, ∑ j : Fin n, if i < j then M i i * M j j - M i j * M j i else 0

/-- Definitional unfolding of `NormalizedPLaplace.sigma2Matrix`. -/
theorem sigma2Matrix_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    sigma2Matrix M =
      -∑ i : Fin n, ∑ j : Fin n, if i < j then M i i * M j j - M i j * M j i else 0 := by
  rw [sigma2Matrix]

/-- In dimension $2$, $\sigma_2(M) = -\det M$ for every $2 \times 2$ matrix $M$. -/
@[simp, grind =]
theorem sigma2Matrix_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sigma2Matrix M = -M.det := by
  rw [sigma2Matrix_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.det_fin_two]
  norm_num

/-- Transposing a matrix leaves $\sigma_2(M)$ unchanged. -/
@[simp, grind =]
theorem sigma2Matrix_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    sigma2Matrix Mᵀ = sigma2Matrix M := by
  rw [sigma2Matrix_def, sigma2Matrix_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [mul_comm]

private lemma sum_split_lt {n : ℕ} (f : Fin n → Fin n → ℝ) (hsym : ∀ i j, f i j = f j i) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ i : Fin n, f i i) + 2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  have hdiag : ∀ i : Fin n, ∑ j : Fin n, f i j =
      f i i + (∑ j : Fin n, if i < j then f i j else 0) +
        ∑ j : Fin n, if j < i then f i j else 0 := fun i ↦ by
    have hpart : ∀ j : Fin n, f i j =
        (if j = i then f i j else 0) + (if i < j then f i j else 0) +
          (if j < i then f i j else 0) := fun j ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt.ne', hlt, not_lt_of_gt hlt]
      · simp
      · simp [hgt.ne, hgt, not_lt_of_gt hgt]
    simp_rw [Finset.sum_congr rfl fun j _ ↦ hpart j, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hdiag, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, (if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [hsym]
  rw [hswap]; ring

/-- Trace identity $\sigma_2(M) = \frac{1}{2}(\mathrm{tr}(M^2) - (\mathrm{tr}\,M)^2)$ for every
square matrix $M$. -/
theorem sigma2Matrix_eq_half_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    sigma2Matrix M = (1 / 2 : ℝ) * ((M * M).trace - M.trace ^ 2) := by
  have htr2 : (M * M).trace = ∑ i : Fin n, ∑ j : Fin n, M i j * M j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have htr_sq : M.trace ^ 2 = ∑ i : Fin n, ∑ j : Fin n, M i i * M j j := by
    rw [Matrix.trace, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hdiff : (M * M).trace - M.trace ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (M i j * M j i - M i i * M j j) := by
    rw [htr2, htr_sq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm
  have hsum := sum_split_lt (fun i j : Fin n ↦ M i j * M j i - M i i * M j j)
    fun i j ↦ by ring
  have hdiag0 : ∑ i : Fin n, (M i i * M i i - M i i * M i i) = 0 := by simp
  rw [hdiag0, zero_add] at hsum
  rw [hdiff, hsum, sigma2Matrix_def]
  have hneg : ∑ i : Fin n, ∑ j : Fin n, (if i < j then M i j * M j i - M i i * M j j else 0) =
      -∑ i : Fin n, ∑ j : Fin n, if i < j then M i i * M j j - M i j * M j i else 0 := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hneg]; ring

/-- On symmetric matrices, `sigma2Matrix M` equals `-elemSymmMatrix 2 M`. -/
theorem sigma2Matrix_eq_neg_elemSymmMatrix_of_isHermitian {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    sigma2Matrix M = -elemSymmMatrix 2 M := by
  have htr : M.trace = ∑ i : Fin n, hM.eigenvalues i := by
    simpa [RCLike.re_to_real] using hM.trace_eq_sum_eigenvalues
  have htr2 : (M * M).trace = ∑ i : Fin n, (hM.eigenvalues i) ^ 2 := by
    have hspec : M = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal hM.eigenvalues * (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hM.spectral_theorem
    have hUU : (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hMM : M * M = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ hM.eigenvalues i ^ 2) *
        (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      conv_lhs => rw [hspec]
      calc ((hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hM.eigenvalues *
            (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            ((hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hM.eigenvalues *
            (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ)
          = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hM.eigenvalues *
              (((hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
                (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
                Matrix.diagonal hM.eigenvalues) *
              (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
              (Matrix.diagonal hM.eigenvalues * Matrix.diagonal hM.eigenvalues) *
              (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
              rw [hUU, one_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
    rw [hMM, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have helem : elemSymmMatrix 2 M =
      (Finset.univ.powersetCard 2).sum fun t ↦ t.prod hM.eigenvalues := by
    set s : Multiset ℝ := Finset.univ.val.map hM.eigenvalues
    rw [← Finset.esymm_map_val]
    by_cases hn2 : 2 ≤ n
    · rw [elemSymmMatrix_of_le hn2]
      have hpoly : M.charpoly = (s.map fun t : ℝ ↦ Polynomial.X - Polynomial.C t).prod := by
        rw [hM.charpoly_eq]; simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
      have hcard : Multiset.card s = n := by simp [s]
      rw [hpoly, Multiset.prod_X_sub_C_coeff s (by omega), hcard, Nat.sub_sub_self hn2,
        ← mul_assoc, ← mul_pow]
      simp [s]
    · have hnlt : n < 2 := Nat.lt_of_not_ge hn2
      rw [elemSymmMatrix_of_gt hnlt, Multiset.esymm_of_card_lt (by simpa [s] using hnlt)]
  have hpair : (Finset.univ.powersetCard 2).sum (fun t : Finset (Fin n) ↦ t.prod hM.eigenvalues) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then hM.eigenvalues i * hM.eigenvalues j else 0 := by
    have hbi : ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2),
        hM.eigenvalues p.1 * hM.eigenvalues p.2 =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then hM.eigenvalues i * hM.eigenvalues j else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [← hbi]
    refine (Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.2.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
      have h4 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      ext <;> omega
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht.2
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact absurd rfl hab
      · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        rw [Finset.pair_comm]
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact (Finset.prod_pair hp.2.ne).symm
  have htr_sq : M.trace ^ 2 = ∑ i : Fin n, ∑ j : Fin n, hM.eigenvalues i * hM.eigenvalues j := by
    rw [htr, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hsplit := sum_split_lt (fun i j : Fin n ↦ hM.eigenvalues i * hM.eigenvalues j)
    fun i j ↦ mul_comm _ _
  simp only [← sq] at hsplit
  rw [sigma2Matrix_eq_half_trace, helem, hpair, htr2, htr_sq, hsplit]
  ring

end MatrixAndField

/-! ### Section 3: Local Scalar Second-Order Sobolev Space and Weak Jacobian Matrix -/

section LocalSobolev

/-- A scalar function $u : \mathbb{R}^n \to \mathbb{R}$ belongs to $W^{2,q}_{\mathrm{loc}}(U)$
if on every open set $V$ with compact closure in $U$, $u$ is represented almost everywhere by a
member of `TauCeti.Wkp volume V q 2`. -/
def MemScalarW2pLoc {n : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
    IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) →
    closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ U →
    ∃ w : Wkp volume V q 2,
      Wkp.value 2 w =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] u

/-- Equivalence unfolding `NormalizedPLaplace.MemScalarW2pLoc`. -/
@[simp, grind =]
theorem memScalarW2pLoc_iff {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemScalarW2pLoc q U u ↔
      ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
        IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) →
        closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ U →
        ∃ w : Wkp volume V q 2,
          Wkp.value 2 w =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] u := by
  rw [MemScalarW2pLoc]

/-- Restriction of `MemScalarW2pLoc` to subsets. -/
theorem MemScalarW2pLoc.mono_set {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {U V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemScalarW2pLoc q U u) (hVU : V ⊆ U) : MemScalarW2pLoc q V u := by
  rw [memScalarW2pLoc_iff] at hu ⊢
  exact fun W hWc hWV ↦ hu W hWc (hWV.trans hVU)

/-- Canonical weak Jacobian matrix $DF(x) = (\partial_{x_j} F_i(x))_{i,j}$ of a weakly
differentiable vector field $F$ on an open set $U \subseteq \mathbb{R}^n$. Defaults to `0` when
$U$ is not open or $F$ has no weak Fréchet derivative on $U$. -/
def weakJacobianMatrix {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if hU : IsOpen U then
    if hF : ∃ D, HasWeakFDerivOn volume ⟨U, hU⟩ F D then
      Matrix.of fun i j ↦ (hF.choose x (EuclideanSpace.single j 1)) i
    else 0
  else 0

/-- Almost-everywhere identification of `NormalizedPLaplace.weakJacobianMatrix U F` with any weak
Fréchet derivative `D` of `F` on open `U`. -/
theorem weakJacobianMatrix_ae_eq {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hD : HasWeakFDerivOn volume ⟨U, hU⟩ F D) :
    weakJacobianMatrix U F =ᵐ[volume.restrict U]
      fun x ↦ Matrix.of fun i j ↦ (D x (EuclideanSpace.single j 1)) i := by
  classical
  have hF : ∃ D', HasWeakFDerivOn volume ⟨U, hU⟩ F D' := ⟨D, hD⟩
  have hae := hF.choose_spec.ae_eq hD
  filter_upwards [hae] with x hx
  unfold weakJacobianMatrix
  split_ifs
  ext i j
  simp [hx]

end LocalSobolev

end NormalizedPLaplace
