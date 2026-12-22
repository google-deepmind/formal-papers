module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.Viscosity.Semijet

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakToViscosity
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Viscosity Solutions and Equivalent Characterizations for the `p`-Laplace Equation

This module develops the local viscosity solution theory of the inhomogeneous $p$-Laplace equation
$\Delta_p u = f$ on real inner product spaces under standard Lean axioms. We define the second-order
jet evaluation of the expanded $p$-Laplace operator, establish its Loewner monotonicity for
$2 \le p$ and global continuity across vanishing gradients for $2 < p$, and prove the equivalence
of standard $C^2$ viscosity sub- and supersolutions with unrestricted-gradient, strict-contact,
smooth ($C^\infty$), non-vanishing-$\Delta_p$, second-order semijet, and classical $C^2$
formulations.

## Main declarations

* `Viscosity.pLaplaceJetEval`, `Viscosity.pLaplaceJetEval_mono_right`,
  `Viscosity.continuous_pLaplaceJetEval`, `Viscosity.classicalPLaplacian_eq_pLaplaceJetEval`:
  second-order jet evaluation of the expanded $p$-Laplace operator, Loewner monotonicity for
  $2 \le p$, and global continuity on $E \times (E \to_L[\mathbb{R}] E)$ for $2 < p$.
* `Viscosity.IsPLaplaceSubsolOn`, `Viscosity.IsPLaplaceSupersolOn`, `Viscosity.IsPLaplaceSolOn`:
  viscosity subsolutions, supersolutions, and solutions of $\Delta_p u = f$ on $\Omega \subseteq E$,
  with negation duality, constant-shift invariance, open restriction, and source monotonicity.
* `Viscosity.isPLaplaceSubsolOn_iff_unrestricted`,
  `Viscosity.isPLaplaceSupersolOn_iff_unrestricted`, `Viscosity.isPLaplaceSubsolOn_iff_strict`,
  `Viscosity.isPLaplaceSupersolOn_iff_strict`, `Viscosity.isPLaplaceSubsolOn_iff_smooth`,
  `Viscosity.isPLaplaceSupersolOn_iff_smooth`, `Viscosity.isPLaplaceSubsolOn_iff_smooth_ne_zero`,
  `Viscosity.isPLaplaceSupersolOn_iff_smooth_ne_zero`,
  `Viscosity.isPLaplaceSubsolOn_iff_upperSemijet`,
  `Viscosity.isPLaplaceSupersolOn_iff_lowerSemijet`, `Viscosity.isPLaplaceSubsolOn_iff_classical`,
  `Viscosity.isPLaplaceSupersolOn_iff_classical`, `Viscosity.isPLaplaceSolOn_iff_classical`:
  equivalent viscosity characterizations.
* `Viscosity.isPLaplaceSolOn_const_zero`, `Viscosity.not_isPLaplaceSubsolOn_const_pos`:
  concrete base-case and sharpness checks under standard Lean axioms.

## References

* Félix del Teso, Julio D. Rossi, *Game theoretical asymptotic mean value properties for
  non-homogeneous p-Laplace problems*, arXiv:2412.19410 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Laplacian Metric Module Set
open scoped ContDiff Gradient InnerProductSpace Topology

namespace Viscosity

/-! ### Section 1: Jet Evaluation and Viscosity Solution Predicates -/

section JetBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second-order jet evaluation of the expanded $p$-Laplace operator at gradient vector $q \in E$
and symmetric Hessian operator $X : E \to_L[\mathbb{R}] E$:
$\|q\|^{p - 2}\,\mathrm{tr}(X) + (p - 2)\,\|q\|^{p - 4}\,\langle X q, q \rangle$. -/
def pLaplaceJetEval (p : ℝ) (q : E) (X : E →L[ℝ] E) : ℝ :=
  ‖q‖ ^ (p - 2) * LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) +
    (p - 2) * ‖q‖ ^ (p - 4) * ⟪X q, q⟫_ℝ

/-- Definitional unfolding of `pLaplaceJetEval`. -/
theorem pLaplaceJetEval_def (p : ℝ) (q : E) (X : E →L[ℝ] E) :
    pLaplaceJetEval p q X =
      ‖q‖ ^ (p - 2) * LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) +
        (p - 2) * ‖q‖ ^ (p - 4) * ⟪X q, q⟫_ℝ := by
  rfl

/-- At vanishing gradient $q = 0$, `pLaplaceJetEval p 0 X = 0` whenever $p \ne 2$. -/
@[simp]
theorem pLaplaceJetEval_zero_left {p : ℝ} (hp : p ≠ 2) (X : E →L[ℝ] E) :
    pLaplaceJetEval p (0 : E) X = 0 := by
  simp [pLaplaceJetEval_def, Real.zero_rpow (sub_ne_zero.mpr hp)]

/-- Evenness of `pLaplaceJetEval` in the gradient slot $q$. -/
@[simp, grind =]
theorem pLaplaceJetEval_neg_left (p : ℝ) (q : E) (X : E →L[ℝ] E) :
    pLaplaceJetEval p (-q) X = pLaplaceJetEval p q X := by
  simp [pLaplaceJetEval_def]

/-- Oddness of `pLaplaceJetEval` in the operator slot $X$. -/
@[simp, grind =]
theorem pLaplaceJetEval_neg_right (p : ℝ) (q : E) (X : E →L[ℝ] E) :
    pLaplaceJetEval p q (-X) = -pLaplaceJetEval p q X := by
  have htr : LinearMap.trace ℝ E ((-X : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      -LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) := by
    change LinearMap.trace ℝ E (-(X : E →ₗ[ℝ] E)) = _
    rw [map_neg]
  simp only [pLaplaceJetEval_def, htr, neg_apply, inner_neg_left]
  ring

end JetBasic

section JetFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Consistency between `TauCeti.PDE.classicalPLaplacian` and `pLaplaceJetEval`. -/
theorem classicalPLaplacian_eq_pLaplaceJetEval (p : ℝ) (φ : E → ℝ) (x : E) :
    TauCeti.PDE.classicalPLaplacian p φ x =
      pLaplaceJetEval p (∇ φ x) (TauCeti.hessianOperator φ x) := by
  rw [TauCeti.PDE.classicalPLaplacian_eq_trace_add, TauCeti.PDE.infinityLaplacian_def,
    pLaplaceJetEval_def]

/-- Shifting the Hessian operator by $\delta\,\mathrm{id}_E$ shifts `pLaplaceJetEval` affinely. -/
theorem pLaplaceJetEval_add_smul_id (p : ℝ) (q : E) (X : E →L[ℝ] E) (δ : ℝ) :
    pLaplaceJetEval p q (X + δ • ContinuousLinearMap.id ℝ E) =
      pLaplaceJetEval p q X +
        δ * (‖q‖ ^ (p - 2) * (finrank ℝ E : ℝ) + (p - 2) * ‖q‖ ^ (p - 4) * ‖q‖ ^ 2) := by
  have htr : LinearMap.trace ℝ E ((X + δ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) + δ * (finrank ℝ E : ℝ) := by
    change LinearMap.trace ℝ E ((X : E →ₗ[ℝ] E) + δ • LinearMap.id) = _
    rw [map_add, map_smul, LinearMap.trace_id, smul_eq_mul]
  have hin : ⟪(X + δ • ContinuousLinearMap.id ℝ E) q, q⟫_ℝ = ⟪X q, q⟫_ℝ + δ * ‖q‖ ^ 2 := by
    simp [inner_add_left, real_inner_smul_left]
  rw [pLaplaceJetEval_def, pLaplaceJetEval_def, htr, hin]
  ring

/-- Simplified shift formula for `pLaplaceJetEval` when $q \ne 0$. -/
theorem pLaplaceJetEval_add_smul_id_of_ne_zero (p : ℝ) {q : E} (hq : q ≠ 0) (X : E →L[ℝ] E)
    (δ : ℝ) :
    pLaplaceJetEval p q (X + δ • ContinuousLinearMap.id ℝ E) =
      pLaplaceJetEval p q X + δ * ((finrank ℝ E : ℝ) + p - 2) * ‖q‖ ^ (p - 2) := by
  rw [pLaplaceJetEval_add_smul_id]
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hpow : ‖q‖ ^ (p - 4) * ‖q‖ ^ 2 = ‖q‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖q‖ 2, ← Real.rpow_add hpos]
    congr 1; push_cast; ring
  linear_combination δ * (p - 2) * hpow

/-- **Loewner monotonicity of `pLaplaceJetEval`** in the superquadratic regime $2 \le p$: if
$\langle X v, v \rangle \le \langle Y v, v \rangle$ for all $v \in E$, then
`pLaplaceJetEval p q X ≤ pLaplaceJetEval p q Y`. -/
theorem pLaplaceJetEval_mono_right {p : ℝ} (hp : 2 ≤ p) (q : E) {X Y : E →L[ℝ] E}
    (hXY : ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    pLaplaceJetEval p q X ≤ pLaplaceJetEval p q Y := by
  set b := stdOrthonormalBasis ℝ E
  have htr : LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) ≤ LinearMap.trace ℝ E (Y : E →ₗ[ℝ] E) := by
    rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [ContinuousLinearMap.coe_coe, real_inner_comm (b i)] using hXY (b i)
  have h1 : ‖q‖ ^ (p - 2) * LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) ≤
      ‖q‖ ^ (p - 2) * LinearMap.trace ℝ E (Y : E →ₗ[ℝ] E) :=
    mul_le_mul_of_nonneg_left htr (Real.rpow_nonneg (norm_nonneg q) _)
  have h2 : (p - 2) * ‖q‖ ^ (p - 4) * ⟪X q, q⟫_ℝ ≤ (p - 2) * ‖q‖ ^ (p - 4) * ⟪Y q, q⟫_ℝ :=
    mul_le_mul_of_nonneg_left (hXY q)
      (mul_nonneg (sub_nonneg.mpr hp) (Real.rpow_nonneg (norm_nonneg q) _))
  rw [pLaplaceJetEval_def, pLaplaceJetEval_def]
  linarith

private lemma abs_trace_le_finrank_mul_norm (X : E →L[ℝ] E) :
    |LinearMap.trace ℝ E (X : E →ₗ[ℝ] E)| ≤ (finrank ℝ E : ℝ) * ‖X‖ := by
  set b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc |∑ i, ⟪b i, X (b i)⟫_ℝ|
      ≤ ∑ i, |⟪b i, X (b i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E), ‖X‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc |⟪b i, X (b i)⟫_ℝ|
            ≤ ‖b i‖ * ‖X (b i)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖b i‖ * (‖X‖ * ‖b i‖) :=
              mul_le_mul_of_nonneg_left (X.le_opNorm (b i)) (norm_nonneg _)
          _ = ‖X‖ := by rw [b.norm_eq_one i]; ring
    _ = (finrank ℝ E : ℝ) * ‖X‖ := by simp

/-- Pointwise operator-norm bound on `pLaplaceJetEval` for $2 < p$. -/
theorem abs_pLaplaceJetEval_le {p : ℝ} (hp : 2 < p) (q : E) (X : E →L[ℝ] E) :
    |pLaplaceJetEval p q X| ≤ ((finrank ℝ E : ℝ) + (p - 2)) * ‖X‖ * ‖q‖ ^ (p - 2) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  rcases eq_or_ne q 0 with rfl | hq
  · simp [pLaplaceJetEval_zero_left hp.ne', Real.zero_rpow hp2.ne']
  · have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hpow : ‖q‖ ^ (p - 4) * ‖q‖ ^ 2 = ‖q‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖q‖ 2, ← Real.rpow_add hpos]
      congr 1; push_cast; ring
    have h1 : |‖q‖ ^ (p - 2) * LinearMap.trace ℝ E (X : E →ₗ[ℝ] E)| ≤
        (finrank ℝ E : ℝ) * ‖X‖ * ‖q‖ ^ (p - 2) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      nlinarith [abs_trace_le_finrank_mul_norm X, Real.rpow_pos_of_pos hpos (p - 2)]
    have h2 : |(p - 2) * ‖q‖ ^ (p - 4) * ⟪X q, q⟫_ℝ| ≤
        (p - 2) * ‖X‖ * ‖q‖ ^ (p - 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hp2, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      have hxq : |⟪X q, q⟫_ℝ| ≤ ‖X‖ * ‖q‖ ^ 2 := by
        calc |⟪X q, q⟫_ℝ| ≤ ‖X q‖ * ‖q‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖X‖ * ‖q‖) * ‖q‖ := mul_le_mul_of_nonneg_right (X.le_opNorm q) hpos.le
          _ = ‖X‖ * ‖q‖ ^ 2 := by ring
      calc (p - 2) * ‖q‖ ^ (p - 4) * |⟪X q, q⟫_ℝ|
          ≤ (p - 2) * ‖q‖ ^ (p - 4) * (‖X‖ * ‖q‖ ^ 2) := by gcongr
        _ = (p - 2) * ‖X‖ * (‖q‖ ^ (p - 4) * ‖q‖ ^ 2) := by ring
        _ = (p - 2) * ‖X‖ * ‖q‖ ^ (p - 2) := by rw [hpow]
    rw [pLaplaceJetEval_def]
    calc |‖q‖ ^ (p - 2) * LinearMap.trace ℝ E (X : E →ₗ[ℝ] E) +
            (p - 2) * ‖q‖ ^ (p - 4) * ⟪X q, q⟫_ℝ|
        ≤ |‖q‖ ^ (p - 2) * LinearMap.trace ℝ E (X : E →ₗ[ℝ] E)| +
            |(p - 2) * ‖q‖ ^ (p - 4) * ⟪X q, q⟫_ℝ| := abs_add_le _ _
      _ ≤ (finrank ℝ E : ℝ) * ‖X‖ * ‖q‖ ^ (p - 2) + (p - 2) * ‖X‖ * ‖q‖ ^ (p - 2) :=
          add_le_add h1 h2
      _ = ((finrank ℝ E : ℝ) + (p - 2)) * ‖X‖ * ‖q‖ ^ (p - 2) := by ring

/-- **Global joint continuity of `pLaplaceJetEval`** on $E \times (E \to_L[\mathbb{R}] E)$ in the
superquadratic regime $2 < p$ (including across $q = 0$). -/
theorem continuous_pLaplaceJetEval {p : ℝ} (hp : 2 < p) :
    Continuous (fun z : E × (E →L[ℝ] E) ↦ pLaplaceJetEval p z.1 z.2) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  rw [continuous_iff_continuousAt]
  rintro ⟨q₀, X₀⟩
  rcases eq_or_ne q₀ 0 with rfl | hq₀
  · rw [ContinuousAt, pLaplaceJetEval_zero_left hp.ne']
    refine squeeze_zero_norm (fun z ↦ by
      simpa only [Real.norm_eq_abs] using abs_pLaplaceJetEval_le hp z.1 z.2) ?_
    have hc : ContinuousAt
        (fun z : E × (E →L[ℝ] E) ↦ ((finrank ℝ E : ℝ) + (p - 2)) * ‖z.2‖ * ‖z.1‖ ^ (p - 2))
        (0, X₀) :=
      (continuousAt_const.mul continuousAt_snd.norm).mul
        (continuousAt_fst.norm.rpow_const (Or.inr hp2.le))
    simpa [Real.zero_rpow hp2.ne'] using hc.tendsto
  · set b := stdOrthonormalBasis ℝ E
    have htr_cont : Continuous (fun X : E →L[ℝ] E ↦ LinearMap.trace ℝ E (X : E →ₗ[ℝ] E)) := by
      rw [show (fun X : E →L[ℝ] E ↦ LinearMap.trace ℝ E (X : E →ₗ[ℝ] E)) =
        fun X ↦ ∑ i, ⟪b i, X (b i)⟫_ℝ from funext fun X ↦ LinearMap.trace_eq_sum_inner _ b]
      fun_prop
    have hq_ne : ‖q₀‖ ≠ 0 := norm_ne_zero_iff.mpr hq₀
    have hc1 : ContinuousAt (fun z : E × (E →L[ℝ] E) ↦
        ‖z.1‖ ^ (p - 2) * LinearMap.trace ℝ E (z.2 : E →ₗ[ℝ] E)) (q₀, X₀) :=
      (continuousAt_fst.norm.rpow_const (Or.inl hq_ne)).mul
        (htr_cont.continuousAt.comp continuousAt_snd)
    have hc2 : ContinuousAt (fun z : E × (E →L[ℝ] E) ↦
        (p - 2) * ‖z.1‖ ^ (p - 4) * ⟪z.2 z.1, z.1⟫_ℝ) (q₀, X₀) := by
      have hin : Continuous (fun z : E × (E →L[ℝ] E) ↦ ⟪z.2 z.1, z.1⟫_ℝ) :=
        (isBoundedBilinearMap_apply.continuous.comp (continuous_snd.prodMk continuous_fst)).inner
          continuous_fst
      exact (continuousAt_const.mul (continuousAt_fst.norm.rpow_const (Or.inl hq_ne))).mul
        hin.continuousAt
    exact hc1.add hc2

end JetFiniteDim

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function $u : E \to \mathbb{R}$ is a **viscosity subsolution** of $\Delta_p u = f$ on
$\Omega \subseteq E$ if at every $x_0 \in \Omega$ and for every $C^2$ test function $\varphi$
touching $u$ from above at $x_0$ on $\Omega$ (with $\nabla\varphi(x_0) \ne 0$ when $f(x_0) = 0$),
one has $f(x_0) \le \Delta_p \varphi(x_0)$. -/
def IsPLaplaceSubsolOn (p : ℝ) (Ω : Set E) (f u : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
    TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
    (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
    f x₀ ≤ TauCeti.PDE.classicalPLaplacian p φ x₀

/-- A function $u : E \to \mathbb{R}$ is a **viscosity supersolution** of $\Delta_p u = f$ on
$\Omega \subseteq E$ if at every $x_0 \in \Omega$ and for every $C^2$ test function $\varphi$
touching $u$ from below at $x_0$ on $\Omega$ (with $\nabla\varphi(x_0) \ne 0$ when $f(x_0) = 0$),
one has $\Delta_p \varphi(x_0) \le f(x_0)$. -/
def IsPLaplaceSupersolOn (p : ℝ) (Ω : Set E) (f u : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
    TauCeti.PDE.TouchesFromBelowOn Ω u φ x₀ →
    (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
    TauCeti.PDE.classicalPLaplacian p φ x₀ ≤ f x₀

/-- A function $u : E \to \mathbb{R}$ is a **viscosity solution** of $\Delta_p u = f$ on
$\Omega \subseteq E$ if it is simultaneously a viscosity subsolution and a viscosity
supersolution. -/
def IsPLaplaceSolOn (p : ℝ) (Ω : Set E) (f u : E → ℝ) : Prop :=
  IsPLaplaceSubsolOn p Ω f u ∧ IsPLaplaceSupersolOn p Ω f u

/-- Definitional unfolding of `IsPLaplaceSubsolOn`. -/
theorem isPLaplaceSubsolOn_def (p : ℝ) (Ω : Set E) (f u : E → ℝ) :
    IsPLaplaceSubsolOn p Ω f u =
      (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        f x₀ ≤ TauCeti.PDE.classicalPLaplacian p φ x₀) := by
  rfl

/-- Definitional unfolding of `IsPLaplaceSupersolOn`. -/
theorem isPLaplaceSupersolOn_def (p : ℝ) (Ω : Set E) (f u : E → ℝ) :
    IsPLaplaceSupersolOn p Ω f u =
      (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.TouchesFromBelowOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        TauCeti.PDE.classicalPLaplacian p φ x₀ ≤ f x₀) := by
  rfl

/-- Definitional unfolding of `IsPLaplaceSolOn`. -/
theorem isPLaplaceSolOn_def (p : ℝ) (Ω : Set E) (f u : E → ℝ) :
    IsPLaplaceSolOn p Ω f u =
      (IsPLaplaceSubsolOn p Ω f u ∧ IsPLaplaceSupersolOn p Ω f u) := by
  rfl

theorem isPLaplaceSubsolOn_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        f x₀ ≤ TauCeti.PDE.classicalPLaplacian p φ x₀ := by
  rfl

theorem isPLaplaceSupersolOn_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.TouchesFromBelowOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        TauCeti.PDE.classicalPLaplacian p φ x₀ ≤ f x₀ := by
  rfl

theorem isPLaplaceSolOn_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSolOn p Ω f u ↔
      IsPLaplaceSubsolOn p Ω f u ∧ IsPLaplaceSupersolOn p Ω f u := by
  rfl

/-- Subsolution projection of `IsPLaplaceSolOn`. -/
theorem IsPLaplaceSolOn.subsol {p : ℝ} {Ω : Set E} {f u : E → ℝ}
    (h : IsPLaplaceSolOn p Ω f u) : IsPLaplaceSubsolOn p Ω f u :=
  h.1

/-- Supersolution projection of `IsPLaplaceSolOn`. -/
theorem IsPLaplaceSolOn.supersol {p : ℝ} {Ω : Set E} {f u : E → ℝ}
    (h : IsPLaplaceSolOn p Ω f u) : IsPLaplaceSupersolOn p Ω f u :=
  h.2

end Predicates

section StructuralProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact negation duality: `-u` is a viscosity subsolution of $\Delta_p w = f$ if and only if
`u` is a viscosity supersolution of $\Delta_p u = -f$. -/
@[simp, grind =]
theorem isPLaplaceSubsolOn_neg_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSubsolOn p Ω f (-u) ↔ IsPLaplaceSupersolOn p Ω (-f) u := by
  rw [isPLaplaceSubsolOn_iff, isPLaplaceSupersolOn_iff]
  constructor
  · intro h x₀ hx₀ φ hφ ht hg
    have ht' : TauCeti.PDE.TouchesFromAboveOn Ω (-u) (-φ) x₀ :=
      TauCeti.PDE.touchesFromBelowOn_iff_neg.mp ht
    have hg' : f x₀ = 0 → ∇ (-φ) x₀ ≠ 0 := fun hf0 ↦ by
      rw [TauCeti.gradient_neg, neg_ne_zero]
      exact hg (by simp [hf0])
    have hstep := h x₀ hx₀ (-φ) hφ.neg ht' hg'
    rw [TauCeti.PDE.classicalPLaplacian_neg] at hstep
    simp only [Pi.neg_apply]
    linarith
  · intro h x₀ hx₀ φ hφ ht hg
    have ht' : TauCeti.PDE.TouchesFromBelowOn Ω u (-φ) x₀ := by
      rw [TauCeti.PDE.touchesFromBelowOn_iff_neg, neg_neg]
      exact ht
    have hg' : (-f) x₀ = 0 → ∇ (-φ) x₀ ≠ 0 := fun hf0 ↦ by
      rw [TauCeti.gradient_neg, neg_ne_zero]
      exact hg (neg_eq_zero.mp hf0)
    have hstep := h x₀ hx₀ (-φ) hφ.neg ht' hg'
    rw [TauCeti.PDE.classicalPLaplacian_neg] at hstep
    simp only [Pi.neg_apply] at hstep
    linarith

/-- Duality rewriting `IsPLaplaceSupersolOn p Ω f u` as `IsPLaplaceSubsolOn p Ω (-f) (-u)`. -/
theorem isPLaplaceSupersolOn_iff_subsol_neg {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔ IsPLaplaceSubsolOn p Ω (-f) (-u) := by
  rw [isPLaplaceSubsolOn_neg_iff, neg_neg]

/-- Exact negation duality: `-u` is a viscosity supersolution of $\Delta_p w = f$ if and only if
`u` is a viscosity subsolution of $\Delta_p u = -f$. -/
@[simp, grind =]
theorem isPLaplaceSupersolOn_neg_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSupersolOn p Ω f (-u) ↔ IsPLaplaceSubsolOn p Ω (-f) u := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, neg_neg]

/-- Exact negation duality for viscosity solutions of $\Delta_p u = f$. -/
@[simp, grind =]
theorem isPLaplaceSolOn_neg_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSolOn p Ω f (-u) ↔ IsPLaplaceSolOn p Ω (-f) u := by
  rw [isPLaplaceSolOn_iff, isPLaplaceSolOn_iff, isPLaplaceSubsolOn_neg_iff,
    isPLaplaceSupersolOn_neg_iff, and_comm]

/-- Adding a constant to $u$ preserves `IsPLaplaceSubsolOn`. -/
theorem IsPLaplaceSubsolOn.add_const {p : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsPLaplaceSubsolOn p Ω f u) (c : ℝ) :
    IsPLaplaceSubsolOn p Ω f (fun x ↦ u x + c) := by
  rw [isPLaplaceSubsolOn_iff] at hu ⊢
  intro x₀ hx₀ φ hφ ht hg
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have ht' : TauCeti.PDE.TouchesFromAboveOn Ω u (fun x ↦ φ x - c) x₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff]
    exact ⟨ht.1, by linarith [ht.2.1], ht.2.2.mono fun y hy ↦ by linarith⟩
  have hgrad : ∇ (fun x ↦ φ x - c) x₀ = ∇ φ x₀ := by
    simp [gradient, fderiv_sub_const]
  have hstep := hu x₀ hx₀ (fun x ↦ φ x - c) (hφ.sub contDiffAt_const) ht'
    (fun hf0 ↦ by rw [hgrad]; exact hg hf0)
  simpa only [sub_eq_add_neg, TauCeti.PDE.classicalPLaplacian_add_const] using hstep

/-- Adding a constant to $u$ preserves `IsPLaplaceSupersolOn`. -/
theorem IsPLaplaceSupersolOn.add_const {p : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsPLaplaceSupersolOn p Ω f u) (c : ℝ) :
    IsPLaplaceSupersolOn p Ω f (fun x ↦ u x + c) := by
  have hneg : IsPLaplaceSubsolOn p Ω (-f) (fun x ↦ (-u) x + (-c)) :=
    (isPLaplaceSupersolOn_iff_subsol_neg.mp hu).add_const (-c)
  have heq : (fun x ↦ (-u) x + (-c)) = -(fun x ↦ u x + c) := by ext x; simp; ring
  rw [heq, isPLaplaceSubsolOn_neg_iff, neg_neg] at hneg
  exact hneg

/-- Adding a constant to $u$ preserves `IsPLaplaceSolOn`. -/
theorem IsPLaplaceSolOn.add_const {p : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsPLaplaceSolOn p Ω f u) (c : ℝ) :
    IsPLaplaceSolOn p Ω f (fun x ↦ u x + c) :=
  ⟨hu.subsol.add_const c, hu.supersol.add_const c⟩

/-- Constant-shift invariance of `IsPLaplaceSubsolOn`. -/
@[simp]
theorem isPLaplaceSubsolOn_add_const_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} (c : ℝ) :
    IsPLaplaceSubsolOn p Ω f (fun x ↦ u x + c) ↔ IsPLaplaceSubsolOn p Ω f u :=
  ⟨fun h ↦ by simpa using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Constant-shift invariance of `IsPLaplaceSupersolOn`. -/
@[simp]
theorem isPLaplaceSupersolOn_add_const_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} (c : ℝ) :
    IsPLaplaceSupersolOn p Ω f (fun x ↦ u x + c) ↔ IsPLaplaceSupersolOn p Ω f u :=
  ⟨fun h ↦ by simpa using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Constant-shift invariance of `IsPLaplaceSolOn`. -/
@[simp]
theorem isPLaplaceSolOn_add_const_iff {p : ℝ} {Ω : Set E} {f u : E → ℝ} (c : ℝ) :
    IsPLaplaceSolOn p Ω f (fun x ↦ u x + c) ↔ IsPLaplaceSolOn p Ω f u :=
  ⟨fun h ↦ by simpa using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Restriction of `IsPLaplaceSubsolOn` to an open subset $U \subseteq \Omega$. -/
theorem IsPLaplaceSubsolOn.mono_open {p : ℝ} {U Ω : Set E} {f u : E → ℝ}
    (hu : IsPLaplaceSubsolOn p Ω f u) (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    IsPLaplaceSubsolOn p U f u := by
  rw [isPLaplaceSubsolOn_iff] at hu ⊢
  intro x₀ hx₀ φ hφ ht hg
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have ht' : TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff]
    refine ⟨hUΩ hx₀, ht.2.1, ?_⟩
    have hnhds : 𝓝[U] x₀ = 𝓝 x₀ := hU.nhdsWithin_eq hx₀
    rw [hnhds] at ht
    exact ht.2.2.filter_mono nhdsWithin_le_nhds
  exact hu x₀ (hUΩ hx₀) φ hφ ht' hg

/-- Restriction of `IsPLaplaceSupersolOn` to an open subset $U \subseteq \Omega$. -/
theorem IsPLaplaceSupersolOn.mono_open {p : ℝ} {U Ω : Set E} {f u : E → ℝ}
    (hu : IsPLaplaceSupersolOn p Ω f u) (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    IsPLaplaceSupersolOn p U f u := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg] at hu ⊢
  exact hu.mono_open hU hUΩ

/-- Source monotonicity for viscosity subsolutions in the superquadratic regime $2 < p$: if
$f_1 \le f_2$ on $\Omega$ and $u$ is a viscosity subsolution for $f_2$, then $u$ is a viscosity
subsolution for $f_1$. -/
theorem IsPLaplaceSubsolOn.mono_rhs {p : ℝ} (hp : 2 < p) {Ω : Set E} {f₁ f₂ u : E → ℝ}
    (hu : IsPLaplaceSubsolOn p Ω f₂ u) (hf : ∀ x ∈ Ω, f₁ x ≤ f₂ x) :
    IsPLaplaceSubsolOn p Ω f₁ u := by
  rw [isPLaplaceSubsolOn_iff] at hu ⊢
  intro x₀ hx₀ φ hφ ht hg₁
  by_cases hgrad : ∇ φ x₀ = 0
  · by_cases hf₂0 : f₂ x₀ = 0
    · rw [classicalPLaplacian_eq_pLaplaceJetEval, hgrad, pLaplaceJetEval_zero_left hp.ne']
      exact (hf x₀ hx₀).trans_eq hf₂0
    · exact (hf x₀ hx₀).trans (hu x₀ hx₀ φ hφ ht fun h0 ↦ (hf₂0 h0).elim)
  · exact (hf x₀ hx₀).trans (hu x₀ hx₀ φ hφ ht fun _ ↦ hgrad)

/-- Source monotonicity for viscosity supersolutions in the superquadratic regime $2 < p$: if
$f_1 \le f_2$ on $\Omega$ and $v$ is a viscosity supersolution for $f_1$, then $v$ is a viscosity
supersolution for $f_2$. -/
theorem IsPLaplaceSupersolOn.mono_rhs {p : ℝ} (hp : 2 < p) {Ω : Set E} {f₁ f₂ v : E → ℝ}
    (hv : IsPLaplaceSupersolOn p Ω f₁ v) (hf : ∀ x ∈ Ω, f₁ x ≤ f₂ x) :
    IsPLaplaceSupersolOn p Ω f₂ v := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg] at hv ⊢
  exact hv.mono_rhs hp fun x hx ↦ neg_le_neg (hf x hx)

end StructuralProperties

/-! ### Section 2: Equivalent Test-Function, Semijet, and Classical Characterizations -/

section Equivalences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unrestricted gradient characterization (subsolutions, $2 < p$)**: when $2 < p$, the
critical-point guard $f(x_0) = 0 \implies \nabla\varphi(x_0) \ne 0$ can be omitted without
changing `IsPLaplaceSubsolOn`. -/
theorem isPLaplaceSubsolOn_iff_unrestricted {p : ℝ} (hp : 2 < p) {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
        f x₀ ≤ TauCeti.PDE.classicalPLaplacian p φ x₀ := by
  rw [isPLaplaceSubsolOn_iff]
  refine ⟨fun hu x₀ hx₀ φ hφ ht ↦ ?_, fun hu x₀ hx₀ φ hφ ht _ ↦ hu x₀ hx₀ φ hφ ht⟩
  by_cases hgrad : ∇ φ x₀ = 0
  · by_cases hf0 : f x₀ = 0
    · rw [hf0, classicalPLaplacian_eq_pLaplaceJetEval, hgrad, pLaplaceJetEval_zero_left hp.ne']
    · exact hu x₀ hx₀ φ hφ ht fun h0 ↦ (hf0 h0).elim
  · exact hu x₀ hx₀ φ hφ ht fun _ ↦ hgrad

/-- **Unrestricted gradient characterization (supersolutions, $2 < p$)**. -/
theorem isPLaplaceSupersolOn_iff_unrestricted {p : ℝ} (hp : 2 < p) {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.TouchesFromBelowOn Ω u φ x₀ →
        TauCeti.PDE.classicalPLaplacian p φ x₀ ≤ f x₀ := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, isPLaplaceSubsolOn_iff_unrestricted hp]
  constructor
  · intro h x₀ hx₀ φ hφ ht
    have hstep := h x₀ hx₀ (-φ) hφ.neg (TauCeti.PDE.touchesFromBelowOn_iff_neg.mp ht)
    rw [TauCeti.PDE.classicalPLaplacian_neg] at hstep
    simp only [Pi.neg_apply] at hstep
    linarith
  · intro h x₀ hx₀ φ hφ ht
    have ht' : TauCeti.PDE.TouchesFromBelowOn Ω u (-φ) x₀ := by
      rw [TauCeti.PDE.touchesFromBelowOn_iff_neg, neg_neg]
      exact ht
    have hstep := h x₀ hx₀ (-φ) hφ.neg ht'
    rw [TauCeti.PDE.classicalPLaplacian_neg] at hstep
    simp only [Pi.neg_apply]
    linarith

private lemma two_le_infty : (2 : ℕ∞ω) ≤ ∞ := by decide

/-- **Smooth ($C^\infty$) strictly touching characterization (subsolutions)**: for every
$p \in \mathbb{R}$, testing against $C^2$ touching functions from above is equivalent to testing
against globally $C^\infty$ functions strictly touching from above. -/
theorem isPLaplaceSubsolOn_iff_smooth {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
        TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        f x₀ ≤ TauCeti.PDE.classicalPLaplacian p φ x₀ := by
  rw [isPLaplaceSubsolOn_iff]
  refine ⟨fun hu x₀ hx₀ φ hφ ht hg ↦ hu x₀ hx₀ φ (hφ.contDiffAt.of_le two_le_infty)
    ht.touchesFromAboveOn hg, fun h x₀ hx₀ φ hφ ht hg ↦ ?_⟩
  have hjet := TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht
  set C : ℝ := ‖∇ φ x₀‖ ^ (p - 2) * (finrank ℝ E : ℝ) +
    (p - 2) * ‖∇ φ x₀‖ ^ (p - 4) * ‖∇ φ x₀‖ ^ 2
  have hseq : ∀ n : ℕ,
      f x₀ ≤ TauCeti.PDE.classicalPLaplacian p φ x₀ + ((n : ℝ) + 1)⁻¹ * C := fun n ↦ by
    obtain ⟨hcd, hst, hgrad, hhess⟩ :=
      TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hjet
        (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
    have hstep := h x₀ hx₀ _ (hcd.of_le le_top) hst (fun hf0 ↦ by rw [hgrad]; exact hg hf0)
    rw [classicalPLaplacian_eq_pLaplaceJetEval, hgrad, hhess,
      pLaplaceJetEval_add_smul_id, ← classicalPLaplacian_eq_pLaplaceJetEval] at hstep
    exact hstep
  have hlim_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ TauCeti.PDE.classicalPLaplacian p φ x₀ + ((n : ℝ) + 1)⁻¹ * C)
      atTop (𝓝 (TauCeti.PDE.classicalPLaplacian p φ x₀)) := by
    simpa using tendsto_const_nhds.add (hlim_inv.mul_const C)
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hseq)

/-- **Smooth ($C^\infty$) strictly touching characterization (supersolutions)**. -/
theorem isPLaplaceSupersolOn_iff_smooth {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
        TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        TauCeti.PDE.classicalPLaplacian p φ x₀ ≤ f x₀ := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, isPLaplaceSubsolOn_iff_smooth]
  constructor
  · intro h x₀ hx₀ φ hφ ht hg
    have hg' : (-f) x₀ = 0 → ∇ (-φ) x₀ ≠ 0 := fun hf0 ↦ by
      rw [TauCeti.gradient_neg, neg_ne_zero]
      exact hg (neg_eq_zero.mp hf0)
    have hstep := h x₀ hx₀ (-φ) hφ.neg (TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp ht) hg'
    rw [TauCeti.PDE.classicalPLaplacian_neg] at hstep
    simp only [Pi.neg_apply] at hstep
    linarith
  · intro h x₀ hx₀ φ hφ ht hg
    have ht' : TauCeti.PDE.StrictTouchesFromBelowOn Ω u (-φ) x₀ := by
      rw [TauCeti.PDE.strictTouchesFromBelowOn_iff_neg, neg_neg]
      exact ht
    have hg' : f x₀ = 0 → ∇ (-φ) x₀ ≠ 0 := fun hf0 ↦ by
      rw [TauCeti.gradient_neg, neg_ne_zero]
      exact hg (by simp [hf0])
    have hstep := h x₀ hx₀ (-φ) hφ.neg ht' hg'
    rw [TauCeti.PDE.classicalPLaplacian_neg] at hstep
    simp only [Pi.neg_apply]
    linarith

/-- **Strict contact characterization (subsolutions)**: testing with $C^2$ touching functions from
above is equivalent to testing with $C^2$ strictly touching functions from above. -/
theorem isPLaplaceSubsolOn_iff_strict {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        f x₀ ≤ TauCeti.PDE.classicalPLaplacian p φ x₀ := by
  refine ⟨fun hu x₀ hx₀ φ hφ ht hg ↦
    isPLaplaceSubsolOn_iff.mp hu x₀ hx₀ φ hφ ht.touchesFromAboveOn hg,
    fun h ↦ isPLaplaceSubsolOn_iff_smooth.mpr fun x₀ hx₀ φ hφ ht hg ↦
      h x₀ hx₀ φ (hφ.contDiffAt.of_le two_le_infty) ht hg⟩

/-- **Strict contact characterization (supersolutions)**. -/
theorem isPLaplaceSupersolOn_iff_strict {p : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        TauCeti.PDE.classicalPLaplacian p φ x₀ ≤ f x₀ := by
  refine ⟨fun hu x₀ hx₀ φ hφ ht hg ↦
    isPLaplaceSupersolOn_iff.mp hu x₀ hx₀ φ hφ ht.touchesFromBelowOn hg,
    fun h ↦ isPLaplaceSupersolOn_iff_smooth.mpr fun x₀ hx₀ φ hφ ht hg ↦
      h x₀ hx₀ φ (hφ.contDiffAt.of_le two_le_infty) ht hg⟩

/-- **Non-vanishing $p$-Laplacian test-function characterization (subsolutions)**: on a nontrivial
space $E$ with $2 < p$, it suffices to test against smooth strictly touching functions $\varphi$
satisfying additionally $\nabla\varphi(x_0) \ne 0 \implies \Delta_p\varphi(x_0) \ne 0$. -/
theorem isPLaplaceSubsolOn_iff_smooth_ne_zero [Nontrivial E] {p : ℝ} (hp : 2 < p)
    {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
        TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        (∇ φ x₀ ≠ 0 → TauCeti.PDE.classicalPLaplacian p φ x₀ ≠ 0) →
        f x₀ ≤ TauCeti.PDE.classicalPLaplacian p φ x₀ := by
  refine ⟨fun hu x₀ hx₀ φ hφ ht hg _ ↦ isPLaplaceSubsolOn_iff_smooth.mp hu x₀ hx₀ φ hφ ht hg,
    fun h ↦ isPLaplaceSubsolOn_iff_smooth.mpr fun x₀ hx₀ φ hφ ht hg ↦ ?_⟩
  by_cases hgrad0 : ∇ φ x₀ = 0
  · exact h x₀ hx₀ φ hφ ht hg fun hne ↦ (hne hgrad0).elim
  · by_cases hlap0 : TauCeti.PDE.classicalPLaplacian p φ x₀ = 0
    · have hjet := TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn
        (hφ.contDiffAt.of_le two_le_infty) ht.touchesFromAboveOn
      have hdim : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast finrank_pos
      have hcoef_pos : 0 < ((finrank ℝ E : ℝ) + p - 2) * ‖∇ φ x₀‖ ^ (p - 2) :=
        mul_pos (by linarith) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad0) _)
      set S : ℝ := ((finrank ℝ E : ℝ) + p - 2) * ‖∇ φ x₀‖ ^ (p - 2)
      have hseq : ∀ n : ℕ, f x₀ ≤ ((n : ℝ) + 1)⁻¹ * S := fun n ↦ by
        have hδ : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        set ψ : E → ℝ := fun y ↦ u x₀ + ⟪∇ φ x₀, y - x₀⟫_ℝ +
          (1 / 2 : ℝ) * ⟪(TauCeti.hessianOperator φ x₀ +
            ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) (y - x₀), y - x₀⟫_ℝ
        obtain ⟨hcd, hst, hgr, hhess⟩ :
            ContDiff ℝ ⊤ ψ ∧ TauCeti.PDE.StrictTouchesFromAboveOn Ω u ψ x₀ ∧
              ∇ ψ x₀ = ∇ φ x₀ ∧
              TauCeti.hessianOperator ψ x₀ =
                TauCeti.hessianOperator φ x₀ + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E :=
          TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hjet hδ
        have hval : TauCeti.PDE.classicalPLaplacian p ψ x₀ = ((n : ℝ) + 1)⁻¹ * S := by
          rw [classicalPLaplacian_eq_pLaplaceJetEval, hgr, hhess,
            pLaplaceJetEval_add_smul_id_of_ne_zero p hgrad0,
            ← classicalPLaplacian_eq_pLaplaceJetEval, hlap0, zero_add, mul_assoc]
        have hstep := h x₀ hx₀ ψ (hcd.of_le le_top) hst (fun hf0 ↦ by rw [hgr]; exact hg hf0)
          (fun _ ↦ by rw [hval]; exact (mul_pos hδ hcoef_pos).ne')
        rwa [hval] at hstep
      have hlim_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * S) atTop (𝓝 0) := by
        simpa using hlim_inv.mul_const S
      rw [hlap0]
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall hseq)
    · exact h x₀ hx₀ φ hφ ht hg fun _ ↦ hlap0

/-- **Non-vanishing $p$-Laplacian test-function characterization (supersolutions)**. -/
theorem isPLaplaceSupersolOn_iff_smooth_ne_zero [Nontrivial E] {p : ℝ} (hp : 2 < p)
    {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
        TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x₀ →
        (f x₀ = 0 → ∇ φ x₀ ≠ 0) →
        (∇ φ x₀ ≠ 0 → TauCeti.PDE.classicalPLaplacian p φ x₀ ≠ 0) →
        TauCeti.PDE.classicalPLaplacian p φ x₀ ≤ f x₀ := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, isPLaplaceSubsolOn_iff_smooth_ne_zero hp]
  constructor
  · intro h x₀ hx₀ φ hφ ht hg hnz
    have hg' : (-f) x₀ = 0 → ∇ (-φ) x₀ ≠ 0 := fun hf0 ↦ by
      rw [TauCeti.gradient_neg, neg_ne_zero]
      exact hg (neg_eq_zero.mp hf0)
    have hnz' : ∇ (-φ) x₀ ≠ 0 → TauCeti.PDE.classicalPLaplacian p (-φ) x₀ ≠ 0 := fun hne ↦ by
      rw [TauCeti.PDE.classicalPLaplacian_neg, neg_ne_zero]
      exact hnz (by simpa [TauCeti.gradient_neg] using hne)
    have hstep := h x₀ hx₀ (-φ) hφ.neg (TauCeti.PDE.strictTouchesFromBelowOn_iff_neg.mp ht) hg' hnz'
    rw [TauCeti.PDE.classicalPLaplacian_neg] at hstep
    simp only [Pi.neg_apply] at hstep
    linarith
  · intro h x₀ hx₀ φ hφ ht hg hnz
    have ht' : TauCeti.PDE.StrictTouchesFromBelowOn Ω u (-φ) x₀ := by
      rw [TauCeti.PDE.strictTouchesFromBelowOn_iff_neg, neg_neg]
      exact ht
    have hg' : f x₀ = 0 → ∇ (-φ) x₀ ≠ 0 := fun hf0 ↦ by
      rw [TauCeti.gradient_neg, neg_ne_zero]
      exact hg (by simp [hf0])
    have hnz' : ∇ (-φ) x₀ ≠ 0 → TauCeti.PDE.classicalPLaplacian p (-φ) x₀ ≠ 0 := fun hne ↦ by
      rw [TauCeti.PDE.classicalPLaplacian_neg, neg_ne_zero]
      exact hnz (by simpa [TauCeti.gradient_neg] using hne)
    have hstep := h x₀ hx₀ (-φ) hφ.neg ht' hg' hnz'
    rw [TauCeti.PDE.classicalPLaplacian_neg] at hstep
    simp only [Pi.neg_apply]
    linarith

/-- **Second-order upper-semijet characterization (subsolutions, $2 < p$)**: `u` is a viscosity
subsolution of $\Delta_p u = f$ on $\Omega$ if and only if $f(x_0) \le \Delta_p(q, X)$ for every
$x_0 \in \Omega$ and every $(q, X) \in J^{2,+}_\Omega u(x_0)$. -/
theorem isPLaplaceSubsolOn_iff_upperSemijet {p : ℝ} (hp : 2 < p) {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ (q : E) (X : E →L[ℝ] E),
        (q, X) ∈ TauCeti.PDE.upperSemijet Ω u x₀ → f x₀ ≤ pLaplaceJetEval p q X := by
  rw [isPLaplaceSubsolOn_iff_unrestricted hp]
  constructor
  · intro hu x₀ hx₀ q X hjet
    set C : ℝ := ‖q‖ ^ (p - 2) * (finrank ℝ E : ℝ) + (p - 2) * ‖q‖ ^ (p - 4) * ‖q‖ ^ 2
    have hseq : ∀ n : ℕ, f x₀ ≤ pLaplaceJetEval p q X + ((n : ℝ) + 1)⁻¹ * C := fun n ↦ by
      obtain ⟨hcd, hst, hgr, hhess⟩ :=
        TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hjet
          (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      have hstep := hu x₀ hx₀ _ (hcd.contDiffAt.of_le le_top) hst.touchesFromAboveOn
      rwa [classicalPLaplacian_eq_pLaplaceJetEval, hgr, hhess, pLaplaceJetEval_add_smul_id]
        at hstep
    have hlim_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n : ℕ ↦ pLaplaceJetEval p q X + ((n : ℝ) + 1)⁻¹ * C) atTop
        (𝓝 (pLaplaceJetEval p q X)) := by
      simpa using tendsto_const_nhds.add (hlim_inv.mul_const C)
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hseq)
  · intro h x₀ hx₀ φ hφ ht
    rw [classicalPLaplacian_eq_pLaplaceJetEval]
    exact h x₀ hx₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)
      (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht)

/-- **Second-order lower-semijet characterization (supersolutions, $2 < p$)**. -/
theorem isPLaplaceSupersolOn_iff_lowerSemijet {p : ℝ} (hp : 2 < p) {Ω : Set E} {f u : E → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔
      ∀ x₀ ∈ Ω, ∀ (q : E) (X : E →L[ℝ] E),
        (q, X) ∈ TauCeti.PDE.lowerSemijet Ω u x₀ → pLaplaceJetEval p q X ≤ f x₀ := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, isPLaplaceSubsolOn_iff_upperSemijet hp]
  constructor
  · intro h x₀ hx₀ q X hjet
    have hstep := h x₀ hx₀ (-q) (-X)
      (TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hjet)
    rw [pLaplaceJetEval_neg_left, pLaplaceJetEval_neg_right] at hstep
    simp only [Pi.neg_apply] at hstep
    linarith
  · intro h x₀ hx₀ q X hjet
    have hjet' : (-q, -X) ∈ TauCeti.PDE.lowerSemijet Ω u x₀ := by
      rw [TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet, neg_neg, neg_neg]
      exact hjet
    have hstep := h x₀ hx₀ (-q) (-X) hjet'
    rw [pLaplaceJetEval_neg_left, pLaplaceJetEval_neg_right] at hstep
    simp only [Pi.neg_apply]
    linarith

/-- **Classical $C^2$ equivalence (subsolutions, $2 < p$)**: on an open set $\Omega$, a function
$u \in C^2(\Omega)$ is a viscosity subsolution of $\Delta_p u = f$ if and only if
$f(x) \le \Delta_p u(x)$ pointwise on $\Omega$. -/
theorem isPLaplaceSubsolOn_iff_classical {p : ℝ} (hp : 2 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    IsPLaplaceSubsolOn p Ω f u ↔ ∀ x ∈ Ω, f x ≤ TauCeti.PDE.classicalPLaplacian p u x := by
  rw [isPLaplaceSubsolOn_iff_upperSemijet hp]
  constructor
  · intro h x hx
    rw [classicalPLaplacian_eq_pLaplaceJetEval]
    exact h x hx (∇ u x) (TauCeti.hessianOperator u x)
      (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn (hu.contDiffAt (hΩ.mem_nhds hx))
        (TauCeti.PDE.touchesFromAboveOn_iff.mpr
          ⟨hx, rfl, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩))
  · intro h x hx q X hjet
    obtain ⟨rfl, hle⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ
      (hu.contDiffAt (hΩ.mem_nhds hx)) hjet
    calc f x ≤ TauCeti.PDE.classicalPLaplacian p u x := h x hx
      _ = pLaplaceJetEval p (∇ u x) (TauCeti.hessianOperator u x) :=
          classicalPLaplacian_eq_pLaplaceJetEval p u x
      _ ≤ pLaplaceJetEval p (∇ u x) X := pLaplaceJetEval_mono_right hp.le (∇ u x) hle

/-- **Classical $C^2$ equivalence (supersolutions, $2 < p$)**. -/
theorem isPLaplaceSupersolOn_iff_classical {p : ℝ} (hp : 2 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    IsPLaplaceSupersolOn p Ω f u ↔ ∀ x ∈ Ω, TauCeti.PDE.classicalPLaplacian p u x ≤ f x := by
  have hu' : ContDiffOn ℝ 2 (-u) Ω := hu.neg
  rw [isPLaplaceSupersolOn_iff_subsol_neg, isPLaplaceSubsolOn_iff_classical hp hΩ hu']
  simp only [Pi.neg_apply, TauCeti.PDE.classicalPLaplacian_neg, neg_le_neg_iff]

/-- **Classical $C^2$ equivalence (solutions, $2 < p$)**. -/
theorem isPLaplaceSolOn_iff_classical {p : ℝ} (hp : 2 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    IsPLaplaceSolOn p Ω f u ↔ ∀ x ∈ Ω, TauCeti.PDE.classicalPLaplacian p u x = f x := by
  rw [isPLaplaceSolOn_iff, isPLaplaceSubsolOn_iff_classical hp hΩ hu,
    isPLaplaceSupersolOn_iff_classical hp hΩ hu]
  exact ⟨fun ⟨h1, h2⟩ x hx ↦ le_antisymm (h2 x hx) (h1 x hx),
    fun h ↦ ⟨fun x hx ↦ (h x hx).ge, fun x hx ↦ (h x hx).le⟩⟩

/-! ### Section 3: Base Cases and Sharpness Checks -/

/-- Any constant function is a viscosity solution of the homogeneous $p$-Laplace equation
$\Delta_p u = 0$ on any open set $\Omega \subseteq E$ for $2 < p$. -/
theorem isPLaplaceSolOn_const_zero {p : ℝ} (hp : 2 < p) {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) :
    IsPLaplaceSolOn p Ω (fun _ ↦ 0) (fun _ ↦ c) := by
  rw [isPLaplaceSolOn_iff_classical hp hΩ contDiffOn_const]
  intro x _
  exact TauCeti.PDE.classicalPLaplacian_const p c x

/-- A constant function cannot be a viscosity subsolution of $\Delta_p u = \lambda$ on a nonempty
open set $\Omega \subseteq E$ when $2 < p$ and $0 < \lambda$. -/
theorem not_isPLaplaceSubsolOn_const_pos {p : ℝ} (hp : 2 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    ¬ IsPLaplaceSubsolOn p Ω (fun _ ↦ lam) (fun _ ↦ c) := by
  rw [isPLaplaceSubsolOn_iff_classical hp hΩ contDiffOn_const]
  rcases hne with ⟨x₀, hx₀⟩
  intro h
  have hstep := h x₀ hx₀
  rw [TauCeti.PDE.classicalPLaplacian_const] at hstep
  linarith

end Equivalences

end Viscosity
