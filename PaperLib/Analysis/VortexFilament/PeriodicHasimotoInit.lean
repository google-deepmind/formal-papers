module

public import PaperLib.Analysis.VortexFilament.PeriodicCurve
public import PaperLib.Analysis.VortexFilament.PeriodicCurveImpulse
public import PaperLib.Analysis.VortexFilament.PeriodicHasimotoFrame
public import PaperLib.Analysis.VortexFilament.PeriodicSobolevTools
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative

import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# Periodic Forward Hasimoto Transform and Matrix Dyson ODE Infrastructure

Sobolev derivative-lift estimates on `TauCeti.CircleSobolev`, $3 \times 3$ real matrix Dyson ODE
infrastructure via `EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)`, and the forward
periodic parallel-frame Hasimoto transform (`exists_periodicHasimoto_init`) on
$H^4(\mathbb{T}_L; \mathbb{R}^3)$ arclength-parametrized curves.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Sobolev derivative lift and norm estimate**:
  `VortexFilament.norm_le_of_derivative_circleSobolev`,
  `VortexFilament.exists_circleSobolev_succ_of_derivative`.
- **Matrix Dyson ODE infrastructure**:
  `VortexFilament.matCLMEquiv`, `VortexFilament.matDyson`, `VortexFilament.hasDerivAt_matDyson`,
  `VortexFilament.continuous_parametric_matDyson`, `VortexFilament.eq_of_hasDerivAt_mul_mat`,
  `VortexFilament.mem_specialOrthogonalGroup_of_hasDerivAt_mul_skew`,
  `VortexFilament.norm_le_of_hasDerivAt_linear_bound`.
- **Forward periodic parallel-frame Hasimoto transform**:
  `VortexFilament.exists_periodicHasimoto_init`.
-/

public section

namespace VortexFilament

open Complex Matrix Real TauCeti TauCeti.CircleSobolev

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Sobolev Derivative Lift and Norm Estimate -/

section DerivativeLift

private lemma weight_succ_mul_norm_sq_le {L : ℝ} [hL : Fact (0 < L)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : ℝ} (c d : ℤ → E)
    (hd : ∀ n : ℤ, d n = (2 * π * Complex.I * (n : ℂ) / (L : ℂ)) • c n) (n : ℤ) :
    (weight (s + 1) n * ‖c n‖) ^ 2 ≤
      (weight 0 n * ‖c n‖) ^ 2 + (L / π) ^ 2 * (weight s n * ‖d n‖) ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    have hw : weight (s + 1) 0 = 1 := by
      rw [weight_def]; simp
    rw [hw, weight_zero_left]
    have hnn : 0 ≤ (L / π) ^ 2 * (weight s 0 * ‖d 0‖) ^ 2 := by positivity
    linarith
  · have hLpos : 0 < L := hL.out
    have hpi : 0 < π := Real.pi_pos
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    have hw_le : weight (s + 1) n ≤ (2 * |(n : ℝ)|) * weight s n := by
      rw [weight_add, weight_def 1 n, Real.rpow_one, mul_comm (weight s n)]
      exact mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg s n)
    have hdn : ‖d n‖ = (2 * π * |(n : ℝ)| / L) * ‖c n‖ := by
      rw [hd n, norm_smul, norm_div, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_intCast,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hpi, abs_of_pos hLpos, mul_one]
    have hmain : weight (s + 1) n * ‖c n‖ ≤ (L / π) * (weight s n * ‖d n‖) := by
      rw [hdn]
      have halg : (L / π) * (weight s n * (2 * π * |(n : ℝ)| / L * ‖c n‖)) =
          2 * |(n : ℝ)| * weight s n * ‖c n‖ := by
        field_simp [hLpos.ne', hpi.ne']
      rw [halg]
      exact mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
    have hsq : (weight (s + 1) n * ‖c n‖) ^ 2 ≤ ((L / π) * (weight s n * ‖d n‖)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)) hmain 2
    rw [mul_pow] at hsq
    have h0 : 0 ≤ (weight 0 n * ‖c n‖) ^ 2 := sq_nonneg _
    linarith

/-- $H^{s+1}$ norm bound in terms of $H^0$ norm and the $H^s$ norm of the first derivative. -/
theorem norm_le_of_derivative_circleSobolev {L : ℝ} [hL : Fact (0 < L)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : ℝ} (hs : 0 ≤ s) (v : CircleSobolev (s + 1) E) :
    ‖v‖ ≤ ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s + 1) v‖ +
      (L / π) * ‖CircleSobolev.derivative L (le_refl (s + 1)) v‖ := by
  have h1 := CircleSobolev.hasSum_sq_weight_mul_norm_coeff v
  have h2 := CircleSobolev.hasSum_sq_weight_mul_norm_coeff
    (CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s + 1) v)
  have h3 := (CircleSobolev.hasSum_sq_weight_mul_norm_coeff
    (CircleSobolev.derivative L (le_refl (s + 1)) v)).mul_left ((L / π) ^ 2)
  have hsum := h2.add h3
  have hle : ‖v‖ ^ 2 ≤
      ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s + 1) v‖ ^ 2 +
        (L / π) ^ 2 * ‖CircleSobolev.derivative L (le_refl (s + 1)) v‖ ^ 2 := by
    refine hasSum_le (fun n ↦ ?_) h1 hsum
    simpa only [coeff_inclusion] using
      weight_succ_mul_norm_sq_le (L := L) (s := s) v.coeff
        (CircleSobolev.derivative L (le_refl (s + 1)) v).coeff
        (fun k ↦ by simp [coeff_derivative]) n
  have hLpos : 0 < L := hL.out
  have hpi : 0 < π := Real.pi_pos
  have hrhs_nn : 0 ≤ ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s + 1) v‖ +
      (L / π) * ‖CircleSobolev.derivative L (le_refl (s + 1)) v‖ := by positivity
  have hsq : ‖v‖ ^ 2 ≤
      (‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s + 1) v‖ +
        (L / π) * ‖CircleSobolev.derivative L (le_refl (s + 1)) v‖) ^ 2 := by
    have hcross : 0 ≤ 2 * ‖CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s + 1) v‖ *
        ((L / π) * ‖CircleSobolev.derivative L (le_refl (s + 1)) v‖) := by positivity
    nlinarith
  nlinarith [norm_nonneg v]

/-- Sobolev regularity bootstrap: if $u \in H^1(\mathbb{T}_L; E)$ has first derivative equal to the
inclusion of $g \in H^s(\mathbb{T}_L; E)$ ($s \ge 0$), then $u$ lifts to $H^{s+1}(\mathbb{T}_L; E)$
with derivative $g$. -/
theorem exists_circleSobolev_succ_of_derivative {L : ℝ} [Fact (0 < L)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : ℝ} (hs : 0 ≤ s) (u : CircleSobolev 1 E) (g : CircleSobolev s E)
    (hder : CircleSobolev.derivative L (by norm_num : (0 : ℝ) + 1 ≤ 1) u =
      CircleSobolev.inclusion hs g) :
    ∃ v : CircleSobolev (s + 1) E,
      CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ s + 1) v =
        CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u ∧
      CircleSobolev.derivative L (le_refl (s + 1)) v = g := by
  have hg_coeff : ∀ n : ℤ, g.coeff n = (2 * π * Complex.I * (n : ℂ) / (L : ℂ)) • u.coeff n := by
    intro n
    have h := congrArg (fun a : CircleSobolev 0 E ↦ a.coeff n) hder
    simpa [coeff_derivative, coeff_inclusion] using h.symm
  have hsum_rhs : Summable fun n : ℤ ↦
      (weight 0 n * ‖u.coeff n‖) ^ 2 + (L / π) ^ 2 * (weight s n * ‖g.coeff n‖) ^ 2 := by
    have h0 := (CircleSobolev.hasSum_sq_weight_mul_norm_coeff
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) u)).summable
    have hg := ((CircleSobolev.hasSum_sq_weight_mul_norm_coeff g).mul_left ((L / π) ^ 2)).summable
    simpa [coeff_inclusion] using h0.add hg
  have hsum_lhs : Summable fun n : ℤ ↦ (weight (s + 1) n * ‖u.coeff n‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ weight_succ_mul_norm_sq_le (L := L) (s := s) u.coeff g.coeff hg_coeff n) hsum_rhs
  obtain ⟨v, hv⟩ := (CircleSobolev.exists_coeff_eq_iff (s := s + 1) u.coeff).mpr
    ((CircleSobolev.memℓp_weight_smul_iff (s := s + 1) u.coeff).mpr hsum_lhs)
  refine ⟨v, ?_, ?_⟩
  · ext n
    simp [coeff_inclusion, hv]
  · ext n
    simp [coeff_derivative, hv, hg_coeff n]

end DerivativeLift

/-! ### 2. Private Matrix ODE Infrastructure via `R₃ →L[ℝ] R₃` -/

section MatrixODE

/-- Continuous linear equivalence identifying $3 \times 3$ real matrices with continuous linear
endomorphisms of $\mathbb{R}^3$. -/
noncomputable def matCLMEquiv : Matrix (Fin 3) (Fin 3) ℝ ≃L[ℝ] (R₃ →L[ℝ] R₃) :=
  ContinuousLinearEquiv.mk (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv
    Matrix.continuous_toEuclideanCLM Matrix.continuous_toEuclideanCLM_symm

theorem matCLMEquiv_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matCLMEquiv (A * B) = matCLMEquiv A * matCLMEquiv B :=
  map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) A B

private lemma matCLMEquiv_symm_mul (S T : R₃ →L[ℝ] R₃) :
    matCLMEquiv.symm (S * T) = matCLMEquiv.symm S * matCLMEquiv.symm T :=
  map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).symm S T

private lemma matCLMEquiv_symm_one : matCLMEquiv.symm 1 = 1 :=
  map_one (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).symm

theorem matCLMEquiv_apply_vec (A : Matrix (Fin 3) (Fin 3) ℝ) (x : R₃) :
    matCLMEquiv A x = matMulR3 A x := by
  ext i
  change Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A x i = matMulR3 A x i
  rw [Matrix.toEuclideanCLM_apply_apply, matMulR3_apply]

private lemma hasDerivAt_iff_tendsto_inv_smul_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {f : ℝ → F} {f' : F} {t : ℝ} :
    HasDerivAt f f' t ↔
      Filter.Tendsto (fun x : ℝ ↦ (x - t)⁻¹ • (f x - f t - (x - t) • f')) (nhds t) (nhds 0) := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have h0 : ∀ᶠ x in nhds t, x - t = 0 →
      f x - f t - ContinuousLinearMap.toSpanSingleton ℝ f' (x - t) = 0 :=
    Filter.Eventually.of_forall fun x hx ↦ by rw [sub_eq_zero.mp hx]; simp
  simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
    Asymptotics.isLittleOTVS_iff_tendsto_inv_smul h0

theorem hasDerivAt_mat_iff_clm {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ HasDerivAt (fun s ↦ matCLMEquiv (F s)) (matCLMEquiv F') t := by
  rw [hasDerivAt_iff_tendsto_inv_smul_tvs, hasDerivAt_iff_tendsto_inv_smul_tvs]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := (matCLMEquiv.continuous.continuousAt (x := 0)).tendsto; rw [map_zero] at hc
    simpa [Function.comp_def, map_smul, map_sub] using hc.comp h
  · have hc := (matCLMEquiv.symm.continuous.continuousAt (x := 0)).tendsto; rw [map_zero] at hc
    simpa [Function.comp_def, map_smul, map_sub] using hc.comp h

theorem hasDerivAt_mat_iff_entry {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j : Fin 3, HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  simp only [hasDerivAt_iff_tendsto_inv_smul_tvs]
  change Filter.Tendsto (fun x : ℝ ↦ fun i j : Fin 3 ↦
      (x - t)⁻¹ • (F x i j - F t i j - (x - t) • F' i j)) (nhds t) (nhds (0 : Fin 3 → Fin 3 → ℝ)) ↔
    ∀ i j : Fin 3, Filter.Tendsto (fun x : ℝ ↦
      (x - t)⁻¹ • (F x i j - F t i j - (x - t) • F' i j)) (nhds t) (nhds 0)
  rw [tendsto_pi_nhds]; refine forall_congr' fun i ↦ ?_; rw [tendsto_pi_nhds]; rfl

/-- Right-multiplicative matrix Dyson (time-ordered exponential) solution $U(t)$ to
$U'(t) = U(t) A(t)$ with $U(0) = I_3$. -/
noncomputable def matDyson (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  matCLMEquiv.symm (TauCeti.dysonSeries (fun s ↦ matCLMEquiv (A s)) t)

private noncomputable def matDysonLeft (K : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  matCLMEquiv.symm (TauCeti.dysonSeriesLeft (fun s ↦ matCLMEquiv (K s)) t)

theorem matDyson_zero (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : matDyson A 0 = 1 := by
  simp [matDyson, TauCeti.dysonSeries_zero, matCLMEquiv_symm_one]

private lemma matDysonLeft_zero (K : ℝ → Matrix (Fin 3) (Fin 3) ℝ) : matDysonLeft K 0 = 1 := by
  simp [matDysonLeft, TauCeti.dysonSeriesLeft_zero, matCLMEquiv_symm_one]

theorem hasDerivAt_matDyson {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hA : Continuous A) (t : ℝ) :
    HasDerivAt (matDyson A) (matDyson A t * A t) t := by
  rw [hasDerivAt_mat_iff_clm]
  have h1 := TauCeti.hasDerivAt_dysonSeries (p := fun s ↦ matCLMEquiv (A s))
    (matCLMEquiv.continuous.comp hA) t
  simpa only [matDyson, ContinuousLinearEquiv.apply_symm_apply, matCLMEquiv_mul] using h1

private lemma hasDerivAt_matDysonLeft {K : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hK : Continuous K)
    (t : ℝ) : HasDerivAt (matDysonLeft K) (K t * matDysonLeft K t) t := by
  rw [hasDerivAt_mat_iff_clm]
  have h1 := TauCeti.hasDerivAt_dysonSeriesLeft (p := fun s ↦ matCLMEquiv (K s))
    (matCLMEquiv.continuous.comp hK) t
  simpa only [matDysonLeft, ContinuousLinearEquiv.apply_symm_apply, matCLMEquiv_mul] using h1

theorem continuous_parametric_matDyson {X : Type*} [TopologicalSpace X]
    {A : X → ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hA : Continuous (Function.uncurry A)) :
    Continuous fun q : X × ℝ ↦ matDyson (A q.1) q.2 :=
  matCLMEquiv.symm.continuous.comp
    (TauCeti.continuous_parametric_dysonSeries (p := fun x s ↦ matCLMEquiv (A x s))
      (matCLMEquiv.continuous.comp hA))

private lemma matDysonLeft_add_of_periodic {K : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : Continuous K) {d : ℝ} (hper : Function.Periodic K d) (t : ℝ) :
    matDysonLeft K (t + d) = matDysonLeft K t * matDysonLeft K d := by
  simp only [matDysonLeft]
  rw [TauCeti.dysonSeriesLeft_add_of_periodic (p := fun s ↦ matCLMEquiv (K s))
    (matCLMEquiv.continuous.comp hK) (fun s ↦ by simp [hper s]) t, matCLMEquiv_symm_mul]

theorem eq_of_hasDerivAt_mul_mat {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hA : Continuous A)
    {F G : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ∀ t, HasDerivAt F (F t * A t) t) (hG : ∀ t, HasDerivAt G (G t * A t) t)
    {t₀ : ℝ} (h0 : F t₀ = G t₀) : F = G := by
  have heq := TauCeti.eq_of_hasDerivAt_mul (matCLMEquiv.continuous.comp hA)
    (fun t ↦ by simpa [matCLMEquiv_mul] using hasDerivAt_mat_iff_clm.mp (hF t))
    (fun t ↦ by simpa [matCLMEquiv_mul] using hasDerivAt_mat_iff_clm.mp (hG t))
    (congrArg matCLMEquiv h0)
  funext t; exact matCLMEquiv.injective (congrFun heq t)

theorem hasDerivAt_mat_const (C : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ C) 0 t :=
  hasDerivAt_mat_iff_clm.mpr (by simpa only [map_zero] using hasDerivAt_const t (matCLMEquiv C))

theorem hasDerivAt_mat_mul {F G : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' G' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s ↦ F s * G s) (F' * G t + F t * G') t := by
  rw [hasDerivAt_mat_iff_clm]
  have h1 : HasDerivAt (fun s ↦ matCLMEquiv (F s) * matCLMEquiv (G s))
      (matCLMEquiv F' * matCLMEquiv (G t) + matCLMEquiv (F t) * matCLMEquiv G') t :=
    (hasDerivAt_mat_iff_clm.mp hF).mul (hasDerivAt_mat_iff_clm.mp hG)
  simpa only [matCLMEquiv_mul, map_add] using h1

private lemma hasDerivAt_mat_transpose {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ (F s)ᵀ) F'ᵀ t :=
  hasDerivAt_mat_iff_entry.mpr fun i j ↦ hasDerivAt_mat_iff_entry.mp hF j i

theorem continuous_of_hasDerivAt_mat {F F' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ∀ t, HasDerivAt F (F' t) t) : Continuous F := by
  have hc : Continuous fun s ↦ matCLMEquiv (F s) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_mat_iff_clm.mp (hF t)).continuousAt
  simpa [Function.comp_def] using matCLMEquiv.symm.continuous.comp hc

theorem mem_specialOrthogonalGroup_of_hasDerivAt_mul_skew
    {F A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF0 : F 0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF : ∀ t, HasDerivAt F (F t * A t) t) (hskew : ∀ t, (A t)ᵀ = -A t) (t : ℝ) :
    F t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hderiv : ∀ s, HasDerivAt (fun r ↦ matCLMEquiv (F r * (F r)ᵀ)) 0 s := fun s ↦ by
    have h := hasDerivAt_mat_mul (hF s) (hasDerivAt_mat_transpose (hF s))
    have h0 : F s * A s * (F s)ᵀ + F s * (F s * A s)ᵀ = 0 := by
      rw [Matrix.transpose_mul, hskew s, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
        add_neg_cancel]
    rw [h0] at h; simpa [map_zero] using hasDerivAt_mat_iff_clm.mp h
  have horth : ∀ s, F s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun s ↦ by
    rw [Matrix.mem_orthogonalGroup_iff]
    have h0 : F 0 * (F 0)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hF0).1
    have hc := matCLMEquiv.injective (is_const_of_deriv_eq_zero
      (fun r ↦ (hderiv r).differentiableAt) (fun r ↦ (hderiv r).deriv) s 0)
    simpa [h0] using hc
  have hdet_cont : Continuous fun s ↦ (F s).det := (continuous_of_hasDerivAt_mat hF).matrix_det
  have hdet_sq : ∀ s, (F s).det ^ 2 = 1 := fun s ↦ by
    have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (horth s))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1; nlinarith
  have hdet_eq : (F t).det = 1 := by
    by_contra hne
    have hneg : (F t).det = -1 := (sq_eq_one_iff.mp (hdet_sq t)).resolve_left hne
    have h0mem : (0 : ℝ) ∈ Set.uIcc (F 0).det (F t).det := by
      rw [(Matrix.mem_specialOrthogonalGroup_iff.mp hF0).2, hneg,
        Set.uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_uIcc hdet_cont.continuousOn h0mem
    have := hdet_sq c; dsimp only at hc; rw [hc] at this; norm_num at this
  exact Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨horth t, hdet_eq⟩

private lemma mem_specialOrthogonalGroup_of_hasDerivAt_skew_mul
    {F K : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hF0 : F 0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF : ∀ t, HasDerivAt F (K t * F t) t) (hskew : ∀ t, (K t)ᵀ = -K t) (t : ℝ) :
    F t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hFt : (F t)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine mem_specialOrthogonalGroup_of_hasDerivAt_mul_skew (F := fun s ↦ (F s)ᵀ)
      (A := fun s ↦ -K s) ?_ (fun s ↦ ?_) (fun s ↦ by rw [Matrix.transpose_neg, hskew s]) t
    · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
      have h0 := Matrix.mem_specialOrthogonalGroup_iff.mp hF0
      exact ⟨by simpa [Matrix.transpose_transpose] using
          (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp h0.1, by simp [h0.2]⟩
    · convert hasDerivAt_mat_transpose (hF s) using 1; rw [Matrix.transpose_mul, hskew s]
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hFt ⊢
  refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, by simpa using hFt.2⟩
  simpa [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hFt.1

theorem norm_matCLMEquiv_le_one_of_mem_orthogonalGroup {F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : ‖matCLMEquiv F‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, matCLMEquiv_apply_vec, norm_matMulR3_of_mem_orthogonalGroup hF]

private lemma norm_le_of_hasDerivAt_linear_bound_nonneg
    {f f' : ℝ → (R₃ →L[ℝ] R₃)} {S M C D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f')
    (h0 : ‖f 0‖ ≤ C) (hbound : ∀ r ∈ Set.Icc 0 S, ‖f' r‖ ≤ M * ‖f r‖ + D)
    {s : ℝ} (hs : s ∈ Set.Icc 0 S) :
    ‖f s‖ ≤ (C + D * S) * Real.exp (M * s) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun r ↦ (hf r).continuousAt
  refine volterra_le_exp (T := S) (M := M) (A := C + D * S) hM
    hf_cont.norm.continuousOn (fun t ht ↦ ?_) hs
  have hfeq : f t = f 0 + ∫ r in (0 : ℝ)..t, f' r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hf r)
      (hf'.intervalIntegrable 0 t)]; abel
  have h1 : ‖f t‖ ≤ ‖f 0‖ + ‖∫ r in (0 : ℝ)..t, f' r‖ := by rw [hfeq]; exact norm_add_le _ _
  have h2 := intervalIntegral.norm_integral_le_integral_norm
    (f := f') (μ := MeasureTheory.volume) ht.1
  have h3 : ∫ r in (0 : ℝ)..t, ‖f' r‖ ≤ ∫ r in (0 : ℝ)..t, (M * ‖f r‖ + D) :=
    intervalIntegral.integral_mono_on ht.1 (hf'.norm.intervalIntegrable 0 t)
      (((continuous_const.mul hf_cont.norm).add continuous_const).intervalIntegrable 0 t)
      fun r hr ↦ hbound r ⟨hr.1, hr.2.trans ht.2⟩
  have h4 : ∫ r in (0 : ℝ)..t, (M * ‖f r‖ + D) = M * (∫ r in (0 : ℝ)..t, ‖f r‖) + D * t := by
    have hM_int : IntervalIntegrable (fun r ↦ M * ‖f r‖) MeasureTheory.volume 0 t :=
      (continuous_const.mul hf_cont.norm).intervalIntegrable 0 t
    have hD_int : IntervalIntegrable (fun _ ↦ D) MeasureTheory.volume 0 t :=
      continuous_const.intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hM_int hD_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t D]
  linarith [mul_le_mul_of_nonneg_left ht.2 hD]

theorem norm_le_of_hasDerivAt_linear_bound
    {f f' : ℝ → (R₃ →L[ℝ] R₃)} {S M C D : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f')
    (h0 : ‖f 0‖ ≤ C) (hbound : ∀ r ∈ Set.Icc (-S) S, ‖f' r‖ ≤ M * ‖f r‖ + D)
    {s : ℝ} (hs : s ∈ Set.Icc (-S) S) :
    ‖f s‖ ≤ (C + D * S) * Real.exp (M * |s|) := by
  by_cases hsn : 0 ≤ s
  · rw [abs_of_nonneg hsn]
    exact norm_le_of_hasDerivAt_linear_bound_nonneg hM hD hf hf' h0
      (fun r hr ↦ hbound r ⟨by linarith [hr.1], hr.2⟩) ⟨hsn, hs.2⟩
  · push Not at hsn; rw [abs_of_neg hsn]
    simpa using norm_le_of_hasDerivAt_linear_bound_nonneg hM hD
      (f := fun x ↦ f (-x)) (f' := fun r ↦ -f' (-r))
      (fun r ↦ by simpa [Function.comp_def] using (hf (-r)).scomp r (hasDerivAt_neg r))
      (hf'.comp continuous_neg).neg (by simpa using h0)
      (fun r hr ↦ by rw [norm_neg]; exact hbound (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (s := -s) ⟨by linarith, by linarith [hs.1]⟩

end MatrixODE

/-! ### 3. Forward Periodic Parallel-Frame Hasimoto Transform -/

section ForwardHasimoto

private lemma orthonormal_frame_mem_SO3 (u e₁ : R₃)
    (hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1)
    (hue₁ : u 0 * e₁ 0 + u 1 * e₁ 1 + u 2 * e₁ 2 = 0) :
    let e₂ : R₃ := crossR3 u e₁
    let F₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ match j with | 0 => u i | 1 => e₁ i | 2 => e₂ i
    F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ frameCol F₀ 0 = u := by
  intro e₂ F₀
  have he₂0 : e₂ 0 = u 1 * e₁ 2 - u 2 * e₁ 1 := by simp [e₂, crossR3_apply, crossProduct]
  have he₂1 : e₂ 1 = u 2 * e₁ 0 - u 0 * e₁ 2 := by simp [e₂, crossR3_apply, crossProduct]
  have he₂2 : e₂ 2 = u 0 * e₁ 1 - u 1 * e₁ 0 := by simp [e₂, crossR3_apply, crossProduct]
  have he₂_sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by rw [he₂0, he₂1, he₂2]; nlinarith
  have hue₂ : u 0 * e₂ 0 + u 1 * e₂ 1 + u 2 * e₂ 2 = 0 := by rw [he₂0, he₂1, he₂2]; ring
  have he₁e₂ : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by rw [he₂0, he₂1, he₂2]; ring
  refine ⟨Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩,
    by ext i; simp only [F₀, frameCol_apply, Matrix.of_apply]⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [F₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.one_apply, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte]
    · linear_combination hu_sq
    · linear_combination hue₁
    · linear_combination hue₂
    · linear_combination hue₁
    · linear_combination he₁_sq
    · linear_combination he₁e₂
    · linear_combination hue₂
    · linear_combination he₁e₂
    · linear_combination he₂_sq
  · rw [Matrix.det_fin_three]; simp only [F₀, Matrix.of_apply]
    have hdet : u 0 * e₁ 1 * e₂ 2 - u 0 * e₂ 1 * e₁ 2 - e₁ 0 * u 1 * e₂ 2 +
        e₁ 0 * e₂ 1 * u 2 + e₂ 0 * u 1 * e₁ 2 - e₂ 0 * e₁ 1 * u 2 =
        e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 := by rw [he₂0, he₂1, he₂2]; ring
    rw [hdet, he₂_sq]

private lemma exists_orthonormal_frame_of_unit (u : R₃) (hu : ‖u‖ = 1) :
    ∃ F₀ : Matrix (Fin 3) (Fin 3) ℝ,
      F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ frameCol F₀ 0 = u := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  let v : R₃ := if |u 0| ≤ 1 / 2 then e3Basis 0 else e3Basis 1
  have hv_norm : ‖v‖ = 1 := by dsimp only [v]; split_ifs <;> exact norm_e3Basis _
  have hvu_sq : (inner ℝ v u) ^ 2 < 1 := by
    dsimp only [v]
    split_ifs with h0
    · have hin : inner ℝ (e3Basis 0) u = u 0 := by simp [PiLp.inner_apply, e3Basis_apply]
      rw [hin, ← sq_abs]; nlinarith [abs_nonneg (u 0)]
    · push Not at h0
      have hin : inner ℝ (e3Basis 1) u = u 1 := by simp [PiLp.inner_apply, e3Basis_apply]
      have hu0 : (1 / 4 : ℝ) < u 0 ^ 2 := by rw [← sq_abs]; nlinarith
      rw [hin]; nlinarith [sq_nonneg (u 2)]
  let w : R₃ := v - (inner ℝ v u) • u
  have hwu : inner ℝ w u = 0 := by
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
  have hw_sq : ‖w‖ ^ 2 = 1 - (inner ℝ v u) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm, hu, norm_smul, Real.norm_eq_abs, sq_abs,
      one_pow, mul_one, real_inner_comm u v]; ring
  have hw_pos : 0 < ‖w‖ := by nlinarith [norm_nonneg w]
  let e₁ : R₃ := ‖w‖⁻¹ • w
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq e₁; rw [he₁_norm, one_pow, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  have hue₁ : u 0 * e₁ 0 + u 1 * e₁ 1 + u 2 * e₁ 2 = 0 := by
    have h : inner ℝ e₁ u = 0 := by simp only [e₁, real_inner_smul_left, hwu, mul_zero]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at h
    linarith
  exact ⟨_, orthonormal_frame_mem_SO3 u e₁ hu_sq he₁_sq hue₁⟩

private lemma mem_specialOrthogonalGroup_eq_rotFrame {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h0 : frameCol M 0 = e3Basis 0) :
    ∃ θ : ℝ, M = rotFrame θ := by
  have hMMt : M * Mᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
  have hMtM : Mᵀ * M = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
  have h00 : M 0 0 = 1 := by
    simpa [frameCol_apply, e3Basis_apply] using congrArg (fun x : R₃ ↦ x 0) h0
  have h10 : M 1 0 = 0 := by
    simpa [frameCol_apply, e3Basis_apply] using congrArg (fun x : R₃ ↦ x 1) h0
  have h20 : M 2 0 = 0 := by
    simpa [frameCol_apply, e3Basis_apply] using congrArg (fun x : R₃ ↦ x 2) h0
  have hrow0 : M 0 0 * M 0 0 + M 0 1 * M 0 1 + M 0 2 * M 0 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hMMt 0) 0
  have h01 : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 0 2)]
  have h02 : M 0 2 = 0 := by nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 0 2)]
  have hcol1 : M 1 1 ^ 2 + M 2 1 ^ 2 = 1 := by
    have := congrFun (congrFun hMtM 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, h01, zero_mul,
      zero_add, Matrix.one_apply_eq] at this; nlinarith
  have hcol2 : M 1 2 ^ 2 + M 2 2 ^ 2 = 1 := by
    have := congrFun (congrFun hMtM 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, h02, zero_mul,
      zero_add, Matrix.one_apply_eq] at this; nlinarith
  have hdet2 : M 1 1 * M 2 2 - M 1 2 * M 2 1 = 1 := by
    have hM_det := (Matrix.mem_specialOrthogonalGroup_iff.mp hM).2
    rw [Matrix.det_fin_three, h00, h10, h20, h01, h02] at hM_det; linarith
  have h12 : M 1 2 = -M 2 1 := by
    nlinarith [sq_nonneg (M 1 2 + M 2 1), sq_nonneg (M 2 2 - M 1 1)]
  have h22 : M 2 2 = M 1 1 := by
    nlinarith [sq_nonneg (M 1 2 + M 2 1), sq_nonneg (M 2 2 - M 1 1)]
  let z : ℂ := ⟨M 1 1, M 2 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z, sq] using hcol1
    nlinarith [norm_nonneg z]
  have hcos : Real.cos (Complex.arg z) = M 1 1 := by
    rw [Complex.cos_arg (fun hz ↦ by rw [hz, norm_zero] at hz_norm; norm_num at hz_norm),
      hz_norm, div_one]
  have hsin : Real.sin (Complex.arg z) = M 2 1 := by rw [Complex.sin_arg, hz_norm, div_one]
  refine ⟨Complex.arg z, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotFrame_apply, h00, h01, h02, h10, h20, h12, h22, hcos, hsin]

private noncomputable def periodicToC (L : ℝ) {E : Type*} [TopologicalSpace E]
    (f : ℝ → E) (hf : Continuous f) (hper : Function.Periodic f L) : C(AddCircle L, E) :=
  ⟨hper.lift, continuous_quot_lift _ hf⟩

private lemma hasDerivAt_frameNormal {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ frameNormal (F s)) (frameNormal F') t := by
  have hF_e := hasDerivAt_mat_iff_entry.mp hF
  rw [hasDerivAt_iff_tendsto_inv_smul_tvs]
  have hpi : Filter.Tendsto (fun x : ℝ ↦ fun i : Fin 3 ↦
      (x - t)⁻¹ • (frameNormal (F x) i - frameNormal (F t) i - (x - t) • frameNormal F' i))
      (nhds t) (nhds (0 : Fin 3 → ℂ)) := by
    rw [tendsto_pi_nhds]; intro i
    have h12 : HasDerivAt (fun s ↦ (F s i 1 : ℂ) + Complex.I * (F s i 2 : ℂ))
        ((F' i 1 : ℂ) + Complex.I * (F' i 2 : ℂ)) t :=
      (hF_e i 1).ofReal_comp.add ((hF_e i 2).ofReal_comp.const_mul Complex.I)
    exact hasDerivAt_iff_tendsto_inv_smul_tvs.mp (by simpa only [frameNormal_apply] using h12)
  have hcomp := (((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).continuousAt
    (x := (0 : Fin 3 → ℂ))).tendsto).comp hpi
  convert hcomp using 1
  · funext x; ext i; simp [PiLp.sub_apply, PiLp.smul_apply]
  · simp

private lemma parallel_transport_frame_of_unit_curve (L : ℝ) [hL : Fact (0 < L)]
    {t t' : ℝ → R₃} (ht_cont : Continuous t) (ht'_cont : Continuous t')
    (ht_per : Function.Periodic t L) (ht'_per : Function.Periodic t' L)
    (ht_norm : ∀ s : ℝ, ‖t s‖ = 1) (ht_deriv : ∀ s : ℝ, HasDerivAt t (t' s) s)
    (ht_orth : ∀ s : ℝ, inner ℝ (t s) (t' s) = 0) :
    ∃ (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ) (F_init : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ F_init 0 = F₀ ∧
      (∀ s : ℝ, F_init s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ s : ℝ, HasDerivAt F_init
        (F_init s * hasimotoSpaceMat (dotC3 (ofRealE3 (t' s)) (frameNormal (F_init s)))) s) ∧
      (∀ s : ℝ, frameCol (F_init s) 0 = t s) ∧
      (∀ s : ℝ, F_init (s + L) = F_init s * rotFrame (-α * L)) := by
  obtain ⟨F₀, hF₀_so, hF₀_col0⟩ := exists_orthonormal_frame_of_unit (t 0) (ht_norm 0)
  let K : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    Matrix.of fun i j ↦ t' s i * t s j - t s i * t' s j
  have hK_cont : Continuous K := continuous_pi fun i ↦ continuous_pi fun j ↦
    (((PiLp.continuous_apply 2 _ i).comp ht'_cont).mul
      ((PiLp.continuous_apply 2 _ j).comp ht_cont)).sub
    (((PiLp.continuous_apply 2 _ i).comp ht_cont).mul
      ((PiLp.continuous_apply 2 _ j).comp ht'_cont))
  have hK_per : Function.Periodic K L := fun s ↦ by
    ext i j; simp only [K, Matrix.of_apply, ht_per s, ht'_per s]
  have hK_skew : ∀ s, (K s)ᵀ = -K s := fun s ↦ by
    ext i j; simp only [K, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]; ring
  have hK_t : ∀ s, matMulR3 (K s) (t s) = t' s := fun s ↦ by
    ext i
    have hnorm : ∑ j : Fin 3, t s j * t s j = 1 := by
      have h := real_inner_self_eq_norm_sq (t s); rw [ht_norm s, one_pow, PiLp.inner_apply] at h
      simpa only [RCLike.inner_apply, conj_trivial] using h
    have horth : ∑ j : Fin 3, t' s j * t s j = 0 := by
      have h := ht_orth s; rw [PiLp.inner_apply] at h
      simpa only [RCLike.inner_apply, conj_trivial] using h
    simp only [matMulR3_apply, K, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, hnorm, horth, mul_one, mul_zero, sub_zero]
  let F_init : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ matDysonLeft K s * F₀
  have hF_init_zero : F_init 0 = F₀ := by simp only [F_init, matDysonLeft_zero, Matrix.one_mul]
  have hF_init_Kderiv : ∀ s, HasDerivAt F_init (K s * F_init s) s := fun s ↦ by
    simpa only [F_init, Matrix.mul_zero, add_zero, Matrix.mul_assoc] using
      hasDerivAt_mat_mul (hasDerivAt_matDysonLeft hK_cont s) (hasDerivAt_mat_const F₀ s)
  have hF_init_so : ∀ s, F_init s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun s ↦
    mem_specialOrthogonalGroup_of_hasDerivAt_skew_mul
      (by simpa only [hF_init_zero] using hF₀_so) hF_init_Kderiv hK_skew s
  have hF_init_col0 : ∀ s, frameCol (F_init s) 0 = t s := by
    have hM_cont := matCLMEquiv.continuous.comp hK_cont
    have ht_ode : ∀ s, HasDerivAt t (matCLMEquiv (K s) (t s)) s := fun s ↦ by
      rw [matCLMEquiv_apply_vec, hK_t s]; exact ht_deriv s
    have hv_ode : ∀ s, HasDerivAt (fun r ↦ frameCol (F_init r) 0)
        (matCLMEquiv (K s) (frameCol (F_init s) 0)) s := fun s ↦ by
      have hev : ∀ r, frameCol (F_init r) 0 = matCLMEquiv (F_init r) (e3Basis 0) := fun r ↦ by
        rw [matCLMEquiv_apply_vec, frameCol_eq_matMulR3]
      simp_rw [hev]
      have h1 := (hasDerivAt_mat_iff_clm.mp (hF_init_Kderiv s)).clm_apply
        (hasDerivAt_const s (e3Basis 0))
      rw [matCLMEquiv_mul, map_zero, add_zero] at h1; exact h1
    intro s
    rw [TauCeti.eq_dysonSeriesLeft_apply hM_cont hv_ode s,
      TauCeti.eq_dysonSeriesLeft_apply hM_cont ht_ode s, hF_init_zero, hF₀_col0]
  let ψ₀ : ℝ → ℂ := fun s ↦ dotC3 (ofRealE3 (t' s)) (frameNormal (F_init s))
  have hψ₀_re : ∀ s, (ψ₀ s).re = inner ℝ (t' s) (frameCol (F_init s) 1) := fun s ↦ by
    simp only [ψ₀, dotC3_apply, frameNormal_apply, ofRealE3_apply, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, zero_add, add_zero,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, frameCol_apply, mul_comm]
  have hψ₀_im : ∀ s, (ψ₀ s).im = inner ℝ (t' s) (frameCol (F_init s) 2) := fun s ↦ by
    simp only [ψ₀, dotC3_apply, frameNormal_apply, ofRealE3_apply, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, zero_mul, add_zero, one_mul, zero_add,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, frameCol_apply, mul_comm]
  have hF_init_Aderiv : ∀ s, HasDerivAt F_init (F_init s * hasimotoSpaceMat (ψ₀ s)) s := fun s ↦ by
    have hF_orth := (Matrix.mem_specialOrthogonalGroup_iff.mp (hF_init_so s)).1
    have hconj : (F_init s)ᵀ * K s * F_init s = hasimotoSpaceMat (ψ₀ s) := by
      ext a b
      have hentry : ((F_init s)ᵀ * K s * F_init s) a b =
          inner ℝ (frameCol (F_init s) a) (t' s) * inner ℝ (t s) (frameCol (F_init s) b) -
          inner ℝ (frameCol (F_init s) a) (t s) * inner ℝ (t' s) (frameCol (F_init s) b) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, K, Matrix.of_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, frameCol_apply, Fin.sum_univ_three]; ring
      rw [hentry, ← hF_init_col0 s]
      have horth_ab := inner_frameCol_of_mem_orthogonalGroup hF_orth
      have hnorm0 := norm_frameCol_of_mem_orthogonalGroup hF_orth 0
      have ht'0 : inner ℝ (frameCol (F_init s) 0) (t' s) = 0 := by
        rw [hF_init_col0 s]; exact ht_orth s
      have ht'0' : inner ℝ (t' s) (frameCol (F_init s) 0) = 0 := by rw [real_inner_comm]; exact ht'0
      fin_cases a <;> fin_cases b <;>
        simp [hasimotoSpaceMat_apply, horth_ab, hnorm0, ht'0, ht'0', hψ₀_re, hψ₀_im,
          real_inner_comm]
    have hKA : K s * F_init s = F_init s * hasimotoSpaceMat (ψ₀ s) := by
      calc K s * F_init s = F_init s * (F_init s)ᵀ * K s * F_init s := by
            rw [(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hF_orth, Matrix.one_mul]
        _ = F_init s * ((F_init s)ᵀ * K s * F_init s) := by simp only [Matrix.mul_assoc]
        _ = F_init s * hasimotoSpaceMat (ψ₀ s) := by rw [hconj]
    rw [← hKA]; exact hF_init_Kderiv s
  have hF₀_orth := (Matrix.mem_specialOrthogonalGroup_iff.mp hF₀_so).1
  have hF₀t_mul : F₀ᵀ * F₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hF₀_orth
  have hF₀_mul_t : F₀ * F₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hF₀_orth
  let M : Matrix (Fin 3) (Fin 3) ℝ := F₀ᵀ * F_init L
  have hM_so : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by simpa using hF₀t_mul),
        by simp [(Matrix.mem_specialOrthogonalGroup_iff.mp hF₀_so).2]⟩) (hF_init_so L)
  have hM_col0 : frameCol M 0 = e3Basis 0 := by
    rw [frameCol_mul, hF_init_col0 L, show L = 0 + L by ring, ht_per 0, ← hF₀_col0,
      frameCol_eq_matMulR3, ← ContinuousLinearMap.comp_apply, ← matMulR3_mul, hF₀t_mul,
      matMulR3_one]; rfl
  obtain ⟨φ, hM_eq⟩ := mem_specialOrthogonalGroup_eq_rotFrame hM_so hM_col0
  let α : ℝ := -φ / L
  have hF_init_L : F_init L = F₀ * rotFrame (-α * L) := by
    have hαL : -α * L = φ := by dsimp only [α]; field_simp [hL.out.ne']
    rw [hαL, ← hM_eq]; dsimp only [M]; rw [← Matrix.mul_assoc, hF₀_mul_t, Matrix.one_mul]
  have hF_init_hol : ∀ s, F_init (s + L) = F_init s * rotFrame (-α * L) := fun s ↦ by
    dsimp only [F_init]; rw [matDysonLeft_add_of_periodic hK_cont hK_per s, Matrix.mul_assoc]
    have : matDysonLeft K L * F₀ = F₀ * rotFrame (-α * L) := hF_init_L
    rw [this, ← Matrix.mul_assoc]
  exact ⟨F₀, α, F_init, hF₀_so, hF_init_zero, hF_init_so, hF_init_Aderiv, hF_init_col0,
    hF_init_hol⟩

/-- Forward periodic parallel-frame Hasimoto transform: every real-valued arclength-parametrized
periodic curve $x_0 \in H^4(\mathbb{T}_L; \mathbb{R}^3)$ admits a parallel $SO(3)$ frame
$F_{\mathrm{init}}$, holonomy twist $\alpha \in \mathbb{R}$, and periodic Hasimoto potential
$u_0 \in H^2(\mathbb{T}_L; \mathbb{C})$ with $F_{\mathrm{init}}'(s) = F_{\mathrm{init}}(s)
A(e^{i\alpha s} u_0(s))$, first column $\partial_s x_0(s)$, and holonomy
$F_{\mathrm{init}}(s + L) = F_{\mathrm{init}}(s) R(-\alpha L)$. -/
theorem exists_periodicHasimoto_init (L : ℝ) [hL : Fact (0 < L)]
    {x₀ : CircleSobolev 4 E₃} (hreal : IsRealPeriodic x₀)
    (harc : IsArclengthPeriodicCurve L (by norm_num : (3 / 2 : ℝ) < 4) x₀) :
    ∃ (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ) (u₀ : CircleSobolev 2 ℂ)
      (F_init : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ F_init 0 = F₀ ∧
      (∀ s : ℝ, F_init s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ s : ℝ, HasDerivAt F_init
        (F_init s * hasimotoSpaceMat (Complex.exp (Complex.I * (α * s : ℝ)) *
          toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u₀ (s : AddCircle L))) s) ∧
      (∀ s : ℝ, frameCol (F_init s) 0 =
        realRep L (by norm_num : (1 / 2 : ℝ) < 3)
          (CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) x₀) (s : AddCircle L)) ∧
      (∀ s : ℝ, F_init (s + L) = F_init s * rotFrame (-α * L)) := by
  let T₀ : CircleSobolev 3 E₃ := CircleSobolev.derivative L (by norm_num : (3 : ℝ) + 1 ≤ 4) x₀
  let T₀' : CircleSobolev 2 E₃ := CircleSobolev.derivative L (by norm_num : (2 : ℝ) + 1 ≤ 3) T₀
  have hT₀_real : IsRealPeriodic T₀ := hreal.derivative L _
  have hT₀'_real : IsRealPeriodic T₀' := hT₀_real.derivative L _
  let t : ℝ → R₃ := fun s ↦ realRep L (by norm_num : (1 / 2 : ℝ) < 3) T₀ (s : AddCircle L)
  let t' : ℝ → R₃ := fun s ↦ realRep L (by norm_num : (1 / 2 : ℝ) < 2) T₀' (s : AddCircle L)
  have ht_norm : ∀ s : ℝ, ‖t s‖ = 1 := fun s ↦ by
    have hu := (isArclengthPeriodicCurve_iff L (by norm_num : (3 / 2 : ℝ) < 4) x₀).mp harc ↑s
    have hinc : CircleSobolev.inclusion (by norm_num : (3 : ℝ) ≤ 4 - 1)
        (CircleSobolev.derivative L (by linarith : (4 - 1 : ℝ) + 1 ≤ 4) x₀) = T₀ := by
      ext n; simp [T₀, coeff_derivative]
    have hcast : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 4 - 1)
        (CircleSobolev.derivative L (by linarith : (4 - 1 : ℝ) + 1 ≤ 4) x₀) (s : AddCircle L) =
        toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 3) T₀ (s : AddCircle L) := by
      rw [← hinc, toContinuousMap_inclusion]
    rw [hcast, toContinuousMap_eq_ofRealE3_realRep L (by norm_num : (1 / 2 : ℝ) < 3) hT₀_real,
      norm_ofRealE3] at hu; exact hu
  have ht_deriv : ∀ s : ℝ, HasDerivAt t (t' s) s := fun s ↦ by
    have h1 := CircleSobolev.hasDerivAt_toContinuousMap (T := L)
      (by norm_num : (1 / 2 : ℝ) < 2) (by norm_num : (2 : ℝ) + 1 ≤ 3) T₀ s
    simpa [t, t', T₀', Function.comp_def, realRep_apply] using reE3.hasFDerivAt.comp_hasDerivAt s h1
  have ht_orth : ∀ s : ℝ, inner ℝ (t s) (t' s) = 0 := fun s ↦ by
    have h1 := (ht_deriv s).inner ℝ (ht_deriv s)
    have hconst : (fun r ↦ inner ℝ (t r) (t r)) = fun _ ↦ (1 : ℝ) := funext fun r ↦ by
      rw [real_inner_self_eq_norm_sq, ht_norm r, one_pow]
    rw [hconst] at h1
    have h0 := h1.unique (hasDerivAt_const s (1 : ℝ))
    rw [real_inner_comm (t' s) (t s)] at h0; rw [real_inner_comm]; linarith
  have ht_cont : Continuous t :=
    (realRep L (by norm_num : (1 / 2 : ℝ) < 3) T₀).continuous.comp QuotientAddGroup.continuous_mk
  have ht'_cont : Continuous t' :=
    (realRep L (by norm_num : (1 / 2 : ℝ) < 2) T₀').continuous.comp QuotientAddGroup.continuous_mk
  have ht_per : Function.Periodic t L := fun s ↦ by
    simp only [t, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have ht'_per : Function.Periodic t' L := fun s ↦ by
    simp only [t', QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  obtain ⟨F₀, α, F_init, hF₀_so, hF_init_zero, hF_init_so, hF_init_Aderiv, hF_init_col0,
    hF_init_hol⟩ :=
    parallel_transport_frame_of_unit_curve L ht_cont ht'_cont ht_per ht'_per ht_norm ht_deriv
      ht_orth
  let ψ₀ : ℝ → ℂ := fun s ↦ dotC3 (ofRealE3 (t' s)) (frameNormal (F_init s))
  let Ntilde : ℝ → E₃ := fun s ↦ Complex.exp (-Complex.I * (α * s : ℝ)) • frameNormal (F_init s)
  have hNtilde_cont : Continuous Ntilde := by
    have hF_cont := continuous_of_hasDerivAt_mat hF_init_Aderiv
    have hN_cont : Continuous fun s ↦ frameNormal (F_init s) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp (continuous_pi fun i ↦ by
        simp_rw [frameNormal_apply]
        exact (Complex.continuous_ofReal.comp
            ((continuous_apply 1).comp ((continuous_apply i).comp hF_cont))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_apply 2).comp ((continuous_apply i).comp hF_cont)))))
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).smul hN_cont
  have hNtilde_per : Function.Periodic Ntilde L := fun s ↦ by
    dsimp only [Ntilde]
    rw [hF_init_hol s, show -α * L = -(α * L) by ring, frameNormal_mul_rotFrame_neg, smul_smul,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  let u₀_pt : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (α * s : ℝ)) * ψ₀ s
  have hu₀_pt_eq : ∀ s, u₀_pt s = dotC3 (ofRealE3 (t' s)) (Ntilde s) := fun s ↦ by
    dsimp only [u₀_pt, ψ₀, Ntilde]; rw [map_smul, smul_eq_mul]
  let gN : ℝ → E₃ := fun s ↦ (-Complex.I * (α : ℂ)) • Ntilde s - u₀_pt s • ofRealE3 (t s)
  have hu₀_pt_cont : Continuous u₀_pt := by
    rw [show u₀_pt = fun s ↦ dotC3 (ofRealE3 (t' s)) (Ntilde s) from funext hu₀_pt_eq]
    exact (dotC3.continuous.comp (ofRealE3.continuous.comp ht'_cont)).clm_apply hNtilde_cont
  have hgN_cont : Continuous gN :=
    (hNtilde_cont.const_smul (-Complex.I * (α : ℂ))).sub
      (hu₀_pt_cont.smul (ofRealE3.continuous.comp ht_cont))
  have hgN_per : Function.Periodic gN L := fun s ↦ by
    dsimp only [gN]; rw [hu₀_pt_eq, hu₀_pt_eq, hNtilde_per s, ht'_per s, ht_per s]
  have hNtilde_deriv : ∀ s, HasDerivAt Ntilde (gN s) s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (α * r : ℝ)))
        ((-Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (α * s : ℝ))) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ α * r) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      simpa [mul_comm] using (h1.ofReal_comp.const_mul (-Complex.I)).cexp
    have hFN : HasDerivAt (fun r ↦ frameNormal (F_init r)) (-(ψ₀ s • ofRealE3 (t s))) s := by
      have h1 := hasDerivAt_frameNormal (hF_init_Aderiv s)
      rw [frameNormal_mul_hasimotoSpaceMat, hF_init_col0 s] at h1; exact h1
    convert hexp.smul hFN using 1
    dsimp only [gN, Ntilde, u₀_pt]; rw [smul_neg, smul_smul, smul_smul, sub_eq_add_neg, add_comm]
  let NtildeC := periodicToC L Ntilde hNtilde_cont hNtilde_per
  let gNC := periodicToC L gN hgN_cont hgN_per
  obtain ⟨N₁, hN₁_map, hN₁_der⟩ :=
    CircleSobolev.exists_toContinuousMap_eq_and_derivative_eq (T := L) NtildeC gNC hNtilde_deriv
  let u₁ : CircleSobolev 1 ℂ := dotPeriodic (by norm_num : (1 / 2 : ℝ) < 1)
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) T₀') N₁
  let G₁ : CircleSobolev 1 E₃ := (-Complex.I * (α : ℂ)) • N₁ -
    smulPeriodic (by norm_num : (1 / 2 : ℝ) < 1) u₁
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) T₀)
  have hG₁_map : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) G₁ = gNC := by
    ext θ; induction θ using QuotientAddGroup.induction_on with
    | H s =>
      have hN₁s : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1) N₁ ↑s = Ntilde s := by
        rw [hN₁_map]; rfl
      have hT₀s : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) T₀) ↑s = ofRealE3 (t s) := by
        rw [toContinuousMap_inclusion,
          toContinuousMap_eq_ofRealE3_realRep L (by norm_num : (1 / 2 : ℝ) < 3) hT₀_real]
      have hT₀'s : toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 1)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) T₀') ↑s = ofRealE3 (t' s) := by
        rw [toContinuousMap_inclusion,
          toContinuousMap_eq_ofRealE3_realRep L (by norm_num : (1 / 2 : ℝ) < 2) hT₀'_real]
      simp only [G₁, map_sub, map_smul, sub_apply, smul_apply,
        toContinuousMap_smulPeriodic, u₁, toContinuousMap_dotPeriodic, hN₁s, hT₀s, hT₀'s]
      rw [← hu₀_pt_eq s]; rfl
  obtain ⟨N₂_raw, hN₂_inc, _⟩ := exists_circleSobolev_succ_of_derivative (L := L)
    (by norm_num : (0 : ℝ) ≤ 1) N₁ G₁ (by rw [hN₁_der, ← hG₁_map, ofContinuousMap_toContinuousMap])
  let N₂ : CircleSobolev 2 E₃ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 1 + 1) N₂_raw
  have hN₂_eq : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) N₂ = N₁ :=
    CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 1 by norm_num) (by
      simp only [N₂, CircleSobolev.inclusion_inclusion]; exact hN₂_inc)
  have hN₂_map : ∀ s : ℝ,
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) N₂ ↑s = Ntilde s := fun s ↦ by
    have h := congrArg (fun f : C(AddCircle L, E₃) ↦ f ↑s) (toContinuousMap_inclusion (T := L)
      (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) N₂)
    rw [hN₂_eq, hN₁_map] at h; exact h.symm
  let u₀ : CircleSobolev 2 ℂ := dotPeriodic (by norm_num : (1 / 2 : ℝ) < 2) T₀' N₂
  have hu₀_map : ∀ s : ℝ, Complex.exp (Complex.I * (α * s : ℝ)) *
      toContinuousMap L (by norm_num : (1 / 2 : ℝ) < 2) u₀ ↑s = ψ₀ s := fun s ↦ by
    rw [toContinuousMap_dotPeriodic,
      toContinuousMap_eq_ofRealE3_realRep L (by norm_num : (1 / 2 : ℝ) < 2) hT₀'_real,
      hN₂_map s, ← hu₀_pt_eq s]
    dsimp only [u₀_pt]; rw [← mul_assoc, ← Complex.exp_add]
    have h0 : Complex.I * ((α * s : ℝ) : ℂ) + -Complex.I * ((α * s : ℝ) : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  exact ⟨F₀, α, u₀, F_init, hF₀_so, hF_init_zero, hF_init_so,
    fun s ↦ by rw [hu₀_map s]; exact hF_init_Aderiv s, hF_init_col0, hF_init_hol⟩

end ForwardHasimoto

end VortexFilament

end
