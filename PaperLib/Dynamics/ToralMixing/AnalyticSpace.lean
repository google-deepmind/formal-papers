module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Analytic Function Spaces and Lattice Geometric Series on the Unit Torus

This module develops the Fourier-analytic spaces and geometric-series estimates on the
$d$-dimensional unit torus `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` equipped with its normalized
Haar/Lebesgue probability measure `volume`:

1. **Integer lattice $\ell^1$ norm and higher-dimensional geometric series**:
   exact evaluation of $\sum_{k \in \mathbb{Z}^d} \eta^{|k|_1} = ((1+\eta)/(1-\eta))^d$,
   the punctured sum `UnitAddTorus.torusGeomSum`, and the tail bound
   $\sum_{|k|_1 \ge R} \eta^{|k|_1} \le D_{\eta, d} \eta^{R/d}$ (`UnitAddTorus.torusGeomTailConst`).
2. **Fourier criterion for Lebesgue/Haar measure invariance**:
   a measurable map $T : \mathbb{T}^d \to \mathbb{T}^d$ preserves `volume` if and only if
   $\int_{\mathbb{T}^d} e_k(T z)\, d\mu(z) = \delta_{k, 0}$ for every $k \in \mathbb{Z}^d$
   (`UnitAddTorus.measurePreserving_iff_forall_integral_mFourier`).
3. **Analytic space $\mathcal{H}_\theta(\mathbb{T}^d)$ and hyperfunction space
   $\mathcal{H}_{\theta^{-1}}(\mathbb{T}^d)$**:
   modeled directly on `Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))` and dual sequences
   `(Fin d → ℤ) → ℂ`, with weighted Cauchy--Schwarz (`UnitAddTorus.norm_hyperfunctionPairing_le`),
   continuous embeddings $\mathcal{H}_\theta \hookrightarrow L^2 \hookrightarrow
   \mathcal{H}_{\theta^{-1}}$, linearity, centering, and monotonicity in $\theta$.

## Main declarations

- `UnitAddTorus.intL1Norm`, `UnitAddTorus.torusGeomSum`, `UnitAddTorus.torusGeomTailConst`,
  `UnitAddTorus.summable_pow_intL1Norm`, `UnitAddTorus.tsum_pow_intL1Norm_eq`,
  `UnitAddTorus.tsum_pow_intL1Norm_ne_zero`, `UnitAddTorus.tsum_pow_intL1Norm_tail_le`.
- `UnitAddTorus.integral_mFourier_volume`,
  `UnitAddTorus.measurePreserving_iff_forall_integral_mFourier`.
- `UnitAddTorus.IsInAnalyticSpace`, `UnitAddTorus.analyticNormSq`, `UnitAddTorus.analyticNorm`,
  `UnitAddTorus.IsZeroMean`, `UnitAddTorus.IsHyperfunction`, `UnitAddTorus.hyperfunctionNormSq`,
  `UnitAddTorus.hyperfunctionNorm`, `UnitAddTorus.hyperfunctionPairing`,
  `UnitAddTorus.norm_hyperfunctionPairing_le`, `UnitAddTorus.norm_le_analyticNorm`,
  `UnitAddTorus.hyperfunctionNorm_mFourierCoeff_le_norm`, `UnitAddTorus.analyticNorm_mFourierLp`,
  `UnitAddTorus.isInAnalyticSpace_mFourierLp`, `UnitAddTorus.analyticNorm_le_of_le`,
  `UnitAddTorus.summable_mFourierCoeff_of_isInAnalyticSpace`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace UnitAddTorus

/-! ### 0. Shared Bridge Between Global `volume` and Product `haarAddCircle` -/

section VolumeBridge

/-- The normalized Haar volume on `UnitAddTorus d` is a probability measure. -/
lemma isProbabilityMeasure_volume {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

/-- Isometric equivalence between `Lp ℂ 2 μ₁` and `Lp ℂ 2 μ₂` along a measure equality `μ₁ = μ₂`. -/
def lpCastVol {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private lemma mFourierCoeff_lpCastVol {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : d → ℤ) :
    mFourierCoeff (lpCastVol h f) k = mFourierCoeff f k := by
  subst h; rfl

private lemma integral_conj_mul_lpCastVol {d : Type*}
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f g : Lp ℂ 2 μ₁) :
    ∫ z, conj ((lpCastVol h f) z) * (lpCastVol h g) z ∂μ₂ =
      ∫ z, conj (f z) * g z ∂μ₁ := by
  subst h; rfl

/-- Isometric isomorphism `Lp ℂ 2 volume ≃ₗᵢ[ℂ] ℓ²(d → ℤ, ℂ)` via `mFourierBasis`. -/
def mFourierReprVol {d : Type*} [Fintype d] :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 :=
  (lpCastVol (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))).trans mFourierBasis.repr

/-- The `k`-th coordinate of `mFourierReprVol f` is `mFourierCoeff f k`. -/
lemma mFourierReprVol_apply {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    mFourierReprVol f k = mFourierCoeff (f : UnitAddTorus d → ℂ) k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVol _ f k)

/-- The Fourier monomial `mFourier k` as an element of `Lp ℂ 2 volume`. -/
def mFourierLpVol {d : Type*} [Fintype d] (k : d → ℤ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier k)

/-- Definitional formula for `UnitAddTorus.mFourierLpVol`. -/
lemma mFourierLpVol_def {d : Type*} [Fintype d] (k : d → ℤ) :
    mFourierLpVol k =
      have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus d)) ℂ (mFourier k) :=
  rfl

/-- Almost-everywhere evaluation of `UnitAddTorus.mFourierLpVol`. -/
lemma coeFn_mFourierLpVol {d : Type*} [Fintype d] (k : d → ℤ) :
    (mFourierLpVol k : UnitAddTorus d → ℂ) =ᵐ[volume] mFourier k := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := isProbabilityMeasure_volume
  exact ContinuousMap.coeFn_toLp (volume : Measure (UnitAddTorus d)) (mFourier k)

/-- Fourier coefficients of `mFourierLpVol k` are the Kronecker delta at `k`. -/
lemma mFourierCoeff_mFourierLpVol {d : Type*} [Fintype d] (k j : d → ℤ) :
    mFourierCoeff (mFourierLpVol k : UnitAddTorus d → ℂ) j = if j = k then 1 else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hae : (fun z ↦ mFourier (-j) z • (mFourierLpVol k : UnitAddTorus d → ℂ) z) =ᵐ[volume]
      fun z ↦ mFourier (k - j) z := by
    filter_upwards [coeFn_mFourierLpVol k] with z hz
    rw [hz, smul_eq_mul, sub_eq_add_neg, mFourier_add, mul_comm]
  rw [integral_congr_ae hae, TauCeti.UnitAddTorus.integral_mFourier]
  by_cases h : j = k
  · subst h; simp
  · have hne : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hne]

/-- Parseval identity for inner products on `Lp ℂ 2 volume`. -/
lemma hasSum_prod_mFourierCoeff_vol {d : Type*} [Fintype d]
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun k ↦ conj (mFourierCoeff (f : UnitAddTorus d → ℂ) k) *
      mFourierCoeff (g : UnitAddTorus d → ℂ) k)
      (∫ z, conj (f z) * g z ∂(volume : Measure (UnitAddTorus d))) := by
  let e := lpCastVol (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))
  have hL : (fun k ↦ conj (mFourierCoeff (e f : UnitAddTorus d → ℂ) k) *
        mFourierCoeff (e g : UnitAddTorus d → ℂ) k) =
      fun k ↦ conj (mFourierCoeff (f : UnitAddTorus d → ℂ) k) *
        mFourierCoeff (g : UnitAddTorus d → ℂ) k :=
    funext fun k ↦ by rw [mFourierCoeff_lpCastVol, mFourierCoeff_lpCastVol]
  have hR := integral_conj_mul_lpCastVol
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d)) f g
  exact hL ▸ hR ▸ hasSum_prod_mFourierCoeff (e f) (e g)

/-- Parseval identity for `∫ f * conj g` on `Lp ℂ 2 volume`. -/
lemma hasSum_mFourierCoeff_mul_conj_vol {d : Type*} [Fintype d]
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun k ↦ mFourierCoeff (f : UnitAddTorus d → ℂ) k *
      conj (mFourierCoeff (g : UnitAddTorus d → ℂ) k))
      (∫ z, f z * conj (g z) ∂(volume : Measure (UnitAddTorus d))) := by
  have h := hasSum_prod_mFourierCoeff_vol g f
  have hL : (fun k ↦ conj (mFourierCoeff (g : UnitAddTorus d → ℂ) k) *
        mFourierCoeff (f : UnitAddTorus d → ℂ) k) =
      fun k ↦ mFourierCoeff (f : UnitAddTorus d → ℂ) k *
        conj (mFourierCoeff (g : UnitAddTorus d → ℂ) k) :=
    funext fun k ↦ mul_comm _ _
  have hR : (∫ z, conj (g z) * f z ∂(volume : Measure (UnitAddTorus d))) =
      ∫ z, f z * conj (g z) ∂(volume : Measure (UnitAddTorus d)) := by
    congr 1 with z; exact mul_comm _ _
  rwa [hL, hR] at h

/-- Parseval identity for squared `L²` norms on `Lp ℂ 2 volume`. -/
lemma hasSum_sq_mFourierCoeff_vol {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun k ↦ ‖mFourierCoeff (f : UnitAddTorus d → ℂ) k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_vol f f)
  have hL : (fun k ↦ Complex.reCLM (conj (mFourierCoeff (f : UnitAddTorus d → ℂ) k) *
        mFourierCoeff (f : UnitAddTorus d → ℂ) k)) =
      fun k ↦ ‖mFourierCoeff (f : UnitAddTorus d → ℂ) k‖ ^ 2 :=
    funext fun k ↦ by
      rw [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hR : Complex.reCLM (∫ z, conj (f z) * f z ∂(volume : Measure (UnitAddTorus d))) =
      ‖f‖ ^ 2 := by
    have hint : (∫ z, conj (f z) * f z ∂(volume : Measure (UnitAddTorus d))) = ⟪f, f⟫_ℂ := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [RCLike.inner_apply, mul_comm])
    rw [hint, Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL, hR] at h

/-- Fourier coefficients of a sum in `Lp ℂ 2 volume`. -/
lemma mFourierCoeff_lp_add {d : Type*} [Fintype d]
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    mFourierCoeff ((f + g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
      UnitAddTorus d → ℂ) k =
      mFourierCoeff (f : UnitAddTorus d → ℂ) k + mFourierCoeff (g : UnitAddTorus d → ℂ) k := by
  rw [← mFourierReprVol_apply, map_add, FunLike.coe_add, Pi.add_apply,
    mFourierReprVol_apply, mFourierReprVol_apply]

/-- Fourier coefficients of a difference in `Lp ℂ 2 volume`. -/
lemma mFourierCoeff_lp_sub {d : Type*} [Fintype d]
    (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    mFourierCoeff ((f - g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
      UnitAddTorus d → ℂ) k =
      mFourierCoeff (f : UnitAddTorus d → ℂ) k - mFourierCoeff (g : UnitAddTorus d → ℂ) k := by
  rw [← mFourierReprVol_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
    mFourierReprVol_apply, mFourierReprVol_apply]

/-- Fourier coefficients of a scalar multiple in `Lp ℂ 2 volume`. -/
lemma mFourierCoeff_lp_smul {d : Type*} [Fintype d] (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    mFourierCoeff ((c • f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
      UnitAddTorus d → ℂ) k =
      c * mFourierCoeff (f : UnitAddTorus d → ℂ) k := by
  rw [← mFourierReprVol_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mFourierReprVol_apply]

private lemma mFourierCoeff_lp_zero {d : Type*} [Fintype d] (k : d → ℤ) :
    mFourierCoeff ((0 : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
      UnitAddTorus d → ℂ) k = 0 := by
  rw [← mFourierReprVol_apply, map_zero, FunLike.coe_zero, Pi.zero_apply]

/-- The `0`-th Fourier coefficient equals the integral over `volume`. -/
lemma mFourierCoeff_zero_eq_integral {d : Type*} [Fintype d] (f : UnitAddTorus d → ℂ) :
    mFourierCoeff f 0 = ∫ z, f z ∂(volume : Measure (UnitAddTorus d)) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp [mFourier_zero]

/-- Sum of squared Fourier coefficients equals `‖f‖ ^ 2`. -/
lemma tsum_sq_mFourierCoeff_eq_norm_sq {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (∑' k : d → ℤ, ‖mFourierCoeff (f : UnitAddTorus d → ℂ) k‖ ^ 2) = ‖f‖ ^ 2 :=
  (hasSum_sq_mFourierCoeff_vol f).tsum_eq

/-- Summability of squared Fourier coefficients of an `L²` function. -/
lemma summable_sq_mFourierCoeff_vol {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    Summable (fun k : d → ℤ ↦ ‖mFourierCoeff (f : UnitAddTorus d → ℂ) k‖ ^ 2) :=
  (hasSum_sq_mFourierCoeff_vol f).summable

end VolumeBridge

/-! ### 1. Integer Lattice $\ell^1$ Norm and Higher-Dimensional Geometric Series -/

section GeomSeries

/-- The lattice $\ell^1$ norm $|k|_1 = \sum_{i : \mathrm{Fin}\, d} |k_i|$ of an integer vector
$k \in \mathbb{Z}^d$. -/
def intL1Norm {d : ℕ} (k : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (k i).natAbs

/-- Definitional formula for `UnitAddTorus.intL1Norm`. -/
lemma intL1Norm_def {d : ℕ} (k : Fin d → ℤ) :
    intL1Norm k = ∑ i : Fin d, (k i).natAbs :=
  rfl

/-- The lattice $\ell^1$ norm of the zero vector is `0`. -/
@[simp, grind =]
lemma intL1Norm_zero {d : ℕ} : intL1Norm (0 : Fin d → ℤ) = 0 := by
  simp [intL1Norm]

/-- Negation preserves `UnitAddTorus.intL1Norm`. -/
@[simp, grind =]
lemma intL1Norm_neg {d : ℕ} (k : Fin d → ℤ) : intL1Norm (-k) = intL1Norm k := by
  simp [intL1Norm]

/-- `UnitAddTorus.intL1Norm k` vanishes if and only if `k = 0`. -/
@[simp, grind =]
lemma intL1Norm_eq_zero {d : ℕ} {k : Fin d → ℤ} : intL1Norm k = 0 ↔ k = 0 := by
  simp [intL1Norm, Finset.sum_eq_zero_iff, funext_iff]

/-- `UnitAddTorus.intL1Norm k` is positive if and only if `k ≠ 0`. -/
lemma intL1Norm_pos_iff {d : ℕ} {k : Fin d → ℤ} : 0 < intL1Norm k ↔ k ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr intL1Norm_eq_zero)

/-- Every coordinate's absolute value is bounded by `UnitAddTorus.intL1Norm k`. -/
lemma natAbs_le_intL1Norm {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    (k i).natAbs ≤ intL1Norm k := by
  rw [intL1Norm_def]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ (k j).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

/-- The lattice $\ell^1$ norm is bounded by `d` times any upper bound on the coordinates. -/
lemma intL1Norm_le_mul_max {d : ℕ} (k : Fin d → ℤ) {M : ℕ}
    (hM : ∀ i : Fin d, (k i).natAbs ≤ M) : intL1Norm k ≤ d * M := by
  rw [intL1Norm_def]
  calc
    ∑ i : Fin d, (k i).natAbs ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ ↦ hM i
    _ = d * M := by simp

/-- Triangle inequality for `UnitAddTorus.intL1Norm`. -/
lemma intL1Norm_add_le {d : ℕ} (k j : Fin d → ℤ) :
    intL1Norm (k + j) ≤ intL1Norm k + intL1Norm j := by
  rw [intL1Norm_def, intL1Norm_def, intL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (k i) (j i)

/-- The punctured higher-dimensional geometric sum
$S_{\eta, d} = \left(\frac{1 + \eta}{1 - \eta}\right)^d - 1$. -/
def torusGeomSum (η : ℝ) (d : ℕ) : ℝ :=
  ((1 + η) / (1 - η)) ^ d - 1

/-- Definitional formula for `UnitAddTorus.torusGeomSum`. -/
lemma torusGeomSum_def (η : ℝ) (d : ℕ) :
    torusGeomSum η d = ((1 + η) / (1 - η)) ^ d - 1 :=
  rfl

/-- The higher-dimensional geometric tail constant
$D_{\eta, d} = 2 d \left(\frac{1 + \eta}{1 - \eta}\right)^d \frac{1}{1 + \eta}$. -/
def torusGeomTailConst (η : ℝ) (d : ℕ) : ℝ :=
  2 * (d : ℝ) * ((1 + η) / (1 - η)) ^ d / (1 + η)

/-- Definitional formula for `UnitAddTorus.torusGeomTailConst`. -/
lemma torusGeomTailConst_def (η : ℝ) (d : ℕ) :
    torusGeomTailConst η d = 2 * (d : ℝ) * ((1 + η) / (1 - η)) ^ d / (1 + η) :=
  rfl

/-- Positivity of `torusGeomSum η d` for `d ≥ 1` and `0 < η < 1`. -/
lemma torusGeomSum_pos {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    0 < torusGeomSum η d := by
  rw [torusGeomSum_def, sub_pos]
  have hgt : 1 < (1 + η) / (1 - η) := by
    rw [one_lt_div (sub_pos.mpr h1)]
    linarith
  exact one_lt_pow₀ hgt (by omega)

/-- Positivity of `torusGeomTailConst η d` for `d ≥ 1` and `0 < η < 1`. -/
lemma torusGeomTailConst_pos {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    0 < torusGeomTailConst η d := by
  rw [torusGeomTailConst_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1m : 0 < 1 - η := sub_pos.mpr h1
  positivity

private lemma summable_int_pow_natAbs {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) :
    Summable (fun m : ℤ ↦ η ^ m.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_geometric_of_lt_one h0 h1
  · have hneg : (fun n : ℕ ↦ η ^ (-(n : ℤ)).natAbs) = fun n : ℕ ↦ η ^ n := by
      ext n; simp
    rw [hneg]
    exact summable_geometric_of_lt_one h0 h1

private lemma tsum_int_pow_natAbs {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) :
    (∑' m : ℤ, η ^ m.natAbs) = (1 + η) / (1 - η) := by
  have hgeom := hasSum_geometric_of_lt_one h0 h1
  have h1s : (∑' n : ℕ, η ^ n) = (1 - η)⁻¹ := hgeom.tsum_eq
  have hpos_sum : HasSum (fun n : ℕ ↦ η ^ (n + 1)) (η * (1 - η)⁻¹) := by
    simpa [pow_succ'] using hgeom.mul_left η
  have hneg_natAbs (n : ℕ) : (-((n : ℤ) + 1)).natAbs = n + 1 := by
    have : (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  have hneg_fn : (fun n : ℕ ↦ η ^ (-((n : ℤ) + 1)).natAbs) = fun n : ℕ ↦ η ^ (n + 1) :=
    funext fun n ↦ by rw [hneg_natAbs]
  have hsplit : (∑' m : ℤ, η ^ m.natAbs) =
      (∑' n : ℕ, η ^ n) + ∑' n : ℕ, η ^ (n + 1) := by
    have heq := tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ η ^ m.natAbs)
      (by simpa using hgeom.summable) (by
        have h : (fun n : ℕ ↦ η ^ (-(n + 1 : ℤ)).natAbs) = fun n : ℕ ↦ η ^ (n + 1) := hneg_fn
        rw [h]; exact hpos_sum.summable)
    have hnat_fn : (fun n : ℕ ↦ η ^ (n : ℤ).natAbs) = fun n : ℕ ↦ η ^ n :=
      funext fun n ↦ by simp
    rw [hnat_fn, hneg_fn] at heq
    exact heq
  rw [hsplit, h1s, hpos_sum.tsum_eq]
  have hne : 1 - η ≠ 0 := (sub_pos.mpr h1).ne'
  field_simp [hne]

private lemma summable_and_tsum_pow_intL1Norm_aux (d : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) :
    Summable (fun k : Fin d → ℤ ↦ η ^ intL1Norm k) ∧
      (∑' k : Fin d → ℤ, η ^ intL1Norm k) = ((1 + η) / (1 - η)) ^ d := by
  induction d with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    simp [intL1Norm_def]
  | succ d ih =>
    let E : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun k ↦ (k 0, fun i ↦ k i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    let prodFn : ℤ × (Fin d → ℤ) → ℝ := fun p ↦ η ^ p.1.natAbs * η ^ intL1Norm p.2
    have h1d := summable_int_pow_natAbs h0 h1
    have hprod : Summable prodFn :=
      h1d.mul_of_nonneg ih.1 (fun _ ↦ pow_nonneg h0 _) (fun _ ↦ pow_nonneg h0 _)
    have hsplit (k : Fin (d + 1) → ℤ) : η ^ intL1Norm k = prodFn (E k) := by
      dsimp [prodFn, E]
      rw [intL1Norm_def, Fin.sum_univ_succ, pow_add, ← intL1Norm_def]
    refine ⟨?_, ?_⟩
    · rw [show (fun k : Fin (d + 1) → ℤ ↦ η ^ intL1Norm k) = prodFn ∘ E from funext hsplit]
      exact E.summable_iff.mpr hprod
    · calc
        (∑' k : Fin (d + 1) → ℤ, η ^ intL1Norm k)
            = ∑' k : Fin (d + 1) → ℤ, prodFn (E k) := tsum_congr hsplit
        _ = ∑' p : ℤ × (Fin d → ℤ), prodFn p := E.tsum_eq prodFn
        _ = (∑' m : ℤ, η ^ m.natAbs) * ∑' k : Fin d → ℤ, η ^ intL1Norm k :=
            (h1d.tsum_mul_tsum ih.1 hprod).symm
        _ = ((1 + η) / (1 - η)) ^ (d + 1) := by
            rw [tsum_int_pow_natAbs h0 h1, ih.2, pow_succ']

/-- Summability of `k ↦ η ^ intL1Norm k` over `Fin d → ℤ` for `0 < η < 1`. -/
theorem summable_pow_intL1Norm {d : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    Summable (fun k : Fin d → ℤ ↦ η ^ intL1Norm k) :=
  (summable_and_tsum_pow_intL1Norm_aux d h0.le h1).1

/-- Exact evaluation of the full higher-dimensional geometric series
$\sum_{k \in \mathbb{Z}^d} \eta^{|k|_1} = \left(\frac{1 + \eta}{1 - \eta}\right)^d$. -/
theorem tsum_pow_intL1Norm_eq {d : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    (∑' k : Fin d → ℤ, η ^ intL1Norm k) = ((1 + η) / (1 - η)) ^ d :=
  (summable_and_tsum_pow_intL1Norm_aux d h0.le h1).2

/-- Exact evaluation of the punctured higher-dimensional geometric series
$\sum_{k \in \mathbb{Z}^d \setminus \{0\}} \eta^{|k|_1} = S_{\eta, d}$. -/
theorem tsum_pow_intL1Norm_ne_zero {d : ℕ} {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    (∑' k : {k : Fin d → ℤ // k ≠ 0}, η ^ intL1Norm k.val) = torusGeomSum η d := by
  have hsum := summable_pow_intL1Norm (d := d) h0 h1
  have hsplit := hsum.sum_add_tsum_subtype_compl ({0} : Finset (Fin d → ℤ))
  have hcompl :
      (∑' k : {k : Fin d → ℤ // k ∉ ({0} : Finset (Fin d → ℤ))}, η ^ intL1Norm k.val) =
        ∑' k : {k : Fin d → ℤ // k ≠ 0}, η ^ intL1Norm k.val := by
    let e : {k : Fin d → ℤ // k ∉ ({0} : Finset (Fin d → ℤ))} ≃ {k : Fin d → ℤ // k ≠ 0} :=
      Equiv.subtypeEquivRight fun k ↦ Finset.notMem_singleton
    exact e.tsum_eq (fun k : {k : Fin d → ℤ // k ≠ 0} ↦ η ^ intL1Norm k.val)
  rw [Finset.sum_singleton, intL1Norm_zero, pow_zero, hcompl,
    tsum_pow_intL1Norm_eq h0 h1] at hsplit
  rw [torusGeomSum_def]
  linarith

private lemma tsum_nat_ge_pow_le {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (N : ℕ) :
    (∑' n : {n : ℕ // N ≤ n}, η ^ n.val) = η ^ N / (1 - η) := by
  let e : ℕ ≃ {n : ℕ // N ≤ n} :=
    { toFun := fun m ↦ ⟨N + m, Nat.le_add_right N m⟩
      invFun := fun n ↦ n.val - N
      left_inv := fun m ↦ Nat.add_sub_cancel_left N m
      right_inv := fun n ↦ Subtype.ext (Nat.add_sub_of_le n.property) }
  rw [← e.tsum_eq]
  have hfun : (fun m : ℕ ↦ η ^ (e m).val) = fun m : ℕ ↦ η ^ N * η ^ m := by
    ext m; simp [e, pow_add]
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one h0.le h1, div_eq_mul_inv]

private lemma tsum_coord_ge_le {d : ℕ} (hd : 1 ≤ d) {η R : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (i₀ : Fin d) (hR : 0 ≤ R) :
    (∑' k : {k : Fin d → ℤ // R / (d : ℝ) ≤ (k i₀ : ℝ)}, η ^ intL1Norm k.val) ≤
      (η ^ (R / (d : ℝ)) / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1) := by
  let N : ℕ := Nat.ceil (R / (d : ℝ))
  have hN_ge : R / (d : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hsum_all := summable_pow_intL1Norm (d := d) h0 h1
  have hsub_le : ∀ k : Fin d → ℤ, R / (d : ℝ) ≤ (k i₀ : ℝ) → (N : ℤ) ≤ k i₀ := fun k hk ↦ by
    have hk_pos : (0 : ℝ) ≤ (k i₀ : ℝ) := le_trans (by positivity) hk
    have hki_nonneg : 0 ≤ k i₀ := by exact_mod_cast hk_pos
    have hnat : R / (d : ℝ) ≤ ((k i₀).toNat : ℝ) := by
      have : ((k i₀).toNat : ℝ) = (k i₀ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hki_nonneg
      rwa [this]
    have hceil : N ≤ (k i₀).toNat := Nat.ceil_le.mpr hnat
    have : (N : ℤ) ≤ ((k i₀).toNat : ℤ) := by exact_mod_cast hceil
    rwa [Int.toNat_of_nonneg hki_nonneg] at this
  have hle_N :
      (∑' k : {k : Fin d → ℤ // R / (d : ℝ) ≤ (k i₀ : ℝ)}, η ^ intL1Norm k.val) ≤
        ∑' k : {k : Fin d → ℤ // (N : ℤ) ≤ k i₀}, η ^ intL1Norm k.val := by
    let ι : {k : Fin d → ℤ // R / (d : ℝ) ≤ (k i₀ : ℝ)} →
        {k : Fin d → ℤ // (N : ℤ) ≤ k i₀} := fun k ↦ ⟨k.val, hsub_le k.val k.property⟩
    have hinj : Function.Injective ι := fun k₁ k₂ h ↦
      Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
    exact Summable.tsum_le_tsum_of_inj ι hinj (fun _ _ ↦ pow_nonneg h0.le _)
      (fun _ ↦ le_rfl) (hsum_all.subtype _) (hsum_all.subtype _)
  have hcard : Fintype.card {j : Fin d // j ≠ i₀} = d - 1 := by
    simp [Fintype.card_subtype_compl]
  let eqRest : {j : Fin d // j ≠ i₀} ≃ Fin (d - 1) := Fintype.equivFinOfCardEq hcard
  let E : {k : Fin d → ℤ // (N : ℤ) ≤ k i₀} ≃ {n : ℕ // N ≤ n} × (Fin (d - 1) → ℤ) :=
    { toFun := fun k ↦
        (⟨(k.val i₀).toNat, by
            have hk0 : 0 ≤ k.val i₀ := le_trans (Nat.cast_nonneg N) k.property
            have hle : (N : ℤ) ≤ ((k.val i₀).toNat : ℤ) := by
              rw [Int.toNat_of_nonneg hk0]; exact k.property
            exact_mod_cast hle⟩,
         fun j ↦ k.val (eqRest.symm j).val)
      invFun := fun p ↦
        ⟨fun j ↦ if hj : j = i₀ then (p.1.val : ℤ) else p.2 (eqRest ⟨j, hj⟩), by
          simp only [↓reduceDIte]
          exact_mod_cast p.1.property⟩
      left_inv := fun k ↦ by
        apply Subtype.ext; ext j
        by_cases hj : j = i₀
        · subst hj
          simp only [↓reduceDIte]
          exact Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg N) k.property)
        · simp [hj]
      right_inv := fun p ↦ by
        apply Prod.ext
        · apply Subtype.ext; simp
        · ext j
          have hne : (eqRest.symm j).val ≠ i₀ := (eqRest.symm j).property
          simp [hne] }
  let f1 : {n : ℕ // N ≤ n} → ℝ := fun n ↦ η ^ n.val
  let f2 : (Fin (d - 1) → ℤ) → ℝ := fun r ↦ η ^ intL1Norm r
  have hf1 : Summable f1 := (summable_geometric_of_lt_one h0.le h1).subtype _
  have hf2 : Summable f2 := summable_pow_intL1Norm h0 h1
  have hprod : Summable (fun p : {n : ℕ // N ≤ n} × (Fin (d - 1) → ℤ) ↦ f1 p.1 * f2 p.2) :=
    hf1.mul_of_nonneg hf2 (fun _ ↦ pow_nonneg h0.le _) (fun _ ↦ pow_nonneg h0.le _)
  have hsplit (k : {k : Fin d → ℤ // (N : ℤ) ≤ k i₀}) :
      η ^ intL1Norm k.val = f1 (E k).1 * f2 (E k).2 := by
    dsimp [f1, f2, E]
    rw [← pow_add]
    congr 1
    rw [intL1Norm_def, intL1Norm_def]
    have hk0 : 0 ≤ k.val i₀ := le_trans (Nat.cast_nonneg N) k.property
    have hnatAbs_i0 : (k.val i₀).natAbs = (k.val i₀).toNat := by
      have : ((k.val i₀).natAbs : ℤ) = ((k.val i₀).toNat : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_nonneg hk0, Int.toNat_of_nonneg hk0]
      exact_mod_cast this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hnatAbs_i0]
    congr 1
    refine Finset.sum_bij (fun j hj ↦ eqRest ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have hsub := eqRest.injective heq
      exact congrArg Subtype.val hsub
    · intro m _
      exact ⟨(eqRest.symm m).val, Finset.mem_erase.mpr ⟨(eqRest.symm m).property,
        Finset.mem_univ _⟩,
        by simp⟩
    · intro j hj
      simp
  have hcalc : (∑' k : {k : Fin d → ℤ // (N : ℤ) ≤ k i₀}, η ^ intL1Norm k.val) =
      (η ^ N / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1) := by
    calc
      (∑' k : {k : Fin d → ℤ // (N : ℤ) ≤ k i₀}, η ^ intL1Norm k.val)
          = ∑' k : {k : Fin d → ℤ // (N : ℤ) ≤ k i₀}, f1 (E k).1 * f2 (E k).2 :=
          tsum_congr hsplit
      _ = ∑' p : {n : ℕ // N ≤ n} × (Fin (d - 1) → ℤ), f1 p.1 * f2 p.2 :=
          E.tsum_eq (fun p ↦ f1 p.1 * f2 p.2)
      _ = (∑' n : {n : ℕ // N ≤ n}, f1 n) * ∑' r : Fin (d - 1) → ℤ, f2 r :=
          (hf1.tsum_mul_tsum hf2 hprod).symm
      _ = (η ^ N / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1) := by
          rw [tsum_nat_ge_pow_le h0 h1 N, tsum_pow_intL1Norm_eq h0 h1]
  have hpow_le : η ^ N ≤ η ^ (R / (d : ℝ)) := by
    rw [← Real.rpow_natCast η N]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le hN_ge
  refine hle_N.trans ?_
  rw [hcalc]
  have h1m : 0 < 1 - η := sub_pos.mpr h1
  gcongr

private lemma tsum_coord_neg_le {d : ℕ} (hd : 1 ≤ d) {η R : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (i₀ : Fin d) (hR : 0 ≤ R) :
    (∑' k : {k : Fin d → ℤ // (k i₀ : ℝ) ≤ -(R / (d : ℝ))}, η ^ intL1Norm k.val) ≤
      (η ^ (R / (d : ℝ)) / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1) := by
  let e : {k : Fin d → ℤ // (k i₀ : ℝ) ≤ -(R / (d : ℝ))} ≃
      {k : Fin d → ℤ // R / (d : ℝ) ≤ (k i₀ : ℝ)} :=
    { toFun := fun k ↦ ⟨-k.val, by simp only [Pi.neg_apply, Int.cast_neg]; linarith [k.property]⟩
      invFun := fun k ↦ ⟨-k.val, by simp only [Pi.neg_apply, Int.cast_neg]; linarith [k.property]⟩
      left_inv := fun k ↦ Subtype.ext (neg_neg k.val)
      right_inv := fun k ↦ Subtype.ext (neg_neg k.val) }
  have heq : (∑' k : {k : Fin d → ℤ // (k i₀ : ℝ) ≤ -(R / (d : ℝ))}, η ^ intL1Norm k.val) =
      ∑' k : {k : Fin d → ℤ // R / (d : ℝ) ≤ (k i₀ : ℝ)}, η ^ intL1Norm k.val := by
    rw [← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp [e]
  rw [heq]
  exact tsum_coord_ge_le hd h0 h1 i₀ hR

/-- **Higher-dimensional geometric tail bound.** For `d ≥ 1`, `0 < η < 1`, and `0 ≤ R`,
$\sum_{|k|_1 \ge R} \eta^{|k|_1} \le D_{\eta, d} \, \eta^{R / d}$. -/
theorem tsum_pow_intL1Norm_tail_le {d : ℕ} (hd : 1 ≤ d) {η R : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (hR : 0 ≤ R) :
    (∑' k : {k : Fin d → ℤ // R ≤ (intL1Norm k : ℝ)}, η ^ intL1Norm k.val) ≤
      torusGeomTailConst η d * η ^ (R / (d : ℝ)) := by
  classical
  have hsum_all := summable_pow_intL1Norm (d := d) h0 h1
  let f : (Fin d → ℤ) → ℝ := fun k ↦ η ^ intL1Norm k
  let S : Set (Fin d → ℤ) := {k | R ≤ (intL1Norm k : ℝ)}
  let A : Fin d → Set (Fin d → ℤ) := fun i ↦ {k | R / (d : ℝ) ≤ (k i : ℝ)}
  let B : Fin d → Set (Fin d → ℤ) := fun i ↦ {k | (k i : ℝ) ≤ -(R / (d : ℝ))}
  have hcov : S ⊆ ⋃ i : Fin d, (A i ∪ B i) := by
    intro k hk
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_union, A, B, Set.mem_ofPred_eq, not_exists, not_or,
      not_le] at hnot
    have hlt_abs : ∀ i : Fin d, ((k i).natAbs : ℝ) < R / (d : ℝ) := fun i ↦ by
      have hi := hnot i
      have habs : ((k i).natAbs : ℝ) = |(k i : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [habs, abs_lt]
      exact ⟨hi.2, hi.1⟩
    have hsum_lt : (intL1Norm k : ℝ) < R := by
      rw [intL1Norm_def, Nat.cast_sum]
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        exact Finset.univ_nonempty
      calc
        ∑ i : Fin d, ((k i).natAbs : ℝ) < ∑ _i : Fin d, (R / (d : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hlt_abs i
        _ = (d : ℝ) * (R / (d : ℝ)) := by simp
        _ = R := mul_div_cancel₀ R hd_pos.ne'
    exact (not_le.mpr hsum_lt) hk
  have hpt (k : Fin d → ℤ) :
      S.indicator f k ≤ ∑ i : Fin d, ((A i).indicator f k + (B i).indicator f k) := by
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem hk]
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hk)
      have hsingle : (A i₀).indicator f k + (B i₀).indicator f k ≤
          ∑ i : Fin d, ((A i).indicator f k + (B i).indicator f k) :=
        Finset.single_le_sum (fun i _ ↦ add_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ pow_nonneg h0.le _) k)
          (Set.indicator_nonneg (fun _ _ ↦ pow_nonneg h0.le _) k)) (Finset.mem_univ i₀)
      refine le_trans ?_ hsingle
      rcases hi₀ with hA | hB
      · rw [Set.indicator_of_mem hA]
        exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ pow_nonneg h0.le _) k)
      · rw [Set.indicator_of_mem hB]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ pow_nonneg h0.le _) k)
    · rw [Set.indicator_of_notMem hk]
      exact Finset.sum_nonneg fun i _ ↦ add_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ pow_nonneg h0.le _) k)
        (Set.indicator_nonneg (fun _ _ ↦ pow_nonneg h0.le _) k)
  have hsum_ind (U : Set (Fin d → ℤ)) : Summable (U.indicator f) :=
    hsum_all.indicator U
  have hsum_rhs : Summable (fun k : Fin d → ℤ ↦
      ∑ i : Fin d, ((A i).indicator f k + (B i).indicator f k)) :=
    summable_sum fun i _ ↦ (hsum_ind (A i)).add (hsum_ind (B i))
  have htsum_le : (∑' k : S, f k.val) ≤
      ∑ i : Fin d, ((∑' k : A i, f k.val) + ∑' k : B i, f k.val) := by
    rw [tsum_subtype S f]
    calc
      (∑' k : Fin d → ℤ, S.indicator f k)
          ≤ ∑' k : Fin d → ℤ, ∑ i : Fin d, ((A i).indicator f k + (B i).indicator f k) :=
          (hsum_ind S).tsum_le_tsum hpt hsum_rhs
      _ = ∑ i : Fin d, ∑' k : Fin d → ℤ, ((A i).indicator f k + (B i).indicator f k) :=
          Summable.tsum_finsetSum fun i _ ↦ (hsum_ind (A i)).add (hsum_ind (B i))
      _ = ∑ i : Fin d, ((∑' k : A i, f k.val) + ∑' k : B i, f k.val) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(hsum_ind (A i)).tsum_add (hsum_ind (B i)), ← tsum_subtype, ← tsum_subtype]
  refine htsum_le.trans ?_
  have hterm (i : Fin d) :
      (∑' k : A i, f k.val) + ∑' k : B i, f k.val ≤
        2 * ((η ^ (R / (d : ℝ)) / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1)) := by
    have h1i : (∑' k : A i, f k.val) ≤
        (η ^ (R / (d : ℝ)) / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1) :=
      tsum_coord_ge_le hd h0 h1 i hR
    have h2i : (∑' k : B i, f k.val) ≤
        (η ^ (R / (d : ℝ)) / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1) :=
      tsum_coord_neg_le hd h0 h1 i hR
    linarith
  calc
    ∑ i : Fin d, ((∑' k : A i, f k.val) + ∑' k : B i, f k.val)
        ≤ ∑ _i : Fin d, (2 * ((η ^ (R / (d : ℝ)) / (1 - η)) *
            ((1 + η) / (1 - η)) ^ (d - 1))) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (d : ℝ) * (2 * ((η ^ (R / (d : ℝ)) / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1))) := by
        simp
    _ = torusGeomTailConst η d * η ^ (R / (d : ℝ)) := by
        rw [torusGeomTailConst_def]
        have h1m : 1 - η ≠ 0 := (sub_pos.mpr h1).ne'
        have h1p : 1 + η ≠ 0 := by linarith
        have hpow : ((1 + η) / (1 - η)) ^ d =
            ((1 + η) / (1 - η)) * ((1 + η) / (1 - η)) ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hd]
        rw [hpow]
        field_simp [h1m, h1p]

end GeomSeries

/-! ### 2. Fourier Criterion for Lebesgue / Haar Measure Invariance -/

section LebesgueInvariance

/-- The integral of a multivariate Fourier character `mFourier k` with respect to `volume` on
`UnitAddTorus (Fin d)` equals `1` if `k = 0` and `0` otherwise. -/
theorem integral_mFourier_volume {d : ℕ} (k : Fin d → ℤ) :
    ∫ z, mFourier k z ∂(volume : Measure (UnitAddTorus (Fin d))) = if k = 0 then 1 else 0 :=
  TauCeti.UnitAddTorus.integral_mFourier k

/-- **Fourier criterion for normalized Lebesgue/Haar measure invariance.** A measurable map
$T : \mathbb{T}^d \to \mathbb{T}^d$ preserves `volume` if and only if
$\int_{\mathbb{T}^d} e_k(T z)\, d\mu(z) = \delta_{k, 0}$ for every $k \in \mathbb{Z}^d$. -/
theorem measurePreserving_iff_forall_integral_mFourier {d : ℕ}
    {T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)} (hT : Measurable T) :
    MeasurePreserving T (volume : Measure (UnitAddTorus (Fin d))) volume ↔
      ∀ k : Fin d → ℤ,
        ∫ z, mFourier k (T z) ∂(volume : Measure (UnitAddTorus (Fin d))) =
          if k = 0 then 1 else 0 := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume
  constructor
  · intro hmp k
    have h := integral_map (μ := (volume : Measure (UnitAddTorus (Fin d))))
      hT.aemeasurable (mFourier k).continuous.aestronglyMeasurable
    rw [hmp.map_eq] at h
    rw [← h, integral_mFourier_volume]
  · intro hfour
    refine ⟨hT, ?_⟩
    set ν : Measure (UnitAddTorus (Fin d)) :=
      Measure.map T (volume : Measure (UnitAddTorus (Fin d)))
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hprob
    have hint_eq_C (φ : C(UnitAddTorus (Fin d), ℂ)) :
        ∫ z, φ z ∂ν = ∫ z, φ z ∂(volume : Measure (UnitAddTorus (Fin d))) := by
      let L : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun ψ ↦ (∫ z, ψ z ∂ν) - ∫ z, ψ z ∂(volume : Measure (UnitAddTorus (Fin d)))
          map_add' := fun ψ₁ ψ₂ ↦ by
            have h1 : Integrable ψ₁ ν :=
              ψ₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
            have h2 : Integrable ψ₂ ν :=
              ψ₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
            have h3 : Integrable ψ₁ (volume : Measure (UnitAddTorus (Fin d))) :=
              ψ₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
            have h4 : Integrable ψ₂ (volume : Measure (UnitAddTorus (Fin d))) :=
              ψ₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
            simp only [add_apply, integral_add h1 h2, integral_add h3 h4]
            ring
          map_smul' := fun c ψ ↦ by
            simp only [smul_apply, smul_eq_mul, RingHom.id_apply,
              integral_const_mul]
            ring }
      let Lc : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
        L.mkContinuous 2 fun ψ ↦ by
          dsimp [L]
          have h1 : ‖∫ z, ψ z ∂ν‖ ≤ ‖ψ‖ := by
            simpa using norm_integral_le_of_norm_le_const (μ := ν)
              (Eventually.of_forall ψ.norm_coe_le_norm)
          have h2 : ‖∫ z, ψ z ∂(volume : Measure (UnitAddTorus (Fin d)))‖ ≤ ‖ψ‖ := by
            simpa using norm_integral_le_of_norm_le_const
              (μ := (volume : Measure (UnitAddTorus (Fin d))))
              (Eventually.of_forall ψ.norm_coe_le_norm)
          calc
            ‖(∫ z, ψ z ∂ν) - ∫ z, ψ z ∂(volume : Measure (UnitAddTorus (Fin d)))‖
                ≤ ‖∫ z, ψ z ∂ν‖ + ‖∫ z, ψ z ∂(volume : Measure (UnitAddTorus (Fin d)))‖ :=
                norm_sub_le _ _
            _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add h1 h2
            _ = 2 * ‖ψ‖ := by ring
      have hspan : Submodule.span ℂ (Set.range (mFourier (d := Fin d))) ≤
          LinearMap.ker (Lc : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] ℂ) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change (∫ z, mFourier k z ∂ν) -
            ∫ z, mFourier k z ∂(volume : Measure (UnitAddTorus (Fin d))) = 0
        rw [integral_map hT.aemeasurable (mFourier k).continuous.aestronglyMeasurable,
          hfour k, integral_mFourier_volume k, sub_self]
      have htop := Submodule.topologicalClosure_minimal _ hspan Lc.isClosed_ker
      rw [span_mFourier_closure_eq_top, top_le_iff] at htop
      have hmem : φ ∈ LinearMap.ker (Lc : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] ℂ) :=
        htop ▸ Submodule.mem_top
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
    refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    let φ : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hφ := hint_eq_C φ
    have hf_ν : Integrable f ν := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hf_vol : Integrable f (volume : Measure (UnitAddTorus (Fin d))) :=
      f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h1 : (∫ z, (φ z) ∂ν) = ((∫ z, f z ∂ν : ℝ) : ℂ) := by
      simpa [φ] using Complex.ofRealCLM.integral_comp_comm hf_ν
    have h2 : (∫ z, (φ z) ∂(volume : Measure (UnitAddTorus (Fin d)))) =
        ((∫ z, f z ∂(volume : Measure (UnitAddTorus (Fin d))) : ℝ) : ℂ) := by
      simpa [φ] using Complex.ofRealCLM.integral_comp_comm hf_vol
    rw [h1, h2] at hφ
    exact Complex.ofReal_inj.mp hφ

end LebesgueInvariance

/-! ### 3. Analytic Space $\mathcal{H}_\theta$ and Hyperfunction Space $\mathcal{H}_{\theta^{-1}}$
-/

section AnalyticSpace

variable {d : ℕ}

/-- Membership predicate for the analytic function space $\mathcal{H}_\theta(\mathbb{T}^d)$:
`f ∈ Lp ℂ 2 volume` satisfies $\sum_{k \in \mathbb{Z}^d} |f_k|^2 \theta^{-2 |k|_1} < \infty$. -/
def IsInAnalyticSpace (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : Prop :=
  Summable (fun k : Fin d → ℤ ↦
    ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2)

/-- Definitional formula for `UnitAddTorus.IsInAnalyticSpace`. -/
lemma isInAnalyticSpace_def (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsInAnalyticSpace θ f =
      Summable (fun k : Fin d → ℤ ↦
        ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2) :=
  rfl

/-- Logical characterization of `UnitAddTorus.IsInAnalyticSpace`. -/
@[simp, grind =]
lemma isInAnalyticSpace_iff (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsInAnalyticSpace θ f ↔
      Summable (fun k : Fin d → ℤ ↦
        ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2) :=
  Iff.rfl

/-- Squared analytic norm $\|f\|_\theta^2 = \sum_{k \in \mathbb{Z}^d} |f_k|^2 \theta^{-2 |k|_1}$. -/
def analyticNormSq (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℝ :=
  ∑' k : Fin d → ℤ,
    ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2

/-- Definitional formula for `UnitAddTorus.analyticNormSq`. -/
lemma analyticNormSq_def (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    analyticNormSq θ f =
      ∑' k : Fin d → ℤ,
        ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2 :=
  rfl

/-- The analytic norm $\|f\|_\theta = \sqrt{\|f\|_\theta^2}$. -/
def analyticNorm (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℝ :=
  Real.sqrt (analyticNormSq θ f)

/-- Definitional formula for `UnitAddTorus.analyticNorm`. -/
lemma analyticNorm_def (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    analyticNorm θ f = Real.sqrt (analyticNormSq θ f) :=
  rfl

/-- Nonnegativity of `UnitAddTorus.analyticNormSq`. -/
lemma analyticNormSq_nonneg (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    0 ≤ analyticNormSq θ f :=
  tsum_nonneg fun _ ↦ by positivity

/-- Nonnegativity of `UnitAddTorus.analyticNorm`. -/
lemma analyticNorm_nonneg (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    0 ≤ analyticNorm θ f :=
  Real.sqrt_nonneg _

/-- Squaring `UnitAddTorus.analyticNorm` recovers `UnitAddTorus.analyticNormSq`. -/
@[simp, grind =]
lemma analyticNorm_sq (θ : ℝ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    analyticNorm θ f ^ 2 = analyticNormSq θ f :=
  Real.sq_sqrt (analyticNormSq_nonneg θ f)

/-- Zero-mean predicate $f_0 = 0$ on $L^2(\mathbb{T}^d)$. -/
def IsZeroMean (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : Prop :=
  mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 = 0

/-- Definitional formula for `UnitAddTorus.IsZeroMean`. -/
lemma isZeroMean_def (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsZeroMean f = (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 = 0) :=
  rfl

/-- Logical characterization of `UnitAddTorus.IsZeroMean`. -/
@[simp, grind =]
lemma isZeroMean_iff (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsZeroMean f ↔ mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 = 0 :=
  Iff.rfl

/-- An $L^2$ function has zero mean if and only if its integral over `volume` vanishes. -/
theorem isZeroMean_iff_integral_eq_zero (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsZeroMean f ↔ ∫ z, f z ∂(volume : Measure (UnitAddTorus (Fin d))) = 0 := by
  rw [isZeroMean_iff, mFourierCoeff_zero_eq_integral]

/-- Membership predicate for the hyperfunction space $\mathcal{H}_{\theta^{-1}}(\mathbb{T}^d)$:
a dual Fourier sequence $u : \mathbb{Z}^d \to \mathbb{C}$ satisfying
$\sum_{k \in \mathbb{Z}^d} |u_k|^2 \theta^{2 |k|_1} < \infty$. -/
def IsHyperfunction (θ : ℝ) (u : (Fin d → ℤ) → ℂ) : Prop :=
  Summable (fun k : Fin d → ℤ ↦ ‖u k‖ ^ 2 * (θ ^ intL1Norm k) ^ 2)

/-- Definitional formula for `UnitAddTorus.IsHyperfunction`. -/
lemma isHyperfunction_def (θ : ℝ) (u : (Fin d → ℤ) → ℂ) :
    IsHyperfunction θ u = Summable (fun k : Fin d → ℤ ↦ ‖u k‖ ^ 2 * (θ ^ intL1Norm k) ^ 2) :=
  rfl

/-- Logical characterization of `UnitAddTorus.IsHyperfunction`. -/
@[simp, grind =]
lemma isHyperfunction_iff (θ : ℝ) (u : (Fin d → ℤ) → ℂ) :
    IsHyperfunction θ u ↔ Summable (fun k : Fin d → ℤ ↦ ‖u k‖ ^ 2 * (θ ^ intL1Norm k) ^ 2) :=
  Iff.rfl

/-- Squared hyperfunction norm $\|u\|_{\theta^{-1}}^2 = \sum_{k \in \mathbb{Z}^d}
|u_k|^2 \theta^{2 |k|_1}$. -/
def hyperfunctionNormSq (θ : ℝ) (u : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑' k : Fin d → ℤ, ‖u k‖ ^ 2 * (θ ^ intL1Norm k) ^ 2

/-- Definitional formula for `UnitAddTorus.hyperfunctionNormSq`. -/
lemma hyperfunctionNormSq_def (θ : ℝ) (u : (Fin d → ℤ) → ℂ) :
    hyperfunctionNormSq θ u = ∑' k : Fin d → ℤ, ‖u k‖ ^ 2 * (θ ^ intL1Norm k) ^ 2 :=
  rfl

/-- The hyperfunction norm $\|u\|_{\theta^{-1}} = \sqrt{\|u\|_{\theta^{-1}}^2}$. -/
def hyperfunctionNorm (θ : ℝ) (u : (Fin d → ℤ) → ℂ) : ℝ :=
  Real.sqrt (hyperfunctionNormSq θ u)

/-- Definitional formula for `UnitAddTorus.hyperfunctionNorm`. -/
lemma hyperfunctionNorm_def (θ : ℝ) (u : (Fin d → ℤ) → ℂ) :
    hyperfunctionNorm θ u = Real.sqrt (hyperfunctionNormSq θ u) :=
  rfl

/-- Nonnegativity of `UnitAddTorus.hyperfunctionNormSq`. -/
lemma hyperfunctionNormSq_nonneg (θ : ℝ) (u : (Fin d → ℤ) → ℂ) :
    0 ≤ hyperfunctionNormSq θ u :=
  tsum_nonneg fun _ ↦ by positivity

/-- Nonnegativity of `UnitAddTorus.hyperfunctionNorm`. -/
lemma hyperfunctionNorm_nonneg (θ : ℝ) (u : (Fin d → ℤ) → ℂ) :
    0 ≤ hyperfunctionNorm θ u :=
  Real.sqrt_nonneg _

/-- Squaring `UnitAddTorus.hyperfunctionNorm` recovers `UnitAddTorus.hyperfunctionNormSq`. -/
@[simp, grind =]
lemma hyperfunctionNorm_sq (θ : ℝ) (u : (Fin d → ℤ) → ℂ) :
    hyperfunctionNorm θ u ^ 2 = hyperfunctionNormSq θ u :=
  Real.sq_sqrt (hyperfunctionNormSq_nonneg θ u)

/-- Duality pairing $\langle u, g \rangle = \sum_{k \in \mathbb{Z}^d} u_k \overline{g_k}$
between a Fourier sequence $u$ and an $L^2$ function $g$. -/
def hyperfunctionPairing (u : (Fin d → ℤ) → ℂ)
    (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℂ :=
  ∑' k : Fin d → ℤ, u k * conj (mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k)

/-- Definitional formula for `UnitAddTorus.hyperfunctionPairing`. -/
lemma hyperfunctionPairing_def (u : (Fin d → ℤ) → ℂ)
    (g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    hyperfunctionPairing u g =
      ∑' k : Fin d → ℤ, u k * conj (mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k) :=
  rfl

/-- Product of two nonnegative square-summable families is summable. -/
lemma summable_mul_of_sq {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable (fun i ↦ a i ^ 2)) (hb : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ a i * b i) := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) (fun i ↦ ?_)
    ((ha.add hb).mul_left (1 / 2 : ℝ))
  nlinarith [sq_nonneg (a i - b i)]

/-- Cauchy--Schwarz inequality for nonnegative square-summable families over an arbitrary index
type. -/
lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable (fun i ↦ a i ^ 2)) (hb : Summable (fun i ↦ b i ^ 2)) :
    (∑' i, a i * b i) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  refine Real.tsum_le_of_sum_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) fun s ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have h1 : ∑ i ∈ s, a i ^ 2 ≤ ∑' i, a i ^ 2 :=
    ha.sum_le_tsum s fun i _ ↦ sq_nonneg (a i)
  have h2 : ∑ i ∈ s, b i ^ 2 ≤ ∑' i, b i ^ 2 :=
    hb.sum_le_tsum s fun i _ ↦ sq_nonneg (b i)
  have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) :=
    hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hnonneg : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha0 i) (hb0 i)
  calc
    ∑ i ∈ s, a i * b i = Real.sqrt ((∑ i ∈ s, a i * b i) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt ((∑' i, a i ^ 2) * (∑' i, b i ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) :=
        Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _

/-- **Weighted Cauchy--Schwarz inequality** for the
$\mathcal{H}_{\theta^{-1}}$--$\mathcal{H}_\theta$ duality pairing:
$|\langle u, g \rangle| \le \|u\|_{\theta^{-1}} \|g\|_\theta$. -/
theorem norm_hyperfunctionPairing_le {θ : ℝ} (hθ0 : 0 < θ)
    {u : (Fin d → ℤ) → ℂ} {g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hu : IsHyperfunction θ u) (hg : IsInAnalyticSpace θ g) :
    ‖hyperfunctionPairing u g‖ ≤ hyperfunctionNorm θ u * analyticNorm θ g := by
  let a : (Fin d → ℤ) → ℝ := fun k ↦ ‖u k‖ * θ ^ intL1Norm k
  let b : (Fin d → ℤ) → ℝ := fun k ↦
    ‖mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖ * θ⁻¹ ^ intL1Norm k
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hθ0.le _)
  have hb0 : ∀ k, 0 ≤ b k := fun k ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hθ0.le) _)
  have ha_sq : (fun k ↦ a k ^ 2) = fun k ↦ ‖u k‖ ^ 2 * (θ ^ intL1Norm k) ^ 2 := by
    ext k; dsimp [a]; ring
  have hb_sq : (fun k ↦ b k ^ 2) =
      fun k ↦ ‖mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2 := by
    ext k; dsimp [b]; ring
  have ha : Summable (fun k ↦ a k ^ 2) := ha_sq ▸ hu
  have hb : Summable (fun k ↦ b k ^ 2) := hb_sq ▸ hg
  have hab : Summable (fun k ↦ a k * b k) := summable_mul_of_sq ha0 hb0 ha hb
  have hnorm_eq (k : Fin d → ℤ) :
      ‖u k * conj (mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k)‖ = a k * b k := by
    rw [norm_mul, RCLike.norm_conj]
    dsimp [a, b]
    have hcancel : θ ^ intL1Norm k * θ⁻¹ ^ intL1Norm k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hθ0.ne', one_pow]
    calc
      ‖u k‖ * ‖mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖
          = ‖u k‖ * ‖mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖ *
              (θ ^ intL1Norm k * θ⁻¹ ^ intL1Norm k) := by rw [hcancel, mul_one]
      _ = (‖u k‖ * θ ^ intL1Norm k) *
            (‖mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖ * θ⁻¹ ^ intL1Norm k) := by ring
  have hsum_norm : Summable (fun k ↦
      ‖u k * conj (mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k)‖) := by
    simpa only [hnorm_eq] using hab
  calc
    ‖hyperfunctionPairing u g‖
        ≤ ∑' k, ‖u k * conj (mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' k, a k * b k := tsum_congr hnorm_eq
    _ ≤ Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) :=
        tsum_mul_le_sqrt_mul_sqrt ha0 hb0 ha hb
    _ = hyperfunctionNorm θ u * analyticNorm θ g := by
        rw [ha_sq, hb_sq, hyperfunctionNorm_def, hyperfunctionNormSq_def,
          analyticNorm_def, analyticNormSq_def]

/-- Continuous inclusion $\mathcal{H}_\theta(\mathbb{T}^d) \hookrightarrow L^2(\mathbb{T}^d)$:
$\|f\|_{L^2} \le \|f\|_\theta$ for `0 < θ ≤ 1`. -/
theorem norm_le_analyticNorm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hf : IsInAnalyticSpace θ f) :
    ‖f‖ ≤ analyticNorm θ f := by
  have hge1 : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ0).mpr hθ1
  have hsq : ‖f‖ ^ 2 ≤ analyticNormSq θ f := by
    rw [← tsum_sq_mFourierCoeff_eq_norm_sq f, analyticNormSq_def]
    refine (summable_sq_mFourierCoeff_vol f).tsum_le_tsum (fun k ↦ ?_) hf
    have hpow : (1 : ℝ) ≤ (θ⁻¹ ^ intL1Norm k) ^ 2 := by
      have : (1 : ℝ) ≤ θ⁻¹ ^ intL1Norm k := one_le_pow₀ hge1
      nlinarith
    exact le_mul_of_one_le_right (sq_nonneg _) hpow
  calc
    ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg f)).symm
    _ ≤ Real.sqrt (analyticNormSq θ f) := Real.sqrt_le_sqrt hsq
    _ = analyticNorm θ f := rfl

/-- Continuous inclusion $L^2(\mathbb{T}^d) \hookrightarrow \mathcal{H}_{\theta^{-1}}$:
every $L^2$ function's Fourier sequence defines a hyperfunction for `0 ≤ θ ≤ 1`. -/
theorem isHyperfunction_mFourierCoeff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsHyperfunction θ (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_sq_mFourierCoeff_vol f)
  have hpow : (θ ^ intL1Norm k) ^ 2 ≤ 1 := by
    have h1 : θ ^ intL1Norm k ≤ 1 := pow_le_one₀ hθ0 hθ1
    have h0' : 0 ≤ θ ^ intL1Norm k := pow_nonneg hθ0 _
    nlinarith
  exact mul_le_of_le_one_right (sq_nonneg _) hpow

/-- Norm bound $\|\hat f\|_{\theta^{-1}} \le \|f\|_{L^2}$ for `0 ≤ θ ≤ 1`. -/
theorem hyperfunctionNorm_mFourierCoeff_le_norm {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    hyperfunctionNorm θ (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ)) ≤ ‖f‖ := by
  have hsq : hyperfunctionNormSq θ (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ)) ≤ ‖f‖ ^ 2 := by
    rw [hyperfunctionNormSq_def, ← tsum_sq_mFourierCoeff_eq_norm_sq f]
    refine (isHyperfunction_mFourierCoeff hθ0 hθ1 f).tsum_le_tsum (fun k ↦ ?_)
      (summable_sq_mFourierCoeff_vol f)
    have hpow : (θ ^ intL1Norm k) ^ 2 ≤ 1 := by
      have h1 : θ ^ intL1Norm k ≤ 1 := pow_le_one₀ hθ0 hθ1
      have h0' : 0 ≤ θ ^ intL1Norm k := pow_nonneg hθ0 _
      nlinarith
    exact mul_le_of_le_one_right (sq_nonneg _) hpow
  calc
    hyperfunctionNorm θ (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ))
        = Real.sqrt (hyperfunctionNormSq θ (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ))) := rfl
    _ ≤ Real.sqrt (‖f‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖f‖ := Real.sqrt_sq (norm_nonneg f)

/-- Every Fourier monomial `mFourierLpVol k` belongs to $\mathcal{H}_\theta(\mathbb{T}^d)$. -/
theorem isInAnalyticSpace_mFourierLp (θ : ℝ) (k : Fin d → ℤ) :
    IsInAnalyticSpace θ (mFourierLpVol (d := Fin d) k) := by
  rw [isInAnalyticSpace_iff]
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  have hne : j ≠ k := Finset.notMem_singleton.mp hj
  simp [mFourierCoeff_mFourierLpVol, hne]

/-- Exact analytic norm of a Fourier monomial: $\|e_k\|_\theta = \theta^{-|k|_1}$ for `θ > 0`. -/
theorem analyticNorm_mFourierLp {θ : ℝ} (hθ0 : 0 < θ) (k : Fin d → ℤ) :
    analyticNorm θ (mFourierLpVol (d := Fin d) k) = θ⁻¹ ^ intL1Norm k := by
  rw [analyticNorm_def, analyticNormSq_def]
  have hterm (j : Fin d → ℤ) :
      ‖mFourierCoeff (mFourierLpVol k : UnitAddTorus (Fin d) → ℂ) j‖ ^ 2 *
        (θ⁻¹ ^ intL1Norm j) ^ 2 =
        if j = k then (θ⁻¹ ^ intL1Norm k) ^ 2 else 0 := by
    rw [mFourierCoeff_mFourierLpVol]
    split_ifs with hj
    · subst hj; simp
    · simp
  simp_rw [hterm, tsum_ite_eq]
  exact Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr hθ0.le) _)

/-- Zero belongs to $\mathcal{H}_\theta(\mathbb{T}^d)$. -/
theorem isInAnalyticSpace_zero (θ : ℝ) :
    IsInAnalyticSpace θ (0 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) := by
  rw [isInAnalyticSpace_iff]
  have h0 : (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff ((0 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
        UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2) = fun _ ↦ 0 := by
    ext k; rw [mFourierCoeff_lp_zero]; simp
  rw [h0]
  exact summable_zero

/-- The analytic norm of `0` is `0`. -/
@[simp, grind =]
lemma analyticNorm_zero (θ : ℝ) :
    analyticNorm θ (0 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) = 0 := by
  rw [analyticNorm_def, analyticNormSq_def]
  have h0 : (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff ((0 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
        UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2) = fun _ ↦ 0 := by
    ext k; rw [mFourierCoeff_lp_zero]; simp
  rw [h0, tsum_zero, Real.sqrt_zero]

/-- Closure of $\mathcal{H}_\theta(\mathbb{T}^d)$ under addition. -/
theorem IsInAnalyticSpace.add {θ : ℝ} {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) (hg : IsInAnalyticSpace θ g) :
    IsInAnalyticSpace θ (f + g) := by
  rw [isInAnalyticSpace_iff]
  have hsum_add : Summable (fun k : Fin d → ℤ ↦
      2 * (‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2 +
        ‖mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2)) :=
    (Summable.add hf hg).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_add
  rw [mFourierCoeff_lp_add]
  have htri := norm_add_le (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k)
    (mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k)
  have h1 : ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k +
      mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 ≤
      2 * (‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 +
        ‖mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2) := by
    nlinarith [sq_nonneg (‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ -
      ‖mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k‖),
      norm_nonneg (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k +
        mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k)]
  have hw : 0 ≤ (θ⁻¹ ^ intL1Norm k) ^ 2 := sq_nonneg _
  nlinarith

/-- Closure of $\mathcal{H}_\theta(\mathbb{T}^d)$ under scalar multiplication. -/
theorem IsInAnalyticSpace.smul {θ : ℝ} (c : ℂ)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hf : IsInAnalyticSpace θ f) :
    IsInAnalyticSpace θ (c • f) := by
  rw [isInAnalyticSpace_iff]
  have hfun : (fun k : Fin d → ℤ ↦
      ‖mFourierCoeff ((c • f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
        UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2) =
      fun k ↦ ‖c‖ ^ 2 * (‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 *
        (θ⁻¹ ^ intL1Norm k) ^ 2) := by
    ext k; rw [mFourierCoeff_lp_smul, norm_mul, mul_pow, mul_assoc]
  rw [hfun]
  exact hf.mul_left _

/-- Closure of $\mathcal{H}_\theta(\mathbb{T}^d)$ under subtraction. -/
theorem IsInAnalyticSpace.sub {θ : ℝ} {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) (hg : IsInAnalyticSpace θ g) :
    IsInAnalyticSpace θ (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]
  exact hf.add (hg.smul (-1))

/-- Centering an analytic function $f \mapsto f - (\int f)\, 1$ stays in $\mathcal{H}_\theta$. -/
theorem isInAnalyticSpace_center {θ : ℝ} {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) :
    IsInAnalyticSpace θ
      (f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) :=
  hf.sub ((isInAnalyticSpace_mFourierLp θ 0).smul _)

/-- Subtracting the mean produces a zero-mean function. -/
theorem isZeroMean_center (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    IsZeroMean
      (f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) := by
  rw [isZeroMean_iff]
  have h := mFourierCoeff_lp_sub f
    (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) 0
  rw [mFourierCoeff_lp_smul, mFourierCoeff_mFourierLpVol] at h
  simpa using h

/-- Subtracting the mean does not increase the analytic norm:
$\|f - f_0 \cdot 1\|_\theta \le \|f\|_\theta$. -/
theorem analyticNorm_center_le {θ : ℝ} {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) :
    analyticNorm θ
      (f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) ≤
      analyticNorm θ f := by
  let g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0
  have hcoeff (k : Fin d → ℤ) :
      mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k =
        if k = 0 then 0 else mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k := by
    have h1 := mFourierCoeff_lp_sub f
      (mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 • mFourierLpVol (d := Fin d) 0) k
    rw [mFourierCoeff_lp_smul, mFourierCoeff_mFourierLpVol] at h1
    change mFourierCoeff ((f - mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) 0 •
      mFourierLpVol (d := Fin d) 0 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
      UnitAddTorus (Fin d) → ℂ) k = _
    rw [h1]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hsq : analyticNormSq θ g ≤ analyticNormSq θ f := by
    rw [analyticNormSq_def, analyticNormSq_def]
    refine (isInAnalyticSpace_center hf).tsum_le_tsum (fun k ↦ ?_) hf
    rw [hcoeff k]
    split_ifs
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · exact le_rfl
  exact Real.sqrt_le_sqrt hsq

/-- Monotonicity of analytic membership in $\theta$: if `0 < θ₁ ≤ θ₂`, then
$\mathcal{H}_{\theta_1} \subseteq \mathcal{H}_{\theta_2}$. -/
theorem IsInAnalyticSpace.mono {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hf : IsInAnalyticSpace θ₁ f) :
    IsInAnalyticSpace θ₂ f := by
  have hinv : θ₂⁻¹ ≤ θ₁⁻¹ := inv_anti₀ hθ₁ hle
  have hθ₂0 : 0 ≤ θ₂⁻¹ := inv_nonneg.mpr (hθ₁.le.trans hle)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hf
  have hpow : θ₂⁻¹ ^ intL1Norm k ≤ θ₁⁻¹ ^ intL1Norm k := pow_le_pow_left₀ hθ₂0 hinv _
  have hpow_sq : (θ₂⁻¹ ^ intL1Norm k) ^ 2 ≤ (θ₁⁻¹ ^ intL1Norm k) ^ 2 := by
    nlinarith [pow_nonneg hθ₂0 (intL1Norm k)]
  exact mul_le_mul_of_nonneg_left hpow_sq (sq_nonneg _)

/-- Monotonicity of the analytic norm: if `0 < θ₁ ≤ θ₂`, then
$\|f\|_{\theta_2} \le \|f\|_{\theta_1}$. -/
theorem analyticNorm_le_of_le {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hle : θ₁ ≤ θ₂)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hf : IsInAnalyticSpace θ₁ f) :
    analyticNorm θ₂ f ≤ analyticNorm θ₁ f := by
  have hinv : θ₂⁻¹ ≤ θ₁⁻¹ := inv_anti₀ hθ₁ hle
  have hθ₂0 : 0 ≤ θ₂⁻¹ := inv_nonneg.mpr (hθ₁.le.trans hle)
  have hsq : analyticNormSq θ₂ f ≤ analyticNormSq θ₁ f := by
    rw [analyticNormSq_def, analyticNormSq_def]
    refine (hf.mono hθ₁ hle).tsum_le_tsum (fun k ↦ ?_) hf
    have hpow : θ₂⁻¹ ^ intL1Norm k ≤ θ₁⁻¹ ^ intL1Norm k := pow_le_pow_left₀ hθ₂0 hinv _
    have hpow_sq : (θ₂⁻¹ ^ intL1Norm k) ^ 2 ≤ (θ₁⁻¹ ^ intL1Norm k) ^ 2 := by
      nlinarith [pow_nonneg hθ₂0 (intL1Norm k)]
    exact mul_le_mul_of_nonneg_left hpow_sq (sq_nonneg _)
  exact Real.sqrt_le_sqrt hsq

/-- Every function in $\mathcal{H}_\theta(\mathbb{T}^d)$ (`0 < θ < 1`) has absolutely summable
Fourier coefficients. -/
theorem summable_mFourierCoeff_of_isInAnalyticSpace {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))} (hf : IsInAnalyticSpace θ f) :
    Summable (fun k : Fin d → ℤ ↦ ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖) := by
  let a : (Fin d → ℤ) → ℝ := fun k ↦
    ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ * θ⁻¹ ^ intL1Norm k
  let b : (Fin d → ℤ) → ℝ := fun k ↦ θ ^ intL1Norm k
  have ha_sq : Summable (fun k ↦ a k ^ 2) := by
    have : (fun k ↦ a k ^ 2) = fun k ↦
        ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ ^ 2 * (θ⁻¹ ^ intL1Norm k) ^ 2 := by
      ext k; dsimp [a]; ring
    exact this ▸ hf
  have hb_sq : Summable (fun k ↦ b k ^ 2) := by
    have : (fun k ↦ b k ^ 2) = fun k ↦ (θ ^ 2) ^ intL1Norm k := by
      ext k; dsimp [b]; rw [← pow_mul, mul_comm, pow_mul]
    rw [this]
    exact summable_pow_intL1Norm (sq_pos_of_pos h0) (by nlinarith)
  have hab := summable_mul_of_sq
    (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr h0.le) _))
    (fun k ↦ pow_nonneg h0.le _) ha_sq hb_sq
  have heq : (fun k ↦ a k * b k) =
      fun k ↦ ‖mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) k‖ := by
    ext k; dsimp [a, b]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ h0.ne', one_pow, mul_one]
  rwa [heq] at hab

end AnalyticSpace


end UnitAddTorus
