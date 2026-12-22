module

public import PaperLib.Statistics.TimeSeries.ARMAFilter

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Causal Autoregressive Polynomials, Exponential Transfer Decay, and Yule–Walker Equations

This module develops the second-order stationary theory of causal autoregressive and
autoregressive-moving-average processes driven by weak white noise:

- **Causal AR polynomials (`ProbabilityTheory.IsCausalARPoly`) and characteristic polynomials
  (`ProbabilityTheory.arCharPoly`)**: root-outside-the-unit-disk causality condition ($C(0) \neq 0$
  and $1 < \|z\|$ for every complex root $z \in \mathbb{C}$ of $C$), coefficient formulas, and
  expansion of `polyLagFilter (arCharPoly ϕ)`.
- **Exponential transfer decay and summability**: root-factorization proof via `IsAlgClosed ℂ`
  showing that `armaTransferCoeff C D` decays geometrically (`exists_geom_bound_armaTransferCoeff`)
  and hence satisfies both $\ell^1$ and first-moment $\ell^1$ summability whenever
  `IsCausalARPoly C`.
- **Stationary linear-process autocovariance and Yule–Walker identities**: weak stationarity and
  lag autocovariance $\gamma_X(h) = \sigma^2 \sum_{k=0}^\infty \psi_k \psi_{k+|h|}$ for any
  $\ell^1$-summable causal linear process driven by weak white noise, almost-sure $\mathrm{AR}(p)$
  dynamics and Yule–Walker equations for both the stationary level process $\varepsilon_t$
  ($h \ge 1$) and its first difference $d_t = \varepsilon_t - \varepsilon_{t-1}$ ($h \ge 2$), and
  innovation variance recovery $\sigma^2 = \sum_{j=0}^{p-1} \phi_j \gamma_d(j) - \gamma_d(1)$.
- **Nontrivial positive and unit-root sharpness witnesses**: a causal $\mathrm{AR}(1)$
  characteristic polynomial with $\phi_0 = 1/2$ driving a weakly stationary linear process with
  strictly positive lag-$0$ autocovariance on `ℤ → Bool`, and unit-root failure for $1 - X$.

## Main declarations

- `ProbabilityTheory.IsCausalARPoly`, `ProbabilityTheory.isCausalARPoly_def`,
  `ProbabilityTheory.isCausalARPoly_iff`, `ProbabilityTheory.arCharPoly`,
  `ProbabilityTheory.arCharPoly_def`, `ProbabilityTheory.polyLagFilter_arCharPoly`.
- `ProbabilityTheory.IsCausalARPoly.exists_geom_bound_armaTransferCoeff`,
  `ProbabilityTheory.IsCausalARPoly.summable_abs_armaTransferCoeff`,
  `ProbabilityTheory.IsCausalARPoly.summable_nat_mul_abs_armaTransferCoeff`.
- `ProbabilityTheory.IsWhiteNoise.isWeaklyStationary_causalLinearProcess`,
  `ProbabilityTheory.IsWhiteNoise.autocovariance_causalLinearProcess_eq`,
  `ProbabilityTheory.IsWhiteNoise.cov_causalLinearProcess_eq_zero_of_lt`,
  `ProbabilityTheory.IsCausalARPoly.ar_recursion_ae`,
  `ProbabilityTheory.IsCausalARPoly.yuleWalker_autocovariance`,
  `ProbabilityTheory.IsCausalARPoly.sub_lag_one_recursion_ae`,
  `ProbabilityTheory.IsCausalARPoly.yuleWalker_sub_lag_one`,
  `ProbabilityTheory.IsCausalARPoly.sigmaSq_eq_sub_lag_one_autocovariance`.
- `ProbabilityTheory.exists_nontrivial_causalAR1_poly_witness`,
  `ProbabilityTheory.not_isCausalARPoly_unitRoot`.

## References

* Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi, *Autocovariance Estimation in the
  Presence of Changepoints*, arXiv:2102.10669 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter
open scoped ProbabilityTheory Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Causal autoregressive polynomials and characteristic polynomials -/

section CausalARPolyDefs

/-- A real autoregressive polynomial $C(X) \in \mathbb{R}[X]$ is *causal* if $C(0) \neq 0$ and
every complex root $z \in \mathbb{C}$ of $C$ lies strictly outside the closed unit disk
($1 < \|z\|$). -/
@[expose] def IsCausalARPoly (C : Polynomial ℝ) : Prop :=
  C.coeff 0 ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z C = 0 → 1 < ‖z‖

/-- Defining formula for `ProbabilityTheory.IsCausalARPoly`. -/
lemma isCausalARPoly_def (C : Polynomial ℝ) :
    IsCausalARPoly C = (C.coeff 0 ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z C = 0 → 1 < ‖z‖) :=
  rfl

/-- Unfolding equivalence characterizing `ProbabilityTheory.IsCausalARPoly`. -/
@[simp, grind =]
lemma isCausalARPoly_iff {C : Polynomial ℝ} :
    IsCausalARPoly C ↔ C.coeff 0 ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z C = 0 → 1 < ‖z‖ :=
  Iff.rfl

/-- A causal autoregressive polynomial has nonzero constant term $C(0) \neq 0$. -/
lemma IsCausalARPoly.coeff_zero_ne_zero {C : Polynomial ℝ} (hC : IsCausalARPoly C) :
    C.coeff 0 ≠ 0 :=
  hC.1

/-- Every complex root $z \in \mathbb{C}$ of a causal autoregressive polynomial satisfies
$1 < \|z\|$. -/
lemma IsCausalARPoly.one_lt_norm_of_aeval_eq_zero {C : Polynomial ℝ} (hC : IsCausalARPoly C)
    {z : ℂ} (hz : Polynomial.aeval z C = 0) : 1 < ‖z‖ :=
  hC.2 z hz

/-- Any nonzero constant polynomial is a causal autoregressive polynomial. -/
theorem isCausalARPoly_C {a : ℝ} (ha : a ≠ 0) : IsCausalARPoly (Polynomial.C a) := by
  refine ⟨by simpa using ha, fun z hz ↦ ?_⟩
  simp only [Polynomial.aeval_C] at hz
  exact absurd (Complex.ofReal_eq_zero.mp hz) ha

/-- A first-order autoregressive polynomial $1 - a X$ is causal whenever $|a| < 1$. -/
theorem isCausalARPoly_one_sub_C_mul_X {a : ℝ} (ha : |a| < 1) :
    IsCausalARPoly (1 - Polynomial.C a * Polynomial.X) := by
  refine ⟨by simp, fun z hz ↦ ?_⟩
  simp only [map_sub, map_one, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, sub_eq_zero] at hz
  have ha0 : a ≠ 0 := by
    intro h0
    subst h0
    simp at hz
  have hnorm : |a| * ‖z‖ = 1 := by
    have h1 := congrArg norm hz.symm
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using h1
  have habs_pos : 0 < |a| := abs_pos.mpr ha0
  nlinarith

/-- Autoregressive characteristic polynomial
$\Phi(X) = 1 - \sum_{j=0}^{p-1} \phi_j X^{j+1} \in \mathbb{R}[X]$ of order $p$. -/
@[expose] noncomputable def arCharPoly {p : ℕ} (ϕ : Fin p → ℝ) : Polynomial ℝ :=
  1 - ∑ j : Fin p, Polynomial.C (ϕ j) * Polynomial.X ^ (j.val + 1)

/-- Defining expansion of `ProbabilityTheory.arCharPoly`. -/
lemma arCharPoly_def {p : ℕ} (ϕ : Fin p → ℝ) :
    arCharPoly ϕ = 1 - ∑ j : Fin p, Polynomial.C (ϕ j) * Polynomial.X ^ (j.val + 1) :=
  rfl

private lemma coeff_finsetSum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

/-- The constant coefficient of `arCharPoly ϕ` equals `1`. -/
@[simp, grind =]
lemma coeff_arCharPoly_zero {p : ℕ} (ϕ : Fin p → ℝ) :
    (arCharPoly ϕ).coeff 0 = 1 := by
  simp [arCharPoly_def]

/-- The `(j.val + 1)`-th coefficient of `arCharPoly ϕ` equals `-ϕ j`. -/
@[simp, grind =]
lemma coeff_arCharPoly_succ {p : ℕ} (ϕ : Fin p → ℝ) (j : Fin p) :
    (arCharPoly ϕ).coeff (j.val + 1) = -ϕ j := by
  rw [arCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ by omega), zero_sub, coeff_finsetSum_poly,
    Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : j.val + 1 ≠ i.val + 1 := fun h ↦ hij (Fin.ext (by omega))
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- All coefficients of `arCharPoly ϕ` at degrees strictly exceeding `p` vanish. -/
@[simp]
lemma coeff_arCharPoly_of_gt {p : ℕ} (ϕ : Fin p → ℝ) {k : ℕ} (hk : p < k) :
    (arCharPoly ϕ).coeff k = 0 := by
  rw [arCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ by omega), zero_sub, coeff_finsetSum_poly,
    Finset.sum_eq_zero, neg_zero]
  intro j _
  have hj := j.isLt
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ j.val + 1 by omega]

/-- Applying `polyLagFilter (arCharPoly ϕ)` subtracts the weighted lagged values from `x n`. -/
@[simp]
theorem polyLagFilter_arCharPoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (ϕ : Fin p → ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter (arCharPoly ϕ) x n =
      x n - ∑ j : Fin p, ϕ j • x (n - ((j.val + 1 : ℕ) : ℤ)) := by
  have hsub : (arCharPoly ϕ).support ⊆ Finset.range (p + 1) := by
    intro k hk
    rw [Finset.mem_range]
    by_contra hge
    exact Polynomial.mem_support_iff.mp hk (coeff_arCharPoly_of_gt ϕ (by omega))
  rw [polyLagFilter_eq_sum_of_subset hsub, Finset.sum_range_succ', Nat.cast_zero, sub_zero,
    coeff_arCharPoly_zero, one_smul, add_comm, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (s := Finset.range p) (t := (Finset.univ : Finset (Fin p)))
    (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦ congrArg Fin.val hab)
    (fun j _ ↦ ⟨j.val, Finset.mem_range.mpr j.isLt, Fin.ext rfl⟩)
    (fun k hk ↦ ?_)
  rw [coeff_arCharPoly_succ ϕ ⟨k, Finset.mem_range.mp hk⟩, neg_smul]

end CausalARPolyDefs

/-! ### 2. Geometric decay and summability of rational ARMA transfer coefficients -/

section GeometricTransferDecay

private noncomputable def complexTransferSeries (P Q : Polynomial ℂ) : PowerSeries ℂ :=
  (Q : PowerSeries ℂ) * Ring.inverse (P : PowerSeries ℂ)

private lemma isUnit_complex_coe_of_coeff_zero_ne_zero {P : Polynomial ℂ} (hP : P.coeff 0 ≠ 0) :
    IsUnit (P : PowerSeries ℂ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    Polynomial.coeff_coe]
  exact isUnit_iff_ne_zero.mpr hP

private lemma coe_mul_complexTransferSeries {P : Polynomial ℂ} (hP : P.coeff 0 ≠ 0)
    (Q : Polynomial ℂ) :
    (P : PowerSeries ℂ) * complexTransferSeries P Q = (Q : PowerSeries ℂ) := by
  rw [complexTransferSeries, mul_left_comm,
    Ring.mul_inverse_cancel _ (isUnit_complex_coe_of_coeff_zero_ne_zero hP), mul_one]

private lemma complexTransferSeries_one_sub_mul {α : ℂ} {P : Polynomial ℂ} (hP : P.coeff 0 ≠ 0)
    (Q : Polynomial ℂ) :
    ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
        complexTransferSeries ((1 - Polynomial.C α * Polynomial.X) * P) Q =
      complexTransferSeries P Q := by
  have h1 : (1 - Polynomial.C α * Polynomial.X : Polynomial ℂ).coeff 0 ≠ 0 := by simp
  have h1P : ((1 - Polynomial.C α * Polynomial.X) * P).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero h1 hP
  refine (isUnit_complex_coe_of_coeff_zero_ne_zero hP).mul_left_cancel ?_
  calc
    (P : PowerSeries ℂ) *
        (((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
          complexTransferSeries ((1 - Polynomial.C α * Polynomial.X) * P) Q)
        = (((1 - Polynomial.C α * Polynomial.X) * P : Polynomial ℂ) : PowerSeries ℂ) *
            complexTransferSeries ((1 - Polynomial.C α * Polynomial.X) * P) Q := by
              rw [Polynomial.coe_mul, ← mul_assoc, mul_comm (P : PowerSeries ℂ)]
    _ = (Q : PowerSeries ℂ) := coe_mul_complexTransferSeries h1P Q
    _ = (P : PowerSeries ℂ) * complexTransferSeries P Q :=
          (coe_mul_complexTransferSeries hP Q).symm

private lemma coeff_X_mul_zero_ps (G : PowerSeries ℂ) :
    PowerSeries.coeff 0 (PowerSeries.X * G) = 0 := by
  simp [PowerSeries.coeff_mul]

private lemma coeff_X_mul_succ_ps (G : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.X * G) = PowerSeries.coeff m G := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, m)]
  · simp
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
    simp [PowerSeries.coeff_X, hp1]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

private lemma coeff_of_one_sub_C_mul_X_mul (α : ℂ) (F G : PowerSeries ℂ)
    (hFG : ((1 - Polynomial.C α * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) * G = F)
    (k : ℕ) :
    PowerSeries.coeff k G = ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * PowerSeries.coeff j F := by
  have hstep : ∀ m : ℕ,
      PowerSeries.coeff (m + 1) G = α * PowerSeries.coeff m G + PowerSeries.coeff (m + 1) F := by
    intro m
    have hm := congrArg (PowerSeries.coeff (m + 1)) hFG
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      coeff_X_mul_succ_ps] at hm
    exact sub_eq_iff_eq_add'.mp hm
  induction k with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) hFG
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      coeff_X_mul_zero_ps, mul_zero, sub_zero] at h0
    simpa using h0
  | succ k ih =>
    rw [hstep k, ih, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
      show k + 1 - k = 1 by omega, pow_one]
    have hsum_eq :
        (∑ x ∈ Finset.range k, α * (α ^ (k - x) * PowerSeries.coeff x F)) =
          ∑ x ∈ Finset.range k, α ^ (k + 1 - x) * PowerSeries.coeff x F := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ', mul_assoc]
    rw [hsum_eq]
    simp only [Nat.sub_self, pow_zero, one_mul]

private lemma exists_geom_absorber {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ M > 0, ∃ ρ' ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ((k + 1 : ℝ)) * ρ ^ k ≤ M * ρ' ^ k := by
  let ρ' : ℝ := (ρ + 1) / 2
  have hρρ' : ρ < ρ' := by dsimp [ρ']; linarith
  have hρ'0 : 0 < ρ' := lt_trans hρ0 hρρ'
  have hρ'1 : ρ' < 1 := by dsimp [ρ']; linarith
  let δ : ℝ := (ρ' - ρ) / ρ
  have hδ : 0 < δ := div_pos (sub_pos.mpr hρρ') hρ0
  let M : ℝ := max 1 (1 / δ)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMδ : 1 ≤ M * δ := by
    have h1 : 1 / δ ≤ M := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
    rwa [one_div_mul_cancel hδ.ne'] at h2
  have hlin : ∀ k : ℕ, (k + 1 : ℝ) ≤ M * (1 + δ) ^ k := by
    intro k
    induction k with
    | zero => dsimp [M]; simp
    | succ k ih =>
      have hpow1 : 1 ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
      push_cast
      calc
        (k : ℝ) + 1 + 1 ≤ M * (1 + δ) ^ k + (M * δ) * (1 + δ) ^ k := by nlinarith
        _ = M * (1 + δ) ^ (k + 1) := by rw [pow_succ]; ring
  refine ⟨M, hM, ρ', ⟨hρ'0, hρ'1⟩, fun k ↦ ?_⟩
  have h1δ : (1 + δ) * ρ = ρ' := by dsimp [δ]; field_simp [hρ0.ne']; ring
  calc
    ((k + 1 : ℝ)) * ρ ^ k ≤ (M * (1 + δ) ^ k) * ρ ^ k :=
      mul_le_mul_of_nonneg_right (hlin k) (pow_nonneg hρ0.le k)
    _ = M * ((1 + δ) * ρ) ^ k := by rw [mul_pow]; ring
    _ = M * ρ' ^ k := by rw [h1δ]

private lemma exists_geom_bound_prod_roots :
    ∀ (L : List ℂ), (∀ z ∈ L, 1 < ‖z‖) →
      ∀ (Q : Polynomial ℂ),
        ∃ K > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ k : ℕ,
            ‖PowerSeries.coeff k
                (complexTransferSeries
                  (L.map fun z ↦ 1 - Polynomial.C z⁻¹ * Polynomial.X).prod Q)‖ ≤
              K * ρ ^ k
  | [], _, Q => by
    have hser :
        complexTransferSeries
            ((([] : List ℂ).map fun z : ℂ ↦ 1 - Polynomial.C z⁻¹ * Polynomial.X).prod) Q =
          (Q : PowerSeries ℂ) := by
      simp [complexTransferSeries]
    let K : ℝ := 1 + ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (2 : ℝ) ^ j
    have hK : 0 < K := by
      have hnn : 0 ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (2 : ℝ) ^ j :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    refine ⟨K, hK, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    rw [hser, Polynomial.coeff_coe]
    by_cases hk : k ≤ Q.natDegree
    · have hkmem : k ∈ Finset.range (Q.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hle : ‖Q.coeff k‖ * (2 : ℝ) ^ k ≤ K := by
        have h1 := Finset.single_le_sum (s := Finset.range (Q.natDegree + 1))
          (f := fun j : ℕ ↦ ‖Q.coeff j‖ * (2 : ℝ) ^ j)
          (fun _ _ ↦ by positivity) hkmem
        dsimp [K]; linarith
      calc
        ‖Q.coeff k‖ = (‖Q.coeff k‖ * (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k := by
          rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        _ ≤ K * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hle (by positivity)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; positivity
  | z :: L, hL, Q => by
    have hz : 1 < ‖z‖ := hL z (List.mem_cons.mpr (Or.inl rfl))
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
    obtain ⟨K₁, hK₁, ρ₁, ⟨hρ₁0, hρ₁1⟩, hbound₁⟩ :=
      exists_geom_bound_prod_roots L (fun w hw ↦ hL w (List.mem_cons.mpr (Or.inr hw))) Q
    let P' : Polynomial ℂ := (L.map fun w ↦ 1 - Polynomial.C w⁻¹ * Polynomial.X).prod
    have hP'0 : P'.coeff 0 ≠ 0 := by
      suffices h : ∀ M : List ℂ,
          ((M.map fun w ↦ 1 - Polynomial.C w⁻¹ * Polynomial.X).prod).coeff 0 = 1 by
        rw [show P'.coeff 0 = 1 from h L]; exact one_ne_zero
      intro M; induction M with
      | nil => simp
      | cons w ws ih => simp [List.map_cons, List.prod_cons, Polynomial.mul_coeff_zero, ih]
    have hrel := complexTransferSeries_one_sub_mul (α := z⁻¹) hP'0 Q
    let r : ℝ := ‖z⁻¹‖
    have hr0 : 0 < r := norm_pos_iff.mpr (inv_ne_zero hz0)
    have hr1 : r < 1 := by dsimp [r]; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
    let m : ℝ := max r ρ₁
    have hm0 : 0 < m := lt_of_lt_of_le hr0 (le_max_left _ _)
    have hm1 : m < 1 := max_lt hr1 hρ₁1
    obtain ⟨M, hM, ρ', hρ', habs⟩ := exists_geom_absorber hm0 hm1
    refine ⟨K₁ * M, mul_pos hK₁ hM, ρ', hρ', fun k ↦ ?_⟩
    have hprod :
        ((z :: L).map fun w ↦ 1 - Polynomial.C w⁻¹ * Polynomial.X).prod =
          (1 - Polynomial.C z⁻¹ * Polynomial.X) * P' := by simp [P']
    rw [hprod, coeff_of_one_sub_C_mul_X_mul z⁻¹ (complexTransferSeries P' Q)
      (complexTransferSeries ((1 - Polynomial.C z⁻¹ * Polynomial.X) * P') Q) hrel k]
    have hsum_le :
        ‖∑ j ∈ Finset.range (k + 1),
            (z⁻¹) ^ (k - j) * PowerSeries.coeff j (complexTransferSeries P' Q)‖ ≤
          ((k + 1 : ℝ)) * (K₁ * m ^ k) := by
      calc
        ‖∑ j ∈ Finset.range (k + 1),
            (z⁻¹) ^ (k - j) * PowerSeries.coeff j (complexTransferSeries P' Q)‖
            ≤ ∑ j ∈ Finset.range (k + 1),
                ‖(z⁻¹) ^ (k - j) * PowerSeries.coeff j (complexTransferSeries P' Q)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (k + 1), K₁ * m ^ k := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [norm_mul, norm_pow]
              calc
                r ^ (k - j) * ‖PowerSeries.coeff j (complexTransferSeries P' Q)‖
                    ≤ m ^ (k - j) * (K₁ * ρ₁ ^ j) :=
                      mul_le_mul (pow_le_pow_left₀ hr0.le (le_max_left _ _) _) (hbound₁ j)
                        (norm_nonneg _) (pow_nonneg hm0.le _)
                _ ≤ m ^ (k - j) * (K₁ * m ^ j) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁0.le (le_max_right _ _) _)
                          hK₁.le) (pow_nonneg hm0.le _)
                _ = K₁ * (m ^ (k - j) * m ^ j) := by ring
                _ = K₁ * m ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
        _ = ((k + 1 : ℝ)) * (K₁ * m ^ k) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc
      ‖∑ j ∈ Finset.range (k + 1),
          (z⁻¹) ^ (k - j) * PowerSeries.coeff j (complexTransferSeries P' Q)‖
          ≤ K₁ * (((k + 1 : ℝ)) * m ^ k) := by linarith
      _ ≤ K₁ * (M * ρ' ^ k) := mul_le_mul_of_nonneg_left (habs k) hK₁.le
      _ = (K₁ * M) * ρ' ^ k := by ring

private lemma complexTransferSeries_map_coeff_eq {C : Polynomial ℝ} (hC : C.coeff 0 ≠ 0)
    (D : Polynomial ℝ) (k : ℕ) :
    PowerSeries.coeff k
        (complexTransferSeries (C.map (algebraMap ℝ ℂ)) (D.map (algebraMap ℝ ℂ))) =
      (armaTransferCoeff C D k : ℂ) := by
  let Cℂ : Polynomial ℂ := C.map (algebraMap ℝ ℂ)
  let Dℂ : Polynomial ℂ := D.map (algebraMap ℝ ℂ)
  have hCℂ0 : Cℂ.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]; exact Complex.ofReal_ne_zero.mpr hC
  have hmap : (Cℂ : PowerSeries ℂ) * (armaTransferSeries C D).map (algebraMap ℝ ℂ) =
      (Dℂ : PowerSeries ℂ) := by
    have h1 := congrArg (PowerSeries.map (algebraMap ℝ ℂ)) (coe_mul_armaTransferSeries hC D)
    ext n
    have hn := congrArg (PowerSeries.coeff n) h1
    simpa [Cℂ, Dℂ, PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map] using hn
  have huniq : complexTransferSeries Cℂ Dℂ = (armaTransferSeries C D).map (algebraMap ℝ ℂ) := by
    refine (isUnit_complex_coe_of_coeff_zero_ne_zero hCℂ0).mul_left_cancel ?_
    rw [coe_mul_complexTransferSeries hCℂ0, hmap]
  rw [huniq, PowerSeries.coeff_map, armaTransferCoeff_apply]
  rfl

/-- **Exponential impulse-response decay for causal AR denominators**: if `IsCausalARPoly C`, then
for every numerator polynomial `D : Polynomial ℝ`, the rational ARMA transfer coefficients
`armaTransferCoeff C D k` satisfy $|h_k| \le K \rho^k$ for some $K > 0$ and $\rho \in (0, 1)$. -/
theorem IsCausalARPoly.exists_geom_bound_armaTransferCoeff {C : Polynomial ℝ}
    (hC : IsCausalARPoly C) (D : Polynomial ℝ) :
    ∃ K > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, |armaTransferCoeff C D k| ≤ K * ρ ^ k := by
  let Cℂ : Polynomial ℂ := C.map (algebraMap ℝ ℂ)
  let Dℂ : Polynomial ℂ := D.map (algebraMap ℝ ℂ)
  have hC0 : C.coeff 0 ≠ 0 := hC.1
  have hCℂ0 : Cℂ.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]; exact Complex.ofReal_ne_zero.mpr hC0
  let C₁ : Polynomial ℂ := Polynomial.C (Cℂ.coeff 0)⁻¹ * Cℂ
  have hC₁0 : C₁.coeff 0 = 1 := by simp [C₁, inv_mul_cancel₀ hCℂ0]
  have hsplits : C₁.Splits := IsAlgClosed.splits _
  let L : List ℂ := C₁.roots.toList
  have hfac : C₁ = (L.map fun z ↦ 1 - Polynomial.C z⁻¹ * Polynomial.X).prod := by
    simpa [L, Multiset.map_coe, Multiset.prod_coe] using
      hsplits.eq_prod_roots_of_coeff_zero_eq_one hC₁0
  have hroots : ∀ z ∈ L, 1 < ‖z‖ := by
    intro z hz
    have hz_root : Polynomial.eval z C₁ = 0 :=
      (Polynomial.mem_roots'.mp (Multiset.mem_toList.mp hz)).2
    simp only [C₁, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, inv_eq_zero] at hz_root
    have hz_eval : Polynomial.eval z Cℂ = 0 := hz_root.resolve_left hCℂ0
    exact hC.2 z (by simpa [Cℂ, Polynomial.aeval_def, Polynomial.eval_map] using hz_eval)
  obtain ⟨K, hK, ρ, hρ, hbound⟩ :=
    exists_geom_bound_prod_roots L hroots (Polynomial.C (Cℂ.coeff 0)⁻¹ * Dℂ)
  have hser : complexTransferSeries Cℂ Dℂ =
      complexTransferSeries C₁ (Polynomial.C (Cℂ.coeff 0)⁻¹ * Dℂ) := by
    have hC₁_ne0 : C₁.coeff 0 ≠ 0 := hC₁0 ▸ one_ne_zero
    refine (isUnit_complex_coe_of_coeff_zero_ne_zero hC₁_ne0).mul_left_cancel ?_
    have hC₁_eq : (C₁ : PowerSeries ℂ) =
        (Polynomial.C (Cℂ.coeff 0)⁻¹ : PowerSeries ℂ) * (Cℂ : PowerSeries ℂ) := by simp [C₁]
    rw [coe_mul_complexTransferSeries hC₁_ne0, hC₁_eq, mul_assoc,
      coe_mul_complexTransferSeries hCℂ0, Polynomial.coe_mul]
  refine ⟨K, hK, ρ, hρ, fun k ↦ ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← complexTransferSeries_map_coeff_eq hC0 D k,
    hser, hfac]
  exact hbound k

/-- Every rational ARMA transfer filter `armaTransferCoeff C D` with `IsCausalARPoly C` is
absolutely summable ($\sum_{k=0}^\infty |h_k| < \infty$). -/
theorem IsCausalARPoly.summable_abs_armaTransferCoeff {C : Polynomial ℝ}
    (hC : IsCausalARPoly C) (D : Polynomial ℝ) :
    Summable (fun k : ℕ ↦ |armaTransferCoeff C D k|) := by
  obtain ⟨K, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := hC.exists_geom_bound_armaTransferCoeff D
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left K)

/-- Every rational ARMA transfer filter `armaTransferCoeff C D` with `IsCausalARPoly C` has
finite first absolute moment ($\sum_{k=0}^\infty k |h_k| < \infty$). -/
theorem IsCausalARPoly.summable_nat_mul_abs_armaTransferCoeff {C : Polynomial ℝ}
    (hC : IsCausalARPoly C) (D : Polynomial ℝ) :
    Summable (fun k : ℕ ↦ (k : ℝ) * |armaTransferCoeff C D k|) := by
  obtain ⟨K, hK, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := hC.exists_geom_bound_armaTransferCoeff D
  obtain ⟨M, _, ρ', ⟨hρ'0, hρ'1⟩, habs⟩ := exists_geom_absorber hρ0 hρ1
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _))
    (fun k ↦ ?_) ((summable_geometric_of_lt_one hρ'0.le hρ'1).mul_left (K * M))
  calc
    (k : ℝ) * |armaTransferCoeff C D k| ≤ ((k + 1 : ℝ)) * (K * ρ ^ k) :=
      mul_le_mul (by linarith) (hbound k) (abs_nonneg _) (by positivity)
    _ = K * (((k + 1 : ℝ)) * ρ ^ k) := by ring
    _ ≤ K * (M * ρ' ^ k) := mul_le_mul_of_nonneg_left (habs k) hK.le
    _ = (K * M) * ρ' ^ k := by ring

end GeometricTransferDecay

/-! ### 3. Stationary causal linear-process autocovariances and Yule–Walker equations -/

section CausalLinearAutocovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma summable_abs_mul_shift (ψ : ℕ → ℝ) (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (m : ℕ) :
    Summable (fun k : ℕ ↦ |ψ k * ψ (k + m)|) := by
  let B : ℝ := ∑' j : ℕ, |ψ j|
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hψ.mul_right B)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hψ.le_tsum (k + m) (fun _ _ ↦ abs_nonneg _)) (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
private lemma integral_mul_le_sqrt_mul_sqrt {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ| ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  let A : ℝ := ∫ ω, (f ω) ^ 2 ∂μ
  let B : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  let C : ℝ := ∫ ω, |f ω| * |g ω| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ ω, (t * |f ω| - |g ω|) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    let f1 : Ω → ℝ := fun ω ↦ t ^ 2 * (f ω) ^ 2
    let f2 : Ω → ℝ := fun ω ↦ 2 * t * (|f ω| * |g ω|)
    let f3 : Ω → ℝ := fun ω ↦ (g ω) ^ 2
    have heq : (fun ω ↦ (t * |f ω| - |g ω|) ^ 2) = fun ω ↦ (f1 ω - f2 ω) + f3 ω := by
      ext ω; dsimp only [f1, f2, f3]
      have : |f ω| ^ 2 = (f ω) ^ 2 := sq_abs _
      have : |g ω| ^ 2 = (g ω) ^ 2 := sq_abs _
      nlinarith
    have hint1 : ∫ ω, ((f1 ω - f2 ω) + f3 ω) ∂μ = ∫ ω, (f1 ω - f2 ω) ∂μ + ∫ ω, f3 ω ∂μ :=
      integral_add ((hf.integrable_sq.const_mul (t ^ 2)).sub
        ((hf.abs.integrable_mul hg.abs).const_mul (2 * t))) hg.integrable_sq
    have hint2 : ∫ ω, (f1 ω - f2 ω) ∂μ = ∫ ω, f1 ω ∂μ - ∫ ω, f2 ω ∂μ :=
      integral_sub (hf.integrable_sq.const_mul (t ^ 2))
        ((hf.abs.integrable_mul hg.abs).const_mul (2 * t))
    have hint : ∫ ω, (t * |f ω| - |g ω|) ^ 2 ∂μ = t ^ 2 * A - 2 * t * C + B := by
      rw [heq, hint1, hint2]; dsimp only [f1, f2, f3, A, B, C]
      rw [integral_const_mul, integral_const_mul]
    linarith
  have hCS_sq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hlt; push Not at hlt; rw [hA0, zero_mul] at hlt
      have hCpos : 0 < C := by nlinarith
      have h1 := hquad (B / (2 * C) + 1)
      change 0 ≤ (B / (2 * C) + 1) ^ 2 * A - 2 * (B / (2 * C) + 1) * C + B at h1
      rw [hA0] at h1
      have hcancel : 2 * (B / (2 * C) + 1) * C = B + 2 * C := by field_simp [hCpos.ne']
      linarith
    · have h1 := hquad (C / A)
      have hclear : 0 ≤ A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) := mul_nonneg hA h1
      have hsimp : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA0]; ring
      linarith
  have hCS : C ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA]; exact Real.le_sqrt_of_sq_le hCS_sq
  calc
    |∫ ω, f ω * g ω ∂μ| ≤ ∫ ω, |f ω * g ω| ∂μ := abs_integral_le_integral_abs
    _ = C := by simp_rw [C, abs_mul]
    _ ≤ Real.sqrt A * Real.sqrt B := hCS

private lemma tendsto_cov_of_tendsto_integral_sq_sub {U V : Ω → ℝ} {Un Vn : ℕ → Ω → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hUn : ∀ N : ℕ, MemLp (Un N) 2 μ) (hVn : ∀ N : ℕ, MemLp (Vn N) 2 μ)
    (hU0 : ∫ ω, U ω ∂μ = 0) (hV0 : ∫ ω, V ω ∂μ = 0)
    (hUn0 : ∀ N : ℕ, ∫ ω, Un N ω ∂μ = 0) (hVn0 : ∀ N : ℕ, ∫ ω, Vn N ω ∂μ = 0)
    (hUtend : Tendsto (fun N : ℕ ↦ ∫ ω, (U ω - Un N ω) ^ 2 ∂μ) atTop (nhds 0))
    (hVtend : Tendsto (fun N : ℕ ↦ ∫ ω, (V ω - Vn N ω) ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ cov[Un N, Vn N; μ]) atTop (nhds cov[U, V; μ]) := by
  have hcovUV : cov[U, V; μ] = ∫ ω, U ω * V ω ∂μ := by
    rw [covariance_eq_sub hU hV, hU0, hV0, zero_mul, sub_zero]; rfl
  have hcovUVn : ∀ N : ℕ, cov[Un N, Vn N; μ] = ∫ ω, Un N ω * Vn N ω ∂μ := fun N ↦ by
    rw [covariance_eq_sub (hUn N) (hVn N), hUn0 N, hVn0 N, zero_mul, sub_zero]; rfl
  have hV_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, Real.sqrt (∫ ω, (Vn N ω) ^ 2 ∂μ) ≤ B := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hVtend 1 zero_lt_one
    let CV : ℝ := ∫ ω, (V ω) ^ 2 ∂μ
    have hCV0 : 0 ≤ CV := integral_nonneg fun _ ↦ sq_nonneg _
    let B₀ : ℝ := Real.sqrt (2 * CV + 2 * (CV + 1))
    let fN : ℕ → ℝ := fun N ↦ Real.sqrt (∫ ω, (Vn N ω) ^ 2 ∂μ)
    let S : Finset ℝ := (Finset.range (N₀ + 1)).image fN
    refine ⟨max B₀ (S.sup' (Finset.Nonempty.image Finset.nonempty_range_add_one _) id),
      le_trans (Real.sqrt_nonneg _) (le_max_left _ _), fun N ↦ ?_⟩
    by_cases hN : N < N₀ + 1
    · exact le_trans
        (Finset.le_sup' id (Finset.mem_image_of_mem fN (Finset.mem_range.mpr hN)))
        (le_max_right _ _)
    · have hdist := hN₀ N (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdist
      have hsq_le : ∫ ω, (Vn N ω) ^ 2 ∂μ ≤ 2 * CV + 2 * (CV + 1) := by
        let g1 : Ω → ℝ := fun ω ↦ 2 * (V ω) ^ 2
        let g2 : Ω → ℝ := fun ω ↦ 2 * (V ω - Vn N ω) ^ 2
        have hpt : ∀ ω : Ω, (Vn N ω) ^ 2 ≤ g1 ω + g2 ω := fun ω ↦ by
          dsimp only [g1, g2]; nlinarith [sq_nonneg (2 * V ω - Vn N ω)]
        have hint1 : ∫ ω, (Vn N ω) ^ 2 ∂μ ≤ ∫ ω, (g1 ω + g2 ω) ∂μ :=
          integral_mono (hVn N).integrable_sq
            ((hV.integrable_sq.const_mul 2).add (((hV.sub (hVn N)).integrable_sq).const_mul 2)) hpt
        have hint2 : ∫ ω, (g1 ω + g2 ω) ∂μ = ∫ ω, g1 ω ∂μ + ∫ ω, g2 ω ∂μ :=
          integral_add (hV.integrable_sq.const_mul 2)
            (((hV.sub (hVn N)).integrable_sq).const_mul 2)
        rw [hint2] at hint1; dsimp only [g1, g2, CV] at hint1
        rw [integral_const_mul, integral_const_mul] at hint1; linarith
      exact le_trans (Real.sqrt_le_sqrt hsq_le) (le_max_left _ _)
  obtain ⟨BV, hBV0, hBV⟩ := hV_bdd
  have hdiff_tend : Tendsto (fun N : ℕ ↦ |cov[U, V; μ] - cov[Un N, Vn N; μ]|) atTop (nhds 0) := by
    have hbound : ∀ N : ℕ, |cov[U, V; μ] - cov[Un N, Vn N; μ]| ≤
        Real.sqrt (∫ ω, (U ω - Un N ω) ^ 2 ∂μ) * BV +
          Real.sqrt (∫ ω, (U ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (V ω - Vn N ω) ^ 2 ∂μ) := by
      intro N
      have hsub_int : ∫ ω, U ω * V ω ∂μ - ∫ ω, Un N ω * Vn N ω ∂μ =
          ∫ ω, (U ω * V ω - Un N ω * Vn N ω) ∂μ :=
        (integral_sub (hU.integrable_mul hV) ((hUn N).integrable_mul (hVn N))).symm
      rw [hcovUV, hcovUVn N, hsub_int]
      let p1 : Ω → ℝ := fun ω ↦ (U ω - Un N ω) * Vn N ω
      let p2 : Ω → ℝ := fun ω ↦ U ω * (V ω - Vn N ω)
      have hsplit : (fun ω ↦ U ω * V ω - Un N ω * Vn N ω) = fun ω ↦ p1 ω + p2 ω := by
        ext ω; dsimp only [p1, p2]; ring
      have hadd_int : ∫ ω, (p1 ω + p2 ω) ∂μ = ∫ ω, p1 ω ∂μ + ∫ ω, p2 ω ∂μ :=
        integral_add ((hU.sub (hUn N)).integrable_mul (hVn N))
          (hU.integrable_mul (hV.sub (hVn N)))
      rw [hsplit, hadd_int]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · calc
          |∫ ω, p1 ω ∂μ|
              ≤ Real.sqrt (∫ ω, (U ω - Un N ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Vn N ω) ^ 2 ∂μ) :=
                integral_mul_le_sqrt_mul_sqrt (hU.sub (hUn N)) (hVn N)
          _ ≤ Real.sqrt (∫ ω, (U ω - Un N ω) ^ 2 ∂μ) * BV :=
                mul_le_mul_of_nonneg_left (hBV N) (Real.sqrt_nonneg _)
      · exact integral_mul_le_sqrt_mul_sqrt hU (hV.sub (hVn N))
    have hrhs : Tendsto (fun N : ℕ ↦
        Real.sqrt (∫ ω, (U ω - Un N ω) ^ 2 ∂μ) * BV +
          Real.sqrt (∫ ω, (U ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (V ω - Vn N ω) ^ 2 ∂μ))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ Real.sqrt (∫ ω, (U ω - Un N ω) ^ 2 ∂μ) * BV)
          atTop (nhds 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp hUtend).mul_const BV
      have h2 : Tendsto (fun N : ℕ ↦
          Real.sqrt (∫ ω, (U ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (V ω - Vn N ω) ^ 2 ∂μ))
          atTop (nhds 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp hVtend).const_mul _
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ abs_nonneg _) hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hdiff_tend

private noncomputable def causalPartialSum {Ω : Type*} (ψ : ℕ → ℝ) (Z : ℤ → Ω → ℝ)
    (u : ℤ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range N, ψ j * Z (u - (j : ℤ)) ω

omit [IsProbabilityMeasure μ] in
private lemma memLp_causalPartialSum {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (ψ : ℕ → ℝ) (u : ℤ) (N : ℕ) :
    MemLp (causalPartialSum ψ Z u N) 2 μ := by
  have h := memLp_finsetSum' (Finset.range N)
    (fun (j : ℕ) _ ↦ (hZ.memLp (u - (j : ℤ))).const_mul (ψ j))
  convert h using 1
  ext ω
  simp [causalPartialSum]

omit [IsProbabilityMeasure μ] in
private lemma integral_finsetSum_causal {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    have hint_s : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
      convert integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_causalPartialSum_eq_zero {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (ψ : ℕ → ℝ) (u : ℤ) (N : ℕ) :
    ∫ ω, causalPartialSum ψ Z u N ω ∂μ = 0 := by
  simp only [causalPartialSum]
  rw [integral_finsetSum_causal (Finset.range N) fun (j : ℕ) _ ↦
    ((hZ.memLp (u - (j : ℤ))).const_mul (ψ j)).integrable one_le_two]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, hZ.integral_eq_zero, mul_zero]

private lemma tendsto_integral_sq_sub_causalPartialSum {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (u : ℤ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (causalLinearProcess ψ Z u ω - causalPartialSum ψ Z u N ω) ^ 2 ∂μ)
      atTop (nhds 0) := by
  have hc2 : Summable (fun j : ℕ ↦ (ψ j) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      (hψ.mul_left (∑' i : ℕ, |ψ i|))
    calc
      (ψ j) ^ 2 = |ψ j| * |ψ j| := by rw [← sq_abs, sq]
      _ ≤ (∑' i : ℕ, |ψ i|) * |ψ j| :=
            mul_le_mul_of_nonneg_right (hψ.le_tsum j fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
  have hsq_le : ∀ N : ℕ,
      ∫ ω, (causalLinearProcess ψ Z u ω - causalPartialSum ψ Z u N ω) ^ 2 ∂μ ≤
        σSq * ((∑' j : ℕ, (ψ j) ^ 2) - ∑ j ∈ Finset.range N, (ψ j) ^ 2) := by
    intro N
    let rem : ℕ → ℝ := fun k ↦ ψ (k + N)
    have hrem_abs : Summable (fun k : ℕ ↦ |rem k|) := (summable_nat_add_iff N).mpr hψ
    have hae_rem : (causalLinearProcess ψ Z u - causalPartialSum ψ Z u N) =ᵐ[μ]
        causalLinearProcess rem Z (u - (N : ℤ)) := by
      filter_upwards [hZ.ae_summable_mul_lag hψ u] with ω hω
      have hts := hω.sum_add_tsum_nat_add N
      have htail_sum :
          (∑' k : ℕ, ψ (k + N) * Z (u - ((k + N : ℕ) : ℤ)) ω) =
            ∑' k : ℕ, rem k * Z (u - (N : ℤ) - (k : ℤ)) ω :=
        tsum_congr fun k ↦ by dsimp [rem]; congr 2; ring
      simp only [Pi.sub_apply, causalLinearProcess_apply, causalPartialSum]
      linarith
    have hsq_eq :
        ∫ ω, (causalLinearProcess ψ Z u ω - causalPartialSum ψ Z u N ω) ^ 2 ∂μ =
          ∫ ω, (causalLinearProcess rem Z (u - (N : ℤ)) ω) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae_rem] with ω hω
      dsimp only [Pi.sub_apply] at hω
      rw [hω]
    have htail_eq :
        (∑' j : ℕ, (rem j) ^ 2) = (∑' j : ℕ, (ψ j) ^ 2) - ∑ j ∈ Finset.range N, (ψ j) ^ 2 := by
      have hsplit := hc2.sum_add_tsum_nat_add N
      dsimp only [rem]
      linarith
    rw [hsq_eq, hZ.integral_causalLinearProcess_sq_eq hrem_abs, htail_eq]
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      σSq * ((∑' j : ℕ, (ψ j) ^ 2) - ∑ j ∈ Finset.range N, (ψ j) ^ 2)) atTop (nhds 0) := by
    have h0 : σSq * ((∑' j : ℕ, (ψ j) ^ 2) - ∑' j : ℕ, (ψ j) ^ 2) = 0 := by ring
    rw [← h0]
    exact ((tendsto_const_nhds (x := ∑' j : ℕ, (ψ j) ^ 2)).sub
      hc2.hasSum.tendsto_sum_nat).const_mul σSq
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsq_le

private lemma covariance_finsetSum_left_causal {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (hg : MemLp g 2 μ) :
    cov[∑ i ∈ s, f i, g; μ] = ∑ i ∈ s, cov[f i, g; μ] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      covariance_add_left (hf a (Finset.mem_insert_self a s))
        (memLp_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hg,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma covariance_finsetSum_right_causal {ι : Type*} (s : Finset ι)
    {f : Ω → ℝ} {g : ι → Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ) :
    cov[f, ∑ i ∈ s, g i; μ] = ∑ i ∈ s, cov[f, g i; μ] := by
  rw [covariance_comm, covariance_finsetSum_left_causal s hg hf]
  exact Finset.sum_congr rfl fun i _ ↦ covariance_comm (g i) f

private lemma IsWhiteNoise.cov_causalLinearProcess_pair_eq {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (t s : ℤ) :
    cov[causalLinearProcess ψ Z t, causalLinearProcess ψ Z s; μ] =
      σSq * ∑' k : ℕ, ψ k * ψ (k + (t - s).natAbs) := by
  have hcov_lim : Tendsto (fun N : ℕ ↦ cov[causalPartialSum ψ Z t N, causalPartialSum ψ Z s N; μ])
      atTop (nhds cov[causalLinearProcess ψ Z t, causalLinearProcess ψ Z s; μ]) :=
    tendsto_cov_of_tendsto_integral_sq_sub (hZ.memLp_causalLinearProcess hψ t)
      (hZ.memLp_causalLinearProcess hψ s) (memLp_causalPartialSum hZ ψ t)
      (memLp_causalPartialSum hZ ψ s) (hZ.integral_causalLinearProcess_eq_zero hψ t)
      (hZ.integral_causalLinearProcess_eq_zero hψ s) (integral_causalPartialSum_eq_zero hZ ψ t)
      (integral_causalPartialSum_eq_zero hZ ψ s) (tendsto_integral_sq_sub_causalPartialSum hZ hψ t)
      (tendsto_integral_sq_sub_causalPartialSum hZ hψ s)
  let m : ℕ := (t - s).natAbs
  have hcov_Sn : ∀ N : ℕ, m ≤ N →
      cov[causalPartialSum ψ Z t N, causalPartialSum ψ Z s N; μ] =
        σSq * ∑ k ∈ Finset.range (N - m), ψ k * ψ (k + m) := by
    intro N hN
    have hsumL : causalPartialSum ψ Z t N =
        ∑ j ∈ Finset.range N, fun ω ↦ ψ j * Z (t - (j : ℤ)) ω := by
      ext ω; simp [causalPartialSum]
    have hsumR : causalPartialSum ψ Z s N =
        ∑ k ∈ Finset.range N, fun ω ↦ ψ k * Z (s - (k : ℤ)) ω := by
      ext ω; simp [causalPartialSum]
    rw [hsumL, hsumR, covariance_finsetSum_left_causal (Finset.range N)
      (fun (j : ℕ) _ ↦ (hZ.memLp (t - (j : ℤ))).const_mul (ψ j))
      (memLp_finsetSum' (Finset.range N) fun (k : ℕ) _ ↦
        (hZ.memLp (s - (k : ℤ))).const_mul (ψ k))]
    have hinner_cov :
        (∑ j ∈ Finset.range N,
          cov[fun ω ↦ ψ j * Z (t - (j : ℤ)) ω,
            ∑ k ∈ Finset.range N, fun ω ↦ ψ k * Z (s - (k : ℤ)) ω; μ]) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          if t - (j : ℤ) = s - (k : ℤ) then σSq * (ψ j * ψ k) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_finsetSum_right_causal (Finset.range N)
        ((hZ.memLp (t - (j : ℤ))).const_mul (ψ j))
        (fun (k : ℕ) _ ↦ (hZ.memLp (s - (k : ℤ))).const_mul (ψ k))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]
      split_ifs with heq
      · rw [heq, covariance_self (hZ.memLp _).aemeasurable, hZ.variance_eq]; ring
      · rw [hZ.cov_eq_zero heq]; ring
    rw [hinner_cov]
    rcases le_or_gt 0 (t - s) with hts | hts
    · have hm_eq : (m : ℤ) = t - s := Int.natAbs_of_nonneg hts
      have hrow : ∀ k ∈ Finset.range N,
          (∑ j ∈ Finset.range N, if t - (j : ℤ) = s - (k : ℤ) then σSq * (ψ j * ψ k) else 0) =
            if k < N - m then σSq * (ψ k * ψ (k + m)) else 0 := by
        intro k _
        split_ifs with hk
        · rw [Finset.sum_eq_single (k + m)]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by push_cast; omega) h)]; ring
          · intro j _ hj_ne
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hj_ne)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjN := Finset.mem_range.mp hj
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      rw [Finset.sum_comm, Finset.sum_congr rfl hrow, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · have hm_eq : (m : ℤ) = s - t := by
        have := Int.ofNat_natAbs_of_nonpos hts.le; omega
      have hrow : ∀ j ∈ Finset.range N,
          (∑ k ∈ Finset.range N, if t - (j : ℤ) = s - (k : ℤ) then σSq * (ψ j * ψ k) else 0) =
            if j < N - m then σSq * (ψ j * ψ (j + m)) else 0 := by
        intro j _
        split_ifs with hj
        · rw [Finset.sum_eq_single (j + m)]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by push_cast; omega) h)]
          · intro k _ hk_ne
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hk_ne)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkN := Finset.mem_range.mp hk
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hsum_m : Summable (fun k : ℕ ↦ ψ k * ψ (k + m)) :=
    (summable_abs_mul_shift ψ hψ m).of_abs
  have hrhs_lim : Tendsto (fun N : ℕ ↦ σSq * ∑ k ∈ Finset.range (N - m), ψ k * ψ (k + m))
      atTop (nhds (σSq * ∑' k : ℕ, ψ k * ψ (k + m))) := by
    have hsub_tend : Tendsto (fun N : ℕ ↦ N - m) atTop atTop :=
      Filter.tendsto_sub_atTop_nat m
    exact (hsum_m.hasSum.tendsto_sum_nat.comp hsub_tend).const_mul σSq
  have hcov_lim' : Tendsto (fun N : ℕ ↦ σSq * ∑ k ∈ Finset.range (N - m), ψ k * ψ (k + m))
      atTop (nhds cov[causalLinearProcess ψ Z t, causalLinearProcess ψ Z s; μ]) := by
    refine hcov_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with N hN
    exact hcov_Sn N hN
  exact tendsto_nhds_unique hcov_lim' hrhs_lim

/-- Any causal linear process `causalLinearProcess ψ Z` driven by weak white noise `Z` with
absolutely summable filter `ψ` is weakly stationary on a probability space. -/
theorem IsWhiteNoise.isWeaklyStationary_causalLinearProcess {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) :
    IsWeaklyStationary (causalLinearProcess ψ Z) μ := by
  refine ⟨hZ.memLp_causalLinearProcess hψ, fun t ↦ ?_, fun t s ↦ ?_⟩
  · rw [hZ.integral_causalLinearProcess_eq_zero hψ t, hZ.integral_causalLinearProcess_eq_zero hψ 0]
  · rw [hZ.cov_causalLinearProcess_pair_eq hψ t s, hZ.cov_causalLinearProcess_pair_eq hψ (t - s) 0,
      sub_zero]

/-- Exact lag-$h$ autocovariance formula
$\gamma_X(h) = \sigma^2 \sum_{k=0}^\infty \psi_k \psi_{k + |h|}$ for a causal linear process
$X_t = \sum_{k=0}^\infty \psi_k Z_{t-k}$ driven by weak white noise $Z$. -/
theorem IsWhiteNoise.autocovariance_causalLinearProcess_eq {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|)) (h : ℤ) :
    autocovariance (causalLinearProcess ψ Z) μ h =
      σSq * ∑' k : ℕ, ψ k * ψ (k + h.natAbs) := by
  rw [autocovariance_apply, hZ.cov_causalLinearProcess_pair_eq hψ h 0, sub_zero]

/-- Future innovation orthogonality: for $s < t$, $Z_t$ is uncorrelated with the causal linear
process $(\psi(q^{-1}) Z)_s$. -/
theorem IsWhiteNoise.cov_causalLinearProcess_eq_zero_of_lt {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    {s t : ℤ} (hst : s < t) :
    cov[Z t, causalLinearProcess ψ Z s; μ] = 0 := by
  have hcov_lim : Tendsto (fun N : ℕ ↦ cov[Z t, causalPartialSum ψ Z s N; μ]) atTop
      (nhds cov[Z t, causalLinearProcess ψ Z s; μ]) :=
    tendsto_cov_of_tendsto_integral_sq_sub (hZ.memLp t)
      (hZ.memLp_causalLinearProcess hψ s) (fun _ ↦ hZ.memLp t) (memLp_causalPartialSum hZ ψ s)
      (hZ.integral_eq_zero t) (hZ.integral_causalLinearProcess_eq_zero hψ s)
      (fun _ ↦ hZ.integral_eq_zero t) (integral_causalPartialSum_eq_zero hZ ψ s)
      (by simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero, tendsto_const_nhds])
      (tendsto_integral_sq_sub_causalPartialSum hZ hψ s)
  have hcov_zero : ∀ N : ℕ, cov[Z t, causalPartialSum ψ Z s N; μ] = 0 := by
    intro N
    have hsumR : causalPartialSum ψ Z s N =
        ∑ j ∈ Finset.range N, fun ω ↦ ψ j * Z (s - (j : ℤ)) ω := by
      ext ω; simp [causalPartialSum]
    rw [hsumR, covariance_finsetSum_right_causal (Finset.range N) (hZ.memLp t)
      (fun (j : ℕ) _ ↦ (hZ.memLp (s - (j : ℤ))).const_mul (ψ j))]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [covariance_const_mul_right, hZ.cov_eq_zero (by omega), mul_zero]
  simp_rw [hcov_zero] at hcov_lim
  exact tendsto_nhds_unique hcov_lim tendsto_const_nhds

/-- Almost-sure causal $\mathrm{AR}(p)$ recursion
$\varepsilon_t = \sum_{j=1}^p \phi_j \varepsilon_{t-j} + Z_t$ for
$\varepsilon = \psi(q^{-1}) Z$ with $\psi = \Phi(X)^{-1}$. -/
theorem IsCausalARPoly.ar_recursion_ae {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (t : ℤ) :
    ∀ᵐ ω ∂μ,
      causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z t ω =
        (∑ j : Fin p,
            ϕ j * causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
              (t - ((j.val + 1 : ℕ) : ℤ)) ω) + Z t ω := by
  have hsum : ∀ k ∈ (arCharPoly ϕ).support, ∀ᵐ ω ∂μ,
      Summable (fun j : ℕ ↦
        armaTransferCoeff (arCharPoly ϕ) 1 j * Z (t - (k : ℤ) - (j : ℤ)) ω) := fun k _ ↦
    hZ.ae_summable_mul_lag (hϕ.summable_abs_armaTransferCoeff 1) (t - (k : ℤ))
  filter_upwards [polyLagFilter_causalLinearProcess_armaTransferCoeff_ae hϕ.1 hsum] with ω hω
  rw [polyLagFilter_arCharPoly, polyLagFilter_one] at hω
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hω
  linarith

/-- Yule–Walker equations $\gamma_\varepsilon(h) = \sum_{j=1}^p \phi_j \gamma_\varepsilon(h - j)$
for lags $h = 1, \dots, p$ of a causal $\mathrm{AR}(p)$ process. -/
theorem IsCausalARPoly.yuleWalker_autocovariance {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {h : ℕ} (hh1 : 1 ≤ h) (_hhp : h ≤ p) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    autocovariance ε μ (h : ℤ) =
      ∑ j : Fin p, ϕ j * autocovariance ε μ ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ)) := by
  intro ε
  have hψ : Summable (fun k : ℕ ↦ |armaTransferCoeff (arCharPoly ϕ) 1 k|) :=
    hϕ.summable_abs_armaTransferCoeff 1
  have hε : IsWeaklyStationary ε μ := hZ.isWeaklyStationary_causalLinearProcess hψ
  have hrec : ε (h : ℤ) =ᵐ[μ]
      (∑ j : Fin p, fun ω ↦ ϕ j * ε ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ)) ω) + Z (h : ℤ) := by
    filter_upwards [hϕ.ar_recursion_ae hZ (h : ℤ)] with ω hω
    simpa [ε] using hω
  have hsum_mem :
      MemLp (∑ j : Fin p, fun ω ↦ ϕ j * ε ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ)) ω) 2 μ :=
    memLp_finsetSum' Finset.univ fun j _ ↦
      (hε.memLp ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ))).const_mul (ϕ j)
  rw [autocovariance_apply, TauCeti.covariance_congr_ae hrec EventuallyEq.rfl,
    covariance_add_left hsum_mem (hZ.memLp (h : ℤ)) (hε.memLp 0),
    covariance_finsetSum_left_causal Finset.univ (fun j _ ↦
      (hε.memLp ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ))).const_mul (ϕ j)) (hε.memLp 0),
    hZ.cov_causalLinearProcess_eq_zero_of_lt hψ (by omega : (0 : ℤ) < (h : ℤ)), add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, hε.cov_eq_autocovariance ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ)) 0,
    sub_zero]

/-- Almost-sure $\mathrm{ARMA}(p, 1)$ recursion
$d_t = \sum_{j=1}^p \phi_j d_{t-j} + Z_t - Z_{t-1}$ for the first difference
$d_t = \varepsilon_t - \varepsilon_{t-1}$ of a causal $\mathrm{AR}(p)$ process. -/
theorem IsCausalARPoly.sub_lag_one_recursion_ae {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (t : ℤ) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    let d : ℤ → Ω → ℝ := fun u ω ↦ ε u ω - ε (u - 1) ω
    ∀ᵐ ω ∂μ,
      d t ω =
        (∑ j : Fin p, ϕ j * d (t - ((j.val + 1 : ℕ) : ℤ)) ω) + (Z t ω - Z (t - 1) ω) := by
  intro ε d
  filter_upwards [hϕ.ar_recursion_ae hZ t, hϕ.ar_recursion_ae hZ (t - 1)] with ω h1 h2
  dsimp only [d, ε]; rw [h1, h2]
  have hsub_sum :
      (∑ j : Fin p, ϕ j * causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
        (t - ((j.val + 1 : ℕ) : ℤ)) ω) -
      (∑ j : Fin p, ϕ j * causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
        (t - 1 - ((j.val + 1 : ℕ) : ℤ)) ω) =
      ∑ j : Fin p, ϕ j *
        (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
          (t - ((j.val + 1 : ℕ) : ℤ)) ω -
        causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
          (t - ((j.val + 1 : ℕ) : ℤ) - 1) ω) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : t - 1 - ((j.val + 1 : ℕ) : ℤ) = t - ((j.val + 1 : ℕ) : ℤ) - 1 := by ring
    rw [hidx]; ring
  linarith

private lemma isWeaklyStationary_sub_lag_one {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) :
    IsWeaklyStationary (fun u ω ↦ ε u ω - ε (u - 1) ω) μ := by
  rw [isWeaklyStationary_iff]
  refine ⟨fun t ↦ (hε.memLp t).sub (hε.memLp (t - 1)), fun t ↦ ?_, fun t s ↦ ?_⟩
  · have hz : ∀ u : ℤ, ∫ ω, (ε u ω - ε (u - 1) ω) ∂μ = 0 := fun u ↦ by
      rw [integral_sub ((hε.memLp u).integrable one_le_two)
        ((hε.memLp (u - 1)).integrable one_le_two), hε.integral_eq u, hε.integral_eq (u - 1),
        sub_self]
    rw [hz t, hz 0]
  · have hcov_d : ∀ u v : ℤ,
        cov[fun ω ↦ ε u ω - ε (u - 1) ω, fun ω ↦ ε v ω - ε (v - 1) ω; μ] =
          2 * autocovariance ε μ (u - v) - autocovariance ε μ (u - v + 1) -
            autocovariance ε μ (u - v - 1) := fun u v ↦ by
      have heq1 : (fun ω ↦ ε u ω - ε (u - 1) ω) = ε u - ε (u - 1) := rfl
      have heq2 : (fun ω ↦ ε v ω - ε (v - 1) ω) = ε v - ε (v - 1) := rfl
      rw [heq1, heq2,
        covariance_sub_left (hε.memLp u) (hε.memLp (u - 1))
          ((hε.memLp v).sub (hε.memLp (v - 1))),
        covariance_sub_right (hε.memLp u) (hε.memLp v) (hε.memLp (v - 1)),
        covariance_sub_right (hε.memLp (u - 1)) (hε.memLp v) (hε.memLp (v - 1)),
        hε.cov_eq_autocovariance u v, hε.cov_eq_autocovariance u (v - 1),
        hε.cov_eq_autocovariance (u - 1) v, hε.cov_eq_autocovariance (u - 1) (v - 1),
        show u - (v - 1) = u - v + 1 by omega, show u - 1 - v = u - v - 1 by omega,
        show u - 1 - (v - 1) = u - v by omega]
      ring
    rw [hcov_d t s, hcov_d (t - s) 0, sub_zero]

/-- Differenced Yule–Walker equations $\gamma_d(h) = \sum_{j=1}^p \phi_j \gamma_d(h - j)$ for
lags $h = 2, \dots, p$ of $d_t = \varepsilon_t - \varepsilon_{t-1}$. -/
theorem IsCausalARPoly.yuleWalker_sub_lag_one {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {h : ℕ} (hh2 : 2 ≤ h) (_hhp : h ≤ p) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    let d : ℤ → Ω → ℝ := fun u ω ↦ ε u ω - ε (u - 1) ω
    autocovariance d μ (h : ℤ) =
      ∑ j : Fin p, ϕ j * autocovariance d μ ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ)) := by
  intro ε d
  have hψ : Summable (fun k : ℕ ↦ |armaTransferCoeff (arCharPoly ϕ) 1 k|) :=
    hϕ.summable_abs_armaTransferCoeff 1
  have hε : IsWeaklyStationary ε μ := hZ.isWeaklyStationary_causalLinearProcess hψ
  have hd_eq : ∀ u : ℤ, d u = ε u - ε (u - 1) := fun _ ↦ rfl
  have hd : IsWeaklyStationary d μ := isWeaklyStationary_sub_lag_one hε
  have hrec : d (h : ℤ) =ᵐ[μ]
      (∑ j : Fin p, fun ω ↦ ϕ j * d ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ)) ω) +
        (Z (h : ℤ) - Z ((h : ℤ) - 1)) := by
    filter_upwards [hϕ.sub_lag_one_recursion_ae hZ (h : ℤ)] with ω hω
    simpa [d, ε] using hω
  have hsum_mem :
      MemLp (∑ j : Fin p, fun ω ↦ ϕ j * d ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ)) ω) 2 μ :=
    memLp_finsetSum' Finset.univ fun j _ ↦
      (hd.memLp ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ))).const_mul (ϕ j)
  have horth_Z : ∀ u : ℤ, 1 ≤ u → cov[Z u, d 0; μ] = 0 := fun u hu ↦ by
    rw [hd_eq 0, covariance_sub_right (hZ.memLp u) (hε.memLp 0) (hε.memLp (0 - 1)),
      hZ.cov_causalLinearProcess_eq_zero_of_lt hψ (by omega : (0 : ℤ) < u),
      hZ.cov_causalLinearProcess_eq_zero_of_lt hψ (by omega : (0 : ℤ) - 1 < u), sub_self]
  rw [autocovariance_apply, TauCeti.covariance_congr_ae hrec EventuallyEq.rfl,
    covariance_add_left hsum_mem ((hZ.memLp (h : ℤ)).sub (hZ.memLp ((h : ℤ) - 1))) (hd.memLp 0),
    covariance_finsetSum_left_causal Finset.univ (fun j _ ↦
      (hd.memLp ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ))).const_mul (ϕ j)) (hd.memLp 0),
    covariance_sub_left (hZ.memLp (h : ℤ)) (hZ.memLp ((h : ℤ) - 1)) (hd.memLp 0),
    horth_Z (h : ℤ) (by omega), horth_Z ((h : ℤ) - 1) (by omega), sub_self, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, hd.cov_eq_autocovariance ((h : ℤ) - ((j.val + 1 : ℕ) : ℤ)) 0,
    sub_zero]

/-- Innovation-variance recovery identity
$\sigma^2 = \sum_{j=1}^p \phi_j \gamma_d(j - 1) - \gamma_d(1)$ for the first difference
$d_t = \varepsilon_t - \varepsilon_{t-1}$ of a causal $\mathrm{AR}(p)$ process. -/
theorem IsCausalARPoly.sigmaSq_eq_sub_lag_one_autocovariance {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    let d : ℤ → Ω → ℝ := fun u ω ↦ ε u ω - ε (u - 1) ω
    σSq = (∑ j : Fin p, ϕ j * autocovariance d μ (j.val : ℤ)) - autocovariance d μ 1 := by
  intro ε d
  have hψ : Summable (fun k : ℕ ↦ |armaTransferCoeff (arCharPoly ϕ) 1 k|) :=
    hϕ.summable_abs_armaTransferCoeff 1
  have hε : IsWeaklyStationary ε μ := hZ.isWeaklyStationary_causalLinearProcess hψ
  have hd_eq : ∀ u : ℤ, d u = ε u - ε (u - 1) := fun _ ↦ rfl
  have hd : IsWeaklyStationary d μ := isWeaklyStationary_sub_lag_one hε
  have hrec : d 1 =ᵐ[μ]
      (∑ j : Fin p, fun ω ↦ ϕ j * d ((1 : ℤ) - ((j.val + 1 : ℕ) : ℤ)) ω) + (Z 1 - Z 0) := by
    filter_upwards [hϕ.sub_lag_one_recursion_ae hZ 1] with ω hω
    simpa [d, ε] using hω
  have hsum_mem :
      MemLp (∑ j : Fin p, fun ω ↦ ϕ j * d ((1 : ℤ) - ((j.val + 1 : ℕ) : ℤ)) ω) 2 μ :=
    memLp_finsetSum' Finset.univ fun j _ ↦
      (hd.memLp ((1 : ℤ) - ((j.val + 1 : ℕ) : ℤ))).const_mul (ϕ j)
  have hZ1_d0 : cov[Z 1, d 0; μ] = 0 := by
    rw [hd_eq 0, covariance_sub_right (hZ.memLp 1) (hε.memLp 0) (hε.memLp (0 - 1)),
      hZ.cov_causalLinearProcess_eq_zero_of_lt hψ (by omega : (0 : ℤ) < 1),
      hZ.cov_causalLinearProcess_eq_zero_of_lt hψ (by omega : (0 : ℤ) - 1 < 1), sub_self]
  have hZ0_e0 : cov[Z 0, ε 0; μ] = σSq := by
    let tail : ℕ → ℝ := fun k ↦ armaTransferCoeff (arCharPoly ϕ) 1 (k + 1)
    have htail : Summable (fun k : ℕ ↦ |tail k|) := by
      dsimp only [tail]
      exact (summable_nat_add_iff 1).mpr hψ
    have hae0 : ε 0 =ᵐ[μ] Z 0 + causalLinearProcess tail Z (-1) := by
      filter_upwards [hZ.ae_summable_mul_lag hψ 0] with ω hω
      dsimp only [ε, causalLinearProcess_apply, tail]
      rw [hω.tsum_eq_zero_add]
      have hψ0 : armaTransferCoeff (arCharPoly ϕ) 1 0 = 1 := by
        rw [armaTransferCoeff_zero (coeff_arCharPoly_zero ϕ) 1]
        simp
      rw [hψ0, Nat.cast_zero, sub_zero, one_mul]
      congr 1
      refine tsum_congr fun k ↦ ?_
      congr 2
      push_cast
      ring
    rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hae0,
      covariance_add_right (hZ.memLp 0) (hZ.memLp 0) (hZ.memLp_causalLinearProcess htail (-1)),
      covariance_self (hZ.memLp 0).aemeasurable, hZ.variance_eq 0,
      hZ.cov_causalLinearProcess_eq_zero_of_lt htail (by omega : (-1 : ℤ) < 0), add_zero]
  have hZ0_d0 : cov[Z 0, d 0; μ] = σSq := by
    rw [hd_eq 0, covariance_sub_right (hZ.memLp 0) (hε.memLp 0) (hε.memLp (0 - 1)), hZ0_e0,
      hZ.cov_causalLinearProcess_eq_zero_of_lt hψ (by omega : (0 : ℤ) - 1 < 0), sub_zero]
  have hg1 : autocovariance d μ 1 =
      (∑ j : Fin p, ϕ j * autocovariance d μ (j.val : ℤ)) - σSq := by
    rw [autocovariance_apply, TauCeti.covariance_congr_ae hrec EventuallyEq.rfl,
      covariance_add_left hsum_mem ((hZ.memLp 1).sub (hZ.memLp 0)) (hd.memLp 0),
      covariance_finsetSum_left_causal Finset.univ (fun j _ ↦
        (hd.memLp ((1 : ℤ) - ((j.val + 1 : ℕ) : ℤ))).const_mul (ϕ j)) (hd.memLp 0),
      covariance_sub_left (hZ.memLp 1) (hZ.memLp 0) (hd.memLp 0), hZ1_d0, hZ0_d0, zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, hd.cov_eq_autocovariance ((1 : ℤ) - ((j.val + 1 : ℕ) : ℤ)) 0,
      sub_zero, show (1 : ℤ) - ((j.val + 1 : ℕ) : ℤ) = -(j.val : ℤ) by omega,
      hd.autocovariance_neg (j.val : ℤ)]
  linarith

end CausalLinearAutocovariance

/-! ### 4. Nontrivial Causal AR(1) and Unit-Root Sharpness Witnesses -/

section CausalARPolyWitnesses

/-- Positive witness on a nontrivial probability space: the $\mathrm{AR}(1)$ characteristic
polynomial with $\phi_0 = 1/2$ is causal, and the driven process on `ℤ → Bool` with
`rademacherCoordProcess` is weakly stationary with strictly positive lag-$0$ autocovariance. -/
theorem exists_nontrivial_causalAR1_poly_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (Z : ℤ → Ω → ℝ)
      (ϕ : Fin 1 → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧ IsWhiteNoise Z 1 μ ∧
        IsCausalARPoly (arCharPoly ϕ) ∧
        IsWeaklyStationary
          (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) μ ∧
        0 < autocovariance
          (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) μ 0 := by
  let ϕ : Fin 1 → ℝ := ![1 / 2]
  have hchar : arCharPoly ϕ = 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
    rw [arCharPoly_def, Fin.sum_univ_one]
    simp [ϕ]
  have hcausal : IsCausalARPoly (arCharPoly ϕ) := by
    rw [hchar]
    exact isCausalARPoly_one_sub_C_mul_X (by norm_num)
  have hZ : IsWhiteNoise rademacherCoordProcess 1
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) :=
    isWhiteNoise_rademacherCoordProcess
  have hψ : Summable (fun k : ℕ ↦ |armaTransferCoeff (arCharPoly ϕ) 1 k|) :=
    hcausal.summable_abs_armaTransferCoeff 1
  have hψ0 : armaTransferCoeff (arCharPoly ϕ) 1 0 = 1 := by
    rw [armaTransferCoeff_zero (coeff_arCharPoly_zero ϕ) 1]
    simp
  have hsq : Summable (fun k : ℕ ↦
      armaTransferCoeff (arCharPoly ϕ) 1 k * armaTransferCoeff (arCharPoly ϕ) 1 (k + 0)) :=
    (summable_abs_mul_shift (armaTransferCoeff (arCharPoly ϕ) 1) hψ 0).of_abs
  refine ⟨ℤ → Bool, inferInstance, Measure.infinitePi (Function.const ℤ fairCoinMeasure),
    rademacherCoordProcess, ϕ, inferInstance, inferInstance, hZ, hcausal,
    hZ.isWeaklyStationary_causalLinearProcess hψ, ?_⟩
  rw [hZ.autocovariance_causalLinearProcess_eq hψ 0, Int.natAbs_zero, one_mul]
  exact lt_of_lt_of_le (by simp [hψ0])
    (hsq.le_tsum 0 fun _ _ ↦ by simpa using mul_self_nonneg _)

/-- Unit-root sharpness witness: the unit-root polynomial $1 - X$ is not a causal autoregressive
polynomial because $z = 1$ lies on the unit circle. -/
theorem not_isCausalARPoly_unitRoot : ¬ IsCausalARPoly ((1 : Polynomial ℝ) - Polynomial.X) := by
  intro h
  have hroot : Polynomial.aeval (1 : ℂ) ((1 : Polynomial ℝ) - Polynomial.X) = 0 := by simp
  have hgt := h.2 1 hroot
  norm_num at hgt

end CausalARPolyWitnesses

end ProbabilityTheory
