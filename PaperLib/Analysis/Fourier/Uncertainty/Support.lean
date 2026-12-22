module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.WeightedPlancherel
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Euclidean Bernstein Criterion, Matolcsi–Szűcs Uncertainty, and Support Uniqueness

On a finite-dimensional real inner product space $E$ equipped with Borel Lebesgue measure, this
module proves:

1. **Multiplicative Euclidean Bernstein Fourier-integrability inequality**:
   for `[Nontrivial E]`, a complex Hilbert space $H$, an orthonormal basis $b$ of $E$, and
   $2N > d = \mathrm{finrank}_{\mathbb{R}} E$, optimizing the ball/tail split at the balancing
   scale yields an explicit constant $C > 0$ bounding $\|\mathcal{F}^{-1}\sigma\|_{L^1(E)}$ by
   $C\,\|\sigma\|_{L^2}^{1 - d/(2N)}$ times
   $\bigl(\sum_i \|\partial_{b_i}^N \sigma\|_{L^2}^2\bigr)^{d/(4N)}$ for all
   $\sigma \in \mathcal{S}(E, H)$.
2. **Matolcsi–Szűcs finite-measure uncertainty and Paley–Wiener support uniqueness**:
   for measurable $A, B \subseteq E$ and $f \in L^1(E, \mathbb{C}) \cap L^2(E, \mathbb{C})$ with
   $\|f\|_{L^2} > 0$ supported almost everywhere in $A$ and $\mathcal{F}f$ supported almost
   everywhere in $B$, $1 \le \mathrm{vol}(A)\,\mathrm{vol}(B)$ in `ℝ≥0∞` (and in `ℝ` under finite
   measure); moreover, any compactly supported $f \in L^1(E, \mathbb{C})$ whose Fourier transform
   vanishes on a non-empty open set vanishes almost everywhere (so for `[Nontrivial E]`, $f$ and
   $\mathcal{F}f$ cannot both have compact support unless $f = 0$ a.e.).

## Main declarations

* `SchwartzMap.exists_integral_norm_fourierInv_le_rpow`,
  `SchwartzMap.exists_norm_fourierInv_toLp_one_le_rpow`: multiplicative Euclidean Bernstein $L^1$
  Fourier-integrability inequality with strictly positive constant $C > 0$.
* `MeasureTheory.one_le_measure_mul_measure_of_ae_support_fourier`,
  `MeasureTheory.one_le_measureReal_mul_measureReal_of_ae_support_fourier`: Matolcsi–Szűcs
  quantitative finite-measure uncertainty in `ℝ≥0∞` and `ℝ`.
* `MeasureTheory.ae_eq_zero_of_hasCompactSupport_of_isOpen_fourier_eq_zero`,
  `MeasureTheory.ae_eq_zero_of_hasCompactSupport_of_hasCompactSupport_fourier`: Paley–Wiener
  open-set and double-compact-support uniqueness theorems on $L^1(E, \mathbb{C})$.
-/

public section

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap RealInnerProductSpace Real LineDeriv ENNReal

namespace SchwartzMap

/-! ### Multiplicative Euclidean Bernstein Fourier-Integrability Inequality -/

section EuclideanBernstein

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- If all $N$-th directional derivatives of $\sigma \in \mathcal{S}(E, H)$ along an orthonormal
basis of a nontrivial space $E$ vanish in $L^2$, then $\sigma = 0$. -/
private theorem eq_zero_of_sum_norm_iterate_lineDerivOp_toLp_sq_eq_zero [Nontrivial E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {N : ℕ} (hN : N ≠ 0) (σ : 𝓢(E, H))
    (hD : ∑ i : ι, ‖((∂_{b i})^[N] σ).toLp 2‖ ^ 2 = 0) : σ = 0 := by
  have hcard_pos : 0 < Fintype.card ι := by
    have hfin := Module.finrank_eq_card_basis b.toBasis
    have hd := Module.finrank_pos (R := ℝ) (M := E)
    omega
  have hw := integral_norm_pow_mul_norm_fourierInv_sq_le σ b hN
  rw [hD, mul_zero] at hw
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2) volume :=
    (𝓕⁻ σ).integrable_norm_pow_mul_norm_sq (μ := volume) (2 * N)
  have hnn : 0 ≤ ∫ x : E, ‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2 :=
    integral_nonneg fun _ ↦ by positivity
  have hint_zero : ∫ x : E, ‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2 = 0 := by
    have h2pi : 0 < (2 * Real.pi) ^ (2 * N) := by positivity
    nlinarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint).mp hint_zero
  have hcont : Continuous (fun x : E ↦ ‖x‖ ^ (2 * N) * ‖𝓕⁻ σ x‖ ^ 2) :=
    (continuous_norm.pow (2 * N)).mul ((𝓕⁻ σ).continuous.norm.pow 2)
  have hpt_eq := congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).mp hae)
  have hu_away (x : E) (hx : x ≠ 0) : 𝓕⁻ σ x = 0 := by
    have hpx := hpt_eq x
    dsimp only [Pi.zero_apply] at hpx
    have hxn : ‖x‖ ^ (2 * N) ≠ 0 := pow_ne_zero (2 * N) (norm_ne_zero_iff.mpr hx)
    have hsq0 : ‖𝓕⁻ σ x‖ ^ 2 = 0 := (mul_eq_zero.mp hpx).resolve_left hxn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hu_zero : 𝓕⁻ σ 0 = 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • v) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop)
      simpa using hinv.smul_const v
    have hcont0 := ((𝓕⁻ σ).continuous.tendsto 0).comp htend
    have hseq0 : (fun n : ℕ ↦ 𝓕⁻ σ (((n : ℝ) + 1)⁻¹ • v)) = fun _ ↦ 0 := by
      ext n
      apply hu_away
      exact smul_ne_zero (inv_ne_zero (by positivity)) hv
    rw [Function.comp_def, hseq0] at hcont0
    exact tendsto_nhds_unique hcont0 tendsto_const_nhds
  have hu_all : 𝓕⁻ σ = 0 := by
    ext x
    by_cases hx : x = 0
    · rw [hx, hu_zero]; rfl
    · rw [hu_away x hx]; rfl
  have hinv : (𝓕 (𝓕⁻ σ : 𝓢(E, H)) : 𝓢(E, H)) = σ := FourierTransform.fourier_fourierInv_eq σ
  rw [← hinv, hu_all, FourierTransform.fourier_zero]

/-- **Multiplicative Euclidean Bernstein Fourier-integrability inequality** (integral form): on a
nontrivial $d$-dimensional real inner product space $E$ with orthonormal basis $b$, for $2N > d$
there exists an explicit strictly positive constant $C > 0$ such that for all $\sigma \in
\mathcal{S}(E, H)$,
$\int_E \|\mathcal{F}^{-1}\sigma(x)\|\,\mathrm{d}x \le C\,\|\sigma\|_{L^2}^{1 - d/(2N)}
\bigl(\sum_i \|\partial_{b_i}^N \sigma\|_{L^2}^2\bigr)^{d/(4N)}$. -/
theorem exists_integral_norm_fourierInv_le_rpow [Nontrivial E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {N : ℕ} (hN : Module.finrank ℝ E < 2 * N) :
    ∃ C > 0, ∀ σ : 𝓢(E, H),
      ∫ x : E, ‖𝓕⁻ σ x‖ ≤
        C * ‖σ.toLp 2‖ ^ (1 - (Module.finrank ℝ E : ℝ) / (2 * N)) *
          (∑ i : ι, ‖((∂_{b i})^[N] σ).toLp 2‖ ^ 2) ^
            ((Module.finrank ℝ E : ℝ) / (4 * N)) := by
  obtain ⟨C₀, hC₀, hadd⟩ := exists_integral_norm_fourierInv_le (H := H) b hN
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  refine ⟨2 * (C₀ + 1), by positivity, fun σ ↦ ?_⟩
  by_cases hσ : σ = 0
  · subst hσ
    rw [FourierTransform.fourierInv_zero]
    simp only [zero_apply, norm_zero, integral_zero]
    positivity
  · set S : ℝ := ‖σ.toLp 2‖
    set Q : ℝ := ∑ i : ι, ‖((∂_{b i})^[N] σ).toLp 2‖ ^ 2
    set D : ℝ := Real.sqrt Q
    have hS_pos : 0 < S := by
      refine norm_pos_iff.mpr fun hLp0 ↦ hσ ?_
      have hsq : ∫ x : E, ‖σ x‖ ^ 2 = 0 := by
        have h1 : ∫ x : E, ‖σ x‖ ^ 2 = ‖σ.toLp 2‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [σ.coeFn_toLp (p := 2) two_ne_zero] with x hx
          rw [hx]
        rw [h1, hLp0, norm_zero, zero_pow two_ne_zero]
      exact σ.integral_norm_sq_eq_zero_iff.mp hsq
    have hQ_pos : 0 < Q := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hQ0 ↦ hσ ?_
      exact eq_zero_of_sum_norm_iterate_lineDerivOp_toLp_sq_eq_zero b hN0 σ hQ0.symm
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hQ_pos
    set R : ℝ := (D / S) ^ ((N : ℝ)⁻¹)
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hD_pos hS_pos) _
    have hmain := hadd σ R hR_pos
    have hC_mono : C₀ ≤ C₀ + 1 := le_add_of_nonneg_right zero_le_one
    have hterm1 : R ^ (d / 2) * S = S ^ (1 - d / (2 * N)) * Q ^ (d / (4 * N)) := by
      have hDS : 0 < D / S := div_pos hD_pos hS_pos
      have hRp : R ^ (d / 2) = D ^ (d / (2 * N)) * S ^ (-(d / (2 * N))) := by
        rw [← Real.rpow_mul hDS.le, show (N : ℝ)⁻¹ * (d / 2) = d / (2 * N) by field_simp,
          Real.div_rpow hD_pos.le hS_pos.le, div_eq_mul_inv, Real.rpow_neg hS_pos.le]
      have hDQ : D ^ (d / (2 * N)) = Q ^ (d / (4 * N)) := by
        dsimp only [D]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le]
        congr 1; ring
      have hSp : S ^ (-(d / (2 * N))) * S = S ^ (1 - d / (2 * N)) := by
        rw [← Real.rpow_add_one hS_pos.ne']
        congr 1; ring
      rw [hRp, hDQ, mul_assoc, hSp, mul_comm]
    have hterm2 : R ^ (d / 2 - N) * D = S ^ (1 - d / (2 * N)) * Q ^ (d / (4 * N)) := by
      have hRN : R ^ (d / 2 - N) * D = R ^ (d / 2) * (R ^ (-(N : ℝ)) * D) := by
        rw [sub_eq_add_neg, Real.rpow_add hR_pos, mul_assoc]
      have hRinv : R ^ (-(N : ℝ)) * D = S := by
        have hDS : 0 < D / S := div_pos hD_pos hS_pos
        rw [← Real.rpow_mul hDS.le, mul_neg, inv_mul_cancel₀ hN_pos.ne',
          Real.rpow_neg_one, inv_div, div_mul_cancel₀ _ hD_pos.ne']
      rw [hRN, hRinv, hterm1]
    calc ∫ x : E, ‖𝓕⁻ σ x‖
        ≤ C₀ * (R ^ (d / 2) * S + R ^ (d / 2 - N) * D) := hmain
      _ ≤ (C₀ + 1) * (R ^ (d / 2) * S + R ^ (d / 2 - N) * D) := by gcongr
      _ = 2 * (C₀ + 1) * S ^ (1 - d / (2 * N)) * Q ^ (d / (4 * N)) := by
          rw [hterm1, hterm2]; ring

/-- **Multiplicative Euclidean Bernstein Fourier-integrability inequality** (`Lp` norm form): for
`[Nontrivial E]` and $2N > \mathrm{finrank}_{\mathbb{R}} E$, there exists $C > 0$ such that
$\|(\mathcal{F}^{-1}\sigma).\mathrm{toLp}\;1\| \le C\,\|\sigma\|_{L^2}^{1 - d/(2N)}
\bigl(\sum_i \|\partial_{b_i}^N \sigma\|_{L^2}^2\bigr)^{d/(4N)}$. -/
theorem exists_norm_fourierInv_toLp_one_le_rpow [Nontrivial E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {N : ℕ} (hN : Module.finrank ℝ E < 2 * N) :
    ∃ C > 0, ∀ σ : 𝓢(E, H),
      ‖(𝓕⁻ σ).toLp 1‖ ≤
        C * ‖σ.toLp 2‖ ^ (1 - (Module.finrank ℝ E : ℝ) / (2 * N)) *
          (∑ i : ι, ‖((∂_{b i})^[N] σ).toLp 2‖ ^ 2) ^
            ((Module.finrank ℝ E : ℝ) / (4 * N)) := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_norm_fourierInv_le_rpow (H := H) b hN
  refine ⟨C, hC, fun σ ↦ ?_⟩
  have hnorm_eq : ‖(𝓕⁻ σ).toLp 1‖ = ∫ x : E, ‖𝓕⁻ σ x‖ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕⁻ σ).coeFn_toLp (p := 1) one_ne_zero] with x hx
    rw [hx]
  rw [hnorm_eq]
  exact hbound σ

end EuclideanBernstein

end SchwartzMap

namespace MeasureTheory

/-! ### Matolcsi–Szűcs Finite-Measure Uncertainty and Paley–Wiener Support Uniqueness -/

section SupportUncertaintyAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Matolcsi–Szűcs quantitative finite-measure uncertainty inequality** (`ℝ≥0∞` form): if
$A, B \subseteq E$ are measurable sets and $f \in L^1(E, \mathbb{C}) \cap L^2(E, \mathbb{C})$ with
$\|f\|_{L^2} > 0$ vanishes almost everywhere outside $A$ while $\mathcal{F}f$ vanishes almost
everywhere outside $B$, then $1 \le \mathrm{vol}(A)\,\mathrm{vol}(B)$. -/
theorem one_le_measure_mul_measure_of_ae_support_fourier {A B : Set E}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B) {f : E → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) (hf_pos : 0 < eLpNorm f 2 volume)
    (hA : ∀ᵐ x ∂volume, x ∉ A → f x = 0) (hB : ∀ᵐ ξ ∂volume, ξ ∉ B → 𝓕 f ξ = 0) :
    1 ≤ volume A * volume B := by
  have hf_lt : eLpNorm f 2 volume < ∞ := hf₂.eLpNorm_lt_top
  have hFf_eq : eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := hf₁.eLpNorm_fourier_two_eq hf₂
  have hFf₂ : MemLp (𝓕 f) 2 volume := hf₁.memLp_fourier_two hf₂
  have hL1_le : eLpNorm f 1 volume ≤ volume A ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf₁.aestronglyMeasurable]
    have hsupp : ∫⁻ x, ‖f x‖ₑ = ∫⁻ x, A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x * ‖f x‖ₑ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hA] with x hx
      by_cases hxA : x ∈ A
      · simp [hxA]
      · simp [hxA, hx hxA]
    rw [hsupp]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := A.indicator fun _ : E ↦ (1 : ℝ≥0∞)) (g := fun x : E ↦ ‖f x‖ₑ)
      ((measurable_const : Measurable fun _ : E ↦ (1 : ℝ≥0∞)).indicator hA_meas).aemeasurable
      hf₁.aestronglyMeasurable.eNorm
    refine hcs.trans ?_
    gcongr
    · have hind : (fun x : E ↦ A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x ^ (2 : ℝ)) =
          A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) := by
        ext x; by_cases hxA : x ∈ A <;> simp [hxA]
      rw [hind, lintegral_indicator hA_meas, setLIntegral_const, one_mul]
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hf₂.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
  have hL2_le : eLpNorm f 2 volume ^ 2 ≤ volume B * eLpNorm (𝓕 f) ∞ volume ^ 2 := by
    rw [← hFf_eq]
    have hsq_eq : eLpNorm (𝓕 f) 2 volume ^ 2 = ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hFf₂.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num
    rw [hsq_eq]
    have hae_top : ∀ᵐ ξ ∂volume, ‖𝓕 f ξ‖ₑ ≤ eLpNorm (𝓕 f) ∞ volume := by
      rw [eLpNorm_exponent_top hFf₂.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    have hsupp_B : ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ ξ, B.indicator (fun _ : E ↦ eLpNorm (𝓕 f) ∞ volume ^ 2) ξ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hB, hae_top] with ξ hξ htop
      by_cases hξB : ξ ∈ B
      · rw [Set.indicator_of_mem hξB, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
        exact ENNReal.rpow_le_rpow htop zero_le_two
      · rw [Set.indicator_of_notMem hξB, hξ hξB]
        simp
    rw [lintegral_indicator hB_meas, setLIntegral_const, mul_comm] at hsupp_B
    exact hsupp_B
  have htop_le : eLpNorm (𝓕 f) ∞ volume ≤ eLpNorm f 1 volume := TauCeti.eLpNorm_fourier_top_le f
  have hcomb : 1 * eLpNorm f 2 volume ^ 2 ≤
      (volume A * volume B) * eLpNorm f 2 volume ^ 2 := by
    calc 1 * eLpNorm f 2 volume ^ 2
        = eLpNorm f 2 volume ^ 2 := one_mul _
      _ ≤ volume B * eLpNorm (𝓕 f) ∞ volume ^ 2 := hL2_le
      _ ≤ volume B * eLpNorm f 1 volume ^ 2 := by gcongr
      _ ≤ volume B * (volume A ^ (1 / (2 : ℝ)) * eLpNorm f 2 volume) ^ 2 := by gcongr
      _ = volume B * ((volume A ^ (1 / (2 : ℝ))) ^ (2 : ℝ) * eLpNorm f 2 volume ^ 2) := by
          rw [mul_pow, ← ENNReal.rpow_natCast (volume A ^ _), Nat.cast_ofNat]
      _ = (volume A * volume B) * eLpNorm f 2 volume ^ 2 := by
          rw [← ENNReal.rpow_mul]; norm_num; ring
  have hsq_ne_zero : eLpNorm f 2 volume ^ 2 ≠ 0 := pow_ne_zero 2 hf_pos.ne'
  have hsq_ne_top : eLpNorm f 2 volume ^ 2 ≠ ∞ := ENNReal.pow_ne_top hf_lt.ne
  exact (ENNReal.mul_le_mul_iff_left hsq_ne_zero hsq_ne_top).mp hcomb

/-- Real-valued Matolcsi–Szűcs finite-measure uncertainty corollary under explicit finite-measure
guards $\mathrm{vol}(A) \neq \infty$ and $\mathrm{vol}(B) \neq \infty$:
$1 \le \mathrm{vol}_{\mathbb{R}}(A)\,\mathrm{vol}_{\mathbb{R}}(B)$. -/
theorem one_le_measureReal_mul_measureReal_of_ae_support_fourier {A B : Set E}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B) (hA_fin : volume A ≠ ∞)
    (hB_fin : volume B ≠ ∞) {f : E → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_pos : 0 < eLpNorm f 2 volume) (hA : ∀ᵐ x ∂volume, x ∉ A → f x = 0)
    (hB : ∀ᵐ ξ ∂volume, ξ ∉ B → 𝓕 f ξ = 0) :
    1 ≤ volume.real A * volume.real B := by
  have henn := one_le_measure_mul_measure_of_ae_support_fourier hA_meas hB_meas hf₁ hf₂ hf_pos
    hA hB
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hA_fin hB_fin) henn
  simpa only [ENNReal.toReal_one, ENNReal.toReal_mul, measureReal_def] using htr

/-- $L^1$ Fourier uniqueness on $E$: an integrable complex-valued function whose Fourier transform
vanishes identically is zero almost everywhere. -/
private theorem ae_eq_zero_of_integrable_of_fourier_eq_zero_complex {f : E → ℂ}
    (hf : Integrable f volume) (h0 : ∀ ξ : E, 𝓕 f ξ = 0) : f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
    fun φ₀ hφ_smooth hφ_cpt ↦ ?_
  let φ : 𝓢(E, ℂ) := (hφ_cpt.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ_smooth)
  let ψ : 𝓢(E, ℂ) := 𝓕⁻ φ
  have hψ_fourier (x : E) : 𝓕 (ψ : E → ℂ) x = (φ₀ x : ℂ) := by
    have h1 : 𝓕 (𝓕⁻ (φ : E → ℂ)) = (φ : E → ℂ) :=
      φ.continuous.fourier_fourierInv_eq (φ.integrable (μ := volume))
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable (μ := volume))
    rw [SchwartzMap.fourierInv_coe φ, congrFun h1 x]
    rfl
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hf
  have hL (x : E) :
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ E) (ψ : E → ℂ) x = 𝓕 (ψ : E → ℂ) x := rfl
  have hR (ξ : E) :
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ E).flip f ξ = 𝓕 f ξ := by
    rw [Real.fourier_eq, VectorFourier.fourierIntegral]
    congr 1 with x
    simp [innerₗ, innerₛₗ_apply_apply ℝ, real_inner_comm]
  have hlhs : (∫ x : E, φ₀ x • f x) =
      ∫ x : E, VectorFourier.fourierIntegral 𝐞 volume (innerₗ E) (ψ : E → ℂ) x • f x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hL x, hψ_fourier x, Complex.coe_smul]
  rw [hlhs, hflip]
  have hzero : (fun ξ : E ↦ ψ ξ • VectorFourier.fourierIntegral 𝐞 volume (innerₗ E).flip f ξ) =
      fun _ ↦ (0 : ℂ) := by
    ext ξ; rw [hR ξ, h0 ξ, smul_zero]
  rw [hzero, integral_zero]

private lemma differentiable_fourierSlice {f : E → ℂ} (hf : Integrable f volume) {R' : ℝ}
    (hR'_pos : 0 < R') (hf_zero_outside : ∀ x : E, R' < ‖x‖ → f x = 0) (ξ₀ v : E) :
    Differentiable ℂ
      (fun z : ℂ ↦ ∫ x : E, cexp (-2 * Real.pi * Complex.I * (⟪x, ξ₀⟫ + z * ⟪x, v⟫)) * f x) := by
  set K : ℂ → E → ℂ := fun z x ↦
    cexp (-2 * Real.pi * Complex.I * (⟪x, ξ₀⟫ + z * ⟪x, v⟫)) * f x
  set K' : ℂ → E → ℂ := fun z x ↦
    (-2 * Real.pi * Complex.I * ⟪x, v⟫) *
      cexp (-2 * Real.pi * Complex.I * (⟪x, ξ₀⟫ + z * ⟪x, v⟫)) * f x
  have hexp_bound (z : ℂ) (x : E) (hx : ‖x‖ ≤ R') :
      ‖cexp (-2 * Real.pi * Complex.I * (⟪x, ξ₀⟫ + z * ⟪x, v⟫))‖ ≤
        Real.exp (2 * Real.pi * ‖z‖ * R' * ‖v‖) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-2 * (Real.pi : ℂ) * Complex.I * ((⟪x, ξ₀⟫ : ℂ) + z * (⟪x, v⟫ : ℂ))).re =
        2 * Real.pi * z.im * ⟪x, v⟫ := by simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]
    calc 2 * Real.pi * z.im * ⟪x, v⟫
        ≤ |2 * Real.pi * z.im * ⟪x, v⟫| := le_abs_self _
      _ = 2 * Real.pi * |z.im| * |⟪x, v⟫| := by
          rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ 2 * Real.pi * ‖z‖ * (‖x‖ * ‖v‖) := by
          gcongr
          · exact Complex.abs_im_le_norm z
          · exact abs_real_inner_le_norm x v
      _ ≤ 2 * Real.pi * ‖z‖ * (R' * ‖v‖) := by gcongr
      _ = 2 * Real.pi * ‖z‖ * R' * ‖v‖ := by ring
  have hK_meas (z : ℂ) : AEStronglyMeasurable (K z) volume := by
    have hcont : Continuous fun x : E ↦
        cexp (-2 * Real.pi * Complex.I * (⟪x, ξ₀⟫ + z * ⟪x, v⟫)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).add
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))))
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hK_int (z : ℂ) : Integrable (K z) volume := by
    refine (hf.norm.const_mul (Real.exp (2 * Real.pi * ‖z‖ * R' * ‖v‖))).mono' (hK_meas z)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : ‖x‖ ≤ R'
    · simp only [K, norm_mul]
      exact mul_le_mul_of_nonneg_right (hexp_bound z x hx) (norm_nonneg _)
    · push Not at hx; simp [K, hf_zero_outside x hx]
  intro z₀
  set M : ℝ := Real.exp (2 * Real.pi * (‖z₀‖ + 1) * R' * ‖v‖)
  set bound : E → ℝ := fun x ↦ (2 * Real.pi * R' * ‖v‖ * M) * ‖f x‖
  have hK'0_meas : AEStronglyMeasurable (K' z₀) volume := by
    have hcont : Continuous fun x : E ↦
        (-2 * Real.pi * Complex.I * ⟪x, v⟫) *
          cexp (-2 * Real.pi * Complex.I * (⟪x, ξ₀⟫ + z₀ * ⟪x, v⟫)) :=
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).add
            (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))))
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hdiff_pt (x : E) (z : ℂ) : HasDerivAt (K · x) (K' z x) z := by
    have hlin : HasDerivAt (fun w : ℂ ↦
        -2 * (Real.pi : ℂ) * Complex.I * ((⟪x, ξ₀⟫ : ℂ) + w * (⟪x, v⟫ : ℂ)))
        (-2 * (Real.pi : ℂ) * Complex.I * (⟪x, v⟫ : ℂ)) z := by
      have h1 := ((hasDerivAt_id z).mul_const (⟪x, v⟫ : ℂ)).const_add (⟪x, ξ₀⟫ : ℂ)
      exact (h1.const_mul (-2 * (Real.pi : ℂ) * Complex.I)).congr_deriv (by ring)
    exact (hlin.cexp.mul_const (f x)).congr_deriv (by simp only [K']; ring)
  have hdom (x : E) (z : ℂ) (hz : z ∈ Metric.ball z₀ 1) : ‖K' z x‖ ≤ bound x := by
    by_cases hx : ‖x‖ ≤ R'
    · have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        linarith [sub_add_cancel z z₀ ▸ norm_add_le (z - z₀) z₀]
      have hexp_z : ‖cexp (-2 * Real.pi * Complex.I * (⟪x, ξ₀⟫ + z * ⟪x, v⟫))‖ ≤ M :=
        (hexp_bound z x hx).trans (Real.exp_le_exp.mpr (by gcongr))
      have hcoef : ‖(-2 * (Real.pi : ℂ) * Complex.I * (⟪x, v⟫ : ℂ))‖ ≤ 2 * Real.pi * R' * ‖v‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one,
          Real.norm_eq_abs]
        have hcs : |⟪x, v⟫| ≤ R' * ‖v‖ := (abs_real_inner_le_norm x v).trans (by gcongr)
        exact (mul_le_mul_of_nonneg_left hcs Real.two_pi_pos.le).trans_eq (by ring)
      dsimp only [K', bound]; rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hcoef hexp_z (norm_nonneg _) (by positivity)) (norm_nonneg _)
    · push Not at hx; simp [K', bound, hf_zero_outside x hx]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) (Filter.Eventually.of_forall hK_meas)
    (hK_int z₀) hK'0_meas (Filter.Eventually.of_forall hdom) (hf.norm.const_mul _)
    (Filter.Eventually.of_forall fun x z _ ↦ hdiff_pt x z)).2.differentiableAt

/-- **Paley–Wiener compact-support uniqueness**: if $f \in L^1(E, \mathbb{C})$ has compact support
and its Fourier transform $\mathcal{F}f$ vanishes on a non-empty open set $U \subseteq E$, then
$f = 0$ almost everywhere on $E$. -/
theorem ae_eq_zero_of_hasCompactSupport_of_isOpen_fourier_eq_zero {f : E → ℂ}
    (hf : Integrable f volume) (hsupp : HasCompactSupport f) {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) (hvan : ∀ ξ ∈ U, 𝓕 f ξ = 0) :
    f =ᵐ[volume] 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp
    hsupp.isCompact.isBounded
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hf_zero_outside (x : E) (hx : R' < ‖x‖) : f x = 0 := by
    refine Function.notMem_support.mp fun hmem ↦ ?_
    have hx_cb : x ∈ Metric.closedBall (0 : E) R := hR_sub (subset_tsupport f hmem)
    rw [Metric.mem_closedBall, dist_zero_right] at hx_cb
    linarith [le_max_left R 1]
  have hF_slice (v : E) : 𝓕 f (ξ₀ + v) = 0 := by
    set K : ℂ → E → ℂ := fun z x ↦
      cexp (-2 * Real.pi * Complex.I * (⟪x, ξ₀⟫ + z * ⟪x, v⟫)) * f x
    set Φ : ℂ → ℂ := fun z ↦ ∫ x : E, K z x
    have hΦ_real (t : ℝ) : Φ (t : ℂ) = 𝓕 f (ξ₀ + t • v) := by
      rw [Real.fourier_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [K, Circle.smul_def, Real.fourierChar_apply, inner_add_right, inner_smul_right]
      congr 2
      push_cast
      ring
    have hΦ_diff : Differentiable ℂ Φ := differentiable_fourierSlice hf hR'_pos hf_zero_outside ξ₀ v
    have hΦ_ana : AnalyticOnNhd ℂ Φ Set.univ :=
      hΦ_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hcont_line : Continuous (fun t : ℝ ↦ ξ₀ + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hU.preimage hcont_line) 0
      (by simpa using hξ₀)
    have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, Φ z = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨W, hW_open, h0W, hWV⟩ := hV
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
      set t : ℝ := min (r / 2) (δ / 2)
      have ht_pos : 0 < t := lt_min (half_pos hr_pos) (half_pos hδ_pos)
      have ht_W : (t : ℂ) ∈ W := hr_sub (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
      have ht_ne : (t : ℂ) ∈ ({(0 : ℂ)}ᶜ : Set ℂ) :=
        Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr ht_pos.ne')
      have ht_U : ξ₀ + t • v ∈ U := hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
      exact ⟨(t : ℂ), hWV ⟨ht_W, ht_ne⟩, (hΦ_real t).trans (hvan _ ht_U)⟩
    have hΦ_zero : Set.EqOn Φ 0 Set.univ :=
      hΦ_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ 0) hfreq
    have h1 : Φ (1 : ℂ) = 0 := hΦ_zero (Set.mem_univ 1)
    have h1_real := hΦ_real 1
    simp only [Complex.ofReal_one, one_smul] at h1_real
    exact h1_real.symm.trans h1
  refine ae_eq_zero_of_integrable_of_fourier_eq_zero_complex hf fun ξ ↦ ?_
  simpa only [add_sub_cancel ξ₀ ξ] using hF_slice (ξ - ξ₀)

/-- **Paley–Wiener double-compact-support uniqueness**: on a nontrivial finite-dimensional real
inner product space $E$ ($d \ge 1$), if $f \in L^1(E, \mathbb{C})$ and $\mathcal{F}f$ both have
compact support, then $f = 0$ almost everywhere. -/
theorem ae_eq_zero_of_hasCompactSupport_of_hasCompactSupport_fourier [Nontrivial E] {f : E → ℂ}
    (hf : Integrable f volume) (hsupp : HasCompactSupport f) (hFsupp : HasCompactSupport (𝓕 f)) :
    f =ᵐ[volume] 0 := by
  set U : Set E := (tsupport (𝓕 f))ᶜ
  have hU_open : IsOpen U := (isClosed_tsupport (𝓕 f)).isOpen_compl
  have hU_ne : U.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h_empty
    have h_univ_cpt : IsCompact (Set.univ : Set E) := h_empty ▸ hFsupp.isCompact
    exact not_compactSpace_iff.mpr inferInstance ⟨h_univ_cpt⟩
  refine ae_eq_zero_of_hasCompactSupport_of_isOpen_fourier_eq_zero hf hsupp hU_open hU_ne
    fun ξ hξ ↦ image_eq_zero_of_notMem_tsupport hξ

end SupportUncertaintyAndUniqueness

end MeasureTheory
