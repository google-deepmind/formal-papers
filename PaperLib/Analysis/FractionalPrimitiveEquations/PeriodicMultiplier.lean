module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Fourier.Laplacian.Symbol

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Real-Valued Periodic Fourier Multipliers and Fractional Laplacian Calculus

Real-valued periodic Fourier multiplier calculus on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
(`UnitAddCircle`) with normalized Haar probability measure: $\ell^2$ and $\ell^1$ multiplier
domains, deterministic jointly-Borel $L^2(\mathbb{T})$ Fourier synthesis, the periodic fractional
Laplacian $\Lambda_h^s$ bridged to `TauCeti`, the periodic Hilbert transform $\mathcal{H}$, the
spectral horizontal derivative $\partial_x$, trigonometric eigenmodes, and an explicit
$L^2(\mathbb{T})$ multiplier-domain separation witness.

## Main declarations

- `circleFourierCoeff`, `MemCircleMultiplierDomain`, `SummableCircleMultiplier`,
  `circlePartialSum`, `circleTailEnergy`, `circleSubseqIndex`, `circleL2Synth`,
  `circleMultiplier`, `measurable_circleL2Synth`, `measurable_circleMultiplier_prod`,
  `aestronglyMeasurable_circleMultiplier_prod`: periodic Fourier coefficients, domains, and
  deterministic jointly-Borel multiplier synthesis.
- `fracLaplacianSymbol`, `fracLaplacianSymbol_eq_sqrtNegLaplacianSymbol_rpow`,
  `sq_fracLaplacianSymbol_one_eq_neg_laplacianSymbol`, `circleFracLaplacian`: fractional Laplacian.
- `hilbertTransformSymbol`, `circleHilbertTransform`, `horizDerivSymbol`, `circleHorizDeriv`:
  periodic Hilbert transform $\mathcal{H}$ and spectral horizontal derivative $\partial_x$.
- `cosMode`, `sinMode`, `exists_memLp_two_not_memCircleMultiplierDomain_fracLaplacian_one`:
  trigonometric eigenmodes and $L^2(\mathbb{T})$ domain-separation witness.
-/

@[expose] public section

section PeriodicMultiplier

namespace FractionalPrimitiveEquations

open MeasureTheory Filter Set
open AddCircle (haarAddCircle)
open scoped ENNReal ComplexConjugate

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = (haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- Complex Fourier coefficient $\widehat{f}(k) = \int_{\mathbb{T}} e^{-2\pi i k x} f(x)\,dx$. -/
noncomputable def circleFourierCoeff (f : UnitAddCircle → ℝ) (k : ℤ) : ℂ :=
  AddCircle.fourierCoeff (fun x : UnitAddCircle ↦ (f x : ℂ)) k

/-- Definitional equality for `circleFourierCoeff`. -/
lemma circleFourierCoeff_def (f : UnitAddCircle → ℝ) (k : ℤ) :
    circleFourierCoeff f k = AddCircle.fourierCoeff (fun x : UnitAddCircle ↦ (f x : ℂ)) k := rfl

/-- Every Fourier coefficient of the zero profile vanishes. -/
@[simp, grind =] lemma circleFourierCoeff_zero_fun (k : ℤ) : circleFourierCoeff 0 k = 0 := by
  simp [circleFourierCoeff_def, AddCircle.fourierCoeff]

/-- Hermitian conjugate symmetry $\widehat{f}(-k) = \overline{\widehat{f}(k)}$ for real profiles. -/
lemma circleFourierCoeff_neg_freq (f : UnitAddCircle → ℝ) (k : ℤ) :
    circleFourierCoeff f (-k) = conj (circleFourierCoeff f k) := by
  simp only [circleFourierCoeff_def, AddCircle.fourierCoeff, smul_eq_mul, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)

/-- Real scalar homogeneity $\widehat{c f}(k) = c\,\widehat{f}(k)$ of Fourier coefficients. -/
lemma circleFourierCoeff_smul (c : ℝ) (f : UnitAddCircle → ℝ) (k : ℤ) :
    circleFourierCoeff (c • f) k = (c : ℂ) * circleFourierCoeff f k := by
  simpa [circleFourierCoeff_def, Pi.smul_apply] using
    AddCircle.fourierCoeff_const_mul (fun x : UnitAddCircle ↦ (f x : ℂ)) (c : ℂ) k

/-- Additivity $\widehat{f + g}(k) = \widehat{f}(k) + \widehat{g}(k)$ for integrable profiles. -/
lemma circleFourierCoeff_add {f g : UnitAddCircle → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : ℤ) :
    circleFourierCoeff (f + g) k = circleFourierCoeff f k + circleFourierCoeff g k := by
  rw [volume_unitAddCircle_eq_haar] at hf hg
  have hfC : Integrable (fun x : UnitAddCircle ↦ (f x : ℂ)) haarAddCircle :=
    Complex.ofRealCLM.integrable_comp hf
  have hgC : Integrable (fun x : UnitAddCircle ↦ (g x : ℂ)) haarAddCircle :=
    Complex.ofRealCLM.integrable_comp hg
  rw [circleFourierCoeff_def, circleFourierCoeff_def, circleFourierCoeff_def,
    show (fun x : UnitAddCircle ↦ ((f + g) x : ℂ)) = (fun x ↦ (f x : ℂ)) + fun x ↦ (g x : ℂ)
      by ext x; simp, congr_fun (AddCircle.fourierCoeff_add hfC hgC) k, Pi.add_apply]

/-- Almost-everywhere equal real profiles on `UnitAddCircle` have identical Fourier sequences. -/
theorem circleFourierCoeff_congr_ae {f g : UnitAddCircle → ℝ} (hfg : f =ᵐ[volume] g) :
    circleFourierCoeff f = circleFourierCoeff g := by
  rw [volume_unitAddCircle_eq_haar] at hfg; ext k
  rw [circleFourierCoeff_def, circleFourierCoeff_def,
    AddCircle.fourierCoeff_congr_ae (hfg.mono fun _ hx ↦ congr_arg Complex.ofReal hx)]

/-- Fourier coefficients of a constant real profile $x \mapsto c$ on `UnitAddCircle`. -/
theorem circleFourierCoeff_const (c : ℝ) (k : ℤ) :
    circleFourierCoeff (fun _ : UnitAddCircle ↦ c) k = if k = 0 then (c : ℂ) else 0 := by
  rw [circleFourierCoeff_def, show (fun x : UnitAddCircle ↦ ((c : ℝ) : ℂ)) =
    fun x ↦ (c : ℂ) * AddCircle.fourier (T := 1) 0 x by ext x; simp,
    AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier]
  by_cases hk : k = 0 <;> simp [hk]

private lemma integral_eq_re_circleFourierCoeff_zero {g : UnitAddCircle → ℝ}
    (hg : MemLp g 2 volume) : (∫ x : UnitAddCircle, g x) = (circleFourierCoeff g 0).re := by
  rw [volume_unitAddCircle_eq_haar] at hg ⊢
  have hintC := (Complex.ofRealCLM.comp_memLp' hg).integrable one_le_two
  have h0 : circleFourierCoeff g 0 = ∫ x : UnitAddCircle, (g x : ℂ) ∂haarAddCircle := by
    simp [circleFourierCoeff_def, AddCircle.fourierCoeff]
  rw [h0]; exact (by simpa using Complex.reCLM.integral_comp_comm hintC)

/-- Spectral $\ell^2$ domain predicate: $(m(k)\widehat{f}(k))_{k \in \mathbb{Z}} \in \ell^2$. -/
def MemCircleMultiplierDomain (m : ℤ → ℂ) (f : UnitAddCircle → ℝ) : Prop :=
  Memℓp (fun k : ℤ ↦ m k * circleFourierCoeff f k) 2

/-- Unfolding characterization of `MemCircleMultiplierDomain`. -/
@[simp, grind =] lemma memCircleMultiplierDomain_iff (m : ℤ → ℂ) (f : UnitAddCircle → ℝ) :
    MemCircleMultiplierDomain m f ↔ Memℓp (fun k : ℤ ↦ m k * circleFourierCoeff f k) 2 := Iff.rfl

/-- Transfer of `MemCircleMultiplierDomain` across almost-everywhere equality. -/
theorem MemCircleMultiplierDomain.congr_ae {m : ℤ → ℂ} {f g : UnitAddCircle → ℝ}
    (hmf : MemCircleMultiplierDomain m f) (hfg : f =ᵐ[volume] g) :
    MemCircleMultiplierDomain m g := by
  rwa [memCircleMultiplierDomain_iff, ← circleFourierCoeff_congr_ae hfg]

/-- Spectral $\ell^1$ summability predicate: $\sum_k \|m(k)\widehat{f}(k)\| < \infty$. -/
def SummableCircleMultiplier (m : ℤ → ℂ) (f : UnitAddCircle → ℝ) : Prop :=
  Summable (fun k : ℤ ↦ ‖m k * circleFourierCoeff f k‖)

/-- Unfolding characterization of `SummableCircleMultiplier`. -/
@[simp, grind =] lemma summableCircleMultiplier_iff (m : ℤ → ℂ) (f : UnitAddCircle → ℝ) :
    SummableCircleMultiplier m f ↔ Summable (fun k : ℤ ↦ ‖m k * circleFourierCoeff f k‖) := Iff.rfl

/-- Transfer of `SummableCircleMultiplier` across almost-everywhere equality. -/
theorem SummableCircleMultiplier.congr_ae {m : ℤ → ℂ} {f g : UnitAddCircle → ℝ}
    (hsf : SummableCircleMultiplier m f) (hfg : f =ᵐ[volume] g) :
    SummableCircleMultiplier m g := by
  rwa [summableCircleMultiplier_iff, ← circleFourierCoeff_congr_ae hfg]

/-- Every $\ell^1$-summable Fourier multiplier sequence lies in `MemCircleMultiplierDomain`. -/
theorem SummableCircleMultiplier.memCircleMultiplierDomain {m : ℤ → ℂ} {f : UnitAddCircle → ℝ}
    (hs : SummableCircleMultiplier m f) : MemCircleMultiplierDomain m f :=
  ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mpr
    (by simpa using hs)).of_exponent_ge (by norm_num)

/-- Closure of `SummableCircleMultiplier` under real scalar multiplication. -/
lemma SummableCircleMultiplier.smul {m : ℤ → ℂ} {f : UnitAddCircle → ℝ} (c : ℝ)
    (hs : SummableCircleMultiplier m f) : SummableCircleMultiplier m (c • f) := by
  rw [summableCircleMultiplier_iff] at hs ⊢
  convert hs.mul_left |c| using 2 with k
  rw [circleFourierCoeff_smul, ← mul_assoc, mul_comm (m k) (c : ℂ), mul_assoc, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- Closure of `SummableCircleMultiplier` under addition of integrable profiles. -/
lemma SummableCircleMultiplier.add {m : ℤ → ℂ} {f g : UnitAddCircle → ℝ}
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hsf : SummableCircleMultiplier m f) (hsg : SummableCircleMultiplier m g) :
    SummableCircleMultiplier m (f + g) := by
  rw [summableCircleMultiplier_iff] at hsf hsg ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsf.add hsg)
  rw [circleFourierCoeff_add hf_int hg_int k, mul_add]; exact norm_add_le _ _

/-- Every constant real profile lies in `SummableCircleMultiplier m` for any symbol $m$. -/
lemma summableCircleMultiplier_const (m : ℤ → ℂ) (c : ℝ) :
    SummableCircleMultiplier m (fun _ : UnitAddCircle ↦ c) := by
  rw [summableCircleMultiplier_iff]
  refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
  rw [Finset.mem_singleton] at hk; simp [circleFourierCoeff_const, hk]

/-- Symmetric Fourier partial sum $\mathrm{Re}\sum_{k=-N}^{N} c(k) e^{2\pi i k x}$ on
`UnitAddCircle`. -/
noncomputable def circlePartialSum (c : ℤ → ℂ) (N : ℕ) (x : UnitAddCircle) : ℝ :=
  Complex.re (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * AddCircle.fourier (T := 1) k x)

/-- Pointwise evaluation formula for `circlePartialSum`. -/
@[simp, grind =] lemma circlePartialSum_apply (c : ℤ → ℂ) (N : ℕ) (x : UnitAddCircle) :
    circlePartialSum c N x =
      Complex.re (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * AddCircle.fourier (T := 1) k x) := rfl

/-- Extended-nonnegative $\ell^2$ tail energy $\sum_{|k| > N} \|c(k)\|^2 \in [0, \infty]$ of a
Fourier coefficient sequence `c : ℤ → ℂ`. -/
noncomputable def circleTailEnergy (c : ℤ → ℂ) (N : ℕ) : ℝ≥0∞ :=
  ∑' k : ℤ, if N < k.natAbs then ENNReal.ofReal (‖c k‖ ^ 2) else 0

/-- Evaluation formula for `circleTailEnergy`. -/
@[simp, grind =] lemma circleTailEnergy_apply (c : ℤ → ℂ) (N : ℕ) :
    circleTailEnergy c N =
      ∑' k : ℤ, if N < k.natAbs then ENNReal.ofReal (‖c k‖ ^ 2) else 0 := rfl

/-- Deterministic adaptive truncation index
$N_j(c) = \inf\{N \in \mathbb{N} \mid \sum_{|k| > N} \|c(k)\|^2 \le 2^{-j}\}$. -/
noncomputable def circleSubseqIndex (c : ℤ → ℂ) (j : ℕ) : ℕ :=
  sInf {N : ℕ | circleTailEnergy c N ≤ (2 : ℝ≥0∞)⁻¹ ^ j}

/-- Evaluation formula for `circleSubseqIndex`. -/
@[simp, grind =] lemma circleSubseqIndex_apply (c : ℤ → ℂ) (j : ℕ) :
    circleSubseqIndex c j = sInf {N : ℕ | circleTailEnergy c N ≤ (2 : ℝ≥0∞)⁻¹ ^ j} := rfl

/-- Deterministic jointly-Borel real-valued $L^2(\mathbb{T})$ Fourier synthesis
$\limsup_{j \to \infty} S_{N_j(c)}(c)(x)$ (evaluated via `EReal.toReal`). -/
noncomputable def circleL2Synth (c : ℤ → ℂ) (x : UnitAddCircle) : ℝ :=
  EReal.toReal (limsup (fun j : ℕ ↦ (circlePartialSum c (circleSubseqIndex c j) x : EReal)) atTop)

/-- Pointwise evaluation formula for `circleL2Synth`. -/
@[simp, grind =] lemma circleL2Synth_apply (c : ℤ → ℂ) (x : UnitAddCircle) :
    circleL2Synth c x = EReal.toReal
      (limsup (fun j : ℕ ↦ (circlePartialSum c (circleSubseqIndex c j) x : EReal)) atTop) := rfl

private lemma circleTailEnergy_antitone (c : ℤ → ℂ) : Antitone (circleTailEnergy c) := by
  intro N₁ N₂ hN
  refine tsum_le_tsum fun k ↦ ?_
  by_cases h2 : N₂ < k.natAbs
  · have h1 : N₁ < k.natAbs := lt_of_le_of_lt hN h2
    simp [h1, h2]
  · simp [h2]

private lemma tsum_ofReal_ne_top_iff_summable {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑' i, ENNReal.ofReal (a i)) ≠ ⊤ ↔ Summable a := by
  have heq : (fun i ↦ ENNReal.ofReal (a i)) = fun i ↦ ((a i).toNNReal : ℝ≥0∞) := rfl
  have hcoe : (fun i ↦ ((a i).toNNReal : ℝ)) = a := by
    ext i; exact Real.coe_toNNReal (a i) (ha i)
  rw [heq, ENNReal.tsum_coe_ne_top_iff_summable_coe, hcoe]

private lemma mem_Icc_neg_iff_natAbs_le (N : ℕ) (k : ℤ) :
    k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ↔ k.natAbs ≤ N := by
  rw [Finset.mem_Icc]; omega

private lemma summable_sq_of_memℓp_two {c : ℤ → ℂ} (hc : Memℓp c 2) :
    Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hc
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hc

private lemma circleTailEnergy_subseqIndex_le {c : ℤ → ℂ} (hc : Memℓp c 2) (j : ℕ) :
    circleTailEnergy c (circleSubseqIndex c j) ≤ (2 : ℝ≥0∞)⁻¹ ^ j := by
  have hsum := summable_sq_of_memℓp_two hc
  have hne : {N : ℕ | circleTailEnergy c N ≤ (2 : ℝ≥0∞)⁻¹ ^ j}.Nonempty := by
    have hε : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
    obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hsum.hasSum ((2 : ℝ)⁻¹ ^ j) hε
    let N : ℕ := F.sup Int.natAbs
    refine ⟨N, ?_⟩
    have hsub : F ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun k hk ↦
      (mem_Icc_neg_iff_natAbs_le N k).mpr (Finset.le_sup (f := Int.natAbs) hk)
    have hdist := hF (Finset.Icc (-(N : ℤ)) (N : ℤ)) hsub
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)), neg_sub] at hdist
    have htail_sum : Summable (fun k : ℤ ↦ if N < k.natAbs then ‖c k‖ ^ 2 else 0) :=
      hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by
          split_ifs
          · exact le_rfl
          · exact sq_nonneg _)
    have hsplit : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖c k‖ ^ 2) +
        (∑' k : ℤ, if N < k.natAbs then ‖c k‖ ^ 2 else 0) = ∑' k : ℤ, ‖c k‖ ^ 2 := by
      have hfin : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖c k‖ ^ 2) =
          ∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then ‖c k‖ ^ 2 else 0 := by
        rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun k hk ↦ by simp [hk])]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [hfin, ← (summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
        fun k hk ↦ by simp [hk]).tsum_add htail_sum]
      congr 1 with k
      by_cases hk : N < k.natAbs
      · have hnot : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          rw [mem_Icc_neg_iff_natAbs_le]; omega
        simp [hk, hnot]
      · have hmem : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          rw [mem_Icc_neg_iff_natAbs_le]; omega
        simp [hk, hmem]
    have htail_le : (∑' k : ℤ, if N < k.natAbs then ‖c k‖ ^ 2 else 0) ≤ (2 : ℝ)⁻¹ ^ j := by
      linarith
    have hofReal : circleTailEnergy c N =
        ENNReal.ofReal (∑' k : ℤ, if N < k.natAbs then ‖c k‖ ^ 2 else 0) := by
      rw [circleTailEnergy_apply, ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ by split_ifs <;> positivity) htail_sum]
      congr 1 with k; split_ifs <;> simp
    change circleTailEnergy c N ≤ (2 : ℝ≥0∞)⁻¹ ^ j
    rw [hofReal]
    calc ENNReal.ofReal (∑' k : ℤ, if N < k.natAbs then ‖c k‖ ^ 2 else 0)
        ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := ENNReal.ofReal_le_ofReal htail_le
      _ = (2 : ℝ≥0∞)⁻¹ ^ j := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat]
  exact Nat.sInf_mem hne

private lemma circleL2Synth_eq_re_tsum_of_summable {c : ℤ → ℂ} (hc : Summable (fun k ↦ ‖c k‖))
    (x : UnitAddCircle) :
    circleL2Synth c x = Complex.re (∑' k : ℤ, c k * AddCircle.fourier (T := 1) k x) := by
  have hc2 : Memℓp c 2 :=
    ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mpr
      (by simpa using hc)).of_exponent_ge (by norm_num)
  have hcx : Summable (fun k : ℤ ↦ c k * AddCircle.fourier (T := 1) k x) :=
    Summable.of_norm (by simpa [AddCircle.fourier_apply] using hc)
  have hconv_c : Tendsto
      (fun j : ℕ ↦ ∑ k ∈ Finset.Icc (-(circleSubseqIndex c j : ℤ)) (circleSubseqIndex c j),
        c k * AddCircle.fourier (T := 1) k x)
      atTop (nhds (∑' k : ℤ, c k * AddCircle.fourier (T := 1) k x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hcx.hasSum ε hε
    let F' : Finset ℤ := F.filter (fun k ↦ c k ≠ 0)
    have hpow : Tendsto (fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ j) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hev : ∀ k ∈ F', ∀ᶠ j : ℕ in atTop,
        (2 : ℝ≥0∞)⁻¹ ^ j < ENNReal.ofReal (‖c k‖ ^ 2) := by
      intro k hk
      have hne : c k ≠ 0 := (Finset.mem_filter.mp hk).2
      have hpos : 0 < ENNReal.ofReal (‖c k‖ ^ 2) :=
        ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hne))
      exact (tendsto_order.mp hpow).2 _ hpos
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset F').mpr hev)
    refine ⟨J, fun j hj ↦ ?_⟩
    let N := circleSubseqIndex c j
    let G := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hF'G : F' ⊆ G := by
      intro k hk
      rw [mem_Icc_neg_iff_natAbs_le]
      by_contra hlt
      push Not at hlt
      have hle1 : ENNReal.ofReal (‖c k‖ ^ 2) ≤ circleTailEnergy c N := by
        rw [circleTailEnergy_apply]
        have := le_tsum (fun m : ℤ ↦
          if N < m.natAbs then ENNReal.ofReal (‖c m‖ ^ 2) else 0) k
        simpa [hlt] using this
      exact not_lt_of_ge (hle1.trans (circleTailEnergy_subseqIndex_le hc2 j)) (hJ j hj k hk)
    have hsum_eq : (∑ k ∈ G, c k * AddCircle.fourier (T := 1) k x) =
        ∑ k ∈ G ∪ F, c k * AddCircle.fourier (T := 1) k x := by
      refine Finset.sum_subset Finset.subset_union_left fun k hkU hkG ↦ ?_
      have hkF : k ∈ F := (Finset.mem_union.mp hkU).resolve_left hkG
      have hck : c k = 0 := by
        by_contra hne
        exact hkG (hF'G (Finset.mem_filter.mpr ⟨hkF, hne⟩))
      simp [hck]
    rw [show (∑ k ∈ Finset.Icc (-(circleSubseqIndex c j : ℤ)) (circleSubseqIndex c j),
      c k * AddCircle.fourier (T := 1) k x) =
        ∑ k ∈ G, c k * AddCircle.fourier (T := 1) k x from rfl, hsum_eq]
    exact hF (G ∪ F) Finset.subset_union_right
  have hconv_r : Tendsto (fun j : ℕ ↦ circlePartialSum c (circleSubseqIndex c j) x) atTop
      (nhds (Complex.re (∑' k : ℤ, c k * AddCircle.fourier (T := 1) k x))) :=
    Complex.continuous_re.continuousAt.tendsto.comp hconv_c
  have hconv_e : Tendsto (fun j : ℕ ↦ (circlePartialSum c (circleSubseqIndex c j) x : EReal)) atTop
      (nhds ((Complex.re (∑' k : ℤ, c k * AddCircle.fourier (T := 1) k x) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hconv_r
  rw [circleL2Synth_apply, hconv_e.limsup_eq, EReal.toReal_coe]

private lemma lintegral_sq_sub_partialSum {c : ℤ → ℂ} (hc : Memℓp c 2) (N : ℕ) :
    (∫⁻ x : UnitAddCircle,
        ENNReal.ofReal (‖((AddCircle.fourierBasis (T := 1)).repr.symm
          ⟨c, hc⟩ : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) x -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * AddCircle.fourier (T := 1) k x‖ ^ 2)
      ∂haarAddCircle) = circleTailEnergy c N := by
  let g : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) :=
    (AddCircle.fourierBasis (T := 1)).repr.symm ⟨c, hc⟩
  let S : UnitAddCircle → ℂ :=
    fun x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * AddCircle.fourier (T := 1) k x
  let sN : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) :=
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k • AddCircle.fourierBasis (T := 1) k
  have hsN_ae : (sN : UnitAddCircle → ℂ) =ᵐ[haarAddCircle] S := by
    have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k ↦ c k • AddCircle.fourierBasis (T := 1) k)
    have hterm_ae : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((c k • AddCircle.fourierBasis (T := 1) k :
            Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) :
          UnitAddCircle → ℂ) =ᵐ[haarAddCircle]
          fun x ↦ c k * AddCircle.fourier (T := 1) k x := fun k _ ↦ by
      have hfb : ((AddCircle.fourierBasis (T := 1) k :
            Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) :
          UnitAddCircle → ℂ) =ᵐ[haarAddCircle] AddCircle.fourier (T := 1) k := by
        rw [AddCircle.coe_fourierBasis]; exact AddCircle.coeFn_fourierLp 2 k
      filter_upwards [Lp.coeFn_smul (c k) (AddCircle.fourierBasis (T := 1) k), hfb] with x hx1 hx2
      show ((c k • AddCircle.fourierBasis (T := 1) k : Lp ℂ 2 _) : UnitAddCircle → ℂ) x =
        c k * AddCircle.fourier (T := 1) k x
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    filter_upwards [hsum_ae, (Filter.eventually_all_finset _).mpr hterm_ae] with x hx hxs
    show (sN : UnitAddCircle → ℂ) x = S x
    rw [hx]
    exact Finset.sum_congr rfl fun k hk ↦ hxs k hk
  have hdiff_ae : ((g - sN : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) :
      UnitAddCircle → ℂ) =ᵐ[haarAddCircle] fun x ↦ g x - S x := by
    filter_upwards [Lp.coeFn_sub g sN, hsN_ae] with x h1 h2
    show ((g - sN : Lp ℂ 2 _) : UnitAddCircle → ℂ) x = g x - S x
    rw [h1, Pi.sub_apply, h2]
  have hcoeff (k : ℤ) :
      AddCircle.fourierCoeff ((g - sN : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) :
        UnitAddCircle → ℂ) k = if N < k.natAbs then c k else 0 := by
    rw [← AddCircle.fourierBasis_repr, map_sub]
    have hg : ((AddCircle.fourierBasis (T := 1)).repr g : ℤ → ℂ) k = c k :=
      congr_arg (fun v : lp (fun _ : ℤ ↦ ℂ) 2 ↦ (v : ℤ → ℂ) k)
        ((AddCircle.fourierBasis (T := 1)).repr.apply_symm_apply ⟨c, hc⟩)
    have hs : ((AddCircle.fourierBasis (T := 1)).repr sN : ℤ → ℂ) k =
        if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then c k else 0 := by
      simp only [sN, map_sum, map_smul, HilbertBasis.repr_self]
      rw [FunLike.coe_sum, Finset.sum_apply]
      trans ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), if j = k then c j else 0
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [Ne.symm hjk, hjk]
      · simp
    rw [FunLike.coe_sub, Pi.sub_apply, hg, hs]
    by_cases hk : N < k.natAbs
    · have hnot : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [mem_Icc_neg_iff_natAbs_le]; omega
      simp [hk, hnot]
    · have hmem : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [mem_Icc_neg_iff_natAbs_le]; omega
      simp [hk, hmem]
  have hsum := AddCircle.hasSum_sq_fourierCoeff (g - sN)
  have hsum_tail : HasSum (fun k : ℤ ↦ if N < k.natAbs then ‖c k‖ ^ 2 else 0)
      (∫ x : UnitAddCircle, ‖g x - S x‖ ^ 2 ∂haarAddCircle) := by
    have hfun : (fun k : ℤ ↦
          ‖AddCircle.fourierCoeff ((g - sN : Lp ℂ 2 _) : UnitAddCircle → ℂ) k‖ ^ 2) =
        fun k : ℤ ↦ if N < k.natAbs then ‖c k‖ ^ 2 else 0 := by
      ext k; rw [hcoeff k]; split_ifs <;> simp
    have hint : (∫ x : UnitAddCircle, ‖(g - sN) x‖ ^ 2 ∂haarAddCircle) =
        ∫ x : UnitAddCircle, ‖g x - S x‖ ^ 2 ∂haarAddCircle :=
      integral_congr_ae (hdiff_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rwa [hfun, hint] at hsum
  have hint_fn : Integrable (fun x : UnitAddCircle ↦ ‖g x - S x‖ ^ 2) haarAddCircle := by
    refine ((Lp.memLp (g - sN)).integrable_norm_pow two_ne_zero).congr ?_
    exact hdiff_ae.mono fun x hx ↦ by dsimp only; rw [hx]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fn (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← hsum_tail.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity)
      hsum_tail.summable, circleTailEnergy_apply]
  congr 1 with k; split_ifs <;> simp

private lemma circleL2Synth_ae_eq_re_fourierBasis_symm {c : ℤ → ℂ} (hc : Memℓp c 2) :
    circleL2Synth c =ᵐ[haarAddCircle] fun x ↦
      Complex.re (((AddCircle.fourierBasis (T := 1)).repr.symm ⟨c, hc⟩ :
        Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) x) := by
  let g : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) :=
    (AddCircle.fourierBasis (T := 1)).repr.symm ⟨c, hc⟩
  let S : ℕ → UnitAddCircle → ℂ :=
    fun N x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * AddCircle.fourier (T := 1) k x
  have hS_meas (N : ℕ) : Measurable (S N) :=
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (AddCircle.fourier (T := 1) k).continuous.measurable
  have hterm_meas (j : ℕ) : AEMeasurable
      (fun x : UnitAddCircle ↦ ENNReal.ofReal (‖g x - S (circleSubseqIndex c j) x‖ ^ 2))
      haarAddCircle :=
    ((((Lp.aestronglyMeasurable g).sub
      (hS_meas _).aestronglyMeasurable).norm.pow 2).aemeasurable).ennreal_ofReal
  have hlint_lt : (∫⁻ x : UnitAddCircle,
      ∑' j : ℕ, ENNReal.ofReal (‖g x - S (circleSubseqIndex c j) x‖ ^ 2) ∂haarAddCircle) < ⊤ := by
    rw [lintegral_tsum hterm_meas]
    calc (∑' j : ℕ, ∫⁻ x : UnitAddCircle,
            ENNReal.ofReal (‖g x - S (circleSubseqIndex c j) x‖ ^ 2) ∂haarAddCircle)
        = ∑' j : ℕ, circleTailEnergy c (circleSubseqIndex c j) := by
            congr 1 with j; exact lintegral_sq_sub_partialSum hc (circleSubseqIndex c j)
      _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j :=
            tsum_le_tsum fun j ↦ circleTailEnergy_subseqIndex_le hc j
      _ = (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.tsum_geometric _
      _ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by norm_num))
  have hae_fin : ∀ᵐ x ∂(haarAddCircle : Measure UnitAddCircle),
      (∑' j : ℕ, ENNReal.ofReal (‖g x - S (circleSubseqIndex c j) x‖ ^ 2)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hterm_meas) hlint_lt.ne
  filter_upwards [hae_fin] with x hx
  have hsum_r : Summable (fun j : ℕ ↦ ‖g x - S (circleSubseqIndex c j) x‖ ^ 2) :=
    (tsum_ofReal_ne_top_iff_summable fun _ ↦ sq_nonneg _).mp hx.ne
  have hsq_zero : Tendsto (fun j : ℕ ↦ ‖g x - S (circleSubseqIndex c j) x‖ ^ 2) atTop (nhds 0) :=
    hsum_r.tendsto_atTop_zero
  have hre_conv : Tendsto (fun j : ℕ ↦ circlePartialSum c (circleSubseqIndex c j) x) atTop
      (nhds (Complex.re (g x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsq_zero) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    have hre_le : |circlePartialSum c (circleSubseqIndex c j) x - Complex.re (g x)| ≤
        ‖g x - S (circleSubseqIndex c j) x‖ := by
      rw [circlePartialSum_apply, abs_sub_comm, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hsq_le : |circlePartialSum c (circleSubseqIndex c j) x - Complex.re (g x)| ^ 2 < ε ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hre_le 2).trans_lt h1
    rw [Real.dist_eq]
    nlinarith [abs_nonneg (circlePartialSum c (circleSubseqIndex c j) x - Complex.re (g x))]
  have he_conv : Tendsto (fun j : ℕ ↦ (circlePartialSum c (circleSubseqIndex c j) x : EReal)) atTop
      (nhds ((Complex.re (g x) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hre_conv
  rw [circleL2Synth_apply, he_conv.limsup_eq, EReal.toReal_coe]

/-- Joint Borel measurability of `circleL2Synth` when the Fourier coefficients vary measurably. -/
theorem measurable_circleL2Synth {Z : Type*} [MeasurableSpace Z] {c : Z → ℤ → ℂ}
    (hc : ∀ k : ℤ, Measurable fun z ↦ c z k) :
    Measurable fun q : UnitAddCircle × Z ↦ circleL2Synth (c q.2) q.1 := by
  have htail (N : ℕ) : Measurable fun z : Z ↦ circleTailEnergy (c z) N := by
    refine Measurable.tsum fun k ↦ ?_
    by_cases hk : N < k.natAbs
    · simp only [hk, ↓reduceIte]
      exact ((hc k).norm.pow_const 2).ennreal_ofReal
    · simp only [hk, ↓reduceIte]; exact measurable_const
  have hidx (j : ℕ) : Measurable fun z : Z ↦ circleSubseqIndex (c z) j := by
    refine measurable_to_countable' fun n ↦ ?_
    let A : ℕ → Set Z := fun N ↦ {z | circleTailEnergy (c z) N ≤ (2 : ℝ≥0∞)⁻¹ ^ j}
    have hA (N : ℕ) : MeasurableSet (A N) := (htail N) measurableSet_Iic
    have hA_mono : Monotone A := fun N₁ N₂ hN z hz ↦
      (circleTailEnergy_antitone (c z) hN).trans hz
    cases n with
    | zero =>
      have heq : (fun z : Z ↦ circleSubseqIndex (c z) j) ⁻¹' {0} = A 0 ∪ (⋃ m : ℕ, A m)ᶜ := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, circleSubseqIndex_apply, mem_union,
          mem_compl_iff, mem_iUnion]
        constructor
        · intro h0
          change sInf {N : ℕ | z ∈ A N} = 0 at h0
          by_cases hne : {N : ℕ | z ∈ A N}.Nonempty
          · exact Or.inl (h0 ▸ Nat.sInf_mem hne)
          · exact Or.inr fun ⟨m, hm⟩ ↦ hne ⟨m, hm⟩
        · rintro (h0 | hno)
          · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
          · change sInf {N : ℕ | z ∈ A N} = 0
            have hemp : {N : ℕ | z ∈ A N} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
              fun m hm ↦ hno ⟨m, hm⟩
            rw [hemp, Nat.sInf_empty]
      rw [heq]
      exact (hA 0).union (MeasurableSet.iUnion hA).compl
    | succ m =>
      have heq : (fun z : Z ↦ circleSubseqIndex (c z) j) ⁻¹' {m + 1} = A (m + 1) \ A m := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, circleSubseqIndex_apply, Set.mem_sdiff]
        constructor
        · intro hm1
          change sInf {N : ℕ | z ∈ A N} = m + 1 at hm1
          have hne : {N : ℕ | z ∈ A N}.Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty.mp hemp, Nat.sInf_empty] at hm1
            omega
          refine ⟨hm1 ▸ Nat.sInf_mem hne, fun hm ↦ ?_⟩
          have hle : sInf {N : ℕ | z ∈ A N} ≤ m := Nat.sInf_le hm
          omega
        · rintro ⟨hm1, hnotm⟩
          change sInf {N : ℕ | z ∈ A N} = m + 1
          refine le_antisymm (Nat.sInf_le hm1) (le_csInf ⟨m + 1, hm1⟩ fun k hk ↦ ?_)
          by_contra hlt
          push Not at hlt
          exact hnotm (hA_mono (Nat.lt_succ_iff.mp hlt) hk)
      rw [heq]
      exact (hA (m + 1)).diff (hA m)
  have hpsum (N : ℕ) : Measurable fun q : UnitAddCircle × Z ↦ circlePartialSum (c q.2) N q.1 := by
    refine Complex.continuous_re.measurable.comp ?_
    exact Finset.measurable_sum _ fun k _ ↦
      ((hc k).comp measurable_snd).mul
        ((AddCircle.fourier (T := 1) k).continuous.measurable.comp measurable_fst)
  have hsub (j : ℕ) : Measurable fun q : UnitAddCircle × Z ↦
      circlePartialSum (c q.2) (circleSubseqIndex (c q.2) j) q.1 := by
    intro s hs
    have heq : (fun q : UnitAddCircle × Z ↦
        circlePartialSum (c q.2) (circleSubseqIndex (c q.2) j) q.1) ⁻¹' s =
        ⋃ n : ℕ, ((fun q : UnitAddCircle × Z ↦ circleSubseqIndex (c q.2) j) ⁻¹' {n}) ∩
          ((fun q : UnitAddCircle × Z ↦ circlePartialSum (c q.2) n q.1) ⁻¹' s) := by
      ext q
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨circleSubseqIndex (c q.2) j, rfl, h⟩, fun ⟨_, hn, h⟩ ↦ hn ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      (((hidx j).comp measurable_snd) (measurableSet_singleton n)).inter ((hpsum n) hs)
  exact measurable_ereal_toReal.comp (Measurable.limsup fun j ↦ (hsub j).coe_real_ereal)

/-- Real-valued periodic Fourier multiplier $T_m f$ via deterministic Borel $L^2(\mathbb{T})$
spectral synthesis on `MemCircleMultiplierDomain m f` and zero outside. -/
noncomputable def circleMultiplier (m : ℤ → ℂ) (f : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  @ite _ (MemCircleMultiplierDomain m f) (Classical.propDecidable _)
    (circleL2Synth (fun k ↦ m k * circleFourierCoeff f k)) 0

/-- Definitional equality for `circleMultiplier`. -/
lemma circleMultiplier_def (m : ℤ → ℂ) (f : UnitAddCircle → ℝ) : circleMultiplier m f =
    @ite _ (MemCircleMultiplierDomain m f) (Classical.propDecidable _)
      (circleL2Synth (fun k ↦ m k * circleFourierCoeff f k)) 0 := rfl

/-- Pointwise Fourier-series evaluation of `circleMultiplier m f` on `SummableCircleMultiplier`. -/
theorem circleMultiplier_eq_re_tsum_of_summable {m : ℤ → ℂ} {f : UnitAddCircle → ℝ}
    (hs : SummableCircleMultiplier m f) (x : UnitAddCircle) : circleMultiplier m f x =
      Complex.re (∑' k : ℤ, m k * circleFourierCoeff f k * AddCircle.fourier (T := 1) k x) := by
  classical
  rw [circleMultiplier_def, ite_eq_left hs.memCircleMultiplierDomain]
  exact circleL2Synth_eq_re_tsum_of_summable hs x

/-- Almost-everywhere equal profiles yield identical Fourier multiplier syntheses. -/
theorem circleMultiplier_congr_ae {m : ℤ → ℂ} {f g : UnitAddCircle → ℝ} (hfg : f =ᵐ[volume] g) :
    circleMultiplier m f = circleMultiplier m g := by
  have hcoeff := circleFourierCoeff_congr_ae hfg
  classical
  rw [circleMultiplier_def, circleMultiplier_def]
  have hiff : MemCircleMultiplierDomain m f ↔ MemCircleMultiplierDomain m g :=
    ⟨fun h ↦ h.congr_ae hfg, fun h ↦ h.congr_ae hfg.symm⟩
  by_cases hm : MemCircleMultiplierDomain m f
  · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm), hcoeff]
  · rw [ite_eq_right hm, ite_eq_right (fun h ↦ hm (hiff.mpr h))]

/-- Joint Borel measurability of slicewise `circleMultiplier m` for jointly measurable profiles. -/
theorem measurable_circleMultiplier_prod {Z : Type*} [MeasurableSpace Z] (m : ℤ → ℂ)
    {f : UnitAddCircle × Z → ℝ} (hf : Measurable f) :
    Measurable fun q : UnitAddCircle × Z ↦ circleMultiplier m (fun x ↦ f (x, q.2)) q.1 := by
  have hfC : StronglyMeasurable fun q : UnitAddCircle × Z ↦ (f q : ℂ) :=
    (Complex.continuous_ofReal.measurable.comp hf).stronglyMeasurable
  have hc (k : ℤ) : Measurable fun z : Z ↦ m k * circleFourierCoeff (fun x ↦ f (x, z)) k := by
    have hint : StronglyMeasurable fun z : Z ↦
        ∫ x : UnitAddCircle, AddCircle.fourier (T := 1) (-k) x * (f (x, z) : ℂ) ∂haarAddCircle :=
      (((AddCircle.fourier (T := 1) (-k)).continuous.measurable.comp
        measurable_fst).stronglyMeasurable.mul hfC).integral_prod_left'
    have hcoeff : (fun z : Z ↦ m k * circleFourierCoeff (fun x ↦ f (x, z)) k) =
        fun z ↦ m k *
          ∫ x : UnitAddCircle,
            AddCircle.fourier (T := 1) (-k) x * (f (x, z) : ℂ) ∂haarAddCircle := by
      ext z; simp [circleFourierCoeff_def, AddCircle.fourierCoeff]
    rw [hcoeff]
    exact measurable_const.mul hint.measurable
  have hnorm_sum : Measurable fun z : Z ↦
      ∑' k : ℤ, ENNReal.ofReal (‖m k * circleFourierCoeff (fun x ↦ f (x, z)) k‖ ^ 2) :=
    Measurable.tsum fun k ↦ ((hc k).norm.pow_const 2).ennreal_ofReal
  have hdom_meas : MeasurableSet {z : Z | MemCircleMultiplierDomain m (fun x ↦ f (x, z))} := by
    have heq : {z : Z | MemCircleMultiplierDomain m (fun x ↦ f (x, z))} =
        (fun z : Z ↦
          ∑' k : ℤ, ENNReal.ofReal (‖m k * circleFourierCoeff (fun x ↦ f (x, z)) k‖ ^ 2)) ⁻¹'
          ({⊤}ᶜ) := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, memCircleMultiplierDomain_iff,
        memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
        Real.rpow_two]
      exact (tsum_ofReal_ne_top_iff_summable fun _ ↦ sq_nonneg _).symm
    rw [heq]
    exact hnorm_sum (measurableSet_singleton ⊤).compl
  let D : Set (UnitAddCircle × Z) :=
    Prod.snd ⁻¹' {z : Z | MemCircleMultiplierDomain m (fun x ↦ f (x, z))}
  have hD : MeasurableSet D := measurable_snd hdom_meas
  have heq_fn : (fun q : UnitAddCircle × Z ↦ circleMultiplier m (fun x ↦ f (x, q.2)) q.1) =
      D.indicator (fun q ↦
        circleL2Synth (fun k ↦ m k * circleFourierCoeff (fun x ↦ f (x, q.2)) k) q.1) := by
    ext q
    by_cases hm : MemCircleMultiplierDomain m (fun x ↦ f (x, q.2))
    · have hmem : q ∈ D := hm
      rw [circleMultiplier_def, ite_eq_left hm, Set.indicator_of_mem hmem]
    · have hnot : q ∉ D := hm
      rw [circleMultiplier_def, ite_eq_right hm, Set.indicator_of_notMem hnot, Pi.zero_apply]
  rw [heq_fn]
  exact (measurable_circleL2Synth hc).indicator hD

/-- Joint `AEStronglyMeasurable` preservation of slicewise `circleMultiplier m` on product measures
`volume.prod μZ`. -/
theorem aestronglyMeasurable_circleMultiplier_prod {Z : Type*} [MeasurableSpace Z]
    {μZ : Measure Z} [SFinite μZ] (m : ℤ → ℂ) {f : UnitAddCircle × Z → ℝ}
    (hf : AEStronglyMeasurable f (volume.prod μZ)) :
    AEStronglyMeasurable
      (fun q : UnitAddCircle × Z ↦ circleMultiplier m (fun x ↦ f (x, q.2)) q.1)
      (volume.prod μZ) := by
  let f' := hf.mk f
  have hf'_meas : Measurable f' := hf.stronglyMeasurable_mk.measurable
  have hae_swap : ∀ᵐ z ∂μZ, ∀ᵐ x ∂(volume : Measure UnitAddCircle), f (x, z) = f' (x, z) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk)
  have hae_z : ∀ᵐ z ∂μZ,
      circleMultiplier m (fun x ↦ f (x, z)) = circleMultiplier m (fun x ↦ f' (x, z)) :=
    hae_swap.mono fun _ h ↦ circleMultiplier_congr_ae h
  have hae_prod : (fun q : UnitAddCircle × Z ↦ circleMultiplier m (fun x ↦ f (x, q.2)) q.1) =ᵐ[
      volume.prod μZ]
      fun q : UnitAddCircle × Z ↦ circleMultiplier m (fun x ↦ f' (x, q.2)) q.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_z] with q hq
    exact congr_fun hq q.1
  exact (measurable_circleMultiplier_prod m hf'_meas).aestronglyMeasurable.congr hae_prod.symm

/-- The periodic Fourier multiplier with the zero symbol vanishes identically. -/
@[simp, grind =] lemma circleMultiplier_zero_left (f : UnitAddCircle → ℝ) :
    circleMultiplier 0 f = 0 := by
  have hs : SummableCircleMultiplier 0 f := by rw [summableCircleMultiplier_iff]; simp
  ext x; rw [circleMultiplier_eq_re_tsum_of_summable hs x]; simp

/-- Every periodic Fourier multiplier maps the zero profile to zero. -/
@[simp, grind =] lemma circleMultiplier_zero_right (m : ℤ → ℂ) : circleMultiplier m 0 = 0 := by
  have hs : SummableCircleMultiplier m 0 := by rw [summableCircleMultiplier_iff]; simp
  ext x; rw [circleMultiplier_eq_re_tsum_of_summable hs x]; simp

private lemma circleMultiplier_const_of_zero {m : ℤ → ℂ} (hm0 : m 0 = 0) (c : ℝ) :
    circleMultiplier m (fun _ : UnitAddCircle ↦ c) = 0 := by
  have hzero (k : ℤ) : m k * circleFourierCoeff (fun _ ↦ c) k = 0 := by
    rw [circleFourierCoeff_const]; by_cases hk : k = 0 <;> simp [hk, hm0]
  ext x; rw [circleMultiplier_eq_re_tsum_of_summable (summableCircleMultiplier_const m c) x]
  simp_rw [hzero, zero_mul, tsum_zero, Complex.zero_re, Pi.zero_apply]

/-- Real scalar homogeneity $T_m(c f) = c\,T_m f$ on the $\ell^1$ summability domain. -/
theorem circleMultiplier_smul_of_summable {m : ℤ → ℂ} {f : UnitAddCircle → ℝ} (c : ℝ)
    (hs : SummableCircleMultiplier m f) :
    circleMultiplier m (c • f) = c • circleMultiplier m f := by
  ext x; rw [Pi.smul_apply, smul_eq_mul, circleMultiplier_eq_re_tsum_of_summable (hs.smul c) x,
    circleMultiplier_eq_re_tsum_of_summable hs x, show (∑' k : ℤ, m k *
      circleFourierCoeff (c • f) k * AddCircle.fourier (T := 1) k x) = (c : ℂ) * ∑' k : ℤ, m k *
      circleFourierCoeff f k * AddCircle.fourier (T := 1) k x by
      rw [← tsum_mul_left]; congr 1 with k; rw [circleFourierCoeff_smul]; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Additivity $T_m(f + g) = T_m f + T_m g$ for integrable profiles in the $\ell^1$ domain. -/
theorem circleMultiplier_add_of_summable {m : ℤ → ℂ} {f g : UnitAddCircle → ℝ}
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hsf : SummableCircleMultiplier m f) (hsg : SummableCircleMultiplier m g) :
    circleMultiplier m (f + g) = circleMultiplier m f + circleMultiplier m g := by
  ext x; rw [Pi.add_apply, circleMultiplier_eq_re_tsum_of_summable (hsf.add hf_int hg_int hsg) x,
    circleMultiplier_eq_re_tsum_of_summable hsf x, circleMultiplier_eq_re_tsum_of_summable hsg x,
    ← Complex.add_re]; congr 1
  have hcf : Summable (fun k : ℤ ↦ m k * circleFourierCoeff f k * AddCircle.fourier (T := 1) k x) :=
    Summable.of_norm (by simpa [AddCircle.fourier_apply] using hsf)
  have hcg : Summable (fun k : ℤ ↦ m k * circleFourierCoeff g k * AddCircle.fourier (T := 1) k x) :=
    Summable.of_norm (by simpa [AddCircle.fourier_apply] using hsg)
  rw [← hcf.tsum_add hcg]; congr 1 with k; rw [circleFourierCoeff_add hf_int hg_int k]; ring

/-- Continuity of `circleMultiplier m f` whenever `SummableCircleMultiplier m f` holds. -/
theorem continuous_circleMultiplier_of_summable {m : ℤ → ℂ} {f : UnitAddCircle → ℝ}
    (hs : SummableCircleMultiplier m f) : Continuous (circleMultiplier m f) := by
  rw [funext (circleMultiplier_eq_re_tsum_of_summable hs)]
  exact Complex.continuous_re.comp (continuous_tsum
    (fun k ↦ continuous_const.mul (AddCircle.fourier (T := 1) k).continuous) hs fun _ _ ↦ by simp)

private lemma conj_closed_of_fourierCoeff_symm {g : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)}
    (hsym : ∀ k : ℤ, AddCircle.fourierCoeff (g : UnitAddCircle → ℂ) (-k) =
      conj (AddCircle.fourierCoeff (g : UnitAddCircle → ℂ) k)) :
    ∀ᵐ x ∂(haarAddCircle : Measure UnitAddCircle), (Complex.re (g x) : ℂ) = g x := by
  have hg_conj : MemLp (star (g : UnitAddCircle → ℂ)) 2 haarAddCircle := (Lp.memLp g).star
  have h_eq : hg_conj.toLp _ = g := (AddCircle.fourierBasis (T := 1)).repr.injective <| by
    ext k
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
      AddCircle.fourierCoeff_congr_ae hg_conj.coeFn_toLp,
      show AddCircle.fourierCoeff (star (g : UnitAddCircle → ℂ)) k =
        conj (AddCircle.fourierCoeff (g : UnitAddCircle → ℂ) (-k)) by
        simp only [AddCircle.fourierCoeff, neg_neg, smul_eq_mul, ← integral_conj]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp), hsym k, RCLike.conj_conj]
  filter_upwards [h_eq ▸ hg_conj.coeFn_toLp] with _ hx using Complex.conj_eq_iff_re.mp hx.symm

private lemma circleFourierCoeff_re_fourierBasis_symm {u : ℤ → ℂ} (hu : Memℓp u 2)
    (hsym : ∀ k : ℤ, u (-k) = conj (u k)) (k : ℤ) :
    circleFourierCoeff (fun x : UnitAddCircle ↦
      Complex.re (((AddCircle.fourierBasis (T := 1)).repr.symm ⟨u, hu⟩ :
        Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) x)) k = u k := by
  let g := (AddCircle.fourierBasis (T := 1)).repr.symm ⟨u, hu⟩
  have hg_coeff (j : ℤ) : AddCircle.fourierCoeff (g : UnitAddCircle → ℂ) j = u j := by
    rw [← AddCircle.fourierBasis_repr]
    exact congr_arg (fun v : lp (fun _ : ℤ ↦ ℂ) 2 ↦ (v : ℤ → ℂ) j)
      ((AddCircle.fourierBasis (T := 1)).repr.apply_symm_apply ⟨u, hu⟩)
  rw [circleFourierCoeff_def,
    AddCircle.fourierCoeff_congr_ae (conj_closed_of_fourierCoeff_symm fun j ↦ by
      rw [hg_coeff (-j), hg_coeff j, hsym j]), hg_coeff]

/-- Every `circleMultiplier m f` belongs to $L^2(\mathbb{T})$. -/
theorem memLp_circleMultiplier_two (m : ℤ → ℂ) (f : UnitAddCircle → ℝ) :
    MemLp (circleMultiplier m f) 2 volume := by
  rw [volume_unitAddCircle_eq_haar]; classical
  rw [circleMultiplier_def]; split_ifs with hm
  · exact ((Lp.memLp ((AddCircle.fourierBasis (T := 1)).repr.symm ⟨_, hm⟩)).re).ae_eq
      (circleL2Synth_ae_eq_re_fourierBasis_symm hm).symm
  · exact MemLp.zero

/-- Fourier coefficients $\widehat{T_m f}(k) = m(k)\widehat{f}(k)$ for conjugate-symmetric $m$. -/
theorem circleFourierCoeff_circleMultiplier {m : ℤ → ℂ} (hmsym : ∀ k : ℤ, m (-k) = conj (m k))
    {f : UnitAddCircle → ℝ} (hmf : MemCircleMultiplierDomain m f) (k : ℤ) :
    circleFourierCoeff (circleMultiplier m f) k = m k * circleFourierCoeff f k := by
  have hae : circleMultiplier m f =ᵐ[volume] fun x : UnitAddCircle ↦
      Complex.re (((AddCircle.fourierBasis (T := 1)).repr.symm
        ⟨fun j ↦ m j * circleFourierCoeff f j, hmf⟩ :
        Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle)) x) := by
    rw [volume_unitAddCircle_eq_haar]; classical
    rw [circleMultiplier_def, ite_eq_left hmf]
    exact circleL2Synth_ae_eq_re_fourierBasis_symm hmf
  rw [congr_fun (circleFourierCoeff_congr_ae hae) k]
  exact circleFourierCoeff_re_fourierBasis_symm hmf
    (fun j ↦ by rw [hmsym j, circleFourierCoeff_neg_freq, map_mul]) k

private lemma hasSum_sq_circleFourierCoeff {f : UnitAddCircle → ℝ} (hf : MemLp f 2 volume) :
    HasSum (fun k : ℤ ↦ ‖circleFourierCoeff f k‖ ^ 2) (lpNorm f 2 volume ^ 2) := by
  rw [volume_unitAddCircle_eq_haar] at hf ⊢
  have hfC : MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) 2 haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' hf
  have hcoe : (hfC.toLp _ : UnitAddCircle → ℂ) =ᵐ[haarAddCircle] fun x ↦ (f x : ℂ) := hfC.coeFn_toLp
  have hsum := AddCircle.hasSum_sq_fourierCoeff (hfC.toLp _)
  have hcoeff : (fun k : ℤ ↦ ‖AddCircle.fourierCoeff ((hfC.toLp _) : UnitAddCircle → ℂ) k‖ ^ 2) =
      fun k : ℤ ↦ ‖circleFourierCoeff f k‖ ^ 2 := by
    ext k; rw [AddCircle.fourierCoeff_congr_ae hcoe, circleFourierCoeff]
  have hint : (∫ x : UnitAddCircle, ‖(hfC.toLp _) x‖ ^ 2 ∂haarAddCircle) =
      lpNorm f 2 haarAddCircle ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ two_ne_zero,
      Real.rpow_one]
    refine integral_congr_ae ?_; filter_upwards [hcoe] with _ hx
    rw [hx, Complex.norm_real, Real.rpow_two]
  rwa [hcoeff, hint] at hsum

/-- Parseval identity $\|f\|_{L^2(\mathbb{T})}^2 = \sum_{k \in \mathbb{Z}} \|\widehat{f}(k)\|^2$. -/
theorem lpNorm_two_sq_eq_tsum_circleFourierCoeff {f : UnitAddCircle → ℝ} (hf : MemLp f 2 volume) :
    lpNorm f 2 volume ^ 2 = ∑' k : ℤ, ‖circleFourierCoeff f k‖ ^ 2 :=
  (hasSum_sq_circleFourierCoeff hf).tsum_eq.symm

/-- Summability of $\|\widehat{f}(k)\|^2$ for any $f \in L^2(\mathbb{T})$. -/
theorem summable_sq_circleFourierCoeff {f : UnitAddCircle → ℝ} (hf : MemLp f 2 volume) :
    Summable (fun k : ℤ ↦ ‖circleFourierCoeff f k‖ ^ 2) :=
  (hasSum_sq_circleFourierCoeff hf).summable

/-- Multiplier Parseval identity $\|T_m f\|_{L^2}^2 = \sum_k \|m(k)\|^2 \|\widehat{f}(k)\|^2$. -/
theorem lpNorm_circleMultiplier_two_sq {m : ℤ → ℂ} (hmsym : ∀ k : ℤ, m (-k) = conj (m k))
    {f : UnitAddCircle → ℝ} (hmf : MemCircleMultiplierDomain m f) :
    lpNorm (circleMultiplier m f) 2 volume ^ 2 =
      ∑' k : ℤ, ‖m k‖ ^ 2 * ‖circleFourierCoeff f k‖ ^ 2 := by
  rw [lpNorm_two_sq_eq_tsum_circleFourierCoeff (memLp_circleMultiplier_two m f)]
  congr 1 with k; rw [circleFourierCoeff_circleMultiplier hmsym hmf k, norm_mul, mul_pow]

/-- Fourier symbol $(2\pi |k|)^s$ of the periodic fractional Laplacian $\Lambda_h^s$. -/
noncomputable def fracLaplacianSymbol (s : ℝ) (k : ℤ) : ℝ := (2 * Real.pi * |(k : ℝ)|) ^ s

/-- Pointwise evaluation formula for `fracLaplacianSymbol`. -/
@[simp, grind =] lemma fracLaplacianSymbol_apply (s : ℝ) (k : ℤ) :
    fracLaplacianSymbol s k = (2 * Real.pi * |(k : ℝ)|) ^ s := rfl

/-- Functional definitional equality for `fracLaplacianSymbol`. -/
lemma fracLaplacianSymbol_def (s : ℝ) :
    fracLaplacianSymbol s = fun k : ℤ ↦ (2 * Real.pi * |(k : ℝ)|) ^ s := rfl

/-- At order $s = 0$, the fractional Laplacian symbol is identically $1$. -/
@[grind =] lemma fracLaplacianSymbol_zero_order (k : ℤ) : fracLaplacianSymbol 0 k = 1 := by
  simp [fracLaplacianSymbol_apply]

/-- At nonzero order $s \ne 0$, the fractional Laplacian symbol vanishes at frequency $k = 0$. -/
@[grind =] lemma fracLaplacianSymbol_zero_freq_of_ne {s : ℝ} (hs : s ≠ 0) :
    fracLaplacianSymbol s 0 = 0 := by simp [fracLaplacianSymbol_apply, Real.zero_rpow hs]

/-- Evenness $\sigma_s(-k) = \sigma_s(k)$ of the fractional Laplacian symbol. -/
@[grind =] lemma fracLaplacianSymbol_neg (s : ℝ) (k : ℤ) :
    fracLaplacianSymbol s (-k) = fracLaplacianSymbol s k := by simp [fracLaplacianSymbol_apply]

/-- Nonnegativity $\sigma_s(k) \ge 0$ of the fractional Laplacian symbol. -/
lemma fracLaplacianSymbol_nonneg (s : ℝ) (k : ℤ) : 0 ≤ fracLaplacianSymbol s k :=
  Real.rpow_nonneg (by positivity) s

/-- Hermitian conjugate symmetry $\sigma_s(-k) = \overline{\sigma_s(k)}$ in $\mathbb{C}$. -/
lemma fracLaplacianSymbol_conj_symm (s : ℝ) (k : ℤ) :
    ((fracLaplacianSymbol s (-k) : ℝ) : ℂ) = conj ((fracLaplacianSymbol s k : ℝ) : ℂ) := by simp

/-- Multiplicative semigroup law $\sigma_{s_1}(k)\sigma_{s_2}(k) = \sigma_{s_1 + s_2}(k)$ at
nonzero frequencies $k \ne 0$. -/
lemma fracLaplacianSymbol_mul_of_ne_zero (s₁ s₂ : ℝ) {k : ℤ} (hk : k ≠ 0) :
    fracLaplacianSymbol s₁ k * fracLaplacianSymbol s₂ k = fracLaplacianSymbol (s₁ + s₂) k := by
  have hpos : 0 < 2 * Real.pi * |(k : ℝ)| := by
    have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk; positivity
  simp only [fracLaplacianSymbol_apply, Real.rpow_add hpos]

/-- Bridge from `fracLaplacianSymbol s k` to `TauCeti.sqrtNegLaplacianSymbol (k : ℝ) ^ s`. -/
theorem fracLaplacianSymbol_eq_sqrtNegLaplacianSymbol_rpow (s : ℝ) (k : ℤ) :
    fracLaplacianSymbol s k = TauCeti.sqrtNegLaplacianSymbol (k : ℝ) ^ s := by
  rw [fracLaplacianSymbol_apply, TauCeti.sqrtNegLaplacianSymbol_apply, Real.norm_eq_abs]

/-- The square of `fracLaplacianSymbol 1 k` equals `-TauCeti.laplacianSymbol (k : ℝ)`. -/
theorem sq_fracLaplacianSymbol_one_eq_neg_laplacianSymbol (k : ℤ) :
    fracLaplacianSymbol 1 k ^ 2 = -TauCeti.laplacianSymbol (k : ℝ) := by
  rw [fracLaplacianSymbol_eq_sqrtNegLaplacianSymbol_rpow, Real.rpow_one,
    TauCeti.sq_sqrtNegLaplacianSymbol]

/-- Real-order periodic fractional Laplacian $\Lambda_h^s f$ on `UnitAddCircle`. -/
noncomputable def circleFracLaplacian (s : ℝ) (f : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  circleMultiplier (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f

/-- Pointwise evaluation formula for `circleFracLaplacian`. -/
@[simp, grind =] lemma circleFracLaplacian_apply (s : ℝ) (f : UnitAddCircle → ℝ)
    (x : UnitAddCircle) :
    circleFracLaplacian s f x = circleMultiplier (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f x := rfl

/-- Functional definitional equality for `circleFracLaplacian`. -/
lemma circleFracLaplacian_def (s : ℝ) (f : UnitAddCircle → ℝ) :
    circleFracLaplacian s f = circleMultiplier (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f := rfl

/-- The periodic fractional Laplacian of the zero profile vanishes. -/
@[simp, grind =] lemma circleFracLaplacian_zero_right (s : ℝ) : circleFracLaplacian s 0 = 0 :=
  circleMultiplier_zero_right _

/-- Almost-everywhere equal profiles have identical periodic fractional Laplacians. -/
theorem circleFracLaplacian_congr_ae {s : ℝ} {f g : UnitAddCircle → ℝ} (hfg : f =ᵐ[volume] g) :
    circleFracLaplacian s f = circleFracLaplacian s g := circleMultiplier_congr_ae hfg

/-- At nonzero order $s \ne 0$, the periodic fractional Laplacian of a constant vanishes. -/
theorem circleFracLaplacian_const_of_ne_zero {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    circleFracLaplacian s (fun _ : UnitAddCircle ↦ c) = 0 :=
  circleMultiplier_const_of_zero
    (by rw [fracLaplacianSymbol_zero_freq_of_ne hs, Complex.ofReal_zero]) c

/-- Zero mean $\int_{\mathbb{T}} \Lambda_h^s f(x)\,dx = 0$ for every $s \ne 0$ and profile $f$. -/
theorem integral_circleFracLaplacian_eq_zero_of_ne_zero {s : ℝ} (hs : s ≠ 0)
    (f : UnitAddCircle → ℝ) : (∫ x : UnitAddCircle, circleFracLaplacian s f x) = 0 := by
  by_cases hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f
  · rw [circleFracLaplacian_def,
      integral_eq_re_circleFourierCoeff_zero (memLp_circleMultiplier_two _ f),
      circleFourierCoeff_circleMultiplier (fracLaplacianSymbol_conj_symm s) hdom 0,
      fracLaplacianSymbol_zero_freq_of_ne hs]; simp
  · rw [show circleFracLaplacian s f = 0 by
      classical rw [circleFracLaplacian_def, circleMultiplier_def, ite_eq_right hdom]]; simp

/-- At order $s = 0$, every $f \in L^2(\mathbb{T})$ satisfies $\Lambda_h^0 f = f$ a.e. -/
theorem circleFracLaplacian_zero_ae_eq {f : UnitAddCircle → ℝ} (hf : MemLp f 2 volume) :
    circleFracLaplacian 0 f =ᵐ[volume] f := by
  have hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol 0 k : ℂ)) f := by
    rw [memCircleMultiplierDomain_iff, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [fracLaplacianSymbol_zero_order] using summable_sq_circleFourierCoeff hf
  have h1 := memLp_circleMultiplier_two (fun k ↦ (fracLaplacianSymbol 0 k : ℂ)) f
  rw [volume_unitAddCircle_eq_haar, ← circleFracLaplacian_def] at h1
  rw [volume_unitAddCircle_eq_haar] at hf ⊢
  have hLP1 : MemLp (fun x : UnitAddCircle ↦ (circleFracLaplacian 0 f x : ℂ)) 2 haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' h1
  have hLP2 : MemLp (fun x : UnitAddCircle ↦ (f x : ℂ)) 2 haarAddCircle :=
    Complex.ofRealCLM.comp_memLp' hf
  have heqLp : hLP1.toLp _ = hLP2.toLp _ := (AddCircle.fourierBasis (T := 1)).repr.injective <| by
    ext k
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr,
      AddCircle.fourierCoeff_congr_ae hLP1.coeFn_toLp,
      AddCircle.fourierCoeff_congr_ae hLP2.coeFn_toLp,
      ← circleFourierCoeff_def, ← circleFourierCoeff_def,
      circleFracLaplacian_def, circleFourierCoeff_circleMultiplier (fracLaplacianSymbol_conj_symm 0)
        hdom k, fracLaplacianSymbol_zero_order, Complex.ofReal_one, one_mul]
  filter_upwards [hLP1.coeFn_toLp.symm.trans (heqLp ▸ hLP2.coeFn_toLp)] with _ hx
    using Complex.ofReal_injective hx

/-- Order-zero norm identity $\|\Lambda_h^0 f\|_{L^2} = \|f\|_{L^2}$ for $f \in L^2(\mathbb{T})$. -/
theorem lpNorm_circleFracLaplacian_zero_two {f : UnitAddCircle → ℝ} (hf : MemLp f 2 volume) :
    lpNorm (circleFracLaplacian 0 f) 2 volume = lpNorm f 2 volume :=
  congr_arg ENNReal.toReal (eLpNorm_congr_ae (circleFracLaplacian_zero_ae_eq hf))

/-- Sobolev inclusion $\mathcal{D}(\Lambda_h^m) \cap L^2 \subseteq \mathcal{D}(\Lambda_h^j)$. -/
theorem memCircleMultiplierDomain_fracLaplacian_of_le {j m : ℝ} (hjm : j ≤ m)
    {f : UnitAddCircle → ℝ} (hf2 : MemLp f 2 volume)
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol m k : ℂ)) f) :
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol j k : ℂ)) f := by
  rw [memCircleMultiplierDomain_iff, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    at hdom ⊢
  refine ((summable_sq_circleFourierCoeff hf2).add hdom).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun k ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]; rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne j 0 with rfl | hj0
    · simp only [fracLaplacianSymbol_zero_order, Complex.ofReal_one, one_mul,
        le_add_iff_nonneg_right]; positivity
    · simp only [fracLaplacianSymbol_zero_freq_of_ne hj0, Complex.ofReal_zero, zero_mul, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  · have hbase : 1 ≤ 2 * Real.pi * |(k : ℝ)| := by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      nlinarith [Real.two_le_pi]
    have hnorm : ‖(fracLaplacianSymbol j k : ℂ) * circleFourierCoeff f k‖ ≤
        ‖(fracLaplacianSymbol m k : ℂ) * circleFourierCoeff f k‖ := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (fracLaplacianSymbol_nonneg j k),
        Complex.norm_of_nonneg (fracLaplacianSymbol_nonneg m k)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hbase hjm) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma fracLaplacian_comp_coeff_eq {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₁₂ : s₁ + s₂ ≠ 0)
    {f : UnitAddCircle → ℝ}
    (hdom₁ : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s₁ k : ℂ)) f) (k : ℤ) :
    (fracLaplacianSymbol s₂ k : ℂ) * circleFourierCoeff (circleFracLaplacian s₁ f) k =
      (fracLaplacianSymbol (s₁ + s₂) k : ℂ) * circleFourierCoeff f k := by
  rw [circleFracLaplacian_def,
    circleFourierCoeff_circleMultiplier (fracLaplacianSymbol_conj_symm s₁) hdom₁ k]
  by_cases hk : k = 0
  · subst hk; simp [Real.zero_rpow hs₁, Real.zero_rpow hs₁₂]
  · rw [← mul_assoc, ← Complex.ofReal_mul, mul_comm (fracLaplacianSymbol s₂ k),
      fracLaplacianSymbol_mul_of_ne_zero s₁ s₂ hk]

/-- Semigroup domain transfer to $\mathcal{D}(\Lambda_h^{s_2})$ for $s_1, s_1 + s_2 \ne 0$. -/
theorem memCircleMultiplierDomain_fracLaplacian_comp {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₁₂ : s₁ + s₂ ≠ 0) {f : UnitAddCircle → ℝ}
    (hdom₁ : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s₁ k : ℂ)) f)
    (hdom₁₂ : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol (s₁ + s₂) k : ℂ)) f) :
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s₂ k : ℂ))
      (circleFracLaplacian s₁ f) := by
  rw [memCircleMultiplierDomain_iff] at hdom₁₂ ⊢
  simpa only [fracLaplacian_comp_coeff_eq hs₁ hs₁₂ hdom₁] using hdom₁₂

/-- Semigroup $L^2$ norm identity for $\Lambda_h^{s_2} \circ \Lambda_h^{s_1}$. -/
theorem lpNorm_circleFracLaplacian_comp_two_eq {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₁₂ : s₁ + s₂ ≠ 0) {f : UnitAddCircle → ℝ}
    (hdom₁ : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s₁ k : ℂ)) f)
    (hdom₁₂ : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol (s₁ + s₂) k : ℂ)) f) :
    lpNorm (circleFracLaplacian s₂ (circleFracLaplacian s₁ f)) 2 volume =
      lpNorm (circleFracLaplacian (s₁ + s₂) f) 2 volume := by
  have hdom₂ := memCircleMultiplierDomain_fracLaplacian_comp hs₁ hs₁₂ hdom₁ hdom₁₂
  refine (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp ?_
  rw [circleFracLaplacian_def s₂, circleFracLaplacian_def (s₁ + s₂),
    lpNorm_circleMultiplier_two_sq (fracLaplacianSymbol_conj_symm s₂) hdom₂,
    lpNorm_circleMultiplier_two_sq (fracLaplacianSymbol_conj_symm (s₁ + s₂)) hdom₁₂]
  congr 1 with k; simp_rw [← mul_pow, ← norm_mul, fracLaplacian_comp_coeff_eq hs₁ hs₁₂ hdom₁ k]

/-- Fourier symbol $-i\,\mathrm{sgn}(k)$ of the periodic Hilbert transform $\mathcal{H}$. -/
noncomputable def hilbertTransformSymbol (k : ℤ) : ℂ :=
  if 0 < k then -Complex.I else if k < 0 then Complex.I else 0

/-- Pointwise evaluation formula for `hilbertTransformSymbol`. -/
@[grind =] lemma hilbertTransformSymbol_apply (k : ℤ) : hilbertTransformSymbol k =
    if 0 < k then -Complex.I else if k < 0 then Complex.I else 0 := rfl

/-- Functional definitional equality for `hilbertTransformSymbol`. -/
lemma hilbertTransformSymbol_def : hilbertTransformSymbol =
    fun k : ℤ ↦ if 0 < k then -Complex.I else if k < 0 then Complex.I else 0 := rfl

/-- The periodic Hilbert transform symbol vanishes at frequency $k = 0$. -/
@[simp, grind =] lemma hilbertTransformSymbol_zero : hilbertTransformSymbol 0 = 0 := by
  simp [hilbertTransformSymbol_apply]

/-- Hermitian conjugate symmetry $\sigma_{\mathcal{H}}(-k) = \overline{\sigma_{\mathcal{H}}(k)}$. -/
lemma hilbertTransformSymbol_neg (k : ℤ) :
    hilbertTransformSymbol (-k) = conj (hilbertTransformSymbol k) := by
  rw [hilbertTransformSymbol_apply, hilbertTransformSymbol_apply]
  split_ifs with h1 h2 h3 h4 <;> first | omega | simp

/-- Unit modulus $|\sigma_{\mathcal{H}}(k)| = 1$ at every nonzero frequency $k \ne 0$. -/
lemma norm_hilbertTransformSymbol_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    ‖hilbertTransformSymbol k‖ = 1 := by
  rw [hilbertTransformSymbol_apply]
  rcases lt_trichotomy 0 k with hpos | rfl | hneg
  · simp [hpos]
  · exact (hk rfl).elim
  · simp [show ¬0 < k by omega, hneg]

/-- Uniform bound $|\sigma_{\mathcal{H}}(k)| \le 1$ across all integer frequencies $k$. -/
lemma norm_hilbertTransformSymbol_le_one (k : ℤ) : ‖hilbertTransformSymbol k‖ ≤ 1 := by
  by_cases hk : k = 0; · subst hk; simp
  exact (norm_hilbertTransformSymbol_of_ne_zero hk).le

/-- Periodic Hilbert transform $\mathcal{H} f$ on `UnitAddCircle`. -/
noncomputable def circleHilbertTransform (f : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  circleMultiplier hilbertTransformSymbol f

/-- Pointwise evaluation formula for `circleHilbertTransform`. -/
@[simp, grind =] lemma circleHilbertTransform_apply (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    circleHilbertTransform f x = circleMultiplier hilbertTransformSymbol f x := rfl

/-- Functional definitional equality for `circleHilbertTransform`. -/
lemma circleHilbertTransform_def (f : UnitAddCircle → ℝ) :
    circleHilbertTransform f = circleMultiplier hilbertTransformSymbol f := rfl

/-- The periodic Hilbert transform of the zero profile vanishes. -/
@[simp, grind =] lemma circleHilbertTransform_zero_right : circleHilbertTransform 0 = 0 :=
  circleMultiplier_zero_right _

/-- Almost-everywhere equal profiles have identical periodic Hilbert transforms. -/
theorem circleHilbertTransform_congr_ae {f g : UnitAddCircle → ℝ} (hfg : f =ᵐ[volume] g) :
    circleHilbertTransform f = circleHilbertTransform g := circleMultiplier_congr_ae hfg

private lemma hilbert_term_le (f : UnitAddCircle → ℝ) (k : ℤ) :
    ‖hilbertTransformSymbol k‖ ^ 2 * ‖circleFourierCoeff f k‖ ^ 2 ≤ ‖circleFourierCoeff f k‖ ^ 2 :=
  mul_le_of_le_one_left (sq_nonneg _)
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_hilbertTransformSymbol_le_one k) 2)

/-- Every $f \in L^2(\mathbb{T})$ lies in the $\ell^2$ multiplier domain of $\mathcal{H}$. -/
theorem memCircleMultiplierDomain_hilbert_of_memLp_two {f : UnitAddCircle → ℝ}
    (hf : MemLp f 2 volume) : MemCircleMultiplierDomain hilbertTransformSymbol f := by
  rw [memCircleMultiplierDomain_iff, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine (summable_sq_circleFourierCoeff hf).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]; exact hilbert_term_le f k

/-- $L^2(\mathbb{T})$ contraction $\|\mathcal{H} f\|_{L^2} \le \|f\|_{L^2}$ for $f \in L^2$. -/
theorem lpNorm_circleHilbertTransform_two_le {f : UnitAddCircle → ℝ} (hf : MemLp f 2 volume) :
    lpNorm (circleHilbertTransform f) 2 volume ≤ lpNorm f 2 volume := by
  have hsum := summable_sq_circleFourierCoeff hf
  refine nonneg_le_nonneg_of_sq_le_sq lpNorm_nonneg ?_; simp_rw [← sq]
  rw [circleHilbertTransform_def, lpNorm_circleMultiplier_two_sq hilbertTransformSymbol_neg
    (memCircleMultiplierDomain_hilbert_of_memLp_two hf),
    lpNorm_two_sq_eq_tsum_circleFourierCoeff hf]
  exact (hsum.of_nonneg_of_le (fun _ ↦ by positivity) (hilbert_term_le f)).tsum_le_tsum
    (hilbert_term_le f) hsum

/-- Fourier symbol $2\pi i k$ of the spectral horizontal derivative $\partial_x$. -/
noncomputable def horizDerivSymbol (k : ℤ) : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)

/-- Pointwise evaluation formula for `horizDerivSymbol`. -/
@[simp, grind =] lemma horizDerivSymbol_apply (k : ℤ) :
    horizDerivSymbol k = 2 * Real.pi * Complex.I * (k : ℂ) := rfl

/-- Functional definitional equality for `horizDerivSymbol`. -/
lemma horizDerivSymbol_def :
    horizDerivSymbol = fun k : ℤ ↦ 2 * Real.pi * Complex.I * (k : ℂ) := rfl

/-- The spectral horizontal derivative symbol vanishes at frequency $k = 0$. -/
@[grind =] lemma horizDerivSymbol_zero : horizDerivSymbol 0 = 0 := by
  simp [horizDerivSymbol_apply]

/-- Hermitian conjugate symmetry $\sigma_{\partial_x}(-k) = \overline{\sigma_{\partial_x}(k)}$. -/
lemma horizDerivSymbol_neg (k : ℤ) : horizDerivSymbol (-k) = conj (horizDerivSymbol k) := by
  simp only [horizDerivSymbol_apply, Int.cast_neg, mul_neg, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_intCast]; ring

/-- Modulus equality $|\sigma_{\partial_x}(k)| = \sigma_1(k)$ with the order-$1$ fractional
Laplacian symbol. -/
lemma norm_horizDerivSymbol (k : ℤ) : ‖horizDerivSymbol k‖ = fracLaplacianSymbol 1 k := by
  rw [horizDerivSymbol_apply, fracLaplacianSymbol_apply, Real.rpow_one, norm_mul, norm_mul,
    norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one,
    Complex.norm_intCast]

/-- Spectral horizontal derivative $\partial_x f$ on `UnitAddCircle`. -/
noncomputable def circleHorizDeriv (f : UnitAddCircle → ℝ) : UnitAddCircle → ℝ :=
  circleMultiplier horizDerivSymbol f

/-- Pointwise evaluation formula for `circleHorizDeriv`. -/
@[simp, grind =] lemma circleHorizDeriv_apply (f : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    circleHorizDeriv f x = circleMultiplier horizDerivSymbol f x := rfl

/-- Functional definitional equality for `circleHorizDeriv`. -/
lemma circleHorizDeriv_def (f : UnitAddCircle → ℝ) :
    circleHorizDeriv f = circleMultiplier horizDerivSymbol f := rfl

/-- The spectral horizontal derivative of the zero profile vanishes. -/
@[simp, grind =] lemma circleHorizDeriv_zero : circleHorizDeriv 0 = 0 :=
  circleMultiplier_zero_right _

/-- Almost-everywhere equal profiles have identical spectral horizontal derivatives. -/
theorem circleHorizDeriv_congr_ae {f g : UnitAddCircle → ℝ} (hfg : f =ᵐ[volume] g) :
    circleHorizDeriv f = circleHorizDeriv g := circleMultiplier_congr_ae hfg

/-- The spectral horizontal derivative of any constant profile vanishes on `UnitAddCircle`. -/
theorem circleHorizDeriv_const (c : ℝ) : circleHorizDeriv (fun _ : UnitAddCircle ↦ c) = 0 :=
  circleMultiplier_const_of_zero horizDerivSymbol_zero c

/-- Equivalence of the $\ell^2$ multiplier domains of $\partial_x$ and $\Lambda_h^1$. -/
theorem memCircleMultiplierDomain_horizDeriv_iff (f : UnitAddCircle → ℝ) :
    MemCircleMultiplierDomain horizDerivSymbol f ↔
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol 1 k : ℂ)) f := by
  have htwo : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memCircleMultiplierDomain_iff, memCircleMultiplierDomain_iff, memℓp_gen_iff htwo,
    memℓp_gen_iff htwo, show (fun k : ℤ ↦ ‖horizDerivSymbol k * circleFourierCoeff f k‖ ^
      (2 : ℝ≥0∞).toReal) = fun k : ℤ ↦ ‖(fracLaplacianSymbol 1 k : ℂ) * circleFourierCoeff f k‖ ^
      (2 : ℝ≥0∞).toReal by ext k; rw [norm_mul, norm_mul, norm_horizDerivSymbol,
        Complex.norm_of_nonneg (fracLaplacianSymbol_nonneg 1 k)]]

/-- Isometric $L^2$ equality $\|\partial_x f\|_{L^2} = \|\Lambda_h^1 f\|_{L^2}$. -/
theorem lpNorm_circleHorizDeriv_two_eq {f : UnitAddCircle → ℝ}
    (hdom : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol 1 k : ℂ)) f) :
    lpNorm (circleHorizDeriv f) 2 volume = lpNorm (circleFracLaplacian 1 f) 2 volume := by
  refine (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp ?_
  rw [circleHorizDeriv_def, circleFracLaplacian_def,
    lpNorm_circleMultiplier_two_sq horizDerivSymbol_neg
      ((memCircleMultiplierDomain_horizDeriv_iff f).mpr hdom),
    lpNorm_circleMultiplier_two_sq (fracLaplacianSymbol_conj_symm 1) hdom]
  congr 1 with k
  rw [norm_horizDerivSymbol, Complex.norm_of_nonneg (fracLaplacianSymbol_nonneg 1 k)]

/-- Real cosine Fourier mode $\phi_n(x) = \mathrm{Re}(e^{2\pi i n x}) = \cos(2\pi n x)$. -/
noncomputable def cosMode (n : ℤ) (x : UnitAddCircle) : ℝ := (AddCircle.fourier (T := 1) n x).re

/-- Pointwise evaluation formula for `cosMode`. -/
@[simp, grind =] lemma cosMode_apply (n : ℤ) (x : UnitAddCircle) :
    cosMode n x = (AddCircle.fourier (T := 1) n x).re := rfl

/-- Functional definitional equality for `cosMode`. -/
lemma cosMode_def (n : ℤ) :
    cosMode n = fun x : UnitAddCircle ↦ (AddCircle.fourier (T := 1) n x).re := rfl

/-- Real sine Fourier mode $\psi_n(x) = \mathrm{Im}(e^{2\pi i n x}) = \sin(2\pi n x)$. -/
noncomputable def sinMode (n : ℤ) (x : UnitAddCircle) : ℝ := (AddCircle.fourier (T := 1) n x).im

/-- Pointwise evaluation formula for `sinMode`. -/
@[simp, grind =] lemma sinMode_apply (n : ℤ) (x : UnitAddCircle) :
    sinMode n x = (AddCircle.fourier (T := 1) n x).im := rfl

/-- Functional definitional equality for `sinMode`. -/
lemma sinMode_def (n : ℤ) :
    sinMode n = fun x : UnitAddCircle ↦ (AddCircle.fourier (T := 1) n x).im := rfl

private lemma fourier_coe_unit_eq (n : ℤ) (y : ℝ) :
    AddCircle.fourier (T := 1) n (y : UnitAddCircle) =
      Real.cos (2 * Real.pi * n * y) + Real.sin (2 * Real.pi * n * y) * Complex.I := by
  rw [AddCircle.fourier_coe_apply]
  have hexp : (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) * (y : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * (n : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma integrable_const_mul_fourier (c : ℂ) (m : ℤ) :
    Integrable (fun x : UnitAddCircle ↦ c * AddCircle.fourier (T := 1) m x) haarAddCircle := by
  refine MemLp.integrable one_le_two (MemLp.of_bound
    (continuous_const.mul (AddCircle.fourier m).continuous).aestronglyMeasurable ‖c‖
    (Eventually.of_forall fun x ↦ ?_)); simp [AddCircle.fourier_apply]

private lemma fourierCoeff_pair_fourier {n : ℤ} (hn : n ≠ 0) (a b : ℂ) (k : ℤ) :
    AddCircle.fourierCoeff (T := 1) ((fun x : UnitAddCircle ↦ a * AddCircle.fourier (T := 1) n x) +
      fun x ↦ b * AddCircle.fourier (T := 1) (-n) x) k =
      if k = n then a else if k = -n then b else 0 := by
  rw [congr_fun (AddCircle.fourierCoeff_add (integrable_const_mul_fourier a n)
    (integrable_const_mul_fourier b (-n))) k, Pi.add_apply, AddCircle.fourierCoeff_const_mul,
    AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier,
    AddCircle.fourierCoeff_fourier]
  have hne : n ≠ -n := by omega
  rcases eq_or_ne k n with rfl | hkn
  · simp [hne]
  · by_cases hknn : k = -n <;> simp [hkn, hknn, hne.symm]

/-- Fourier coefficients of `cosMode n` ($n \ne 0$): $1/2$ at $\pm n$ and $0$ otherwise. -/
theorem circleFourierCoeff_cosMode {n : ℤ} (hn : n ≠ 0) (k : ℤ) :
    circleFourierCoeff (cosMode n) k =
      if k = n then (1 / 2 : ℂ) else if k = -n then (1 / 2 : ℂ) else 0 := by
  rw [circleFourierCoeff_def, show (fun x : UnitAddCircle ↦ (cosMode n x : ℂ)) =
      (fun x ↦ (1 / 2 : ℂ) * AddCircle.fourier (T := 1) n x) +
        fun x ↦ (1 / 2 : ℂ) * AddCircle.fourier (T := 1) (-n) x by
    ext x; simp only [cosMode_apply, Pi.add_apply, AddCircle.fourier_neg]
    exact Complex.ext (by simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.conj_re]; ring)
      (by simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.conj_im]; ring),
    fourierCoeff_pair_fourier hn]

/-- Fourier coefficients of `sinMode n` ($n \ne 0$): $\mp i/2$ at $\pm n$ and $0$ otherwise. -/
theorem circleFourierCoeff_sinMode {n : ℤ} (hn : n ≠ 0) (k : ℤ) :
    circleFourierCoeff (sinMode n) k =
      if k = n then -Complex.I / 2 else if k = -n then Complex.I / 2 else 0 := by
  rw [circleFourierCoeff_def, show (fun x : UnitAddCircle ↦ (sinMode n x : ℂ)) =
      (fun x ↦ (-Complex.I / 2 : ℂ) * AddCircle.fourier (T := 1) n x) +
        fun x ↦ (Complex.I / 2 : ℂ) * AddCircle.fourier (T := 1) (-n) x by
    ext x; simp only [sinMode_apply, Pi.add_apply, AddCircle.fourier_neg]
    exact Complex.ext (by simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.conj_re, Complex.conj_im]; ring)
      (by simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]; ring),
    fourierCoeff_pair_fourier hn]

private lemma summableCircleMultiplier_of_support_pair (m : ℤ → ℂ) {f : UnitAddCircle → ℝ}
    {n : ℤ} (hzero : ∀ k : ℤ, k ≠ n → k ≠ -n → circleFourierCoeff f k = 0) :
    SummableCircleMultiplier m f := by
  rw [summableCircleMultiplier_iff]
  refine summable_of_ne_finset_zero (s := {n, -n}) fun k hk ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rw [hzero k hk.1 hk.2, mul_zero, norm_zero]

private lemma circleMultiplier_apply_of_support_pair (m : ℤ → ℂ) {f : UnitAddCircle → ℝ} {n : ℤ}
    (hn : n ≠ 0) (hzero : ∀ k : ℤ, k ≠ n → k ≠ -n → circleFourierCoeff f k = 0)
    (x : UnitAddCircle) : circleMultiplier m f x =
      ((m n * circleFourierCoeff f n).re + (m (-n) * circleFourierCoeff f (-n)).re) * cosMode n x +
      (-(m n * circleFourierCoeff f n).im + (m (-n) * circleFourierCoeff f (-n)).im) *
        sinMode n x := by
  have hne : n ≠ -n := by omega
  rw [circleMultiplier_eq_re_tsum_of_summable (summableCircleMultiplier_of_support_pair m hzero) x,
    tsum_eq_sum (s := {n, -n})]
  · rw [Finset.sum_pair hne, AddCircle.fourier_neg]
    simp only [cosMode_apply, sinMode_apply, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]; ring
  · intro k hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hzero k hk.1 hk.2, mul_zero, zero_mul]

private lemma circleFourierCoeff_cosMode_eq_zero_of_ne {n k : ℤ} (hn : n ≠ 0)
    (h1 : k ≠ n) (h2 : k ≠ -n) : circleFourierCoeff (cosMode n) k = 0 := by
  simp [circleFourierCoeff_cosMode hn k, h1, h2]

private lemma circleFourierCoeff_sinMode_eq_zero_of_ne {n k : ℤ} (hn : n ≠ 0)
    (h1 : k ≠ n) (h2 : k ≠ -n) : circleFourierCoeff (sinMode n) k = 0 := by
  simp [circleFourierCoeff_sinMode hn k, h1, h2]

/-- Every nonzero cosine mode `cosMode n` lies in `SummableCircleMultiplier m` for any `m`. -/
lemma summableCircleMultiplier_cosMode (m : ℤ → ℂ) {n : ℤ} (hn : n ≠ 0) :
    SummableCircleMultiplier m (cosMode n) :=
  summableCircleMultiplier_of_support_pair m fun _ ↦ circleFourierCoeff_cosMode_eq_zero_of_ne hn

/-- Every nonzero sine mode `sinMode n` lies in `SummableCircleMultiplier m` for any `m`. -/
lemma summableCircleMultiplier_sinMode (m : ℤ → ℂ) {n : ℤ} (hn : n ≠ 0) :
    SummableCircleMultiplier m (sinMode n) :=
  summableCircleMultiplier_of_support_pair m fun _ ↦ circleFourierCoeff_sinMode_eq_zero_of_ne hn

/-- Eigenmode identity $\Lambda_h^s(\cos(2\pi n x)) = (2\pi |n|)^s \cos(2\pi n x)$ for $n \ne 0$. -/
theorem circleFracLaplacian_cosMode (s : ℝ) {n : ℤ} (hn : n ≠ 0) :
    circleFracLaplacian s (cosMode n) = fun x ↦ fracLaplacianSymbol s n * cosMode n x := by
  have hne : -n ≠ n := by omega
  ext x; rw [circleFracLaplacian_apply, circleMultiplier_apply_of_support_pair _ hn
    (fun _ ↦ circleFourierCoeff_cosMode_eq_zero_of_ne hn) x,
    circleFourierCoeff_cosMode hn n, circleFourierCoeff_cosMode hn (-n), fracLaplacianSymbol_neg]
  simp only [↓reduceIte, hne, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
    Complex.one_im]; ring

/-- Scalar cosine-mode action of `circleFracLaplacian` for $n \ne 0$. -/
lemma circleFracLaplacian_smul_cosMode (s c : ℝ) {n : ℤ} (hn : n ≠ 0) :
    circleFracLaplacian s (c • cosMode n) = (c * fracLaplacianSymbol s n) • cosMode n := by
  rw [circleFracLaplacian_def,
    circleMultiplier_smul_of_summable c (summableCircleMultiplier_cosMode _ hn),
    ← circleFracLaplacian_def, circleFracLaplacian_cosMode s hn]; ext x; simp [mul_assoc]

private lemma hilbertTransformSymbol_pos_neg {n : ℤ} (hn : 0 < n) :
    hilbertTransformSymbol n = -Complex.I ∧ hilbertTransformSymbol (-n) = Complex.I :=
  ⟨by simp [hilbertTransformSymbol_apply, hn],
    by simp [hilbertTransformSymbol_apply, hn, show ¬ n < 0 by omega]⟩

/-- Exact pointwise Hilbert action $\mathcal{H}(\cos(2\pi n x)) = \sin(2\pi n x)$ for $n > 0$. -/
theorem circleHilbertTransform_cosMode {n : ℤ} (hn : 0 < n) :
    circleHilbertTransform (cosMode n) = sinMode n := by
  have hne : -n ≠ n := by omega
  ext x; rw [circleHilbertTransform_apply, circleMultiplier_apply_of_support_pair _ hn.ne'
    (fun _ ↦ circleFourierCoeff_cosMode_eq_zero_of_ne hn.ne') x,
    circleFourierCoeff_cosMode hn.ne' n, circleFourierCoeff_cosMode hn.ne' (-n),
    (hilbertTransformSymbol_pos_neg hn).1, (hilbertTransformSymbol_pos_neg hn).2]
  simp only [↓reduceIte, hne, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
    Complex.one_im]; ring

/-- Exact pointwise Hilbert action $\mathcal{H}(\sin(2\pi n x)) = -\cos(2\pi n x)$ for $n > 0$. -/
theorem circleHilbertTransform_sinMode {n : ℤ} (hn : 0 < n) :
    circleHilbertTransform (sinMode n) = -cosMode n := by
  have hne : -n ≠ n := by omega
  ext x; rw [circleHilbertTransform_apply, circleMultiplier_apply_of_support_pair _ hn.ne'
    (fun _ ↦ circleFourierCoeff_sinMode_eq_zero_of_ne hn.ne') x,
    circleFourierCoeff_sinMode hn.ne' n, circleFourierCoeff_sinMode hn.ne' (-n),
    (hilbertTransformSymbol_pos_neg hn).1, (hilbertTransformSymbol_pos_neg hn).2]
  simp only [↓reduceIte, hne, Pi.neg_apply, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring

/-- Spectral derivative action $\partial_x(\cos(2\pi n x)) = -2\pi n \sin(2\pi n x)$ ($n \ne 0$). -/
theorem circleHorizDeriv_cosMode {n : ℤ} (hn : n ≠ 0) :
    circleHorizDeriv (cosMode n) = -(2 * Real.pi * (n : ℝ)) • sinMode n := by
  have hne : -n ≠ n := by omega
  ext x; rw [circleHorizDeriv_apply, circleMultiplier_apply_of_support_pair _ hn
    (fun _ ↦ circleFourierCoeff_cosMode_eq_zero_of_ne hn) x,
    circleFourierCoeff_cosMode hn n, circleFourierCoeff_cosMode hn (-n)]
  simp only [↓reduceIte, hne, Pi.smul_apply, smul_eq_mul, horizDerivSymbol_apply, Int.cast_neg,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    Complex.intCast_re, Complex.intCast_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat]; ring

/-- Product-to-sum identity $\phi_m \phi_n = \frac{1}{2}\phi_{n - m} + \frac{1}{2}\phi_{n + m}$. -/
lemma cosMode_mul_cosMode (m n : ℤ) :
    cosMode m * cosMode n = (1 / 2 : ℝ) • cosMode (n - m) + (1 / 2 : ℝ) • cosMode (n + m) := by
  ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cosMode_apply,
    fourier_coe_unit_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, mul_zero]
  have hc1 := Real.cos_sub (2 * Real.pi * (n : ℝ) * y) (2 * Real.pi * (m : ℝ) * y)
  have hc2 := Real.cos_add (2 * Real.pi * (n : ℝ) * y) (2 * Real.pi * (m : ℝ) * y)
  rw [show 2 * Real.pi * (n : ℝ) * y - 2 * Real.pi * (m : ℝ) * y =
      2 * Real.pi * ((n - m : ℤ) : ℝ) * y by push_cast; ring] at hc1
  rw [show 2 * Real.pi * (n : ℝ) * y + 2 * Real.pi * (m : ℝ) * y =
      2 * Real.pi * ((n + m : ℤ) : ℝ) * y by push_cast; ring] at hc2
  linarith

/-- Continuity of the cosine Fourier mode $\phi_n(x) = \cos(2\pi n x)$ on `UnitAddCircle`. -/
lemma continuous_cosMode (n : ℤ) : Continuous (cosMode n) :=
  Complex.continuous_re.comp (AddCircle.fourier (T := 1) n).continuous

/-- Continuity of the sine Fourier mode $\psi_n(x) = \sin(2\pi n x)$ on `UnitAddCircle`. -/
lemma continuous_sinMode (n : ℤ) : Continuous (sinMode n) :=
  Complex.continuous_im.comp (AddCircle.fourier (T := 1) n).continuous

/-- Every cosine Fourier mode `cosMode n` belongs to $L^p(\mathbb{T})$ for all $p$. -/
lemma memLp_cosMode (n : ℤ) (p : ℝ≥0∞) : MemLp (cosMode n) p volume :=
  MemLp.of_bound (continuous_cosMode n).aestronglyMeasurable 1 (.of_forall fun x ↦ by
    simpa [cosMode_apply, AddCircle.fourier_apply] using
      Complex.abs_re_le_norm (AddCircle.fourier (T := 1) n x))

/-- Every sine Fourier mode `sinMode n` belongs to $L^p(\mathbb{T})$ for all $p$. -/
lemma memLp_sinMode (n : ℤ) (p : ℝ≥0∞) : MemLp (sinMode n) p volume :=
  MemLp.of_bound (continuous_sinMode n).aestronglyMeasurable 1 (.of_forall fun x ↦ by
    simpa [sinMode_apply, AddCircle.fourier_apply] using
      Complex.abs_im_le_norm (AddCircle.fourier (T := 1) n x))

/-- Exact $L^2(\mathbb{T})$ norm square $\|\cos(2\pi n \cdot)\|_{L^2}^2 = 1/2$ for $n \ne 0$. -/
theorem lpNorm_cosMode_two_sq {n : ℤ} (hn : n ≠ 0) : lpNorm (cosMode n) 2 volume ^ 2 = 1 / 2 := by
  have hne : n ≠ -n := by omega
  rw [lpNorm_two_sq_eq_tsum_circleFourierCoeff (memLp_cosMode n 2), tsum_eq_sum (s := {n, -n})]
  · rw [Finset.sum_pair hne, circleFourierCoeff_cosMode hn n, circleFourierCoeff_cosMode hn (-n)]
    simp only [↓reduceIte, hne.symm]; norm_num
  · intro k hk; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [circleFourierCoeff_cosMode_eq_zero_of_ne hn hk.1 hk.2, norm_zero, sq, mul_zero]

/-- Exact $L^2(\mathbb{T})$ norm $\|\cos(2\pi n \cdot)\|_{L^2} = (\sqrt{2})^{-1}$ for $n \ne 0$. -/
theorem lpNorm_cosMode_two {n : ℤ} (hn : n ≠ 0) :
    lpNorm (cosMode n) 2 volume = (Real.sqrt 2)⁻¹ :=
  (sq_eq_sq₀ lpNorm_nonneg (by positivity)).mp ((lpNorm_cosMode_two_sq hn).trans
    (by rw [inv_pow, Real.sq_sqrt zero_le_two]; ring))

/-- Uniform norm bound $\|\cos(2\pi n \cdot)\|_{L^p(\mathbb{T})} \le 1$ for all $n$ and $p$. -/
theorem lpNorm_cosMode_le_one (n : ℤ) (p : ℝ≥0∞) : lpNorm (cosMode n) p volume ≤ 1 := by
  rcases eq_or_ne p 0 with rfl | hp; · simp
  refine (lpNorm_mono_real (memLp_const (1 : ℝ)) fun x ↦ ?_).trans_eq ?_
  · simpa [cosMode_apply, AddCircle.fourier_apply] using
      Complex.abs_re_le_norm (AddCircle.fourier (T := 1) n x)
  · rw [lpNorm_const hp (NeZero.ne _)]; simp [volume_unitAddCircle_eq_haar, Measure.real]

/-- Pointwise bound $\|g(x_0)\| \le \|g\|_{L^\infty}$ for continuous $g \in L^\infty$. -/
theorem norm_eval_le_lpNorm_top_of_continuous {g : UnitAddCircle → ℝ}
    (hg_cont : Continuous g) (hg_mem : MemLp g ∞ (volume : Measure UnitAddCircle))
    (x₀ : UnitAddCircle) : ‖g x₀‖ ≤ lpNorm g ∞ (volume : Measure UnitAddCircle) := by
  by_contra! hlt
  have hUpos : 0 < (volume : Measure UnitAddCircle) {x | lpNorm g ∞ volume < ‖g x‖} :=
    (isOpen_lt continuous_const hg_cont.norm).measure_pos volume ⟨x₀, hlt⟩
  exact hUpos.ne' (measure_mono_null (fun _ hx ↦ not_le.mpr hx)
    (ae_iff.mp (ae_le_lpNorm_exponent_top hg_mem)))

/-- Exact $L^\infty(\mathbb{T})$ norm $\|\cos(2\pi n \cdot)\|_{L^\infty(\mathbb{T})} = 1$. -/
theorem lpNorm_cosMode_top (n : ℤ) : lpNorm (cosMode n) ∞ (volume : Measure UnitAddCircle) = 1 :=
  le_antisymm (lpNorm_cosMode_le_one n ∞) <| by
    simpa [cosMode_apply] using
      norm_eval_le_lpNorm_top_of_continuous (continuous_cosMode n) (memLp_cosMode n ∞) 0

/-- Strict positivity $0 < \|\cos(2\pi n \cdot)\|_{L^p(\mathbb{T})}$ whenever $p \ne 0$. -/
lemma lpNorm_cosMode_pos (n : ℤ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    0 < lpNorm (cosMode n) p (volume : Measure UnitAddCircle) := by
  refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm fun hzero ↦ ?_)
  have hae := (lpNorm_eq_zero (memLp_cosMode n p) hp).mp hzero
  let U : Set UnitAddCircle := {x | 0 < cosMode n x}
  have hUpos : 0 < (volume : Measure UnitAddCircle) U :=
    (isOpen_lt continuous_const (continuous_cosMode n)).measure_pos volume ⟨0, by simp⟩
  have hsub : U ⊆ {x : UnitAddCircle | ¬ cosMode n x = 0} := fun _ hx hx0 ↦ ne_of_gt hx hx0
  exact hUpos.ne' (measure_mono_null hsub (ae_iff.mp hae))

/-- Zero mean $\int_{\mathbb{T}} \cos(2\pi n x)\,dx = 0$ for every nonzero $n \ne 0$. -/
theorem integral_cosMode_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ x : UnitAddCircle, cosMode n x) = 0 := by
  rw [integral_eq_re_circleFourierCoeff_zero (memLp_cosMode n 2), circleFourierCoeff_cosMode hn 0]
  simp [hn.symm, show (0 : ℤ) ≠ -n by omega]

/-- Quarter-period phase-shift identity $\sin(2\pi x) = \cos(2\pi(x - 1/4))$ on `UnitAddCircle`. -/
lemma sinMode_one_eq_cosMode_one_sub (x : UnitAddCircle) :
    sinMode 1 x = cosMode 1 (x + ((-1 / 4 : ℝ) : UnitAddCircle)) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, sinMode_apply, cosMode_apply, fourier_coe_unit_eq,
    fourier_coe_unit_eq]
  simp only [Int.cast_one, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, mul_zero, Complex.add_im, Complex.mul_im, Complex.I_im,
    mul_one, zero_add]
  rw [show 2 * Real.pi * (y + -1 / 4) = 2 * Real.pi * y - Real.pi / 2 by ring,
    Real.cos_sub_pi_div_two]; ring

/-- Norm equality $\|\sin(2\pi \cdot)\|_{L^p} = \|\cos(2\pi \cdot)\|_{L^p}$ on `UnitAddCircle`. -/
theorem lpNorm_sinMode_one_eq_lpNorm_cosMode_one (p : ℝ≥0∞) :
    lpNorm (sinMode 1) p (volume : Measure UnitAddCircle) =
      lpNorm (cosMode 1) p (volume : Measure UnitAddCircle) := by
  rw [funext sinMode_one_eq_cosMode_one_sub, volume_unitAddCircle_eq_haar]; simp only [lpNorm]
  exact congr_arg ENNReal.toReal (eLpNorm_comp_measurePreserving
    (continuous_cosMode 1).measurable.aestronglyMeasurable (measurePreserving_add_right _ _))

/-- Witness $f \in L^2(\mathbb{T})$ outside $\mathcal{D}(\Lambda_h^1)$ and $\ell^1(\mathbb{Z})$. -/
theorem exists_memLp_two_not_memCircleMultiplierDomain_fracLaplacian_one :
    ∃ f : UnitAddCircle → ℝ, MemLp f 2 volume ∧
      ¬ MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol 1 k : ℂ)) f ∧
      ¬ SummableCircleMultiplier (fun _ ↦ 1) f := by
  have htwo : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let c : ℤ → ℂ := fun k ↦ if k = 0 then 0 else (k.natAbs : ℂ)⁻¹
  have hc_neg (k : ℤ) : c (-k) = c k := by simp only [c, neg_eq_zero, Int.natAbs_neg]
  have hc_sym (k : ℤ) : c (-k) = conj (c k) := by
    rw [hc_neg]; by_cases hk : k = 0 <;> simp [c, hk]
  have hc_lp : Memℓp c 2 := by
    rw [memℓp_gen_iff htwo, summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ ↦ ‖c (n : ℤ)‖ ^ (2 : ℝ≥0∞).toReal) := by
      refine (Real.summable_nat_pow_inv.mpr one_lt_two).congr fun n ↦ ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_two]
      by_cases hn : n = 0 <;> simp [c, hn]
    exact ⟨hnat, by simp_rw [hc_neg]; exact hnat⟩
  let g : Lp ℂ 2 (haarAddCircle : Measure UnitAddCircle) :=
    (AddCircle.fourierBasis (T := 1)).repr.symm ⟨c, hc_lp⟩
  let f : UnitAddCircle → ℝ := fun x ↦ Complex.re (g x)
  have hf_coeff (k : ℤ) : circleFourierCoeff f k = c k :=
    circleFourierCoeff_re_fourierBasis_symm hc_lp hc_sym k
  refine ⟨f, by rw [volume_unitAddCircle_eq_haar]; exact (Lp.memLp g).re, ?_, ?_⟩
  · intro hdom; rw [memCircleMultiplierDomain_iff, memℓp_gen_iff htwo] at hdom
    have hsub : Summable (fun n : ℕ ↦ ‖(fracLaplacianSymbol 1 ((n + 1 : ℕ) : ℤ) : ℂ) *
        circleFourierCoeff f ((n + 1 : ℕ) : ℤ)‖ ^ (2 : ℝ≥0∞).toReal) :=
      hdom.comp_injective (Nat.cast_injective.comp (add_left_injective 1))
    have hconst : (fun n : ℕ ↦ ‖(fracLaplacianSymbol 1 ((n + 1 : ℕ) : ℤ) : ℂ) *
        circleFourierCoeff f ((n + 1 : ℕ) : ℤ)‖ ^ (2 : ℝ≥0∞).toReal) =
        fun _ : ℕ ↦ (2 * Real.pi) ^ 2 := by
      ext n; have hn0 : (((n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      have hnpos : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [ENNReal.toReal_ofNat, Real.rpow_two, hf_coeff]
      simp only [c, hn0, ↓reduceIte, Int.natAbs_natCast, fracLaplacianSymbol_apply, Real.rpow_one,
        norm_mul, norm_inv, Complex.norm_natCast, Int.cast_natCast, Nat.abs_cast]
      rw [Complex.norm_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one,
        mul_assoc, mul_inv_cancel₀ hnpos, mul_one]
    rw [hconst] at hsub; have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    exact hpi (tendsto_nhds_unique tendsto_const_nhds hsub.tendsto_atTop_zero)
  · intro hsum; rw [summableCircleMultiplier_iff] at hsum
    have hsub : Summable (fun n : ℕ ↦ ‖(1 : ℂ) * circleFourierCoeff f (n : ℤ)‖) :=
      hsum.comp_injective Nat.cast_injective
    have hharm : (fun n : ℕ ↦ ‖(1 : ℂ) * circleFourierCoeff f (n : ℤ)‖) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ := by
      ext n; rw [one_mul, hf_coeff]; by_cases hn : n = 0 <;> simp [c, hn]
    rw [hharm] at hsub; exact Real.not_summable_natCast_inv hsub

end FractionalPrimitiveEquations

end PeriodicMultiplier

