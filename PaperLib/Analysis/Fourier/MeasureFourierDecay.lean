module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Bochner.CharFun.Smooth

/-!
# Characteristic-function decay of finite measures on `ℝ`

For a finite Borel measure `μ` on `ℝ`, the asymptotic decay of its characteristic function
`charFun μ t = ∫ x, exp (t * x * I) ∂μ` as `|t| → ∞` governs the regularity and support geometry
of `μ` across three classical regimes:

1. **Polynomial decay and `C^k` inversion/occupation densities**: if
   `‖charFun μ t‖ ≤ C * |t| ^ (-β)` for `|t| ≥ T` with `(k : ℝ) + 1 < β`, then
   `t ↦ ‖t‖ ^ j * ‖charFun μ t‖` is integrable on `ℝ` for every `0 ≤ j ≤ k`, `μ.charFunDensity`
   belongs to `C^k(ℝ)`, and `μ = volume.withDensity (fun x ↦ ENNReal.ofReal (μ.charFunDensity x))`
   is absolutely continuous with respect to Lebesgue measure. Specializing to pushforward measures
   `ν.map g` yields `C^k` occupation densities from oscillatory integral bounds.
2. **Paley–Wiener obstruction to exponential decay**: a nonzero finite measure `μ` on `ℝ` with
   compact support cannot satisfy `‖charFun μ t‖ ≤ C * exp (-c * |t|)` for `|t| ≥ T` with `c > 0`;
   otherwise the Fourier inversion integral extends holomorphically to the open horizontal strip
   `{z : ℂ | |z.im| < c}` while vanishing on `(R, ∞)`, forcing `μ = 0` by the identity principle.
3. **One-sided vanishing at `+∞` and Wiener atomlessness**: Hermitian symmetry
   `charFun μ (-t) = conj (charFun μ t)` makes `Tendsto (charFun μ) atTop (𝓝 0)` equivalent to
   cocompact vanishing at infinity, and Cesàro averaging of `exp (-i t x₀) * charFun μ t` over
   `[0, T]` forces `μ {x₀} = 0` for every `x₀ : ℝ`.

Sharpness is witnessed by `Measure.dirac 0` (compact support, unit-modulus characteristic function,
atom at `0`) and `ProbabilityTheory.gaussianReal 0 1` (exponential and arbitrary-order polynomial
characteristic-function decay, smooth inversion density, non-compact support).

## Main declarations

* `MeasureTheory.Measure.integrable_charFun_of_rpow_decay` and
  `MeasureTheory.Measure.integrable_pow_mul_norm_charFun_of_rpow_decay`: weighted `L¹`
  integrability of `charFun μ` under polynomial tail decay.
* `MeasureTheory.Measure.contDiff_charFunDensity_of_rpow_decay`,
  `MeasureTheory.Measure.contDiff_top_charFunDensity_of_forall_rpow_decay`, and
  `MeasureTheory.Measure.eq_withDensity_contDiff_of_charFun_rpow_decay`: `C^k` / `C^∞` regularity
  of `μ.charFunDensity` and Lebesgue `withDensity` representation.
* `MeasureTheory.Measure.charFun_map_real`,
  `MeasureTheory.Measure.contDiff_charFunDensity_map_of_rpow_decay`, and
  `MeasureTheory.Measure.eq_withDensity_contDiff_map_of_rpow_decay`: smooth pushforward and
  occupation densities from oscillatory integral bounds.
* `MeasureTheory.Measure.isCompact_support_iff_exists_measure_Icc_compl_eq_zero`,
  `MeasureTheory.Measure.charFunDensity_eq_zero_of_gt_of_measure_Ioi_eq_zero`, and
  `MeasureTheory.Measure.ofReal_charFunDensity`: compact support characterization on `ℝ`, exterior
  vanishing of `charFunDensity`, and Hermitian reality of the inversion integral.
* `MeasureTheory.Measure.not_charFun_exp_decay_of_measure_Icc_compl_eq_zero`,
  `MeasureTheory.Measure.not_charFun_exp_decay_of_compactSupport`, and
  `MeasureTheory.Measure.not_charFun_global_exp_decay_of_compactSupport`: Paley–Wiener
  non-exponential-decay theorem for nonzero compactly supported finite measures on `ℝ`.
* `MeasureTheory.Measure.tendsto_charFun_cocompact_zero_iff_atTop`,
  `MeasureTheory.Measure.measure_singleton_eq_zero_of_tendsto_charFun_zero`, and
  `MeasureTheory.Measure.nullSingletonClass_of_tendsto_charFun_zero`: atomlessness from
  `Tendsto (charFun μ) atTop (𝓝 0)`.
* `MeasureTheory.Measure.isCompact_support_dirac_zero`,
  `MeasureTheory.Measure.not_tendsto_charFun_dirac_zero`,
  `MeasureTheory.Measure.norm_charFun_gaussianReal_zero_one_le_exp`,
  `MeasureTheory.Measure.not_isCompact_support_gaussianReal_zero_one`, and
  `MeasureTheory.Measure.contDiff_charFunDensity_gaussianReal_zero_one`: sharpness witnesses.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley (1971), Section XV.3.
* W. Rudin, *Fourier Analysis on Groups*, Interscience (1962), Section 1.7.3.
* E. M. Stein and R. Shakarchi, *Complex Analysis*, Princeton University Press (2003), Chapter 4.
* D. Geman and J. Horowitz, *Occupation densities*, Ann. Probab. 8 (1980), 1–67.
* Gaétan Leclerc, Mostafa Sabri, Tuomas Sahlsten, *Arbitrarily Fast Quantum Dispersion in
  Long-Range Crystals*, arXiv:2608.27326 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ContDiff NNReal Real Topology

namespace MeasureTheory.Measure

/-! ### Section 1: Polynomial decay and smooth inversion / occupation densities -/

section PolynomialDecay

/-- If `charFun μ` decays as `C * |t| ^ (-β)` for `|t| ≥ T` with `(k : ℝ) + 1 < β`, then every
polynomial moment `t ↦ ‖t‖ ^ j * ‖charFun μ t‖` with `j ≤ k` is integrable on `ℝ`. -/
theorem integrable_pow_mul_norm_charFun_of_rpow_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k : ℕ} {C T β : ℝ} (hβ : (k : ℝ) + 1 < β)
    (hdecay : ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * |t| ^ (-β)) {j : ℕ} (hj : j ≤ k) :
    Integrable (fun t : ℝ ↦ ‖t‖ ^ j * ‖charFun μ t‖) := by
  let M : ℝ := max T 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
  have hTM : T ≤ M := le_max_left T 1
  let g : ℝ → ℝ := fun t ↦ ‖t‖ ^ j * ‖charFun μ t‖
  have hg_cont : Continuous g :=
    (continuous_norm.pow j).mul (continuous_norm.comp continuous_charFun)
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by
    simp only [g, norm_neg, charFun_neg, RCLike.norm_conj]
  have hj_lt : (j : ℝ) - β < -1 := by
    have hjk : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
    linarith
  have h_dom : IntegrableOn (fun t : ℝ ↦ C * t ^ ((j : ℝ) - β)) (Ioi M) :=
    (integrableOn_Ioi_rpow_of_lt hj_lt hM_pos).const_mul C
  have hg_Ioi : IntegrableOn g (Ioi M) := by
    refine h_dom.mono' hg_cont.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans hM_pos ht
    have ht_abs : |t| = t := abs_of_pos ht_pos
    have hdec : ‖charFun μ t‖ ≤ C * t ^ (-β) := by
      have hT_abs : T ≤ |t| := by rw [ht_abs]; exact le_trans hTM ht.le
      simpa [ht_abs] using hdecay t hT_abs
    have hg_nonneg : 0 ≤ g t := mul_nonneg (pow_nonneg (norm_nonneg t) j) (norm_nonneg _)
    rw [Real.norm_of_nonneg hg_nonneg]
    calc
      g t = t ^ j * ‖charFun μ t‖ := by simp only [g, Real.norm_eq_abs, ht_abs]
      _ ≤ t ^ j * (C * t ^ (-β)) :=
        mul_le_mul_of_nonneg_left hdec (pow_nonneg ht_pos.le j)
      _ = C * (t ^ (j : ℝ) * t ^ (-β)) := by rw [Real.rpow_natCast]; ring
      _ = C * t ^ ((j : ℝ) - β) := by rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
  have h_right : Integrable (indicator (Ioi M) g) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg_Ioi
  have h_mid : Integrable (indicator (Icc (-M) M) g) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg_cont.continuousOn.integrableOn_Icc
  have h_left : Integrable (fun t : ℝ ↦ indicator (Ioi M) g (-t)) := h_right.comp_neg
  have h_decomp : g = (fun t : ℝ ↦ indicator (Ioi M) g (-t)) +
      indicator (Icc (-M) M) g + indicator (Ioi M) g := by
    ext t
    simp only [Pi.add_apply]
    rcases lt_or_ge t (-M) with ht_lt | ht_ge
    · have h1 : M < -t := by linarith
      have h2 : t ∉ Icc (-M) M := fun h ↦ by linarith [h.1]
      have h3 : t ∉ Ioi M := fun h ↦ by linarith [mem_Ioi.mp h]
      simp [mem_Ioi.mpr h1, h2, h3, hg_even]
    · rcases le_or_gt t M with ht_le | ht_gt
      · have h1 : -t ∉ Ioi M := fun h ↦ by linarith [mem_Ioi.mp h]
        have h2 : t ∈ Icc (-M) M := ⟨ht_ge, ht_le⟩
        have h3 : t ∉ Ioi M := not_lt.mpr ht_le
        simp [h1, h2, h3]
      · have h1 : -t ∉ Ioi M := fun h ↦ by linarith [mem_Ioi.mp h]
        have h2 : t ∉ Icc (-M) M := fun h ↦ by linarith [h.2]
        simp [h1, h2, mem_Ioi.mpr ht_gt]
  change Integrable g
  rw [h_decomp]
  exact (h_left.add h_mid).add h_right

/-- If `charFun μ` decays as `C * |t| ^ (-β)` for `|t| ≥ T` with `1 < β`, then `charFun μ` is
integrable on `ℝ`. -/
theorem integrable_charFun_of_rpow_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {C T β : ℝ} (hβ : 1 < β)
    (hdecay : ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * |t| ^ (-β)) :
    Integrable (charFun μ) := by
  have hβ0 : ((0 : ℕ) : ℝ) + 1 < β := by simpa using hβ
  have h0 := integrable_pow_mul_norm_charFun_of_rpow_decay hβ0 hdecay (le_refl 0)
  simp only [pow_zero, one_mul] at h0
  exact (integrable_norm_iff continuous_charFun.aestronglyMeasurable).mp h0

/-- A finite Borel measure on `ℝ` with integrable characteristic function is absolutely
continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_of_integrable_charFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (charFun μ)) : μ ≪ volume := by
  rw [eq_withDensity_charFunDensity h]
  exact withDensity_absolutelyContinuous volume _

/-- A finite Borel measure on `ℝ` whose characteristic function decays faster than `|t| ^ (-1)`
at infinity is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_of_charFun_rpow_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {C T β : ℝ} (hβ : 1 < β)
    (hdecay : ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * |t| ^ (-β)) :
    μ ≪ volume :=
  absolutelyContinuous_of_integrable_charFun (integrable_charFun_of_rpow_decay hβ hdecay)

/-- If `charFun μ` decays as `C * |t| ^ (-β)` for `|t| ≥ T` with `(k : ℝ) + 1 < β`, then the
Fourier inversion density `μ.charFunDensity` is `C^k` on `ℝ`. -/
theorem contDiff_charFunDensity_of_rpow_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k : ℕ} {C T β : ℝ} (hβ : (k : ℝ) + 1 < β)
    (hdecay : ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * |t| ^ (-β)) :
    ContDiff ℝ k μ.charFunDensity :=
  contDiff_charFunDensity fun _ hj ↦
    integrable_pow_mul_norm_charFun_of_rpow_decay hβ hdecay (Nat.cast_le.mp hj)

/-- If for every `k : ℕ` the characteristic function `charFun μ` satisfies a polynomial decay
bound of exponent strictly exceeding `k + 1`, then `μ.charFunDensity` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_top_charFunDensity_of_forall_rpow_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hdecay : ∀ k : ℕ, ∃ C T β : ℝ, (k : ℝ) + 1 < β ∧
      ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * |t| ^ (-β)) :
    ContDiff ℝ ∞ μ.charFunDensity := by
  rw [contDiff_infty]
  intro k
  rcases hdecay k with ⟨C, T, β, hβ, hk⟩
  exact contDiff_charFunDensity_of_rpow_decay hβ hk

/-- Polynomial characteristic-function decay of exponent `β > k + 1` simultaneously gives `C^k`
regularity of `μ.charFunDensity`, the Lebesgue density representation of `μ`, and absolute
continuity `μ ≪ volume`. -/
theorem eq_withDensity_contDiff_of_charFun_rpow_decay {μ : Measure ℝ} [IsFiniteMeasure μ]
    {k : ℕ} {C T β : ℝ} (hβ : (k : ℝ) + 1 < β)
    (hdecay : ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * |t| ^ (-β)) :
    ContDiff ℝ k μ.charFunDensity ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (μ.charFunDensity x)) ∧
      μ ≪ volume := by
  have hβ1 : 1 < β := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hint : Integrable (charFun μ) := integrable_charFun_of_rpow_decay hβ1 hdecay
  exact ⟨contDiff_charFunDensity_of_rpow_decay hβ hdecay,
    eq_withDensity_charFunDensity hint,
    absolutelyContinuous_of_integrable_charFun hint⟩

/-- Characteristic function of the pushforward measure `ν.map f` on `ℝ` expressed as an
oscillatory integral over the source space `Ω`. -/
theorem charFun_map_real {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f ν) (t : ℝ) :
    charFun (ν.map f) t = ∫ s, Complex.exp (t * f s * Complex.I) ∂ν := by
  rw [charFun_apply_real]
  exact integral_map hf (by fun_prop)

/-- Occupation-density smoothness and Lebesgue `withDensity` representation for `ν.map f` under
polynomial oscillatory-integral decay of exponent `β > k + 1`. -/
theorem eq_withDensity_contDiff_map_of_rpow_decay {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : AEMeasurable f ν)
    {k : ℕ} {C T β : ℝ} (hβ : (k : ℝ) + 1 < β)
    (hdecay : ∀ t : ℝ, T ≤ |t| →
      ‖∫ s, Complex.exp (Complex.I * t * f s) ∂ν‖ ≤ C * |t| ^ (-β)) :
    ContDiff ℝ k (ν.map f).charFunDensity ∧
      ν.map f = volume.withDensity (fun x ↦ ENNReal.ofReal ((ν.map f).charFunDensity x)) ∧
      ν.map f ≪ volume := by
  have : IsFiniteMeasure (ν.map f) := isFiniteMeasure_map ν f
  refine eq_withDensity_contDiff_of_charFun_rpow_decay (C := C) (T := T) hβ fun t ht ↦ ?_
  rw [charFun_map_real hf t]
  have heq : (fun s ↦ Complex.exp ((t : ℂ) * (f s : ℂ) * Complex.I)) =
      (fun s ↦ Complex.exp (Complex.I * (t : ℂ) * (f s : ℂ))) := by
    ext s; ring_nf
  rw [heq]
  exact hdecay t ht

/-- If the oscillatory integral `∫ s, exp (I * t * f s) ∂ν` of an a.e.-measurable observable
`f : Ω → ℝ` under a finite measure `ν` decays as `C * |t| ^ (-β)` with `(k : ℝ) + 1 < β`, then
the pushforward / occupation density `(ν.map f).charFunDensity` belongs to `C^k(ℝ)`. -/
theorem contDiff_charFunDensity_map_of_rpow_decay {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : AEMeasurable f ν)
    {k : ℕ} {C T β : ℝ} (hβ : (k : ℝ) + 1 < β)
    (hdecay : ∀ t : ℝ, T ≤ |t| →
      ‖∫ s, Complex.exp (Complex.I * t * f s) ∂ν‖ ≤ C * |t| ^ (-β)) :
    ContDiff ℝ k (ν.map f).charFunDensity :=
  (eq_withDensity_contDiff_map_of_rpow_decay hf hβ hdecay).1

end PolynomialDecay

/-! ### Section 2: Paley–Wiener obstruction to exponential decay for compact support -/

section PaleyWiener

/-- By Hermitian symmetry `charFun μ (-t) = conj (charFun μ t)`, the Fourier inversion integral
is purely real, so `(μ.charFunDensity x : ℂ)` equals the full complex inversion integral. -/
theorem ofReal_charFunDensity (μ : Measure ℝ) (x : ℝ) :
    (μ.charFunDensity x : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-(t * x * Complex.I)) * charFun μ t := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(t * x * Complex.I)) * charFun μ t
  have hconj : conj (∫ t : ℝ, f t) = ∫ t : ℝ, f t := by
    have h1 : conj (∫ t : ℝ, f t) = ∫ t : ℝ, conj (f t) := integral_conj.symm
    have h2 : (fun t : ℝ ↦ conj (f t)) = fun t : ℝ ↦ f ((-1 : ℝ) * t) := by
      ext t
      dsimp [f]
      rw [map_mul, ← Complex.exp_conj, neg_one_mul, charFun_neg]
      congr 2
      simp
    have h3 := integral_comp_mul_left f (-1 : ℝ)
    simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul] at h3
    rw [h1, h2, h3]
  have hJ_eq : ((∫ t : ℝ, f t).re : ℂ) = ∫ t : ℝ, f t := Complex.conj_eq_iff_re.mp hconj
  rw [charFunDensity_def, Complex.ofReal_mul, hJ_eq]
  push_cast
  rfl

/-- A Borel measure `μ` on `ℝ` has compact topological support `μ.support` if and only if it
concentrates on a symmetric compact interval `[-R, R]` for some `R ≥ 0`. -/
theorem isCompact_support_iff_exists_measure_Icc_compl_eq_zero {μ : Measure ℝ} :
    IsCompact μ.support ↔ ∃ R : ℝ, 0 ≤ R ∧ μ (Icc (-R) R)ᶜ = 0 := by
  constructor
  · intro hK
    rcases Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hK.isBounded with ⟨R₀, hR₀⟩
    refine ⟨max R₀ 0, le_max_right R₀ 0, ?_⟩
    have hsub : μ.support ⊆ Icc (-max R₀ 0) (max R₀ 0) := by
      calc
        μ.support ⊆ Metric.closedBall (0 : ℝ) R₀ := hR₀
        _ ⊆ Metric.closedBall (0 : ℝ) (max R₀ 0) :=
          Metric.closedBall_subset_closedBall (le_max_left R₀ 0)
        _ = Icc (-max R₀ 0) (max R₀ 0) := by simp [Real.closedBall_eq_Icc]
    exact measure_mono_null (compl_subset_compl.mpr hsub) μ.measure_compl_support
  · rintro ⟨R, _, hR⟩
    exact IsCompact.of_isClosed_subset isCompact_Icc isClosed_support
      (support_subset_of_isClosed isClosed_Icc (mem_ae_iff.mpr hR))

/-- If `μ` is finite, `charFun μ` is integrable, and `μ (Ioi R) = 0`, then the continuous
nonnegative inversion density `μ.charFunDensity` vanishes everywhere on `(R, ∞)`. -/
theorem charFunDensity_eq_zero_of_gt_of_measure_Ioi_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint : Integrable (charFun μ)) {R : ℝ} (hR : μ (Ioi R) = 0) {x₀ : ℝ} (hx₀ : R < x₀) :
    μ.charFunDensity x₀ = 0 := by
  by_contra hne
  have hpos : 0 < μ.charFunDensity x₀ :=
    lt_of_le_of_ne (charFunDensity_nonneg x₀) (Ne.symm hne)
  let δ : ℝ := μ.charFunDensity x₀ / 2
  have hδ : 0 < δ := half_pos hpos
  have hcont : Continuous μ.charFunDensity := continuous_charFunDensity
  rcases Metric.continuous_iff.mp hcont x₀ δ hδ with ⟨ε₁, hε₁, hball⟩
  let ε : ℝ := min ε₁ ((x₀ - R) / 2)
  have hε : 0 < ε := lt_min hε₁ (half_pos (sub_pos.mpr hx₀))
  let J : Set ℝ := Ioo (x₀ - ε) (x₀ + ε)
  have hJ_sub : J ⊆ Ioi R := fun y hy ↦ by
    have hε_le : ε ≤ (x₀ - R) / 2 := min_le_right _ _
    simp only [J, mem_Ioo, mem_Ioi] at hy ⊢; linarith [hy.1]
  have hμJ_zero : μ J = 0 := measure_mono_null hJ_sub hR
  have hμJ_lint : μ J = ∫⁻ y in J, ENNReal.ofReal (μ.charFunDensity y) := by
    conv_lhs => rw [eq_withDensity_charFunDensity hint]
    exact withDensity_apply _ measurableSet_Ioo
  have h_lower : ENNReal.ofReal δ * volume J ≤ μ J := by
    rw [hμJ_lint, ← setLIntegral_const]
    refine setLIntegral_mono (ENNReal.continuous_ofReal.comp hcont).measurable fun y hy ↦ ?_
    have hy_dist : dist y x₀ < ε₁ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have hε_le : ε ≤ ε₁ := min_le_left _ _
      simp only [J, mem_Ioo] at hy; constructor <;> linarith
    have hy_lt : |μ.charFunDensity y - μ.charFunDensity x₀| < δ := by
      simpa [Real.dist_eq] using hball y hy_dist
    rw [abs_lt] at hy_lt
    exact ENNReal.ofReal_le_ofReal (by dsimp [δ] at hy_lt ⊢; linarith)
  have hvol : volume J = ENNReal.ofReal (2 * ε) := by
    simp only [J, Real.volume_Ioo]; congr 1; ring
  rw [hvol, hμJ_zero, nonpos_iff_eq_zero, mul_eq_zero] at h_lower
  rcases h_lower with h1 | h2
  · exact (ENNReal.ofReal_pos.mpr hδ).ne' h1
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' h2

private theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ Real.exp (-a * |t|)) := by
  have h_right : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * |t|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht; dsimp only; rw [abs_of_pos ht]
  have h_left : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * |t|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro t ht; dsimp only; rw [abs_of_nonpos ht]; ring_nf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h_left.union h_right

private theorem integrable_abs_mul_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ |t| * Real.exp (-a * |t|)) := by
  have h_dom : Integrable (fun t : ℝ ↦ (2 / a) * Real.exp (-(a / 2) * |t|)) :=
    (integrable_exp_neg_mul_abs (half_pos ha)).const_mul (2 / a)
  have h_meas : Continuous (fun t : ℝ ↦ |t| * Real.exp (-a * |t|)) := by fun_prop
  refine h_dom.mono' h_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (Real.exp_pos _).le)]
  have h_lin : (a / 2) * |t| ≤ Real.exp ((a / 2) * |t|) :=
    le_trans (by linarith) (Real.add_one_le_exp ((a / 2) * |t|))
  have h_abs_le : |t| ≤ (2 / a) * Real.exp ((a / 2) * |t|) := by
    have ha_ne : a ≠ 0 := ha.ne'
    calc
      |t| = (2 / a) * ((a / 2) * |t|) := by field_simp
      _ ≤ (2 / a) * Real.exp ((a / 2) * |t|) :=
        mul_le_mul_of_nonneg_left h_lin (by positivity)
  calc
    |t| * Real.exp (-a * |t|)
        ≤ ((2 / a) * Real.exp ((a / 2) * |t|)) * Real.exp (-a * |t|) :=
      mul_le_mul_of_nonneg_right h_abs_le (Real.exp_pos _).le
    _ = (2 / a) * (Real.exp ((a / 2) * |t|) * Real.exp (-a * |t|)) := by ring
    _ = (2 / a) * Real.exp (-(a / 2) * |t|) := by rw [← Real.exp_add]; congr 2; ring

private def paleyWienerExt (μ : Measure ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * z)) * charFun μ t

private theorem differentiableOn_paleyWienerExt {μ : Measure ℝ} [IsFiniteMeasure μ]
    {C' c : ℝ} (hbound : ∀ t : ℝ, ‖charFun μ t‖ ≤ C' * Real.exp (-c * |t|)) :
    DifferentiableOn ℂ (paleyWienerExt μ) {z : ℂ | |z.im| < c} := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold paleyWienerExt
  refine DifferentiableAt.const_mul ?_ _
  have hz₀_lt : |z₀.im| < c := hz₀
  let r : ℝ := (c - |z₀.im|) / 2
  let c₁ : ℝ := (c + |z₀.im|) / 2
  let δ : ℝ := c - c₁
  have hr : 0 < r := half_pos (sub_pos.mpr hz₀_lt)
  have hδ : 0 < δ := by dsimp [δ, c₁]; linarith
  let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp (-(Complex.I * (t : ℂ) * z)) * charFun μ t
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    (-(Complex.I * (t : ℂ))) * Complex.exp (-(Complex.I * (t : ℂ) * z)) * charFun μ t
  have hF_norm : ∀ z ∈ Metric.ball z₀ r, ∀ t : ℝ,
      ‖F z t‖ ≤ C' * Real.exp (-δ * |t|) := by
    intro z hz t
    have hz_im : |z.im| ≤ c₁ := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
      have h2 : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have h3 : |z.im| - |z₀.im| ≤ |z.im - z₀.im| := abs_sub_abs_le_abs_sub z.im z₀.im
      dsimp [r, c₁] at h2 ⊢; linarith
    have hre : (-(Complex.I * (t : ℂ) * z)).re = t * z.im := by simp [mul_assoc]
    have hexp_le : Real.exp (t * z.im) ≤ Real.exp (c₁ * |t|) := by
      apply Real.exp_le_exp.mpr
      calc
        t * z.im ≤ |t * z.im| := le_abs_self _
        _ = |t| * |z.im| := abs_mul t z.im
        _ ≤ |t| * c₁ := mul_le_mul_of_nonneg_left hz_im (abs_nonneg t)
        _ = c₁ * |t| := mul_comm _ _
    rw [norm_mul, Complex.norm_exp, hre]
    calc
      Real.exp (t * z.im) * ‖charFun μ t‖
          ≤ Real.exp (c₁ * |t|) * (C' * Real.exp (-c * |t|)) :=
        mul_le_mul hexp_le (hbound t) (norm_nonneg _) (Real.exp_pos _).le
      _ = C' * (Real.exp (c₁ * |t|) * Real.exp (-c * |t|)) := by ring
      _ = C' * Real.exp (-δ * |t|) := by rw [← Real.exp_add]; congr 2; dsimp [δ]; ring
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) volume := fun z ↦
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * z))).mul continuous_charFun).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      (-(Complex.I * (t : ℂ))) *
        Complex.exp (-(Complex.I * (t : ℂ) * z₀))).mul continuous_charFun).aestronglyMeasurable
  have hF_int : Integrable (F z₀) volume :=
    ((integrable_exp_neg_mul_abs hδ).const_mul C').mono' (hF_meas z₀)
      (ae_of_all _ (hF_norm z₀ (Metric.mem_ball_self hr)))
  have h_deriv_bound : Integrable (fun t : ℝ ↦ C' * (|t| * Real.exp (-δ * |t|))) volume :=
    (integrable_abs_mul_exp_neg_mul_abs hδ).const_mul C'
  have h_deriv : ∀ t : ℝ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (F · t) (F' z t) z := by
    intro t z _
    have hlin : HasDerivAt (fun w : ℂ ↦ -(Complex.I * (t : ℂ)) * w)
        (-(Complex.I * (t : ℂ))) z := by
      simpa using (hasDerivAt_id z).const_mul (-(Complex.I * (t : ℂ)))
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(Complex.I * (t : ℂ) * w)))
        (Complex.exp (-(Complex.I * (t : ℂ) * z)) * (-(Complex.I * (t : ℂ)))) z := by
      simpa [mul_assoc] using hlin.cexp
    convert hexp.mul_const (charFun μ t) using 1; dsimp [F']; ring
  have h_le : ∀ t : ℝ, ∀ z ∈ Metric.ball z₀ r,
      ‖F' z t‖ ≤ C' * (|t| * Real.exp (-δ * |t|)) := by
    intro t z hz
    have hcoef : ‖-(Complex.I * (t : ℂ))‖ = |t| := by simp
    calc
      ‖F' z t‖ = ‖-(Complex.I * (t : ℂ))‖ * ‖F z t‖ := by dsimp [F', F]; rw [mul_assoc, norm_mul]
      _ = |t| * ‖F z t‖ := by rw [hcoef]
      _ ≤ |t| * (C' * Real.exp (-δ * |t|)) :=
        mul_le_mul_of_nonneg_left (hF_norm z hz t) (abs_nonneg t)
      _ = C' * (|t| * Real.exp (-δ * |t|)) := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    (Eventually.of_forall hF_meas) hF_int hF'_meas (ae_of_all _ h_le) h_deriv_bound
    (ae_of_all _ h_deriv)).2.differentiableAt

/-- **Paley–Wiener non-exponential-decay theorem** (interval-complement form): a nonzero finite
Borel measure `μ` on `ℝ` supported in `[-R, R]` cannot have characteristic function decaying
faster than `exp (-c * |t|)` (`c > 0`) for large `|t|`. -/
theorem not_charFun_exp_decay_of_measure_Icc_compl_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0) :
    ¬ ∃ C c T : ℝ, 0 < c ∧ ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * Real.exp (-c * |t|) := by
  rintro ⟨C, c, T, hc, hdecay⟩
  let T₀ : ℝ := max T 0
  let C' : ℝ := max C (μ.real univ * Real.exp (c * T₀))
  have hbound : ∀ t : ℝ, ‖charFun μ t‖ ≤ C' * Real.exp (-c * |t|) := by
    intro t
    rcases le_or_gt T₀ |t| with ht | ht
    · exact le_trans (hdecay t (le_trans (le_max_left T 0) ht))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hexp1 : 1 ≤ Real.exp (c * T₀) * Real.exp (-c * |t|) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [ht.le]
      calc
        ‖charFun μ t‖ ≤ μ.real univ := norm_charFun_le t
        _ = μ.real univ * 1 := (mul_one _).symm
        _ ≤ μ.real univ * (Real.exp (c * T₀) * Real.exp (-c * |t|)) :=
          mul_le_mul_of_nonneg_left hexp1 measureReal_nonneg
        _ = (μ.real univ * Real.exp (c * T₀)) * Real.exp (-c * |t|) := by ring
        _ ≤ C' * Real.exp (-c * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hint : Integrable (charFun μ) :=
    ((integrable_exp_neg_mul_abs hc).const_mul C').mono'
      continuous_charFun.aestronglyMeasurable (ae_of_all _ hbound)
  have hIoi_sub : Ioi R ⊆ (Icc (-R) R)ᶜ := fun x hx hmem ↦ not_lt_of_ge hmem.2 hx
  have hIoi_zero : μ (Ioi R) = 0 := measure_mono_null hIoi_sub hR
  let U : Set ℂ := {z : ℂ | |z.im| < c}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conv : Convex ℝ U := by
    have h_eq : U = Complex.imLm ⁻¹' Metric.ball (0 : ℝ) c := by ext z; simp [U]
    rw [h_eq]
    exact (convex_ball (0 : ℝ) c).linear_preimage Complex.imLm
  have hG_anal : AnalyticOnNhd ℂ (paleyWienerExt μ) U :=
    (differentiableOn_paleyWienerExt hbound).analyticOnNhd hU_open
  have hG_real : ∀ x : ℝ, paleyWienerExt μ (x : ℂ) = (μ.charFunDensity x : ℂ) := by
    intro x
    rw [ofReal_charFunDensity, paleyWienerExt]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; congr 2; ring_nf
  let z₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ U := by simp [U, z₀, hc]
  have h_freq : ∃ᶠ z in 𝓝[≠] z₀, paleyWienerExt μ z = 0 := by
    let seq : ℕ → ℂ := fun n ↦ ((R + 1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h_lim_real : Tendsto (fun n : ℕ ↦ R + 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (R + 1)) := by
      simpa using tendsto_const_nhds.add h_inv
    have h_lim : Tendsto seq atTop (𝓝 z₀) :=
      (Complex.continuous_ofReal.tendsto (R + 1)).comp h_lim_real
    have h_ne : ∀ n : ℕ, seq n ≠ z₀ := fun n h_eq ↦ by
      have h_re := congrArg Complex.re h_eq
      simp only [seq, z₀, Complex.ofReal_re] at h_re
      have h_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    have h_nhdsWithin : Tendsto seq atTop (𝓝[≠] z₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq h_lim
        (Eventually.of_forall h_ne)
    refine h_nhdsWithin.frequently (Frequently.of_forall fun n ↦ ?_)
    have hgt : R < R + 1 + ((n : ℝ) + 1)⁻¹ := by
      have h_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    rw [hG_real, charFunDensity_eq_zero_of_gt_of_measure_Ioi_eq_zero hint hIoi_zero hgt,
      Complex.ofReal_zero]
  have hG_zero : EqOn (paleyWienerExt μ) 0 U :=
    hG_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conv.isPreconnected hz₀_mem h_freq
  have hdens_zero : ∀ x : ℝ, μ.charFunDensity x = 0 := fun x ↦ by
    have hxU : (x : ℂ) ∈ U := by simp [U, hc]
    exact Complex.ofReal_eq_zero.mp ((hG_real x).symm.trans (hG_zero hxU))
  have hμ_zero : μ = 0 := by rw [eq_withDensity_charFunDensity hint]; simp [hdens_zero]
  exact hμ hμ_zero

/-- **Paley–Wiener non-exponential-decay theorem** for compactly supported finite Borel measures:
if `μ` is finite, nonzero, and `IsCompact μ.support`, its characteristic function cannot satisfy
an exponential decay bound `‖charFun μ t‖ ≤ C * exp (-c * |t|)` for `|t| ≥ T` with `c > 0`. -/
theorem not_charFun_exp_decay_of_compactSupport {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (hsupp : IsCompact μ.support) :
    ¬ ∃ (C c T : ℝ), 0 < C ∧ 0 < c ∧ 0 ≤ T ∧
      ∀ t : ℝ, T ≤ |t| → ‖charFun μ t‖ ≤ C * Real.exp (-c * |t|) := by
  rcases isCompact_support_iff_exists_measure_Icc_compl_eq_zero.mp hsupp with ⟨R, _, hR⟩
  rintro ⟨C, c, T, _, hc, _, hdecay⟩
  exact not_charFun_exp_decay_of_measure_Icc_compl_eq_zero hμ hR ⟨C, c, T, hc, hdecay⟩

/-- Global (`T = 0`) corollary of `not_charFun_exp_decay_of_compactSupport`: no nonzero compactly
supported finite measure on `ℝ` satisfies `‖charFun μ t‖ ≤ C * exp (-c * |t|)` for all `t : ℝ`
with `C > 0` and `c > 0`. -/
theorem not_charFun_global_exp_decay_of_compactSupport {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (hsupp : IsCompact μ.support) :
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, ‖charFun μ t‖ ≤ C * Real.exp (-c * |t|) := by
  rintro ⟨C, c, hC, hc, hdecay⟩
  exact not_charFun_exp_decay_of_compactSupport hμ hsupp
    ⟨C, c, 0, hC, hc, le_refl 0, fun t _ ↦ hdecay t⟩

end PaleyWiener

/-! ### Section 3: One-sided vanishing of `charFun` at `+∞` and Wiener atomlessness -/

section WienerAtomlessness

/-- By Hermitian symmetry `charFun μ (-t) = conj (charFun μ t)`, cocompact vanishing of `charFun μ`
at infinity is equivalent to one-sided vanishing as `t → +∞`. -/
theorem tendsto_charFun_cocompact_zero_iff_atTop (μ : Measure ℝ) :
    Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) ↔ Tendsto (charFun μ) atTop (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hconj : Tendsto (fun t : ℝ ↦ conj (charFun μ (-t))) atBot (𝓝 (conj (0 : ℂ))) :=
    (Complex.continuous_conj.tendsto 0).comp (h.comp tendsto_neg_atBot_atTop)
  simpa [charFun_neg] using hconj

/-- **Wiener / Riemann–Lebesgue atomlessness**: if `μ` is a finite Borel measure on `ℝ` whose
characteristic function tends to `0` as `t → +∞`, then every singleton `{x₀}` has `μ`-measure
zero. -/
theorem measure_singleton_eq_zero_of_tendsto_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlim : Tendsto (fun t : ℝ ↦ charFun μ t) atTop (𝓝 0)) (x₀ : ℝ) :
    μ {x₀} = 0 := by
  let Tseq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hT_pos : ∀ n : ℕ, 0 < Tseq n := fun n ↦ by dsimp [Tseq]; positivity
  let k : ℕ → ℝ → ℂ := fun n y ↦
    (Tseq n : ℂ)⁻¹ * ∫ t in Icc (0 : ℝ) (Tseq n), Complex.exp (((t * (y - x₀) : ℝ) : ℂ) * I)
  let lhs : ℕ → ℂ := fun n ↦
    (Tseq n : ℂ)⁻¹ * ∫ t in Icc (0 : ℝ) (Tseq n),
      Complex.exp (-(t * x₀ * I)) * charFun μ t
  have h_fubini : ∀ n : ℕ, lhs n = ∫ y : ℝ, k n y ∂μ := by
    intro n
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (Tseq n))
    have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    let H : ℝ → ℝ → ℂ := fun t y ↦ Complex.exp (((t * (y - x₀) : ℝ) : ℂ) * I)
    have hH_cont : Continuous (Function.uncurry H) := by
      change Continuous (fun p : ℝ × ℝ ↦ Complex.exp (((p.1 * (p.2 - x₀) : ℝ) : ℂ) * I))
      fun_prop
    have hH_int : Integrable (Function.uncurry H) (ν.prod μ) :=
      (integrable_const (1 : ℝ)).mono' hH_cont.aestronglyMeasurable
        (ae_of_all _ fun p ↦ (Complex.norm_exp_ofReal_mul_I (p.1 * (p.2 - x₀))).le)
    have h_swap := integral_integral_swap hH_int
    have h_left_eq : (∫ t : ℝ, (∫ y : ℝ, H t y ∂μ) ∂ν) =
        ∫ t in Icc (0 : ℝ) (Tseq n), Complex.exp (-(t * x₀ * I)) * charFun μ t := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hsplit : (fun y : ℝ ↦ H t y) =
          fun y : ℝ ↦ Complex.exp (-(t * x₀ * I)) * Complex.exp (t * y * I) := by
        ext y; dsimp [H]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only
      rw [hsplit, integral_const_mul, ← charFun_apply_real]
    dsimp [lhs, k]
    rw [← h_left_eq, h_swap, ← integral_const_mul]
  have hlhs : Tendsto lhs atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε) with ⟨M₀, hM₀⟩
    let M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
    let B : ℝ := M * μ.real univ
    have h_B_div : Tendsto (fun n : ℕ ↦ B / Tseq n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rcases (Metric.tendsto_atTop.mp h_B_div) (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
    rcases exists_nat_gt M with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
    have hMT : M ≤ Tseq n := by
      have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right N₁ N₂) hn)
      dsimp [Tseq]; linarith
    have hTp : 0 < Tseq n := hT_pos n
    let φ : ℝ → ℂ := fun t ↦ Complex.exp (-(t * x₀ * I)) * charFun μ t
    have hφ_cont : Continuous φ :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t * x₀ * I))).mul continuous_charFun
    have hφ_norm : ∀ t : ℝ, ‖φ t‖ = ‖charFun μ t‖ := norm_cexp_mul_charFun x₀
    have h_int_bound : ‖∫ t in Icc (0 : ℝ) (Tseq n), φ t‖ ≤ B + (Tseq n - M) * (ε / 2) := by
      have h_disj : Disjoint (Icc (0 : ℝ) M) (Ioc M (Tseq n)) :=
        disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
      rw [← Icc_union_Ioc_eq_Icc hM_nonneg hMT,
        setIntegral_union h_disj measurableSet_Ioc hφ_cont.continuousOn.integrableOn_Icc
          (hφ_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
      have hb1 : ‖∫ t in Icc (0 : ℝ) M, φ t‖ ≤ B := by
        calc
          ‖∫ t in Icc (0 : ℝ) M, φ t‖ ≤ μ.real univ * volume.real (Icc (0 : ℝ) M) :=
            norm_setIntegral_le_of_norm_le_const (by simp) fun t _ ↦
              hφ_norm t ▸ norm_charFun_le t
          _ = B := by simp [B, Real.volume_real_Icc_of_le hM_nonneg]; ring
      have hb2 : ‖∫ t in Ioc M (Tseq n), φ t‖ ≤ (Tseq n - M) * (ε / 2) := by
        calc
          ‖∫ t in Ioc M (Tseq n), φ t‖ ≤ (ε / 2) * volume.real (Ioc M (Tseq n)) := by
            refine norm_setIntegral_le_of_norm_le_const (by simp) fun t ht ↦ ?_
            rw [hφ_norm]
            exact dist_zero_right (charFun μ t) ▸
              (hM₀ t (le_trans (le_max_left M₀ 0) ht.1.le)).le
          _ = (Tseq n - M) * (ε / 2) := by simp [Real.volume_real_Ioc_of_le hMT]; ring
      exact le_trans (norm_add_le _ _) (add_le_add hb1 hb2)
    rw [dist_zero_right]
    have h_norm_lhs : ‖lhs n‖ ≤ B / Tseq n + ε / 2 := by
      dsimp [lhs]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTp.le]
      calc
        (Tseq n)⁻¹ * ‖∫ t in Icc (0 : ℝ) (Tseq n), φ t‖
            ≤ (Tseq n)⁻¹ * (B + (Tseq n - M) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr hTp.le)
        _ ≤ (Tseq n)⁻¹ * (B + Tseq n * (ε / 2)) := by gcongr; nlinarith
        _ = B / Tseq n + ε / 2 := by field_simp [hTp.ne']
    have hd := hN₁ n hn₁
    rw [Real.dist_eq, sub_zero] at hd
    linarith [le_abs_self (B / Tseq n)]
  have hk_meas : ∀ n : ℕ, AEStronglyMeasurable (k n) μ := by
    intro n
    have h_joint : Measurable (fun p : ℝ × ℝ ↦
        Complex.exp (((p.2 * (p.1 - x₀) : ℝ) : ℂ) * I)) := by fun_prop
    exact ((h_joint.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc (0 : ℝ) (Tseq n)))).const_mul (Tseq n : ℂ)⁻¹).aestronglyMeasurable
  have hk_bound : ∀ n : ℕ, ∀ y : ℝ, ‖k n y‖ ≤ 1 := by
    intro n y
    have hTp : 0 < Tseq n := hT_pos n
    dsimp [k]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTp.le]
    have h_int_le : ‖∫ t in Icc (0 : ℝ) (Tseq n),
        Complex.exp (((t * (y - x₀) : ℝ) : ℂ) * I)‖ ≤ Tseq n := by
      calc
        ‖∫ t in Icc (0 : ℝ) (Tseq n), Complex.exp (((t * (y - x₀) : ℝ) : ℂ) * I)‖
            ≤ 1 * volume.real (Icc (0 : ℝ) (Tseq n)) :=
          norm_setIntegral_le_of_norm_le_const (by simp) fun t _ ↦
            (Complex.norm_exp_ofReal_mul_I (t * (y - x₀))).le
        _ = Tseq n := by simp [Real.volume_real_Icc_of_le hTp.le]
    calc
      (Tseq n)⁻¹ * ‖∫ t in Icc (0 : ℝ) (Tseq n),
          Complex.exp (((t * (y - x₀) : ℝ) : ℂ) * I)‖
          ≤ (Tseq n)⁻¹ * Tseq n :=
        mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hTp.le)
      _ = 1 := inv_mul_cancel₀ hTp.ne'
  have hk_lim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ k n y) atTop
      (𝓝 (indicator ({x₀} : Set ℝ) (fun _ ↦ (1 : ℂ)) y)) := by
    intro y
    by_cases hy : y = x₀
    · subst hy
      have h_one : ∀ n : ℕ, k n y = 1 := fun n ↦ by
        have hTp : 0 < Tseq n := hT_pos n
        dsimp [k]
        simp only [sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          setIntegral_const, Real.volume_real_Icc_of_le hTp.le, sub_zero, Complex.real_smul,
          mul_one]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hTp.ne')
      simp [h_one]
    · simp only [indicator_of_notMem (mem_singleton_iff.not.mpr hy)]
      let a : ℝ := y - x₀
      have haC : (a : ℂ) * I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hy)) Complex.I_ne_zero
      have h_ftc : ∀ n : ℕ, ∫ t in Icc (0 : ℝ) (Tseq n),
          Complex.exp (((t * a : ℝ) : ℂ) * I) =
          (Complex.exp (((Tseq n * a : ℝ) : ℂ) * I) - 1) / ((a : ℂ) * I) := by
        intro n
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hT_pos n).le]
        let F : ℝ → ℂ := fun t ↦ Complex.exp (((t * a : ℝ) : ℂ) * I) / ((a : ℂ) * I)
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Tseq n),
            HasDerivAt F (Complex.exp (((x * a : ℝ) : ℂ) * I)) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ ↦ (((t * a : ℝ) : ℂ) * I)) ((a : ℂ) * I) x := by
            have h_real : HasDerivAt (fun t : ℝ ↦ t * a) a x := by
              simpa using (hasDerivAt_id x).mul_const a
            simpa using h_real.ofReal_comp.mul_const I
          have h2 : HasDerivAt F
              (Complex.exp (((x * a : ℝ) : ℂ) * I) * ((a : ℂ) * I) / ((a : ℂ) * I)) x :=
            h1.cexp.div_const ((a : ℂ) * I)
          rwa [mul_div_cancel_right₀ _ haC] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        simp [F, sub_div]
      have h_norm_k : ∀ n : ℕ, ‖k n y‖ ≤ (2 / |a|) / Tseq n := by
        intro n
        have hTp : 0 < Tseq n := hT_pos n
        change ‖(Tseq n : ℂ)⁻¹ * ∫ t in Icc (0 : ℝ) (Tseq n),
          Complex.exp (((t * a : ℝ) : ℂ) * I)‖ ≤ (2 / |a|) / Tseq n
        rw [h_ftc n, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTp.le, norm_div]
        have h_num : ‖Complex.exp (((Tseq n * a : ℝ) : ℂ) * I) - 1‖ ≤ 2 := by
          calc
            ‖Complex.exp (((Tseq n * a : ℝ) : ℂ) * I) - 1‖
                ≤ ‖Complex.exp (((Tseq n * a : ℝ) : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I (Tseq n * a), norm_one]
            _ = 2 := by norm_num
        have h_den : ‖(a : ℂ) * I‖ = |a| := by simp
        rw [h_den]
        calc
          (Tseq n)⁻¹ * (‖Complex.exp (((Tseq n * a : ℝ) : ℂ) * I) - 1‖ / |a|)
              ≤ (Tseq n)⁻¹ * (2 / |a|) := by gcongr
          _ = (2 / |a|) / Tseq n := by ring
      exact squeeze_zero_norm h_norm_k
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hrhs : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, k n y ∂μ) atTop
      (𝓝 (∫ y : ℝ, indicator ({x₀} : Set ℝ) (fun _ ↦ (1 : ℂ)) y ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall hk_meas)
      (Eventually.of_forall fun n ↦ ae_of_all _ (hk_bound n))
      (integrable_const (1 : ℝ)) (ae_of_all _ hk_lim)
  have hrhs' : Tendsto lhs atTop (𝓝 ((μ.real {x₀} : ℝ) : ℂ)) := by
    have h_ind : (∫ y : ℝ, indicator ({x₀} : Set ℝ) (fun _ ↦ (1 : ℂ)) y ∂μ) =
        ((μ.real {x₀} : ℝ) : ℂ) := by
      rw [integral_indicator_const _ (measurableSet_singleton x₀)]; simp
    rw [h_ind] at hrhs
    simpa [funext h_fubini] using hrhs
  have h_real_zero : μ.real {x₀} = 0 :=
    Complex.ofReal_eq_zero.mp (tendsto_nhds_unique hrhs' hlhs)
  exact (measureReal_eq_zero_iff (h := measure_ne_top μ {x₀})).mp h_real_zero

/-- Typeclass form of `measure_singleton_eq_zero_of_tendsto_charFun_zero`: a finite Borel measure
on `ℝ` whose characteristic function vanishes as `t → +∞` satisfies `NullSingletonClass μ`. -/
theorem nullSingletonClass_of_tendsto_charFun_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hlim : Tendsto (fun t : ℝ ↦ charFun μ t) atTop (𝓝 0)) :
    NullSingletonClass μ :=
  ⟨measure_singleton_eq_zero_of_tendsto_charFun_zero hlim⟩

end WienerAtomlessness

/-! ### Section 4: Sharpness witnesses (Dirac point mass and standard Gaussian) -/

section SharpnessWitnesses

/-- The Dirac measure `Measure.dirac (0 : ℝ)` has compact support. -/
theorem isCompact_support_dirac_zero : IsCompact (Measure.dirac (0 : ℝ)).support := by
  rw [isCompact_support_iff_exists_measure_Icc_compl_eq_zero]
  exact ⟨0, le_refl 0, by simp⟩

/-- Every frequency `t : ℝ` gives `‖charFun (Measure.dirac 0) t‖ = 1`. -/
theorem norm_charFun_dirac_zero (t : ℝ) : ‖charFun (Measure.dirac (0 : ℝ)) t‖ = 1 := by
  simp [charFun_dirac]

/-- `charFun (Measure.dirac 0)` does not tend to `0` as `t → +∞`, and `Measure.dirac 0` has an
atom of mass `1` at `0`, demonstrating sharpness of `Tendsto (charFun μ) atTop (𝓝 0)` in
`measure_singleton_eq_zero_of_tendsto_charFun_zero`. -/
theorem not_tendsto_charFun_dirac_zero :
    ¬ Tendsto (fun t : ℝ ↦ charFun (Measure.dirac (0 : ℝ)) t) atTop (𝓝 0) ∧
      (Measure.dirac (0 : ℝ)) {(0 : ℝ)} = 1 := by
  refine ⟨fun h ↦ ?_, by simp⟩
  have hnorm : Tendsto (fun t : ℝ ↦ ‖charFun (Measure.dirac (0 : ℝ)) t‖) atTop (𝓝 0) := by
    simpa using h.norm
  rw [funext norm_charFun_dirac_zero] at hnorm
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
  norm_num at h10

/-- Exact modulus of the characteristic function of the standard Gaussian probability measure
`gaussianReal 0 1`. -/
theorem norm_charFun_gaussianReal_zero_one (t : ℝ) :
    ‖charFun (gaussianReal 0 1) t‖ = Real.exp (-(t ^ 2 / 2)) := by
  rw [charFun_gaussianReal]
  have hexp : (t : ℂ) * (0 : ℝ) * I - ((1 : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2 =
      ((-(t ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.norm_exp, Complex.ofReal_re]

/-- Global exponential decay bound `‖charFun (gaussianReal 0 1) t‖ ≤ exp (1 / 2) * exp (-|t|)`
for the standard Gaussian measure on `ℝ`. -/
theorem norm_charFun_gaussianReal_zero_one_le_exp (t : ℝ) :
    ‖charFun (gaussianReal 0 1) t‖ ≤ Real.exp (1 / 2) * Real.exp (-|t|) := by
  rw [norm_charFun_gaussianReal_zero_one, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [sq_nonneg (|t| - 1), sq_abs t]

/-- The standard Gaussian measure `gaussianReal 0 1` does not have compact support, showing that
compact support cannot be dropped in `not_charFun_exp_decay_of_compactSupport`. -/
theorem not_isCompact_support_gaussianReal_zero_one :
    ¬ IsCompact (gaussianReal 0 1).support := by
  intro hK
  exact not_charFun_global_exp_decay_of_compactSupport
    (IsProbabilityMeasure.ne_zero (gaussianReal 0 1)) hK
    ⟨Real.exp (1 / 2), 1, Real.exp_pos _, zero_lt_one, fun t ↦ by
      simpa using norm_charFun_gaussianReal_zero_one_le_exp t⟩

/-- For every `k : ℕ`, `gaussianReal 0 1` satisfies polynomial characteristic-function decay of
order `k + 2 > k + 1`, witnessing that `contDiff_charFunDensity_of_rpow_decay` produces a `C^k`
inversion density on `ℝ`. -/
theorem contDiff_charFunDensity_gaussianReal_zero_one (k : ℕ) :
    ContDiff ℝ k (gaussianReal 0 1).charFunDensity := by
  let Ck : ℝ := Real.exp (1 / 2) * ((k + 2).factorial : ℝ)
  have hβ : (k : ℝ) + 1 < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
  refine contDiff_charFunDensity_of_rpow_decay (C := Ck) (T := 1) hβ fun t ht ↦ ?_
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have h_pow_pos : 0 < |t| ^ (k + 2) := pow_pos ht_pos (k + 2)
  have h_fac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h_taylor : |t| ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ Real.exp |t| :=
    Real.pow_div_factorial_le_exp |t| ht_pos.le (k + 2)
  have h_exp_inv : Real.exp (-|t|) ≤ ((k + 2).factorial : ℝ) * |t| ^ (-((k + 2 : ℕ) : ℝ)) := by
    rw [Real.exp_neg, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
    have h1 : |t| ^ (k + 2) ≤ Real.exp |t| * ((k + 2).factorial : ℝ) :=
      (div_le_iff₀ h_fac_pos).mp h_taylor
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (Real.exp_pos |t|) h_pow_pos]
    linarith [h1]
  calc
    ‖charFun (gaussianReal 0 1) t‖
        ≤ Real.exp (1 / 2) * Real.exp (-|t|) := norm_charFun_gaussianReal_zero_one_le_exp t
    _ ≤ Real.exp (1 / 2) * (((k + 2).factorial : ℝ) * |t| ^ (-((k + 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left h_exp_inv (Real.exp_pos _).le
    _ = Ck * |t| ^ (-((k + 2 : ℕ) : ℝ)) := by dsimp [Ck]; ring

end SharpnessWitnesses

end MeasureTheory.Measure

end
