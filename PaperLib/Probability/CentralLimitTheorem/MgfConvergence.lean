module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
public import PaperLib.Probability.GeneratingFunction.HarperDarroch

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.Determinacy

/-!
# Curtiss's MGF Convergence Theorem and Harper's Real-Rooted Poisson–Binomial CLT

This module proves Curtiss's continuity theorem for moment-generating functions on `ℝ`, all-order
moment, mean, and variance convergence from MGF convergence, the Gaussian affine standardization
corollary, and Harper's real-rooted generating-polynomial central limit theorem via the
Lindeberg–Feller CLT for Poisson–binomial laws.

## Main declarations

- `ProbabilityTheory.isTightMeasureSet_of_tendsto_mgf`,
  `ProbabilityTheory.tendsto_probabilityMeasure_of_tendsto_mgf`,
  `ProbabilityTheory.tendstoInDistribution_of_tendsto_mgf`: Curtiss's tightness and MGF continuity
  theorems for probability measures and random variables on `ℝ`.
- `ProbabilityTheory.tendsto_integral_pow_of_tendsto_mgf`,
  `ProbabilityTheory.tendsto_integral_id_of_tendsto_mgf`,
  `ProbabilityTheory.tendsto_variance_of_tendsto_mgf`: convergence of all polynomial moments,
  means, and variances under MGF convergence on an open neighborhood of `0`.
- `ProbabilityTheory.tendsto_gaussianReal_and_moments_of_tendsto_mgf`,
  `ProbabilityTheory.tendstoInDistribution_standardize_of_tendsto_mgf`: Gaussian specialization
  and affine standardization corollary of Curtiss's theorem.
- `ProbabilityTheory.tendstoInDistribution_poissonBinomialMeasure_of_tendsto_variance`:
  Poisson–binomial central limit theorem when total variance diverges.
- `ProbabilityTheory.polyProbMeasure`, `ProbabilityTheory.polyProbMeasure_def`,
  `ProbabilityTheory.polyProbMeasure_zero`, `ProbabilityTheory.polyProbMeasure_real_singleton`,
  `ProbabilityTheory.isProbabilityMeasure_polyProbMeasure`,
  `ProbabilityTheory.polyProbMeasure_eq_poissonBinomialMeasure_harperUnitParams`,
  `ProbabilityTheory.tendstoInDistribution_of_splits_polynomial`: discrete probability measures
  associated with nonnegative-coefficient polynomials and Harper's real-rooted polynomial CLT.
- `ProbabilityTheory.exists_tendsto_gaussianReal_binomial_half_curtiss_witness`,
  `ProbabilityTheory.exists_tendstoInDistribution_splits_polynomial_witness`: active
  `Bin(n + 1, 1/2)` non-vacuity witnesses on `Nontrivial ℝ`.

## References

* Élie de Panafieu, François Durand, *Limit Distribution of Two Skellam Distributions,
  Conditionally on Their Equality*, arXiv:2102.10835 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Polynomial Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### Curtiss's MGF Continuity, Tightness, and Moment Convergence -/

section CurtissMGF

private lemma isTightMeasureSet_of_eventually_tight {μ : ℕ → ProbabilityMeasure ℝ} {N : ℕ}
    (htail : IsTightMeasureSet { ((μ n : ProbabilityMeasure ℝ) : Measure ℝ) | n ≥ N }) :
    IsTightMeasureSet { ((μ n : ProbabilityMeasure ℝ) : Measure ℝ) | n : ℕ } := by
  have hfin : ∀ k : ℕ,
      IsTightMeasureSet { ((μ n : ProbabilityMeasure ℝ) : Measure ℝ) | n < k } := by
    intro k; induction k with
    | zero =>
      exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦
        ⟨∅, isCompact_empty, by rintro _ ⟨n, hn, _⟩; exact absurd hn (Nat.not_lt_zero _)⟩
    | succ k ih =>
      exact (ih.union (isTightMeasureSet_singleton (μ := (μ k : Measure ℝ)))).subset
        fun _ ⟨n, hn, heq⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hn).elim
          (fun h ↦ Or.inl ⟨n, h, heq⟩) (fun h ↦ Or.inr (h ▸ heq.symm))
  exact ((hfin N).union htail).subset fun _ ⟨n, hn⟩ ↦
    (lt_or_ge n N).elim (fun h ↦ Or.inl ⟨n, h, hn⟩) (fun h ↦ Or.inr ⟨n, h, hn⟩)

private lemma memLp_two_of_integrable_exp {ρ : Measure ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : Integrable (fun x ↦ Real.exp (c * x)) ρ)
    (hneg : Integrable (fun x ↦ Real.exp ((-c) * x)) ρ) : MemLp (id : ℝ → ℝ) 2 ρ :=
  memLp_of_mem_interior_integrableExpSet (mem_interior.mpr ⟨Set.Ioo (-c) c, fun _ ht ↦
    integrable_exp_mul_of_abs_le hpos hneg ((abs_lt.mpr ht).le.trans (le_abs_self _)),
    isOpen_Ioo, Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hc, hc⟩⟩) 2

private lemma half_mem_Ioo {δ : ℝ} (hδ : 0 < δ) :
    δ / 2 ∈ Set.Ioo (-δ) δ ∧ -(δ / 2) ∈ Set.Ioo (-δ) δ :=
  ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Curtiss tightness criterion**: if `μ : ℕ → ProbabilityMeasure ℝ` has eventually integrable
exponential moments on `(-δ, δ)` (`δ > 0`) and its MGFs converge on `(-δ, δ)`, then `{μ n | n}`
is tight. -/
theorem isTightMeasureSet_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (mgf id (ν : Measure ℝ) t))) :
    IsTightMeasureSet { ((μ n : ProbabilityMeasure ℝ) : Measure ℝ) | n : ℕ } := by
  let c : ℝ := δ / 2; have hc_pos : 0 < c := half_pos hδ
  obtain ⟨hc_mem, hnc_mem⟩ := half_mem_Ioo hδ
  set M₀ : ℝ := max (mgf id (ν : Measure ℝ) c + mgf id (ν : Measure ℝ) (-c) + 1) 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (by
    filter_upwards [hμ_int c hc_mem, hμ_int (-c) hnc_mem,
      ((hmgf c hc_mem).add (hmgf (-c) hnc_mem)).eventually
        (gt_mem_nhds (lt_of_lt_of_le (lt_add_one _) (le_max_left _ 1)))] with n h1 h2 h3
    exact ⟨h1, h2, h3.le⟩ : ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (c * x)) (μ n : Measure ℝ) ∧
        Integrable (fun x ↦ Real.exp (-c * x)) (μ n : Measure ℝ) ∧
        mgf id (μ n : Measure ℝ) c + mgf id (μ n : Measure ℝ) (-c) ≤ M₀)
  refine isTightMeasureSet_of_eventually_tight (N := N) ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  by_cases hε_top : ε = ⊤
  · exact ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, by rintro _ ⟨n, _, rfl⟩; simp [hε_top]⟩
  · let ε₀ : ℝ := min 1 (ε.toReal / 2)
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (half_pos (ENNReal.toReal_pos hε.ne' hε_top))
    have htend : Tendsto (fun R : ℝ ↦ Real.exp (-c * R) * M₀) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos))).mul_const M₀
    obtain ⟨R, hR_le, _⟩ :=
      ((tendsto_order.mp htend).2 ε₀ hε₀_pos |>.and (eventually_gt_atTop (0 : ℝ))).exists
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨n, hn, rfl⟩; obtain ⟨h1, h2, h3⟩ := hN n hn
    have hsub : (Set.Icc (-R) R)ᶜ ⊆ {x : ℝ | R ≤ x} ∪ {x : ℝ | x ≤ -R} := fun x hx ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
      exact hx.elim (fun h ↦ Or.inr h.le) (fun h ↦ Or.inl h.le)
    have hup : (μ n : Measure ℝ).real {x : ℝ | R ≤ x} ≤
        Real.exp (-c * R) * mgf id (μ n : Measure ℝ) c := measure_ge_le_exp_mul_mgf R hc_pos.le h1
    have hlo : (μ n : Measure ℝ).real {x : ℝ | x ≤ -R} ≤
        Real.exp (-c * R) * mgf id (μ n : Measure ℝ) (-c) := by
      simpa [neg_mul_neg] using measure_le_le_exp_mul_mgf
        (μ := (μ n : Measure ℝ)) (X := id) (-R) (neg_nonpos.mpr hc_pos.le) h2
    have hreal : (μ n : Measure ℝ).real (Set.Icc (-R) R)ᶜ ≤ ε₀ :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
        nlinarith [Real.exp_pos (-c * R)]))
    rw [← MeasureTheory.ofReal_measureReal, ← ENNReal.ofReal_toReal hε_top]
    exact ENNReal.ofReal_le_ofReal
      (hreal.trans ((min_le_right _ _).trans (half_le_self ENNReal.toReal_nonneg)))

/-- **Curtiss's theorem (`ProbabilityMeasure` weak-convergence form)**: if the MGFs of a sequence
of probability measures `μ n` on `ℝ` exist eventually on `(-δ, δ)` (`δ > 0`) and converge
pointwise on `(-δ, δ)` to the MGF of a probability measure `ν` integrable on `(-δ, δ)`, then
`μ n → ν` weakly in `ProbabilityMeasure ℝ`. -/
theorem tendsto_probabilityMeasure_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hν_int : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) (ν : Measure ℝ))
    (hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (mgf id (ν : Measure ℝ) t))) :
    Tendsto μ atTop (𝓝 ν) := by
  have h_compact : IsCompact (closure { μ n | n : ℕ }) := isCompact_closure_of_isTightMeasureSet
    (by simpa using isTightMeasureSet_of_tendsto_mgf hδ hμ_int hmgf)
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  obtain ⟨μ', -, hμ' : Tendsto μ U (𝓝 μ')⟩ := h_compact.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  suffices (μ' : Measure ℝ) = (ν : Measure ℝ) by
    simpa [ProbabilityMeasure.toMeasure_injective this] using hμ'
  have h_fin := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds
    (U : Filter ℕ)).1 hμ'
  have hmgf_eq : ∀ t ∈ Set.Ioo (-(δ / 4)) (δ / 4),
      mgf id (ν : Measure ℝ) t = mgf id (μ' : Measure ℝ) t := fun t ht ↦ by
    have ht1 : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : 2 * t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let g : ℝ → ℝ≥0 := fun x ↦ ⟨Real.exp (t * x), (Real.exp_pos _).le⟩
    have hg_coe (x : ℝ) : (g x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (t * x)) :=
      (ENNReal.ofReal_coe_nnreal (p := g x)).symm
    let C : ℝ≥0 := ⟨mgf id (ν : Measure ℝ) (2 * t) + 1,
      by linarith [mgf_nonneg (X := id) (μ := (ν : Measure ℝ)) (t := 2 * t)]⟩
    have hC_ev : ∀ᶠ n in U, ∫⁻ x, (g x : ℝ≥0∞) ^ (2 : ℝ) ∂(μ n : Measure ℝ) ≤ (C : ℝ≥0∞) := by
      filter_upwards [(hμ_int (2 * t) ht2).filter_mono hU,
        ((hmgf (2 * t) ht2).mono_left hU).eventually
          (gt_mem_nhds (lt_add_one (mgf id (ν : Measure ℝ) (2 * t))))] with n hn_int hn_le
      have h_sq (x : ℝ) : (g x : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (Real.exp ((2 * t) * x)) := by
        rw [ENNReal.rpow_two, hg_coe, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← exp_natCast_mul]
        congr 2; ring
      simp_rw [h_sq]
      rw [← ofReal_integral_eq_lintegral_ofReal hn_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ← ENNReal.ofReal_coe_nnreal (p := C)]
      exact ENNReal.ofReal_le_ofReal hn_le.le
    have h_lint := TauCeti.tendsto_lintegral_of_rpow_bound (g := g) (by fun_prop) h_fin
      one_lt_two hC_ev
    have h_other : Tendsto (fun n ↦ ∫⁻ x, (g x : ℝ≥0∞) ∂(μ n : Measure ℝ)) U
        (𝓝 (ENNReal.ofReal (mgf id (ν : Measure ℝ) t))) := by
      refine (ENNReal.tendsto_ofReal ((hmgf t ht1).mono_left hU)).congr'
        (((hμ_int t ht1).filter_mono hU).mono fun n hn_int ↦ ?_)
      simp_rw [hg_coe]
      exact ofReal_integral_eq_lintegral_ofReal hn_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have h_eq_lint : ∫⁻ x, (g x : ℝ≥0∞) ∂(μ' : Measure ℝ) =
        ENNReal.ofReal (mgf id (ν : Measure ℝ) t) := tendsto_nhds_unique h_lint h_other
    have hμ'_int : Integrable (fun x ↦ Real.exp (t * x)) (μ' : Measure ℝ) := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      change ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(μ' : Measure ℝ) < ⊤
      simp_rw [← hg_coe, h_eq_lint]; exact ENNReal.ofReal_lt_top
    have h_ofReal_eq : ENNReal.ofReal (mgf id (μ' : Measure ℝ) t) =
        ENNReal.ofReal (mgf id (ν : Measure ℝ) t) := by
      rw [← h_eq_lint]; simp_rw [hg_coe]
      exact ofReal_integral_eq_lintegral_ofReal hμ'_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    exact ((ENNReal.ofReal_eq_ofReal_iff mgf_nonneg mgf_nonneg).mp h_ofReal_eq).symm
  exact (TauCeti.Measure.ext_of_mgf (mem_interior.mpr ⟨Set.Ioo (-δ) δ, hν_int, isOpen_Ioo,
    Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hδ, hδ⟩⟩) (Eventually.mono (isOpen_Ioo.mem_nhds
    (Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr (div_pos hδ four_pos), div_pos hδ four_pos⟩)) hmgf_eq)).symm

/-- **Curtiss's theorem (`TendstoInDistribution` form)**: if `mgf (X n) (P n) t → mgf Z P' t` on
`(-δ, δ)` (`δ > 0`) with eventual exponential integrability, then `X n → Z` in distribution. -/
theorem tendstoInDistribution_of_tendsto_mgf {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω'] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} (hX : ∀ n, AEMeasurable (X n) (P n))
    (hZ : AEMeasurable Z P') {δ : ℝ} (hδ : 0 < δ)
    (hZ_int : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun ω' ↦ Real.exp (t * Z ω')) P')
    (hX_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun ω ↦ Real.exp (t * X n ω)) (P n))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ, Tendsto (fun n ↦ mgf (X n) (P n) t) atTop (𝓝 (mgf Z P' t))) :
    TendstoInDistribution X atTop Z P P' :=
  ⟨hX, hZ, tendsto_probabilityMeasure_of_tendsto_mgf
    (μ := fun n ↦ ⟨(P n).map (X n), inferInstance⟩) (ν := ⟨P'.map Z, inferInstance⟩) hδ
    (fun t ht ↦ (integrable_map_measure (by fun_prop) hZ).mpr (hZ_int t ht))
    (fun t ht ↦ (hX_int t ht).mono fun n hn ↦ (integrable_map_measure (by fun_prop) (hX n)).mpr hn)
    (fun t ht ↦ by
      simpa only [ProbabilityMeasure.coe_mk, mgf_id_map (hX _), mgf_id_map hZ] using hmgf t ht)⟩

/-- **Moment convergence from MGF convergence (all orders `k : ℕ`)**: under Curtiss's hypotheses,
`x ^ k` is `ν`-integrable and `∫ x, x ^ k ∂(μ n) → ∫ x, x ^ k ∂ν`. -/
theorem tendsto_integral_pow_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hν_int : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) (ν : Measure ℝ))
    (hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (mgf id (ν : Measure ℝ) t)))
    (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      Tendsto (fun n ↦ ∫ x, x ^ k ∂(μ n : Measure ℝ)) atTop
        (𝓝 (∫ x, x ^ k ∂(ν : Measure ℝ))) := by
  have h_dist : TendstoInDistribution (fun _ (x : ℝ) ↦ x) atTop (id : ℝ → ℝ)
      (fun n ↦ (μ n : Measure ℝ)) (ν : Measure ℝ) :=
    ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, by
      rw [show (fun n ↦ ((μ n : Measure ℝ).map fun x : ℝ ↦ x).toProbabilityMeasure) = μ from
          funext fun n ↦ ProbabilityMeasure.toMeasure_injective (by simp),
        show ((ν : Measure ℝ).map id).toProbabilityMeasure = ν from
          ProbabilityMeasure.toMeasure_injective (by simp)]
      exact tendsto_probabilityMeasure_of_tendsto_mgf hδ hν_int hμ_int hmgf⟩
  let c : ℝ := δ / 2; have hc_pos : 0 < c := half_pos hδ
  obtain ⟨hc_mem, hnc_mem⟩ := half_mem_Ioo hδ
  let q : ℝ := (k : ℝ) + 1
  let C : ℝ := (q / c) ^ q * (mgf id (ν : Measure ℝ) c + mgf id (ν : Measure ℝ) (-c) + 2)
  have hLq : ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ |x| ^ q) (μ n : Measure ℝ) ∧
      ∫ x : ℝ, |x| ^ q ∂(μ n : Measure ℝ) ≤ C := by
    filter_upwards [hμ_int c hc_mem, hμ_int (-c) hnc_mem,
      (hmgf c hc_mem).eventually (gt_mem_nhds (lt_add_one (mgf id (ν : Measure ℝ) c))),
      (hmgf (-c) hnc_mem).eventually (gt_mem_nhds (lt_add_one (mgf id (ν : Measure ℝ) (-c))))] with
      n hn_pos hn_neg hlt1 hlt2
    have h_int_q := integrable_rpow_abs_of_integrable_exp_mul hc_pos.ne' hn_pos hn_neg
      (by positivity : 0 ≤ q)
    refine ⟨h_int_q, ?_⟩
    calc ∫ x : ℝ, |x| ^ q ∂(μ n : Measure ℝ)
        ≤ ∫ x : ℝ, (q / c) ^ q * (Real.exp (c * x) + Real.exp (-c * x)) ∂(μ n : Measure ℝ) := by
          refine integral_mono h_int_q ((hn_pos.add hn_neg).const_mul _) fun x ↦ ?_
          have hr := rpow_abs_le_mul_exp_abs x (by positivity : 0 ≤ q) hc_pos.ne'
          rw [abs_of_pos hc_pos] at hr
          refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
          · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
            exact le_add_of_nonneg_left (Real.exp_pos _).le
      _ = (q / c) ^ q * (mgf id (μ n : Measure ℝ) c + mgf id (μ n : Measure ℝ) (-c)) := by
          rw [integral_const_mul, integral_add hn_pos hn_neg]; rfl
      _ ≤ C := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact tendsto_integral_pow_of_tendstoInDistribution (lt_add_one (k : ℝ)) h_dist ⟨C, hLq⟩

/-- **Mean convergence from MGF convergence**. -/
theorem tendsto_integral_id_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hν_int : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) (ν : Measure ℝ))
    (hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (mgf id (ν : Measure ℝ) t))) :
    Tendsto (fun n ↦ ∫ x, x ∂(μ n : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(ν : Measure ℝ))) := by
  simpa using (tendsto_integral_pow_of_tendsto_mgf hδ hν_int hμ_int hmgf 1).2

/-- **Variance convergence from MGF convergence**. -/
theorem tendsto_variance_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hν_int : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) (ν : Measure ℝ))
    (hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (mgf id (ν : Measure ℝ) t))) :
    Tendsto (fun n ↦ variance id (μ n : Measure ℝ)) atTop (𝓝 (variance id (ν : Measure ℝ))) := by
  obtain ⟨hc_mem, hnc_mem⟩ := half_mem_Ioo hδ
  have hν_var : variance id (ν : Measure ℝ) =
      ∫ x, x ^ 2 ∂(ν : Measure ℝ) - (∫ x, x ∂(ν : Measure ℝ)) ^ 2 := by
    simpa [Pi.pow_apply, id_eq] using variance_eq_sub
      (memLp_two_of_integrable_exp (half_pos hδ) (hν_int _ hc_mem) (hν_int _ hnc_mem))
  have h_ev : ∀ᶠ n in atTop, variance id (μ n : Measure ℝ) =
      ∫ x, x ^ 2 ∂(μ n : Measure ℝ) - (∫ x, x ∂(μ n : Measure ℝ)) ^ 2 := by
    filter_upwards [hμ_int _ hc_mem, hμ_int _ hnc_mem] with n hn_pos hn_neg
    simpa [Pi.pow_apply, id_eq] using
      variance_eq_sub (memLp_two_of_integrable_exp (half_pos hδ) hn_pos hn_neg)
  rw [hν_var]
  exact (((tendsto_integral_pow_of_tendsto_mgf hδ hν_int hμ_int hmgf 2).2).sub
    ((tendsto_integral_id_of_tendsto_mgf hδ hν_int hμ_int hmgf).pow 2)).congr'
    (h_ev.mono fun _ h ↦ h.symm)

/-- **Gaussian specialization of Curtiss's theorem**: MGF convergence to `exp (t ^ 2 / 2)` on
`(-δ, δ)` implies weak convergence to `gaussianReal 0 1`, mean `→ 0`, and variance `→ 1`. -/
theorem tendsto_gaussianReal_and_moments_of_tendsto_mgf {μ : ℕ → ProbabilityMeasure ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (Real.exp (t ^ 2 / 2)))) :
    Tendsto μ atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) ∧
      Tendsto (fun n ↦ ∫ x, x ∂(μ n : Measure ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variance id (μ n : Measure ℝ)) atTop (𝓝 1) := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hν_int : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun x ↦ Real.exp (t * x)) (ν : Measure ℝ) :=
    fun t _ ↦ integrable_exp_mul_gaussianReal t
  have hmgf' : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (mgf id (ν : Measure ℝ) t)) :=
    fun t ht ↦ by simpa [ν, mgf_id_gaussianReal] using hmgf t ht
  exact ⟨tendsto_probabilityMeasure_of_tendsto_mgf hδ hν_int hμ_int hmgf',
    by simpa [ν, integral_id_gaussianReal] using
      tendsto_integral_id_of_tendsto_mgf hδ hν_int hμ_int hmgf',
    by simpa [ν, variance_fun_id_gaussianReal] using
      tendsto_variance_of_tendsto_mgf hδ hν_int hμ_int hmgf'⟩

/-- **Affine standardization corollary of Curtiss's theorem**: if `b n > 0` eventually and
`exp (-(t * a n / b n)) * mgf id (ρ n) (t / b n) → exp (t ^ 2 / 2)` on `(-δ, δ)` (`δ > 0`) with
eventual exponential integrability, then `(x - a n) / b n` and
`(x - ∫ y, y ∂ρ n) / √(variance id (ρ n))` converge in distribution to `gaussianReal 0 1`,
`((∫ x, x ∂ρ n) - a n) / b n → 0`, and `variance id (ρ n) / b n ^ 2 → 1`. -/
theorem tendstoInDistribution_standardize_of_tendsto_mgf {ρ : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (ρ n)] {a b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, 0 < b n)
    {δ : ℝ} (hδ : 0 < δ)
    (hρ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp ((t / b n) * x)) (ρ n))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ Real.exp (-(t * a n / b n)) * mgf id (ρ n) (t / b n)) atTop
        (𝓝 (Real.exp (t ^ 2 / 2)))) :
    TendstoInDistribution (fun n (x : ℝ) ↦ (x - a n) / b n) atTop id ρ (gaussianReal 0 1) ∧
      Tendsto (fun n ↦ ((∫ x, x ∂(ρ n)) - a n) / b n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ variance id (ρ n) / b n ^ 2) atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun n (x : ℝ) ↦ (x - ∫ y, y ∂(ρ n)) / √(variance id (ρ n))) atTop id ρ
        (gaussianReal 0 1) := by
  let Y : ℕ → ℝ → ℝ := fun n x ↦ (x - a n) / b n
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(ρ n).map (Y n), inferInstance⟩
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ (measurable_id.sub_const (a n)).div_const (b n)
  have h_exp_rw (n : ℕ) (t x : ℝ) :
      Real.exp (t * Y n x) = Real.exp (-(t * a n / b n)) * Real.exp ((t / b n) * x) := by
    rw [← Real.exp_add]; congr 1; dsimp only [Y]; ring
  have hμ_int : ∀ t ∈ Set.Ioo (-δ) δ, ∀ᶠ n in atTop,
      Integrable (fun x ↦ Real.exp (t * x)) (μ n : Measure ℝ) := fun t ht ↦
    (hρ_int t ht).mono fun n hn ↦ by
      change Integrable (fun x ↦ Real.exp (t * x)) ((ρ n).map (Y n))
      rw [integrable_map_measure (by fun_prop) (hY_meas n).aemeasurable]
      simpa only [Function.comp_def, h_exp_rw] using hn.const_mul (Real.exp (-(t * a n / b n)))
  have hμ_mgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun n ↦ mgf id (μ n : Measure ℝ) t) atTop (𝓝 (Real.exp (t ^ 2 / 2))) := fun t ht ↦
    (hmgf t ht).congr fun n ↦ by
      change Real.exp (-(t * a n / b n)) * mgf id (ρ n) (t / b n) = mgf id ((ρ n).map (Y n)) t
      rw [mgf_id_map (hY_meas n).aemeasurable, mgf, mgf]
      simp_rw [h_exp_rw, integral_const_mul, id_eq]
  obtain ⟨h_weak, h_mean_map, h_var_map⟩ :=
    tendsto_gaussianReal_and_moments_of_tendsto_mgf hδ hμ_int hμ_mgf
  have h_dist : TendstoInDistribution Y atTop id ρ (gaussianReal 0 1) :=
    ⟨fun n ↦ (hY_meas n).aemeasurable, aemeasurable_id, by
      rw [show ((gaussianReal 0 1).map id).toProbabilityMeasure =
        ⟨gaussianReal 0 1, inferInstance⟩ from ProbabilityMeasure.toMeasure_injective (by simp)]
      exact h_weak⟩
  obtain ⟨hc_mem, hnc_mem⟩ := half_mem_Ioo hδ
  have hρ_mem2 : ∀ᶠ n in atTop, MemLp (id : ℝ → ℝ) 2 (ρ n) := by
    filter_upwards [hb, hρ_int _ hc_mem, hρ_int _ hnc_mem] with n hbn hpos hneg
    exact memLp_two_of_integrable_exp (div_pos (half_pos hδ) hbn) hpos
      (by simpa [neg_div] using hneg)
  have h_mean : Tendsto (fun n ↦ ((∫ x, x ∂(ρ n)) - a n) / b n) atTop (𝓝 0) :=
    h_mean_map.congr' (hρ_mem2.mono fun n hn ↦ by
      have h_int1 : Integrable (fun x : ℝ ↦ x) (ρ n) := hn.integrable one_le_two
      change ∫ x, id x ∂((ρ n).map (Y n)) = ((∫ x, x ∂(ρ n)) - a n) / b n
      rw [integral_map (hY_meas n).aemeasurable aestronglyMeasurable_id]
      dsimp only [Y]; simp_rw [id_eq, div_eq_mul_inv]
      rw [integral_mul_const, integral_sub h_int1 (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul])
  have h_var : Tendsto (fun n ↦ variance id (ρ n) / b n ^ 2) atTop (𝓝 1) :=
    h_var_map.congr' (hρ_mem2.mono fun n _ ↦ by
      change variance id ((ρ n).map (Y n)) = variance id (ρ n) / b n ^ 2
      rw [← (⟨(hY_meas n).aemeasurable, rfl⟩ : HasLaw (Y n) ((ρ n).map (Y n)) (ρ n)).variance_eq,
        show Y n = fun x ↦ (b n)⁻¹ * x + (-a n / b n) by ext x; dsimp only [Y]; ring]
      exact (variance_add_const (aestronglyMeasurable_id.const_mul _) _).trans
        (by rw [variance_const_mul, inv_pow, inv_mul_eq_div]))
  have h_std_dist : TendstoInDistribution
      (fun n (x : ℝ) ↦ (x - ∫ y, y ∂(ρ n)) / √(variance id (ρ n))) atTop id ρ
      (gaussianReal 0 1) := by
    have hKS_Y := (tendstoInDistribution_gaussianReal_iff_tendsto_kolmogorovSmirnovDist
      (fun n ↦ (hY_meas n).aemeasurable)).mp h_dist
    let r : ℕ → ℝ := fun n ↦ b n / √(variance id (ρ n))
    let s : ℕ → ℝ := fun n ↦ -(((∫ y, y ∂(ρ n)) - a n) / √(variance id (ρ n)))
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      simpa only [r, inv_div, inv_one] using
        (by simpa only [Real.sqrt_one] using h_var.sqrt.congr' (hb.mono fun n hbn ↦ by
          rw [Real.sqrt_div (variance_nonneg _ _), Real.sqrt_sq hbn.le]) :
          Tendsto (fun n ↦ √(variance id (ρ n)) / b n) atTop (𝓝 1)).inv₀ one_ne_zero
    have hs_lim : Tendsto s atTop (𝓝 0) :=
      (by simpa using (h_mean.mul hr_lim).neg :
        Tendsto (fun n ↦ -(((∫ y, y ∂(ρ n)) - a n) / b n * r n)) atTop (𝓝 0)).congr'
        (hb.mono fun n hbn ↦ by dsimp only [s, r]; field_simp [hbn.ne'])
    have h_bound : ∀ᶠ n in atTop, kolmogorovSmirnovDist
        ((ρ n).map (fun x ↦ (x - ∫ y, y ∂(ρ n)) / √(variance id (ρ n)))) (gaussianReal 0 1) ≤
        kolmogorovSmirnovDist ((ρ n).map (Y n)) (gaussianReal 0 1) +
          |r n - 1| / (2 * √π * min (r n) 1) + |s n| / √(2 * π) := by
      filter_upwards [hb, hr_lim.eventually (lt_mem_nhds zero_lt_one)] with n hbn hrn
      rw [show (fun x : ℝ ↦ (x - ∫ y, y ∂(ρ n)) / √(variance id (ρ n))) =
          fun x ↦ r n * Y n x + s n from funext fun x ↦ by
        dsimp only [Y, r, s]
        have hσ : √(variance id (ρ n)) ≠ 0 := fun h0 ↦ by simp [r, h0] at hrn
        field_simp [hbn.ne', hσ]; ring]
      exact kolmogorovSmirnovDist_map_affine_le (hY_meas n).aemeasurable hrn (s n)
    have h_rhs : Tendsto (fun n ↦ kolmogorovSmirnovDist ((ρ n).map (Y n)) (gaussianReal 0 1) +
        |r n - 1| / (2 * √π * min (r n) 1) + |s n| / √(2 * π)) atTop (𝓝 0) := by
      have hmin : Tendsto (fun n ↦ 2 * √π * min (r n) 1) atTop (𝓝 (2 * √π * 1)) := by
        simpa only [min_self] using (hr_lim.min (tendsto_const_nhds (x := (1 : ℝ)))).const_mul _
      have hnum : Tendsto (fun n ↦ |r n - 1|) atTop (𝓝 0) := by
        simpa using (hr_lim.sub_const (1 : ℝ)).abs
      have h1 : Tendsto (fun n ↦ |r n - 1| / (2 * √π * min (r n) 1)) atTop (𝓝 0) := by
        change Tendsto ((fun n ↦ |r n - 1|) / fun n ↦ 2 * √π * min (r n) 1) atTop (𝓝 0)
        simpa only [zero_div] using hnum.div hmin (by positivity : 2 * √π * 1 ≠ 0)
      simpa using (hKS_Y.add h1).add (by simpa using (hs_lim.abs).div_const √(2 * π))
    exact tendstoInDistribution_gaussianReal_of_tendsto_kolmogorovSmirnovDist (fun n ↦ by fun_prop)
      (squeeze_zero' (Eventually.of_forall fun _ ↦ kolmogorovSmirnovDist_nonneg _ _) h_bound h_rhs)
  exact ⟨h_dist, h_mean, h_var, h_std_dist⟩

end CurtissMGF

/-! ### Harper's Real-Rooted Poisson–Binomial Central Limit Theorem -/

section HarperCLT

private lemma ae_zero_or_one_bernoulliMeasure (p : unitInterval) :
    ∀ᵐ k : ℕ ∂Ber((1 : ℕ), 0, p), k = 0 ∨ k = 1 := by
  classical
  rw [ae_iff, show {k : ℕ | ¬ (k = 0 ∨ k = 1)} = ({0, 1} : Set ℕ)ᶜ by ext; simp,
    bernoulliMeasure_apply p MeasurableSet.of_discrete]; simp

/-- **Poisson–binomial central limit theorem**: if `p n : Fin (m n) → unitInterval` has total
variance `v n = ∑ i, (p n i : ℝ) * (1 - (p n i : ℝ))` tending to `∞`, then the standardized
`poissonBinomialMeasure (p n)` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_poissonBinomialMeasure_of_tendsto_variance {m : ℕ → ℕ}
    {p : (n : ℕ) → Fin (m n) → unitInterval}
    (hv : Tendsto (fun n ↦ ∑ i : Fin (m n), (p n i : ℝ) * (1 - (p n i : ℝ))) atTop atTop) :
    TendstoInDistribution
      (fun n (k : ℕ) ↦ ((k : ℝ) - ∑ i : Fin (m n), (p n i : ℝ)) /
        √(∑ i : Fin (m n), (p n i : ℝ) * (1 - (p n i : ℝ))))
      atTop id (fun n ↦ TauCeti.Probability.poissonBinomialMeasure (p n)) (gaussianReal 0 1) := by
  let μ_arr : ℕ → ℝ := fun n ↦ ∑ i : Fin (m n), (p n i : ℝ)
  let v : ℕ → ℝ := fun n ↦ ∑ i : Fin (m n), (p n i : ℝ) * (1 - (p n i : ℝ))
  let P_pi : (n : ℕ) → Measure (Fin (m n) → ℕ) :=
    fun n ↦ Measure.pi fun i : Fin (m n) ↦ Ber((1 : ℕ), 0, p n i)
  let X : (n : ℕ) → ℕ → (Fin (m n) → ℕ) → ℝ := fun n j ω ↦
    if h : j < m n then ((ω ⟨j, h⟩ : ℝ) - (p n ⟨j, h⟩ : ℝ)) / √(v n) else 0
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := hv.eventually_gt_atTop 0
  have hX_meas : ∀ n j, Measurable (X n j) := fun n j ↦ by
    by_cases h : j < m n
    · rw [show X n j = fun ω ↦ ((ω ⟨j, h⟩ : ℝ) - (p n ⟨j, h⟩ : ℝ)) / √(v n) from
        funext fun _ ↦ by simp [X, h]]; fun_prop
    · rw [show X n j = fun _ ↦ 0 from funext fun _ ↦ by simp [X, h]]; exact measurable_const
  have hX_bdd : ∀ (n j : ℕ) (hj : j < m n), ∀ᵐ ω ∂(P_pi n),
      |(ω ⟨j, hj⟩ : ℝ) - (p n ⟨j, hj⟩ : ℝ)| ≤ 1 := fun n j hj ↦ by
    filter_upwards [(measurePreserving_eval (fun i : Fin (m n) ↦ Ber((1 : ℕ), 0, p n i))
      ⟨j, hj⟩).quasiMeasurePreserving.ae (ae_zero_or_one_bernoulliMeasure (p n ⟨j, hj⟩))] with
      ω hω
    rcases hω with h0 | h1
    · rw [show ω ⟨j, hj⟩ = 0 from h0, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (p n ⟨j, hj⟩).property.1]; exact (p n ⟨j, hj⟩).property.2
    · rw [show ω ⟨j, hj⟩ = 1 from h1, Nat.cast_one,
        abs_of_nonneg (sub_nonneg.mpr
            (p n ⟨j, hj⟩).property.2)]; linarith [(p n ⟨j, hj⟩).property.1]
  have hX_mem2 : ∀ n, ∀ j < m n, MemLp (X n j) 2 (P_pi n) := fun n j hj ↦ by
    refine MemLp.of_bound (hX_meas n j).aestronglyMeasurable (1 / √(v n) + 1) ?_
    filter_upwards [hX_bdd n j hj] with ω hω
    simp only [X, hj, ↓reduceDIte, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg (v n))]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (v n)) with h0 | hpos
    · rw [← h0, div_zero, div_zero]; linarith
    · exact (div_le_div_of_nonneg_right hω hpos.le).trans (le_add_of_nonneg_right zero_le_one)
  have hL : IsLindebergArray X m P_pi := by
    rw [isLindebergArray_iff]; refine ⟨hX_mem2, fun ε hε ↦ ?_⟩
    refine tendsto_const_nhds.congr' ((hv_pos.and ((Real.tendsto_sqrt_atTop.comp
      hv).eventually_gt_atTop (1 / ε))).mono fun n ⟨hvn, hsqrt⟩ ↦
      (Finset.sum_eq_zero fun j hj ↦ ?_).symm)
    have hjk : j < m n := Finset.mem_range.mp hj
    have h_null : (P_pi n) {ω | ε < |X n j ω|} = 0 := by
      rw [show {ω | ε < |X n j ω|} = {ω | ¬ (|X n j ω| ≤ ε)} by ext; simp [not_le], ← ae_iff]
      filter_upwards [hX_bdd n j hjk] with ω hω
      simp only [X, hjk, ↓reduceDIte, abs_div, abs_of_pos (Real.sqrt_pos.mpr hvn)]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hvn)).mpr
        (hω.trans (by rw [mul_comm]; exact ((div_lt_iff₀ hε).mp (by simpa using hsqrt)).le))
    rw [Measure.restrict_eq_zero.mpr h_null, integral_zero_measure]
  have hindep : ∀ n, iIndepFun ((Finset.range (m n)).restrict (X n)) (P_pi n) := fun n ↦ by
    let φ : Finset.range (m n) → Fin (m n) := fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
    refine (((iIndepFun_pi (μ := fun i : Fin (m n) ↦ Ber((1 : ℕ), 0, p n i))
      (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id).precomp
      (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h) : Function.Injective φ)).comp
      (fun j (k : ℕ) ↦ ((k : ℝ) - (p n (φ j) : ℝ)) / √(v n))
      (fun j ↦ (Measurable.of_discrete.sub_const _).div_const _)).congr fun j ↦
        Eventually.of_forall fun ω ↦ by
          simp [Finset.restrict, Function.comp_apply, X, φ, Finset.mem_range.mp j.property]
  have hmean : ∀ n, ∀ j < m n, ∫ ω, X n j ω ∂(P_pi n) = 0 := fun n j hj ↦ by
    have h_law := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (p n) ⟨j, hj⟩
    have h_int : Integrable (fun ω : Fin (m n) → ℕ ↦ (ω ⟨j, hj⟩ : ℝ)) (P_pi n) :=
      ((Integrable.of_bound (by fun_prop : Measurable fun ω : Fin (m n) → ℕ ↦
          (ω ⟨j, hj⟩ : ℝ) - (p n ⟨j, hj⟩ : ℝ)).aestronglyMeasurable
        1 (hX_bdd n j hj)).add (integrable_const _)).congr
        (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
    rw [show X n j = fun ω ↦ ((ω ⟨j, hj⟩ : ℝ) - (p n ⟨j, hj⟩ : ℝ)) * (√(v n))⁻¹ from
      funext fun _ ↦ by simp [X, hj, div_eq_mul_inv], integral_mul_const,
      integral_sub h_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure h_law, sub_self, zero_mul]
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂(P_pi n))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' (hv_pos.mono fun n hvn ↦ ?_)
    have hterm : ∀ j ∈ Finset.range (m n), ∫ ω, X n j ω ^ 2 ∂(P_pi n) =
        (if h : j < m n then (p n ⟨j, h⟩ : ℝ) * (1 - (p n ⟨j, h⟩ : ℝ)) else 0) / v n := by
      intro j hj; have hjk : j < m n := Finset.mem_range.mp hj
      have h_law := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (p n) ⟨j, hjk⟩
      rw [show (fun ω : Fin (m n) → ℕ ↦ X n j ω ^ 2) = fun ω ↦
          (v n)⁻¹ * ((ω ⟨j, hjk⟩ : ℝ) - (p n ⟨j, hjk⟩ : ℝ)) ^ 2 from funext fun _ ↦ by
          simp only [X, hjk, ↓reduceDIte, div_pow, Real.sq_sqrt hvn.le]; ring,
        integral_const_mul, show ∫ ω : Fin (m n) → ℕ, ((ω ⟨j, hjk⟩ : ℝ) - (p n ⟨j, hjk⟩ : ℝ)) ^ 2
          ∂(P_pi n) = (p n ⟨j, hjk⟩ : ℝ) * (1 - (p n ⟨j, hjk⟩ : ℝ)) from by
          conv_lhs => rw [← TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure h_law,
            ← variance_eq_integral h_law.aemeasurable]
          exact TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure h_law,
        inv_mul_eq_div]; simp [hjk]
    dsimp only; rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
      show (∑ j ∈ Finset.range (m n), if h : j < m n then
          (p n ⟨j, h⟩ : ℝ) * (1 - (p n ⟨j, h⟩ : ℝ)) else 0) = v n by
        dsimp only [v]; rw [Finset.sum_fin_eq_sum_range],
      div_self hvn.ne', NNReal.coe_one]
  have h_sum_dist :=
    hL.tendstoInDistribution_sum hindep hmean hvar (HasLaw.id (μ := gaussianReal 0 1))
  let f_std : ℕ → ℕ → ℝ := fun n k ↦ ((k : ℝ) - μ_arr n) / √(v n)
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, ?_⟩
  have h_map_eq (n : ℕ) : (TauCeti.Probability.poissonBinomialMeasure (p n)).map (f_std n) =
      (P_pi n).map (fun ω ↦ ∑ j ∈ Finset.range (m n), X n j ω) := by
    rw [← TauCeti.Probability.map_sum_pi_bernoulliMeasure (p n),
      Measure.map_map Measurable.of_discrete (by fun_prop)]
    congr 1; ext ω; dsimp only [Function.comp_def, f_std, μ_arr]
    rw [Nat.cast_sum, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [X, Finset.mem_range.mp hj]
  simpa only [f_std, μ_arr, v, h_map_eq] using h_sum_dist.tendsto

/-- Discrete measure on `ℕ` assigning mass `ENNReal.ofReal (P.coeff k / P.eval 1)` to `{k}` for
`k ≤ P.natDegree`; when `P` has nonnegative coefficients and `0 < P.eval 1`, this is a
probability measure proportional to the coefficients of `P`. -/
@[expose] noncomputable def polyProbMeasure (P : ℝ[X]) : Measure ℕ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ENNReal.ofReal (P.coeff k / P.eval 1) • Measure.dirac k

/-- Unfolding formula for `ProbabilityTheory.polyProbMeasure`. -/
lemma polyProbMeasure_def (P : ℝ[X]) :
    polyProbMeasure P = ∑ k ∈ Finset.range (P.natDegree + 1),
      ENNReal.ofReal (P.coeff k / P.eval 1) • Measure.dirac k := rfl

/-- `polyProbMeasure` of the zero polynomial is the zero measure. -/
@[simp]
theorem polyProbMeasure_zero : polyProbMeasure 0 = 0 := by
  simp [polyProbMeasure_def]

/-- Singleton mass of `polyProbMeasure P` at `k : ℕ` when `P` has nonnegative coefficients and
`0 < P.eval 1`. -/
@[simp, grind =]
theorem polyProbMeasure_real_singleton {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k)
    (h1 : 0 < P.eval 1) (k : ℕ) : (polyProbMeasure P).real {k} = P.coeff k / P.eval 1 := by
  rw [polyProbMeasure_def, measureReal_def, _root_.sum_apply]
  by_cases hk : k ∈ Finset.range (P.natDegree + 1)
  · rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h]) (fun hk' ↦ (hk' hk).elim)]
    simp [ENNReal.toReal_ofReal (div_nonneg (hcoeff k) h1.le)]
  · rw [Finset.sum_eq_zero fun _ hm ↦ by simp [show k ≠ _ from fun h ↦ hk (h ▸ hm)],
      ENNReal.toReal_zero, coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hk; omega),
      zero_div]

/-- `polyProbMeasure P` is a probability measure whenever `P` has nonnegative coefficients and
`0 < P.eval 1`. -/
theorem isProbabilityMeasure_polyProbMeasure {P : ℝ[X]} (hcoeff : ∀ k, 0 ≤ P.coeff k)
    (h1 : 0 < P.eval 1) : IsProbabilityMeasure (polyProbMeasure P) := by
  refine ⟨?_⟩; rw [polyProbMeasure_def, _root_.sum_apply]
  simp only [_root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg (hcoeff k) h1.le), ← Finset.sum_div,
    show ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k = P.eval 1 by rw [eval_eq_sum_range]; simp,
    div_self h1.ne', ENNReal.ofReal_one]

/-- Harper's Poisson–binomial identification for normalized real-splitting polynomials. -/
theorem polyProbMeasure_eq_poissonBinomialMeasure_harperUnitParams {P : ℝ[X]} (hsplit : P.Splits)
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1) :
    polyProbMeasure P =
      TauCeti.Probability.poissonBinomialMeasure (harperUnitParams hcoeff h1) := by
  have : IsProbabilityMeasure (polyProbMeasure P) := isProbabilityMeasure_polyProbMeasure hcoeff h1
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  have h_lhs : TauCeti.Probability.pgf id (polyProbMeasure P) z = P.eval z / P.eval 1 := by
    rw [TauCeti.Probability.pgf_def, polyProbMeasure_def, integral_finsetSum_measure]
    · conv_rhs => lhs; rw [eval_eq_sum_range]
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_smul_measure, integral_dirac, id_eq,
        ENNReal.toReal_ofReal (div_nonneg (hcoeff k) h1.le), smul_eq_mul]; ring
    · exact fun k _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h_rhs : TauCeti.Probability.pgf id
      (TauCeti.Probability.poissonBinomialMeasure (harperUnitParams hcoeff h1)) z =
      P.eval z / P.eval 1 := by
    rw [pgf_poissonBinomialMeasure_eq_eval_prod]; simp only [coe_harperUnitParams]
    rw [show (∏ i : Fin (bernoulliParams P).length, bernoulliFactor ((bernoulliParams P).get i)) =
        bernoulliProd (bernoulliParams P) from by
      conv_rhs => rw [bernoulliProd_def, ← List.ofFn_get (bernoulliParams P)]
      rw [List.map_ofFn, List.prod_ofFn]; rfl]
    conv_rhs => lhs; rw [eq_C_eval_one_mul_bernoulliProd hsplit hcoeff h1, eval_mul, eval_C]
    rw [mul_div_cancel_left₀ _ h1.ne']
  exact h_lhs.trans h_rhs.symm

/-- **Harper's real-rooted generating-polynomial central limit theorem**: if `P : ℕ → ℝ[X]` is
real-splitting with nonnegative coefficients, `0 < (P n).eval 1`, and `polyVariance (P n) → ∞`,
then standardized `polyProbMeasure (P n)` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_of_splits_polynomial {P : ℕ → ℝ[X]}
    (hsplit : ∀ n, (P n).Splits) (hcoeff : ∀ n k, 0 ≤ (P n).coeff k)
    (h1 : ∀ n, 0 < (P n).eval 1) (hvar : Tendsto (fun n ↦ polyVariance (P n)) atTop atTop) :
    have : ∀ n, IsProbabilityMeasure (polyProbMeasure (P n)) :=
      fun n ↦ isProbabilityMeasure_polyProbMeasure (hcoeff n) (h1 n)
    TendstoInDistribution
      (fun n (k : ℕ) ↦ ((k : ℝ) - polyMean (P n)) / √(polyVariance (P n))) atTop id
      (fun n ↦ polyProbMeasure (P n)) (gaussianReal 0 1) := by
  have : ∀ n, IsProbabilityMeasure (polyProbMeasure (P n)) :=
    fun n ↦ isProbabilityMeasure_polyProbMeasure (hcoeff n) (h1 n)
  let m : ℕ → ℕ := fun n ↦ (bernoulliParams (P n)).length
  let p : (n : ℕ) → Fin (m n) → unitInterval := fun n ↦ harperUnitParams (hcoeff n) (h1 n)
  have h_mean (n : ℕ) : ∑ i : Fin (m n), (p n i : ℝ) = polyMean (P n) := by
    simp only [p, coe_harperUnitParams]; rw [← List.sum_ofFn, List.ofFn_get]
    exact (polyMean_eq_sum_bernoulliParams (hsplit n) (hcoeff n) (h1 n)).symm
  have h_var (n : ℕ) : ∑ i : Fin (m n), (p n i : ℝ) * (1 - (p n i : ℝ)) = polyVariance (P n) := by
    simp only [p, coe_harperUnitParams]
    rw [← List.sum_ofFn, show (List.ofFn fun i : Fin (m n) ↦
        (bernoulliParams (P n)).get i * (1 - (bernoulliParams (P n)).get i)) =
        (bernoulliParams (P n)).map fun q ↦ q * (1 - q) from by
      (conv_rhs => rw [← List.ofFn_get (bernoulliParams (P n))]); rw [List.map_ofFn]; rfl]
    exact (polyVariance_eq_sum_bernoulliParams (hsplit n) (hcoeff n) (h1 n)).symm
  have h_pb := tendstoInDistribution_poissonBinomialMeasure_of_tendsto_variance
    (p := p) (by simpa only [h_var] using hvar)
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, ?_⟩
  rw [show (fun n ↦ ((polyProbMeasure (P n)).map
      (fun k : ℕ ↦ ((k : ℝ) - polyMean (P n)) / √(polyVariance (P n)))).toProbabilityMeasure) =
      fun n ↦ ((TauCeti.Probability.poissonBinomialMeasure (p n)).map
        (fun k : ℕ ↦ ((k : ℝ) - ∑ i : Fin (m n), (p n i : ℝ)) /
          √(∑ i : Fin (m n), (p n i : ℝ) * (1 - (p n i : ℝ))))).toProbabilityMeasure from
    funext fun n ↦ ProbabilityMeasure.toMeasure_injective (by
      simp only [Measure.coe_toProbabilityMeasure]
      rw [polyProbMeasure_eq_poissonBinomialMeasure_harperUnitParams (hsplit n) (hcoeff n) (h1 n),
        h_mean n, h_var n])]
  exact h_pb.tendsto

end HarperCLT

/-! ### Active `Bin(n + 1, 1/2)` Non-Vacuity Witnesses -/

section Witnesses

private lemma one_add_half_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  wlog hx : 0 ≤ x generalizing x
  · simpa [Real.cosh_neg] using this (-x) (by linarith)
  have h_sinh : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ Real.sinh t - t := fun t ht ↦ by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (f := fun y : ℝ ↦ Real.sinh y - y) (by fun_prop) (by fun_prop) fun y _ ↦ by
        have hd : HasDerivAt (fun z : ℝ ↦ Real.sinh z - z) (Real.cosh y - 1) y :=
          (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
        rw [hd.deriv]; linarith [Real.one_le_cosh y]
    simpa using hm (Set.mem_Ici.mpr le_rfl) ht ht
  have hm2 := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (f := fun y : ℝ ↦ Real.cosh y - (1 + y ^ 2 / 2)) (by fun_prop) (by fun_prop) fun y hy ↦ by
      have hd : HasDerivAt (fun z : ℝ ↦ Real.cosh z - (1 + z ^ 2 / 2)) (Real.sinh y - y) y := by
        convert (Real.hasDerivAt_cosh y).sub
          ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 2 y).div_const 2)) using 1; ring
      rw [hd.deriv]; exact h_sinh y (interior_subset hy)
  have h0 := hm2 (Set.mem_Ici.mpr le_rfl) hx hx; simp at h0; linarith

/-- Active non-vacuity witness for Curtiss's MGF standardization theorem on `Nontrivial ℝ`. -/
theorem exists_tendsto_gaussianReal_binomial_half_curtiss_witness :
    Nontrivial ℝ ∧
      ∃ (ρ : ℕ → Measure ℝ) (_ : ∀ n, IsProbabilityMeasure (ρ n)) (a b : ℕ → ℝ),
        (∀ n, 0 < b n) ∧ (∀ n t, Integrable (fun x ↦ Real.exp ((t / b n) * x)) (ρ n)) ∧
        (∀ t : ℝ, Tendsto (fun n ↦ Real.exp (-(t * a n / b n)) * mgf id (ρ n) (t / b n)) atTop
          (𝓝 (Real.exp (t ^ 2 / 2)))) ∧
        TendstoInDistribution (fun n (x : ℝ) ↦ (x - a n) / b n) atTop id ρ (gaussianReal 0 1) ∧
        Tendsto (fun n ↦ ((∫ x, x ∂(ρ n)) - a n) / b n) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ variance id (ρ n) / b n ^ 2) atTop (𝓝 1) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  let ρ : ℕ → Measure ℝ := fun n ↦ (binomial (n + 1) p₀).map (Nat.cast : ℕ → ℝ)
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / 2; let b : ℕ → ℝ := fun n ↦ √(((n : ℝ) + 1) / 4)
  have hb_pos : ∀ n, 0 < b n := fun n ↦ Real.sqrt_pos.mpr (by positivity)
  have h_int : ∀ n t, Integrable (fun x ↦ Real.exp ((t / b n) * x)) (ρ n) := fun n t ↦
    (integrable_map_measure (by fun_prop) Measurable.of_discrete.aemeasurable).mpr
      (integrable_binomial _)
  have h_mgf_eq (n : ℕ) (t : ℝ) : Real.exp (-(t * a n / b n)) * mgf id (ρ n) (t / b n) =
      (Real.cosh (t / √((n : ℝ) + 1))) ^ (n + 1) := by
    have hb_eq : 2 * b n = √((n : ℝ) + 1) := by
      dsimp only [b]; rw [Real.sqrt_div (by positivity), show √(4 : ℝ) = 2 from by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; ring
    rw [show mgf id (ρ n) (t / b n) = (1 / 2 + 1 / 2 * Real.exp (t / b n)) ^ (n + 1) from by
        dsimp only [ρ, p₀]
        rw [TauCeti.Probability.mgf_id_map_natCast, TauCeti.Probability.pgf_binomial]; ring,
      show Real.exp (-(t * a n / b n)) = (Real.exp (-(t / √((n : ℝ) + 1)))) ^ (n + 1) from by
        rw [← exp_natCast_mul]; congr 1; rw [← hb_eq]; dsimp only [a]; push_cast
        field_simp [(hb_pos n).ne'], ← mul_pow]; congr 1
    rw [show t / b n = 2 * (t / √((n : ℝ) + 1)) by rw [← hb_eq]; field_simp [(hb_pos n).ne'],
      two_mul, Real.exp_add, Real.cosh_eq]
    have hmul : Real.exp (-(t / √((n : ℝ) + 1))) * Real.exp (t / √((n : ℝ) + 1)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (1 / 2 : ℝ) * Real.exp (t / √((n : ℝ) + 1)) * hmul
  have h_mgf_lim (t : ℝ) :
      Tendsto (fun n ↦ Real.exp (-(t * a n / b n)) * mgf id (ρ n) (t / b n)) atTop
        (𝓝 (Real.exp (t ^ 2 / 2))) := by
    simp_rw [h_mgf_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat 1).mpr (Real.tendsto_one_add_div_pow_exp (t ^ 2 / 2)))
      tendsto_const_nhds
      (fun n ↦ pow_le_pow_left₀ (by positivity) (by
        rw [← show (t / √((n : ℝ) + 1)) ^ 2 / 2 = (t ^ 2 / 2) / ((n : ℝ) + 1) by
          rw [div_pow, Real.sq_sqrt (by positivity)]; ring]
        exact one_add_half_sq_le_cosh _) (n + 1))
      (fun n ↦ (pow_le_pow_left₀ (Real.cosh_pos _).le
        (Real.cosh_le_exp_half_sq (t / √((n : ℝ) + 1))) (n + 1)).trans_eq (by
          rw [← exp_natCast_mul, div_pow, Real.sq_sqrt (by positivity)]; congr 1
          push_cast; field_simp [(by positivity : ((n : ℝ) + 1) ≠ 0)]))
  obtain ⟨h_dist, h_mean, h_var, _⟩ := tendstoInDistribution_standardize_of_tendsto_mgf
    (Eventually.of_forall hb_pos) zero_lt_one
    (fun t _ ↦ Eventually.of_forall fun n ↦ h_int n t) (fun t _ ↦ h_mgf_lim t)
  exact ⟨inferInstance, ρ, fun _ ↦ inferInstance, a, b, hb_pos, h_int, h_mgf_lim,
    h_dist, h_mean, h_var⟩

/-- Active non-vacuity witness for Harper's real-rooted generating-polynomial CLT on `Nontrivial ℝ`
via `binomialGenPoly (n + 1) (1 / 2)`. -/
theorem exists_tendstoInDistribution_splits_polynomial_witness :
    Nontrivial ℝ ∧
      ∃ (P : ℕ → ℝ[X]) (hcoeff : ∀ n k, 0 ≤ (P n).coeff k) (h1 : ∀ n, 0 < (P n).eval 1),
        have : ∀ n, IsProbabilityMeasure (polyProbMeasure (P n)) :=
          fun n ↦ isProbabilityMeasure_polyProbMeasure (hcoeff n) (h1 n)
        (∀ n, (P n).Splits) ∧ Tendsto (fun n ↦ polyVariance (P n)) atTop atTop ∧
        TendstoInDistribution
          (fun n (k : ℕ) ↦ ((k : ℝ) - polyMean (P n)) / √(polyVariance (P n))) atTop id
          (fun n ↦ polyProbMeasure (P n)) (gaussianReal 0 1) := by
  let P : ℕ → ℝ[X] := fun n ↦ binomialGenPoly (n + 1) (1 / 2)
  have hsplit : ∀ n, (P n).Splits := fun n ↦ by
    dsimp only [P]; rw [binomialGenPoly_def, show bernoulliFactor (1 / 2 : ℝ) =
        C (1 / 2 : ℝ) * (X - C (-1 : ℝ)) from by
      rw [bernoulliFactor_def]; ext k; simp [coeff_C, coeff_X, coeff_one]; split_ifs <;> norm_num]
    exact ((Splits.C _).mul (Splits.X_sub_C _)).pow (n + 1)
  have hcoeff : ∀ n k, 0 ≤ (P n).coeff k := fun n k ↦ by
    dsimp only [P]; rw [coeff_binomialGenPoly]; positivity
  have h1 : ∀ n, 0 < (P n).eval 1 := fun n ↦ by simp [P, eval_one_binomialGenPoly]
  have hvar : Tendsto (fun n ↦ polyVariance (P n)) atTop atTop := by
    simp_rw [show ∀ n, polyVariance (P n) = ((n : ℝ) + 1) / 4 from fun n ↦ by
      dsimp only [P]; rw [polyVariance_binomialGenPoly]; push_cast; ring]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  exact ⟨inferInstance, P, hcoeff, h1, hsplit, hvar,
    tendstoInDistribution_of_splits_polynomial hsplit hcoeff h1 hvar⟩

end Witnesses

end ProbabilityTheory
