module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Domain-Limit Theorem for Riesz Bases in `L²`

Bounded restriction operators `L²(Ω, μ) →L[ℂ] L²(D, μ)` for measurable subsets `D ⊆ Ω` and the
general measure-theoretic domain-limit theorem for Riesz bases: if measurable subsets `D_n ⊆ Ω`
approximate `D` monotonically from inside (`D_n ∩ D ↑ D` a.e.) and outside (`D_n ∪ D ↓ D` a.e.),
and an increasing chain of subfamilies of `g : ι → L²(Ω, μ)` restricts to Riesz bases of
`L²(D_n, μ)` with uniform frame bounds in `[α₀, β₀]`, then the full family restricts to an
`(α₀, β₀)`-Riesz basis of `L²(D, μ)`. No `L^∞` bound or finite-measure hypothesis on `Ω` is
required.

## Main declarations

- `MeasureTheory.restrictLpCLM`: contractive `ℂ`-linear restriction
  `Lp ℂ 2 (μ.restrict Ω) →L[ℂ] Lp ℂ 2 (μ.restrict D)` for `D ⊆ Ω`, with `restrictLpCLM_def`,
  `coeFn_restrictLpCLM`, `norm_restrictLpCLM_le`, `norm_restrictLpCLM_sq_eq_setIntegral`, and
  `inner_restrictLpCLM_eq_setIntegral`.
- `MeasureTheory.isRieszBasis_restrictLpCLM_of_monotone_approx`: general domain-limit theorem for
  monotonically approximating measurable domains `D_n` and increasing index subsets `I n`.
- `MeasureTheory.isRieszBasis_restrictLpCLM_fixed_of_monotone_approx`: specialization for a fixed
  family `g : ι → Lp ℂ 2 (μ.restrict Ω)` with uniform Riesz bounds `(α₀, β₀)`.
- `MeasureTheory.exists_monotone_approx_rieszBasis_finTwo`: positive non-vacuity witness on
  `(Fin 2, Measure.count)`.
- `MeasureTheory.exists_monotone_approx_vanishing_lower_bound_not_rieszBasis_finTwo`: sharpness
  witness on `(Fin 2, Measure.count)` showing that dropping the uniform lower bound `0 < α₀`
  allows a sequence of Riesz bases whose limit is not a Riesz basis.
-/

public noncomputable section

open Filter Set Topology InnerProductSpace
open scoped InnerProductSpace ENNReal

namespace MeasureTheory

/-! ### Bounded `L²` restriction operator -/

section RestrictLpCLM

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- Contractive `ℂ`-linear restriction operator `L²(Ω, μ) →L[ℂ] L²(D, μ)` induced by an inclusion
`D ⊆ Ω`. -/
def restrictLpCLM {Ω D : Set α} (hD : D ⊆ Ω) :
    Lp ℂ 2 (μ.restrict Ω) →L[ℂ] Lp ℂ 2 (μ.restrict D) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_measure (Measure.restrict_mono hD le_rfl)).toLp u
      map_add' := fun u v ↦ Lp.ext <| by
        have hμ := Measure.restrict_mono (μ := μ) hD le_rfl
        filter_upwards
          [MemLp.coeFn_toLp ((Lp.memLp (u + v)).mono_measure hμ),
            Lp.coeFn_add (((Lp.memLp u).mono_measure hμ).toLp u)
              (((Lp.memLp v).mono_measure hμ).toLp v),
            MemLp.coeFn_toLp ((Lp.memLp u).mono_measure hμ),
            MemLp.coeFn_toLp ((Lp.memLp v).mono_measure hμ),
            ae_restrict_of_ae_restrict_of_subset hD (Lp.coeFn_add u v)] with x h1 h2 h3 h4 h5
        simp only [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c u ↦ Lp.ext <| by
        have hμ := Measure.restrict_mono (μ := μ) hD le_rfl
        filter_upwards
          [MemLp.coeFn_toLp ((Lp.memLp (c • u)).mono_measure hμ),
            Lp.coeFn_smul c (((Lp.memLp u).mono_measure hμ).toLp u),
            MemLp.coeFn_toLp ((Lp.memLp u).mono_measure hμ),
            ae_restrict_of_ae_restrict_of_subset hD (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4] }
    1 fun u ↦ by
      have hμ := Measure.restrict_mono (μ := μ) hD le_rfl
      change ‖((Lp.memLp u).mono_measure hμ).toLp u‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ hμ)

/-- Definitional formula for `MeasureTheory.restrictLpCLM`. -/
theorem restrictLpCLM_def {Ω D : Set α} (hD : D ⊆ Ω) (u : Lp ℂ 2 (μ.restrict Ω)) :
    restrictLpCLM μ hD u =
      ((Lp.memLp u).mono_measure (Measure.restrict_mono hD le_rfl)).toLp u := by rfl

/-- Pointwise a.e. equality `(restrictLpCLM μ hD u : α → ℂ) =ᵐ[μ.restrict D] u`. -/
theorem coeFn_restrictLpCLM {Ω D : Set α} (hD : D ⊆ Ω) (u : Lp ℂ 2 (μ.restrict Ω)) :
    (restrictLpCLM μ hD u : α → ℂ) =ᵐ[μ.restrict D] (u : α → ℂ) :=
  MemLp.coeFn_toLp ((Lp.memLp u).mono_measure (Measure.restrict_mono hD le_rfl))

/-- Operator norm contractivity `‖restrictLpCLM μ hD‖ ≤ 1`. -/
theorem norm_restrictLpCLM_le {Ω D : Set α} (hD : D ⊆ Ω) :
    ‖restrictLpCLM μ hD‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The `L²(D, μ)` inner product of two restricted functions equals the set integral over `D`. -/
theorem inner_restrictLpCLM_eq_setIntegral {Ω D : Set α} (hD : D ⊆ Ω)
    (u v : Lp ℂ 2 (μ.restrict Ω)) :
    ⟪restrictLpCLM μ hD u, restrictLpCLM μ hD v⟫_ℂ = ∫ x in D, ⟪u x, v x⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictLpCLM μ hD u, coeFn_restrictLpCLM μ hD v] with x hu hv
  rw [hu, hv]

/-- The squared `L²(D, μ)` norm of a restricted function equals `∫ x in D, ‖u x‖ ^ 2 ∂μ`. -/
theorem norm_restrictLpCLM_sq_eq_setIntegral {Ω D : Set α} (hD : D ⊆ Ω)
    (u : Lp ℂ 2 (μ.restrict Ω)) :
    ‖restrictLpCLM μ hD u‖ ^ 2 = ∫ x in D, ‖u x‖ ^ 2 ∂μ := by
  have hre : ‖restrictLpCLM μ hD u‖ ^ 2 =
      (⟪restrictLpCLM μ hD u, restrictLpCLM μ hD u⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (restrictLpCLM μ hD u)).symm
  rw [hre, inner_restrictLpCLM_eq_setIntegral]
  have hcast : (∫ x in D, ⟪u x, u x⟫_ℂ ∂μ) = ((∫ x in D, ‖u x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hpt : ∀ x : α, ⟪u x, u x⟫_ℂ = ((‖u x‖ ^ 2 : ℝ) : ℂ) := fun _ ↦ by simp
    simp_rw [hpt]
    exact integral_ofReal
  rw [hcast, Complex.ofReal_re]

end RestrictLpCLM

/-! ### Dominated convergence for monotonically approximating domains -/

section MonotoneApproxHelpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma norm_sq_eq_setIntegral_lp {D : Set α} (f : Lp ℂ 2 (μ.restrict D)) :
    ‖f‖ ^ 2 = ∫ x in D, ‖f x‖ ^ 2 ∂μ := by
  have hre : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def]
  have hcast : (∫ x in D, ⟪f x, f x⟫_ℂ ∂μ) = ((∫ x in D, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hpt : ∀ x : α, ⟪f x, f x⟫_ℂ = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun _ ↦ by simp
    simp_rw [hpt]
    exact integral_ofReal
  rw [hcast, Complex.ofReal_re]

private lemma integrable_norm_sq_lp {D : Set α} (f : Lp ℂ 2 (μ.restrict D)) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) (μ.restrict D) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private lemma ae_indicator_monotone_approx {D : Set α} {D_seq : ℕ → Set α}
    (hD_mono : ∀ n, D_seq n ∩ D ⊆ D_seq (n + 1) ∩ D)
    (hD_iUnion : (⋃ n, D_seq n ∩ D) =ᵐ[μ] D)
    (hD_anti : ∀ n, D_seq (n + 1) ∪ D ⊆ D_seq n ∪ D)
    (hD_iInter : (⋂ n, D_seq n ∪ D) =ᵐ[μ] D) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ D_seq n ↔ x ∈ D) := by
  have h1 : ∀ᵐ x ∂μ, (x ∈ ⋃ n, D_seq n ∩ D) ↔ x ∈ D := by
    filter_upwards [hD_iUnion] with x hx
    exact hx
  have h2 : ∀ᵐ x ∂μ, (x ∈ ⋂ n, D_seq n ∪ D) ↔ x ∈ D := by
    filter_upwards [hD_iInter] with x hx
    exact hx
  have hmono : Monotone (fun n ↦ D_seq n ∩ D) := monotone_nat_of_le_succ hD_mono
  have hanti : Antitone (fun n ↦ D_seq n ∪ D) := antitone_nat_of_succ_le hD_anti
  filter_upwards [h1, h2] with x hx1 hx2
  by_cases hxD : x ∈ D
  · obtain ⟨N, hN⟩ := mem_iUnion.mp (hx1.mpr hxD)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    exact iff_of_true (hmono hn hN).1 hxD
  · have hnot : x ∉ ⋂ n, D_seq n ∪ D := fun hmem ↦ hxD (hx2.mp hmem)
    rw [mem_iInter] at hnot
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    exact iff_of_false (fun hmem ↦ hN (hanti hn (Or.inl hmem))) hxD

private lemma tendsto_setIntegral_of_monotone_approx {Ω D : Set α} {D_seq : ℕ → Set α}
    (hDΩ : D ⊆ Ω) (hsub : ∀ n, D_seq n ⊆ Ω)
    (hD_meas : MeasurableSet D) (hD_seq_meas : ∀ n, MeasurableSet (D_seq n))
    (hD_mono : ∀ n, D_seq n ∩ D ⊆ D_seq (n + 1) ∩ D)
    (hD_iUnion : (⋃ n, D_seq n ∩ D) =ᵐ[μ] D)
    (hD_anti : ∀ n, D_seq (n + 1) ∪ D ⊆ D_seq n ∪ D)
    (hD_iInter : (⋂ n, D_seq n ∪ D) =ᵐ[μ] D)
    {φ : α → ℝ} (hφ : Integrable φ (μ.restrict Ω)) (hφ_nn : ∀ x, 0 ≤ φ x) :
    Tendsto (fun n ↦ ∫ x in D_seq n, φ x ∂μ) atTop (𝓝 (∫ x in D, φ x ∂μ)) := by
  have hrew : ∀ s : Set α, MeasurableSet s → s ⊆ Ω →
      ∫ x in s, φ x ∂μ = ∫ x, s.indicator φ x ∂(μ.restrict Ω) := fun s hs hsΩ ↦ by
    rw [integral_indicator hs, Measure.restrict_restrict hs, Set.inter_eq_left.mpr hsΩ]
  simp_rw [fun n ↦ hrew (D_seq n) (hD_seq_meas n) (hsub n), hrew D hD_meas hDΩ]
  refine tendsto_integral_of_dominated_convergence φ
    (fun n ↦ hφ.aestronglyMeasurable.indicator (hD_seq_meas n)) hφ
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · by_cases hx : x ∈ D_seq n
    · simp [Set.indicator_of_mem hx, Real.norm_of_nonneg (hφ_nn x)]
    · simp [Set.indicator_of_notMem hx, hφ_nn x]
  · filter_upwards [ae_restrict_of_ae
      (ae_indicator_monotone_approx hD_mono hD_iUnion hD_anti hD_iInter)] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    by_cases hxD : x ∈ D
    · simp [Set.indicator_of_mem hxD, Set.indicator_of_mem (hn.mpr hxD)]
    · simp [Set.indicator_of_notMem hxD, Set.indicator_of_notMem (mt hn.mp hxD)]

private lemma tendsto_setIntegral_inter_and_diff {D : Set α} {D_seq : ℕ → Set α}
    (hD_meas : MeasurableSet D) (hD_seq_meas : ∀ n, MeasurableSet (D_seq n))
    (hD_mono : ∀ n, D_seq n ∩ D ⊆ D_seq (n + 1) ∩ D)
    (hD_iUnion : (⋃ n, D_seq n ∩ D) =ᵐ[μ] D)
    {φ : α → ℝ} (hφ : Integrable φ (μ.restrict D)) (hφ_nn : ∀ x, 0 ≤ φ x) :
    Tendsto (fun n ↦ ∫ x in D_seq n ∩ D, φ x ∂μ) atTop (𝓝 (∫ x in D, φ x ∂μ)) ∧
      Tendsto (fun n ↦ ∫ x in D \ D_seq n, φ x ∂μ) atTop (𝓝 0) := by
  have h1 : ∀ᵐ x ∂μ, (x ∈ ⋃ n, D_seq n ∩ D) ↔ x ∈ D := by
    filter_upwards [hD_iUnion] with x hx
    exact hx
  have hmono : Monotone (fun n ↦ D_seq n ∩ D) := monotone_nat_of_le_succ hD_mono
  have hae_D : ∀ᵐ x ∂(μ.restrict D), ∀ᶠ n in atTop, x ∈ D_seq n := by
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hD_meas] with x hx1 hxD
    obtain ⟨N, hN⟩ := mem_iUnion.mp (hx1.mpr hxD)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hmono hn hN).1⟩
  have hrew_inter : ∀ n, ∫ x in D_seq n ∩ D, φ x ∂μ =
      ∫ x, (D_seq n).indicator φ x ∂(μ.restrict D) := fun n ↦ by
    rw [integral_indicator (hD_seq_meas n), Measure.restrict_restrict (hD_seq_meas n)]
  have hlim_inter : Tendsto (fun n ↦ ∫ x in D_seq n ∩ D, φ x ∂μ) atTop
      (𝓝 (∫ x in D, φ x ∂μ)) := by
    simp_rw [hrew_inter]
    refine tendsto_integral_of_dominated_convergence φ
      (fun n ↦ hφ.aestronglyMeasurable.indicator (hD_seq_meas n)) hφ
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · by_cases hx : x ∈ D_seq n
      · simp [Set.indicator_of_mem hx, Real.norm_of_nonneg (hφ_nn x)]
      · simp [Set.indicator_of_notMem hx, hφ_nn x]
    · filter_upwards [hae_D] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      simp [Set.indicator_of_mem hn]
  have hrew_diff : ∀ n, ∫ x in D \ D_seq n, φ x ∂μ =
      ∫ x, (D \ D_seq n).indicator φ x ∂(μ.restrict D) := fun n ↦ by
    rw [integral_indicator (hD_meas.diff (hD_seq_meas n)),
      Measure.restrict_restrict (hD_meas.diff (hD_seq_meas n)),
      Set.inter_eq_left.mpr Set.sdiff_subset]
  have hlim_diff : Tendsto (fun n ↦ ∫ x in D \ D_seq n, φ x ∂μ) atTop (𝓝 0) := by
    simp_rw [hrew_diff]
    rw [show (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂(μ.restrict D) by simp]
    refine tendsto_integral_of_dominated_convergence φ
      (fun n ↦ hφ.aestronglyMeasurable.indicator (hD_meas.diff (hD_seq_meas n))) hφ
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · by_cases hx : x ∈ D \ D_seq n
      · simp [Set.indicator_of_mem hx, Real.norm_of_nonneg (hφ_nn x)]
      · simp [Set.indicator_of_notMem hx, hφ_nn x]
    · filter_upwards [hae_D] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      have hnot : x ∉ D \ D_seq n := fun hmem ↦ hmem.2 hn
      simp [Set.indicator_of_notMem hnot]
  exact ⟨hlim_inter, hlim_diff⟩

end MonotoneApproxHelpers

/-! ### Domain-limit theorem for Riesz bases in `L²` -/

section DomainLimit

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma isRieszSequence_restrictLpCLM_of_monotone_approx
    {Ω D : Set α} {D_seq : ℕ → Set α} (hDΩ : D ⊆ Ω) (hsub : ∀ n, D_seq n ⊆ Ω)
    (hD_meas : MeasurableSet D) (hD_seq_meas : ∀ n, MeasurableSet (D_seq n))
    (hD_mono : ∀ n, D_seq n ∩ D ⊆ D_seq (n + 1) ∩ D)
    (hD_iUnion : (⋃ n, D_seq n ∩ D) =ᵐ[μ] D)
    (hD_anti : ∀ n, D_seq (n + 1) ∪ D ⊆ D_seq n ∪ D)
    (hD_iInter : (⋂ n, D_seq n ∪ D) =ᵐ[μ] D)
    {I : ℕ → Set ι} (hI_mono : Monotone I) (hI_union : (⋃ n, I n) = Set.univ)
    {g : ι → Lp ℂ 2 (μ.restrict Ω)} {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hαβ : α₀ ≤ β₀)
    (hbasis : ∀ n, ∃ A_n B_n, α₀ ≤ A_n ∧ B_n ≤ β₀ ∧
      IsRieszBasis ℂ (fun i : I n ↦ restrictLpCLM μ (hsub n) (g i)) A_n B_n) :
    IsRieszSequence ℂ (fun i : ι ↦ restrictLpCLM μ hDΩ (g i)) α₀ β₀ := by
  classical
  refine isRieszSequence_iff_finset.mpr ⟨hα₀, hαβ, fun s c ↦ ?_⟩
  have hcov : ∀ i : ι, ∃ n : ℕ, i ∈ I n := fun i ↦ by
    have hi : i ∈ ⋃ n, I n := by rw [hI_union]; trivial
    exact mem_iUnion.mp hi
  choose idx hidx using hcov
  let N : ℕ := s.sup idx
  have hs_sub : ∀ n, N ≤ n → ∀ i ∈ s, i ∈ I n := fun n hn i hi ↦
    hI_mono ((Finset.le_sup hi).trans hn) (hidx i)
  let u : Lp ℂ 2 (μ.restrict Ω) := ∑ i ∈ s, c i • g i
  have hnorm_D : ‖∑ i ∈ s, c i • restrictLpCLM μ hDΩ (g i)‖ ^ 2 = ∫ x in D, ‖u x‖ ^ 2 ∂μ := by
    have hmap : ∑ i ∈ s, c i • restrictLpCLM μ hDΩ (g i) = restrictLpCLM μ hDΩ u := by
      simp [u, map_sum, map_smul]
    rw [hmap, norm_restrictLpCLM_sq_eq_setIntegral]
  have hnorm_n : ∀ n, ‖∑ i ∈ s, c i • restrictLpCLM μ (hsub n) (g i)‖ ^ 2 =
      ∫ x in D_seq n, ‖u x‖ ^ 2 ∂μ := fun n ↦ by
    have hmap : ∑ i ∈ s, c i • restrictLpCLM μ (hsub n) (g i) =
        restrictLpCLM μ (hsub n) u := by
      simp [u, map_sum, map_smul]
    rw [hmap, norm_restrictLpCLM_sq_eq_setIntegral]
  have hlim : Tendsto (fun n ↦ ∫ x in D_seq n, ‖u x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x in D, ‖u x‖ ^ 2 ∂μ)) :=
    tendsto_setIntegral_of_monotone_approx hDΩ hsub hD_meas hD_seq_meas hD_mono hD_iUnion
      hD_anti hD_iInter (integrable_norm_sq_lp u) (fun _ ↦ sq_nonneg _)
  have hbounds_ev : ∀ᶠ n in atTop,
      α₀ * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ∫ x in D_seq n, ‖u x‖ ^ 2 ∂μ ∧
        ∫ x in D_seq n, ‖u x‖ ^ 2 ∂μ ≤ β₀ * (∑ i ∈ s, ‖c i‖ ^ 2) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨A_n, B_n, hAn, hBn, hb_n⟩ := hbasis n
    let emb : {i // i ∈ s} ↪ I n :=
      ⟨fun i ↦ ⟨i.val, hs_sub n hn i.val i.property⟩, fun a b hab ↦ by
        injection hab with hval
        exact Subtype.ext hval⟩
    let t : Finset (I n) := s.attach.map emb
    have hsum_c : ∑ j ∈ t, ‖c j.val‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
      rw [Finset.sum_map, ← Finset.sum_attach s (fun i ↦ ‖c i‖ ^ 2)]; rfl
    have hsum_v : ∑ j ∈ t, c j.val • restrictLpCLM μ (hsub n) (g j.val) =
        ∑ i ∈ s, c i • restrictLpCLM μ (hsub n) (g i) := by
      rw [Finset.sum_map, ← Finset.sum_attach s (fun i ↦ c i • restrictLpCLM μ (hsub n) (g i))]
      rfl
    have hlow := (isRieszBasis_iff.mp hb_n).1.le_norm_sum_sq t (fun j ↦ c j.val)
    have hupp := (isRieszBasis_iff.mp hb_n).1.norm_sum_sq_le t (fun j ↦ c j.val)
    rw [hsum_c, hsum_v, hnorm_n n] at hlow hupp
    have hS_nn : 0 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_right hAn hS_nn).trans hlow,
      hupp.trans (mul_le_mul_of_nonneg_right hBn hS_nn)⟩
  rw [hnorm_D]
  exact ⟨ge_of_tendsto hlim (hbounds_ev.mono fun _ h ↦ h.1),
    le_of_tendsto hlim (hbounds_ev.mono fun _ h ↦ h.2)⟩

private lemma eq_zero_of_orth_restrictLpCLM_of_monotone_approx
    {Ω D : Set α} {D_seq : ℕ → Set α} (hDΩ : D ⊆ Ω) (hsub : ∀ n, D_seq n ⊆ Ω)
    (hD_meas : MeasurableSet D) (hD_seq_meas : ∀ n, MeasurableSet (D_seq n))
    (hD_mono : ∀ n, D_seq n ∩ D ⊆ D_seq (n + 1) ∩ D)
    (hD_iUnion : (⋃ n, D_seq n ∩ D) =ᵐ[μ] D)
    {I : ℕ → Set ι} {g : ι → Lp ℂ 2 (μ.restrict Ω)} {α₀ β₀ : ℝ} (hα₀ : 0 < α₀)
    (hbessel : IsBesselFamily ℂ (fun i : ι ↦ restrictLpCLM μ hDΩ (g i)) β₀)
    (hbasis : ∀ n, ∃ A_n B_n, α₀ ≤ A_n ∧ B_n ≤ β₀ ∧
      IsRieszBasis ℂ (fun i : I n ↦ restrictLpCLM μ (hsub n) (g i)) A_n B_n)
    {f : Lp ℂ 2 (μ.restrict D)} (hf_orth : ∀ i : ι, ⟪restrictLpCLM μ hDΩ (g i), f⟫_ℂ = 0) :
    f = 0 := by
  have hf_ind_memLp : MemLp (D.indicator (f : α → ℂ)) 2 (μ.restrict Ω) := by
    rw [memLp_indicator_iff_restrict hD_meas.nullMeasurableSet,
      Measure.restrict_restrict hD_meas, Set.inter_eq_left.mpr hDΩ]
    exact Lp.memLp f
  let f_ext : Lp ℂ 2 (μ.restrict Ω) := hf_ind_memLp.toLp (D.indicator (f : α → ℂ))
  have hf_ext_ae : (f_ext : α → ℂ) =ᵐ[μ.restrict Ω] D.indicator (f : α → ℂ) :=
    MemLp.coeFn_toLp hf_ind_memLp
  have hineq : ∀ n : ℕ,
      α₀ * (∫ x in D_seq n ∩ D, ‖f x‖ ^ 2 ∂μ) ≤ β₀ * (∫ x in D \ D_seq n, ‖f x‖ ^ 2 ∂μ) := by
    intro n
    obtain ⟨A_n, B_n, hAn, _, hb_n⟩ := hbasis n
    have hframe_n := isHilbertFrame_iff.mp hb_n.isHilbertFrame
    let f_n : Lp ℂ 2 (μ.restrict (D_seq n)) := restrictLpCLM μ (hsub n) f_ext
    have hae_Dn : (f_ext : α → ℂ) =ᵐ[μ.restrict (D_seq n)] D.indicator (f : α → ℂ) :=
      ae_restrict_of_ae_restrict_of_subset (hsub n) hf_ext_ae
    have hfn_norm : ‖f_n‖ ^ 2 = ∫ x in D_seq n ∩ D, ‖f x‖ ^ 2 ∂μ := by
      rw [norm_restrictLpCLM_sq_eq_setIntegral]
      calc ∫ x in D_seq n, ‖f_ext x‖ ^ 2 ∂μ
          = ∫ x in D_seq n, ‖D.indicator (f : α → ℂ) x‖ ^ 2 ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hae_Dn] with x hx
            rw [hx]
        _ = ∫ x in D_seq n, D.indicator (fun y ↦ ‖f y‖ ^ 2) x ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            by_cases hx : x ∈ D <;> simp [hx]
        _ = ∫ x in D_seq n ∩ D, ‖f x‖ ^ 2 ∂μ := by
            rw [integral_indicator hD_meas, Measure.restrict_restrict hD_meas, Set.inter_comm]
    have hdiff_meas : MeasurableSet (D \ D_seq n) := hD_meas.diff (hD_seq_meas n)
    have hf_rem_memLp : MemLp ((D \ D_seq n).indicator (f : α → ℂ)) 2 (μ.restrict D) :=
      (Lp.memLp f).indicator hdiff_meas.nullMeasurableSet
    let f_rem : Lp ℂ 2 (μ.restrict D) :=
      hf_rem_memLp.toLp ((D \ D_seq n).indicator (f : α → ℂ))
    have hf_rem_ae : (f_rem : α → ℂ) =ᵐ[μ.restrict D] (D \ D_seq n).indicator (f : α → ℂ) :=
      MemLp.coeFn_toLp hf_rem_memLp
    have hf_rem_norm : ‖f_rem‖ ^ 2 = ∫ x in D \ D_seq n, ‖f x‖ ^ 2 ∂μ := by
      rw [norm_sq_eq_setIntegral_lp]
      calc ∫ x in D, ‖f_rem x‖ ^ 2 ∂μ
          = ∫ x in D, ‖(D \ D_seq n).indicator (f : α → ℂ) x‖ ^ 2 ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hf_rem_ae] with x hx
            rw [hx]
        _ = ∫ x in D, (D \ D_seq n).indicator (fun y ↦ ‖f y‖ ^ 2) x ∂μ := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            by_cases hx : x ∈ D \ D_seq n <;> simp [hx]
        _ = ∫ x in D \ D_seq n, ‖f x‖ ^ 2 ∂μ := by
            rw [integral_indicator hdiff_meas, Measure.restrict_restrict hdiff_meas,
              Set.inter_eq_left.mpr Set.sdiff_subset]
    have hinner_eq : ∀ i : ι,
        ⟪restrictLpCLM μ (hsub n) (g i), f_n⟫_ℂ = -⟪restrictLpCLM μ hDΩ (g i), f_rem⟫_ℂ := by
      intro i
      have h1 : ⟪restrictLpCLM μ (hsub n) (g i), f_n⟫_ℂ =
          ∫ x in D_seq n ∩ D, ⟪g i x, f x⟫_ℂ ∂μ := by
        rw [inner_restrictLpCLM_eq_setIntegral]
        calc ∫ x in D_seq n, ⟪g i x, f_ext x⟫_ℂ ∂μ
            = ∫ x in D_seq n, ⟪g i x, D.indicator (f : α → ℂ) x⟫_ℂ ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [hae_Dn] with x hx
              rw [hx]
          _ = ∫ x in D_seq n, D.indicator (fun y ↦ ⟪g i y, f y⟫_ℂ) x ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              by_cases hx : x ∈ D <;> simp [hx]
          _ = ∫ x in D_seq n ∩ D, ⟪g i x, f x⟫_ℂ ∂μ := by
              rw [integral_indicator hD_meas, Measure.restrict_restrict hD_meas, Set.inter_comm]
      have h2 : ⟪restrictLpCLM μ hDΩ (g i), f_rem⟫_ℂ =
          ∫ x in D \ D_seq n, ⟪g i x, f x⟫_ℂ ∂μ := by
        rw [L2.inner_def]
        calc ∫ x in D, ⟪restrictLpCLM μ hDΩ (g i) x, f_rem x⟫_ℂ ∂μ
            = ∫ x in D, ⟪g i x, (D \ D_seq n).indicator (f : α → ℂ) x⟫_ℂ ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [coeFn_restrictLpCLM μ hDΩ (g i), hf_rem_ae] with x hg hf'
              rw [hg, hf']
          _ = ∫ x in D, (D \ D_seq n).indicator (fun y ↦ ⟪g i y, f y⟫_ℂ) x ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              by_cases hx : x ∈ D \ D_seq n <;> simp [hx]
          _ = ∫ x in D \ D_seq n, ⟪g i x, f x⟫_ℂ ∂μ := by
              rw [integral_indicator hdiff_meas, Measure.restrict_restrict hdiff_meas,
                Set.inter_eq_left.mpr Set.sdiff_subset]
      have h3 : (∫ x in D, ⟪g i x, f x⟫_ℂ ∂μ) = 0 := by
        have hgi := hf_orth i
        rw [L2.inner_def] at hgi
        rw [← hgi]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_restrictLpCLM μ hDΩ (g i)] with x hg
        rw [hg]
      have hint_gf : IntegrableOn (fun x ↦ ⟪g i x, f x⟫_ℂ) D μ := by
        refine (L2.integrable_inner (𝕜 := ℂ) (restrictLpCLM μ hDΩ (g i)) f).congr ?_
        filter_upwards [coeFn_restrictLpCLM μ hDΩ (g i)] with x hg
        rw [hg]
      have hsplit : (∫ x in D_seq n ∩ D, ⟪g i x, f x⟫_ℂ ∂μ) +
          (∫ x in D \ D_seq n, ⟪g i x, f x⟫_ℂ ∂μ) = ∫ x in D, ⟪g i x, f x⟫_ℂ ∂μ := by
        have hdisj : Disjoint (D_seq n ∩ D) (D \ D_seq n) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
        have hunion : (D_seq n ∩ D) ∪ (D \ D_seq n) = D := by
          ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
        rw [← setIntegral_union hdisj hdiff_meas
          (hint_gf.mono_set Set.inter_subset_right) (hint_gf.mono_set Set.sdiff_subset), hunion]
      rw [h1, h2]
      exact eq_neg_of_add_eq_zero_left (hsplit.trans h3)
    have hlow_n := (hframe_n.2.2 f_n).2.1
    rw [hfn_norm] at hlow_n
    have hα_le : α₀ * (∫ x in D_seq n ∩ D, ‖f x‖ ^ 2 ∂μ) ≤
        ∑' i : I n, ‖⟪restrictLpCLM μ (hsub n) (g i.val), f_n⟫_ℂ‖ ^ 2 := by
      have hint_nn : 0 ≤ ∫ x in D_seq n ∩ D, ‖f x‖ ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      exact (mul_le_mul_of_nonneg_right hAn hint_nn).trans hlow_n
    have htsum_le : (∑' i : I n, ‖⟪restrictLpCLM μ (hsub n) (g i.val), f_n⟫_ℂ‖ ^ 2) ≤
        ∑' i : ι, ‖⟪restrictLpCLM μ hDΩ (g i), f_rem⟫_ℂ‖ ^ 2 := by
      have hrew_term : (fun i : I n ↦ ‖⟪restrictLpCLM μ (hsub n) (g i.val), f_n⟫_ℂ‖ ^ 2) =
          fun i : I n ↦ ‖⟪restrictLpCLM μ hDΩ (g i.val), f_rem⟫_ℂ‖ ^ 2 := by
        funext i; rw [hinner_eq i.val, norm_neg]
      rw [hrew_term]
      exact tsum_comp_le_tsum_of_inj (hbessel.summable f_rem) (fun _ ↦ sq_nonneg _)
        Subtype.val_injective
    have hupp_D : (∑' i : ι, ‖⟪restrictLpCLM μ hDΩ (g i), f_rem⟫_ℂ‖ ^ 2) ≤
        β₀ * (∫ x in D \ D_seq n, ‖f x‖ ^ 2 ∂μ) := by
      rw [← hf_rem_norm]
      exact hbessel.tsum_le f_rem
    exact (hα_le.trans htsum_le).trans hupp_D
  obtain ⟨hlim_inter, hlim_diff⟩ := tendsto_setIntegral_inter_and_diff hD_meas hD_seq_meas
    hD_mono hD_iUnion (integrable_norm_sq_lp f) (fun _ ↦ sq_nonneg _)
  have hle_zero : α₀ * (∫ x in D, ‖f x‖ ^ 2 ∂μ) ≤ 0 := by
    have hlim_rhs : Tendsto (fun n ↦ β₀ * (∫ x in D \ D_seq n, ‖f x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa using hlim_diff.const_mul β₀
    exact le_of_tendsto_of_tendsto (hlim_inter.const_mul α₀) hlim_rhs
      (Eventually.of_forall hineq)
  rw [← norm_sq_eq_setIntegral_lp f] at hle_zero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle_zero hα₀) (sq_nonneg ‖f‖)))

/-- **Domain-limit theorem for Riesz bases in `L²`**: if measurable subsets `D_seq n ⊆ Ω`
approximate a measurable set `D ⊆ Ω` monotonically from inside (`D_seq n ∩ D ↑ D` a.e.) and
outside (`D_seq n ∪ D ↓ D` a.e.), `I : ℕ → Set ι` is a monotone exhaustion of `Set.univ`, and for
each `n` the subfamily `{g i | i ∈ I n}` restricts to a Riesz basis of `L²(D_seq n, μ)` with frame
bounds inside `[α₀, β₀]` (`0 < α₀ ≤ β₀`), then `{g i | i : ι}` restricts to an `(α₀, β₀)`-Riesz
basis of `L²(D, μ)`. -/
theorem isRieszBasis_restrictLpCLM_of_monotone_approx
    {Ω D : Set α} {D_seq : ℕ → Set α} (hDΩ : D ⊆ Ω) (hsub : ∀ n, D_seq n ⊆ Ω)
    (hD_meas : MeasurableSet D) (hD_seq_meas : ∀ n, MeasurableSet (D_seq n))
    (hD_mono : ∀ n, D_seq n ∩ D ⊆ D_seq (n + 1) ∩ D)
    (hD_iUnion : (⋃ n, D_seq n ∩ D) =ᵐ[μ] D)
    (hD_anti : ∀ n, D_seq (n + 1) ∪ D ⊆ D_seq n ∪ D)
    (hD_iInter : (⋂ n, D_seq n ∪ D) =ᵐ[μ] D)
    {I : ℕ → Set ι} (hI_mono : Monotone I) (hI_union : (⋃ n, I n) = Set.univ)
    {g : ι → Lp ℂ 2 (μ.restrict Ω)} {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hαβ : α₀ ≤ β₀)
    (hbasis : ∀ n, ∃ A_n B_n, α₀ ≤ A_n ∧ B_n ≤ β₀ ∧
      IsRieszBasis ℂ (fun i : I n ↦ restrictLpCLM μ (hsub n) (g i)) A_n B_n) :
    IsRieszBasis ℂ (fun i : ι ↦ restrictLpCLM μ hDΩ (g i)) α₀ β₀ := by
  have hriesz := isRieszSequence_restrictLpCLM_of_monotone_approx hDΩ hsub hD_meas hD_seq_meas
    hD_mono hD_iUnion hD_anti hD_iInter hI_mono hI_union hα₀ hαβ hbasis
  refine isRieszBasis_iff.mpr ⟨hriesz, ?_⟩
  set V : Submodule ℂ (Lp ℂ 2 (μ.restrict D)) :=
    (Submodule.span ℂ (Set.range fun i : ι ↦ restrictLpCLM μ hDΩ (g i))).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have horth : Vᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hfV
    exact eq_zero_of_orth_restrictLpCLM_of_monotone_approx hDΩ hsub hD_meas hD_seq_meas hD_mono
      hD_iUnion hα₀ hriesz.isBesselFamily hbasis fun i ↦
        (Submodule.mem_orthogonal V f).mp hfV (restrictLpCLM μ hDΩ (g i))
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  calc V = Vᗮᗮ := V.orthogonal_orthogonal.symm
    _ = (⊥ : Submodule ℂ (Lp ℂ 2 (μ.restrict D)))ᗮ := by rw [horth]
    _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- Fixed-family specialization of `isRieszBasis_restrictLpCLM_of_monotone_approx`: if the same
indexed family `g : ι → L²(Ω, μ)` restricts to an `(α₀, β₀)`-Riesz basis of `L²(D_seq n, μ)` for
every `n` along a monotone approximation of `D`, then it restricts to an `(α₀, β₀)`-Riesz basis
of `L²(D, μ)`. -/
theorem isRieszBasis_restrictLpCLM_fixed_of_monotone_approx
    {Ω D : Set α} {D_seq : ℕ → Set α} (hDΩ : D ⊆ Ω) (hsub : ∀ n, D_seq n ⊆ Ω)
    (hD_meas : MeasurableSet D) (hD_seq_meas : ∀ n, MeasurableSet (D_seq n))
    (hD_mono : ∀ n, D_seq n ∩ D ⊆ D_seq (n + 1) ∩ D)
    (hD_iUnion : (⋃ n, D_seq n ∩ D) =ᵐ[μ] D)
    (hD_anti : ∀ n, D_seq (n + 1) ∪ D ⊆ D_seq n ∪ D)
    (hD_iInter : (⋂ n, D_seq n ∪ D) =ᵐ[μ] D)
    {g : ι → Lp ℂ 2 (μ.restrict Ω)} {α₀ β₀ : ℝ}
    (hbasis : ∀ n, IsRieszBasis ℂ (fun i : ι ↦ restrictLpCLM μ (hsub n) (g i)) α₀ β₀) :
    IsRieszBasis ℂ (fun i : ι ↦ restrictLpCLM μ hDΩ (g i)) α₀ β₀ := by
  have hr0 := isRieszSequence_iff.mp (isRieszBasis_iff.mp (hbasis 0)).1
  let e : (Set.univ : Set ι) ≃ ι := Equiv.Set.univ ι
  refine isRieszBasis_restrictLpCLM_of_monotone_approx hDΩ hsub hD_meas hD_seq_meas hD_mono
    hD_iUnion hD_anti hD_iInter (I := fun _ ↦ Set.univ) monotone_const
    (Set.iUnion_const (Set.univ : Set ι)) hr0.1 hr0.2.1 fun n ↦ ⟨α₀, β₀, le_rfl, le_rfl, ?_⟩
  exact (isRieszBasis_comp_equiv_iff e).mpr (hbasis n)

end DomainLimit

/-! ### Non-vacuity and sharpness witnesses on `(Fin 2, Measure.count)` -/

section Witnesses

private lemma memLp_finTwo_count (f : Fin 2 → ℂ) (s : Set (Fin 2)) :
    MemLp f 2 ((Measure.count : Measure (Fin 2)).restrict s) :=
  MemLp.of_discrete

private lemma eq_of_ae_eq_count_univ {f g : Fin 2 → ℂ}
    (h : f =ᵐ[(Measure.count : Measure (Fin 2)).restrict Set.univ] g) (j : Fin 2) :
    f j = g j := by
  rw [Measure.restrict_univ] at h
  by_contra hne
  have hpos : (0 : ℝ≥0∞) < (Measure.count : Measure (Fin 2)) {x : Fin 2 | ¬ f x = g x} :=
    lt_of_lt_of_le (by simp) (measure_mono (Set.singleton_subset_iff.mpr hne))
  rw [ae_iff.mp h] at hpos
  exact lt_irrefl 0 hpos

private lemma norm_sq_lp_finTwo_count_univ
    (f : Lp ℂ 2 ((Measure.count : Measure (Fin 2)).restrict Set.univ)) :
    ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 := by
  rw [norm_sq_eq_setIntegral_lp]
  have hrew : (∫ x in Set.univ, ‖f x‖ ^ 2 ∂(Measure.count : Measure (Fin 2))) =
      ∫ x : Fin 2, ‖f x‖ ^ 2 ∂(Measure.count : Measure (Fin 2)) := setIntegral_univ
  rw [hrew, integral_count, Fin.sum_univ_two]

private def stdBasisFinTwoLp :
    Fin 2 → Lp ℂ 2 ((Measure.count : Measure (Fin 2)).restrict Set.univ) :=
  fun i ↦ (memLp_finTwo_count (fun j ↦ if j = i then (1 : ℂ) else 0) Set.univ).toLp _

private lemma stdBasisFinTwoLp_apply (i j : Fin 2) :
    (stdBasisFinTwoLp i : Fin 2 → ℂ) j = if j = i then (1 : ℂ) else 0 :=
  eq_of_ae_eq_count_univ
    (MemLp.coeFn_toLp (memLp_finTwo_count (fun k ↦ if k = i then (1 : ℂ) else 0) Set.univ)) j

private lemma lp_finTwo_decomp
    (f : Lp ℂ 2 ((Measure.count : Measure (Fin 2)).restrict Set.univ)) :
    f = f 0 • stdBasisFinTwoLp 0 + f 1 • stdBasisFinTwoLp 1 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (f 0 • stdBasisFinTwoLp 0) (f 1 • stdBasisFinTwoLp 1),
    Lp.coeFn_smul (f 0) (stdBasisFinTwoLp 0),
    Lp.coeFn_smul (f 1) (stdBasisFinTwoLp 1)] with j hadd h0 h1
  rw [hadd, Pi.add_apply, h0, h1, Pi.smul_apply, Pi.smul_apply,
    stdBasisFinTwoLp_apply, stdBasisFinTwoLp_apply]
  fin_cases j <;> simp

/-- Positive non-vacuity witness on `(Fin 2, Measure.count)` with strictly increasing approximating
domains `D_seq 0 = {0}`, `D_seq (n + 1) = Set.univ` and index sets `I 0 = {0}`,
`I (n + 1) = Set.univ`, exercising `isRieszBasis_restrictLpCLM_of_monotone_approx` to produce a
`(1, 1)`-Riesz basis of `L²(Fin 2, Measure.count)`. -/
theorem exists_monotone_approx_rieszBasis_finTwo :
    ∃ (D_seq : ℕ → Set (Fin 2)) (I : ℕ → Set (Fin 2))
      (g : Fin 2 → Lp ℂ 2 ((Measure.count : Measure (Fin 2)).restrict Set.univ)),
      (∀ n, D_seq n ∩ Set.univ ⊆ D_seq (n + 1) ∩ Set.univ) ∧
      ((⋃ n, D_seq n ∩ Set.univ) =ᵐ[(Measure.count : Measure (Fin 2))] Set.univ) ∧
      (∀ n, D_seq (n + 1) ∪ Set.univ ⊆ D_seq n ∪ Set.univ) ∧
      ((⋂ n, D_seq n ∪ Set.univ) =ᵐ[(Measure.count : Measure (Fin 2))] Set.univ) ∧
      Monotone I ∧ (⋃ n, I n) = Set.univ ∧
      (∀ n, IsRieszBasis ℂ
        (fun i : I n ↦ restrictLpCLM (Measure.count : Measure (Fin 2))
          (Set.subset_univ (D_seq n)) (g i)) 1 1) ∧
      IsRieszBasis ℂ
        (fun i : Fin 2 ↦ restrictLpCLM (Measure.count : Measure (Fin 2))
          (Set.Subset.refl (Set.univ : Set (Fin 2))) (g i)) 1 1 := by
  let μ : Measure (Fin 2) := Measure.count
  let D_seq : ℕ → Set (Fin 2) := fun n ↦ if n = 0 then {0} else Set.univ
  let I : ℕ → Set (Fin 2) := fun n ↦ if n = 0 then {0} else Set.univ
  have hD_mono : ∀ n, D_seq n ∩ Set.univ ⊆ D_seq (n + 1) ∩ Set.univ := fun n ↦ by
    cases n <;> simp [D_seq]
  have hD_iUnion : (⋃ n, D_seq n ∩ Set.univ) =ᵐ[μ] Set.univ := by
    rw [Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨1, by simp [D_seq]⟩]
  have hD_anti : ∀ n, D_seq (n + 1) ∪ Set.univ ⊆ D_seq n ∪ Set.univ := fun _ ↦ by simp
  have hD_iInter : (⋂ n, D_seq n ∪ Set.univ) =ᵐ[μ] Set.univ := by
    rw [Set.iInter_eq_univ.mpr fun _ ↦ Set.union_univ _]
  have hI_mono : Monotone I := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    cases n <;> simp [I]
  have hI_union : (⋃ n, I n) = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr fun x ↦ ⟨1, by simp [I]⟩
  have horth : Orthonormal ℂ stdBasisFinTwoLp := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hsq : ‖stdBasisFinTwoLp i‖ ^ 2 = 1 := by
        rw [norm_sq_lp_finTwo_count_univ, stdBasisFinTwoLp_apply, stdBasisFinTwoLp_apply]
        fin_cases i <;> simp
      nlinarith [norm_nonneg (stdBasisFinTwoLp i)]
    · change ⟪stdBasisFinTwoLp i, stdBasisFinTwoLp j⟫_ℂ = 0
      rw [L2.inner_def]
      have hrew : (∫ x in Set.univ, ⟪stdBasisFinTwoLp i x, stdBasisFinTwoLp j x⟫_ℂ ∂μ) =
          ∫ x : Fin 2, ⟪stdBasisFinTwoLp i x, stdBasisFinTwoLp j x⟫_ℂ ∂μ := setIntegral_univ
      rw [hrew, integral_count, Fin.sum_univ_two,
        stdBasisFinTwoLp_apply, stdBasisFinTwoLp_apply,
        stdBasisFinTwoLp_apply, stdBasisFinTwoLp_apply]
      fin_cases i <;> fin_cases j <;> simp_all
  have hdense : Dense (Submodule.span ℂ (Set.range stdBasisFinTwoLp) :
      Set (Lp ℂ 2 (μ.restrict Set.univ))) := by
    have hspan : Submodule.span ℂ (Set.range stdBasisFinTwoLp) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      rw [lp_finTwo_decomp f]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [hspan]
    exact dense_univ
  have hbasis_e : IsRieszBasis ℂ stdBasisFinTwoLp 1 1 :=
    isRieszBasis_iff.mpr ⟨horth.isRieszSequence, hdense⟩
  have hbasis_n : ∀ n, IsRieszBasis ℂ
      (fun i : I n ↦ restrictLpCLM μ (Set.subset_univ (D_seq n)) (stdBasisFinTwoLp i)) 1 1 := by
    intro n
    cases n with
    | zero =>
      change IsRieszBasis ℂ
        (fun i : ({0} : Set (Fin 2)) ↦
          restrictLpCLM μ (Set.subset_univ ({0} : Set (Fin 2))) (stdBasisFinTwoLp i)) 1 1
      let v0 : ({0} : Set (Fin 2)) → Lp ℂ 2 (μ.restrict ({0} : Set (Fin 2))) :=
        fun i ↦ restrictLpCLM μ (Set.subset_univ ({0} : Set (Fin 2))) (stdBasisFinTwoLp i)
      have horth0 : Orthonormal ℂ v0 := by
        refine ⟨fun i ↦ ?_, fun i j hij ↦ (hij (Subtype.ext ?_)).elim⟩
        · have hi0 : i.val = 0 := Set.mem_singleton_iff.mp i.property
          have hsq : ‖v0 i‖ ^ 2 = 1 := by
            rw [norm_restrictLpCLM_sq_eq_setIntegral,
              ← integral_indicator (MeasurableSet.of_discrete (s := ({0} : Set (Fin 2)))),
              integral_count, Fin.sum_univ_two]
            simp [hi0, stdBasisFinTwoLp_apply]
          nlinarith [norm_nonneg (v0 i)]
        · exact (Set.mem_singleton_iff.mp i.property).trans
            (Set.mem_singleton_iff.mp j.property).symm
      have hdense0 : Dense (Submodule.span ℂ (Set.range v0) :
          Set (Lp ℂ 2 (μ.restrict ({0} : Set (Fin 2))))) := by
        have hspan0 : Submodule.span ℂ (Set.range v0) = ⊤ := by
          rw [eq_top_iff]
          intro f _
          let i0 : ({0} : Set (Fin 2)) := ⟨0, Set.mem_singleton 0⟩
          have hf_eq : f = f 0 • v0 i0 := by
            refine Lp.ext ?_
            filter_upwards [Lp.coeFn_smul (f 0) (v0 i0),
              coeFn_restrictLpCLM μ (Set.subset_univ ({0} : Set (Fin 2))) (stdBasisFinTwoLp 0),
              ae_restrict_mem (MeasurableSet.of_discrete (s := ({0} : Set (Fin 2))))]
              with x hsmul hres hx
            have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
            subst hx0
            simp [v0, i0, hsmul, hres, stdBasisFinTwoLp_apply]
          rw [hf_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i0, rfl⟩)
        rw [hspan0]
        exact dense_univ
      exact isRieszBasis_iff.mpr ⟨horth0.isRieszSequence, hdense0⟩
    | succ k =>
      change IsRieszBasis ℂ
        (fun i : (Set.univ : Set (Fin 2)) ↦
          restrictLpCLM μ (Set.subset_univ (Set.univ : Set (Fin 2))) (stdBasisFinTwoLp i)) 1 1
      have hrestr_eq : (fun i : (Set.univ : Set (Fin 2)) ↦
          restrictLpCLM μ (Set.subset_univ (Set.univ : Set (Fin 2))) (stdBasisFinTwoLp i)) =
          stdBasisFinTwoLp ∘ (Equiv.Set.univ (Fin 2)) := by
        funext i
        exact Lp.ext (coeFn_restrictLpCLM μ (Set.subset_univ Set.univ) (stdBasisFinTwoLp i))
      rw [hrestr_eq]
      exact (isRieszBasis_comp_equiv_iff (Equiv.Set.univ (Fin 2))).mpr hbasis_e
  refine ⟨D_seq, I, stdBasisFinTwoLp, hD_mono, hD_iUnion, hD_anti, hD_iInter, hI_mono, hI_union,
    hbasis_n, ?_⟩
  exact isRieszBasis_restrictLpCLM_of_monotone_approx
    Set.Subset.rfl (fun n ↦ Set.subset_univ (D_seq n))
    MeasurableSet.univ (fun _ ↦ MeasurableSet.of_discrete)
    hD_mono hD_iUnion hD_anti hD_iInter hI_mono hI_union zero_lt_one le_rfl
    fun n ↦ ⟨1, 1, le_rfl, le_rfl, hbasis_n n⟩

/-- Sharpness witness on `(Fin 2, Measure.count)`: if the uniform positive lower bound `0 < α₀` is
dropped, a sequence of `(1 / (n + 1) ^ 2, 1)`-Riesz bases on `L²(Fin 2, Measure.count)` can
converge pointwise in norm to a degenerate family `(e₀, 0)` that is not a Riesz basis for any
bounds `A, B`. -/
theorem exists_monotone_approx_vanishing_lower_bound_not_rieszBasis_finTwo :
    ∃ (g_seq : ℕ → Fin 2 → Lp ℂ 2 ((Measure.count : Measure (Fin 2)).restrict Set.univ))
      (g_lim : Fin 2 → Lp ℂ 2 ((Measure.count : Measure (Fin 2)).restrict Set.univ)),
      (∀ i : Fin 2, Tendsto (fun n ↦ g_seq n i) atTop (𝓝 (g_lim i))) ∧
      (∀ n : ℕ, IsRieszBasis ℂ (g_seq n) (1 / ((n : ℝ) + 1) ^ 2) 1) ∧
      (∀ A B : ℝ, ¬ IsRieszBasis ℂ g_lim A B) := by
  let μ : Measure (Fin 2) := Measure.count
  let g_seq : ℕ → Fin 2 → Lp ℂ 2 (μ.restrict Set.univ) := fun n i ↦
    match i with
    | 0 => stdBasisFinTwoLp 0
    | 1 => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) • stdBasisFinTwoLp 1
  let g_lim : Fin 2 → Lp ℂ 2 (μ.restrict Set.univ) := fun i ↦
    match i with
    | 0 => stdBasisFinTwoLp 0
    | 1 => 0
  refine ⟨g_seq, g_lim, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact tendsto_const_nhds
    · have hsc : Tendsto (fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
        simpa [Function.comp_def] using hcomp
      simpa [g_seq, g_lim] using hsc.smul_const (stdBasisFinTwoLp 1)
  · intro n
    set r : ℝ := 1 / ((n : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      linarith
    have hr_sq : r ^ 2 = 1 / ((n : ℝ) + 1) ^ 2 := by simp [r]
    have hriesz : IsRieszSequence ℂ (g_seq n) (1 / ((n : ℝ) + 1) ^ 2) 1 := by
      refine isRieszSequence_iff_finset.mpr
        ⟨by positivity, by rw [← hr_sq]; nlinarith, fun s c ↦ ?_⟩
      let c' : Fin 2 → ℂ := fun i ↦ if i ∈ s then c i else 0
      have hsum_c : ∑ i ∈ s, ‖c i‖ ^ 2 = ‖c' 0‖ ^ 2 + ‖c' 1‖ ^ 2 := by
        have hrew : ∑ i ∈ s, ‖c i‖ ^ 2 = ∑ i : Fin 2, ‖c' i‖ ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          · refine Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
          · intro i _ hi; simp [c', hi]
        rw [hrew, Fin.sum_univ_two]
      have hsum_v : ∑ i ∈ s, c i • g_seq n i =
          c' 0 • stdBasisFinTwoLp 0 + (c' 1 * (r : ℂ)) • stdBasisFinTwoLp 1 := by
        have hrew : ∑ i ∈ s, c i • g_seq n i = ∑ i : Fin 2, c' i • g_seq n i := by
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          · refine Finset.sum_congr rfl fun i hi ↦ by simp [c', hi]
          · intro i _ hi; simp [c', hi]
        rw [hrew, Fin.sum_univ_two]
        simp [g_seq, r, smul_smul]
      have hnorm : ‖∑ i ∈ s, c i • g_seq n i‖ ^ 2 = ‖c' 0‖ ^ 2 + r ^ 2 * ‖c' 1‖ ^ 2 := by
        rw [hsum_v, norm_sq_lp_finTwo_count_univ]
        have hae_val :
            (c' 0 • stdBasisFinTwoLp 0 + (c' 1 * (r : ℂ)) • stdBasisFinTwoLp 1 :
              Lp ℂ 2 (μ.restrict Set.univ)) =ᵐ[μ.restrict Set.univ]
            fun j : Fin 2 ↦ if j = 0 then c' 0 else c' 1 * (r : ℂ) := by
          filter_upwards [Lp.coeFn_add (c' 0 • stdBasisFinTwoLp 0)
              ((c' 1 * (r : ℂ)) • stdBasisFinTwoLp 1),
            Lp.coeFn_smul (c' 0) (stdBasisFinTwoLp 0),
            Lp.coeFn_smul (c' 1 * (r : ℂ)) (stdBasisFinTwoLp 1)] with x hadd h0 h1
          rw [hadd, Pi.add_apply, h0, h1, Pi.smul_apply, Pi.smul_apply,
            stdBasisFinTwoLp_apply, stdBasisFinTwoLp_apply]
          fin_cases x <;> simp
        have hval0 := eq_of_ae_eq_count_univ hae_val 0
        have hval1 := eq_of_ae_eq_count_univ hae_val 1
        rw [hval0, hval1]
        simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow]
        ring
      rw [hsum_c, hnorm, ← hr_sq]
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith
      exact ⟨by nlinarith [sq_nonneg ‖c' 0‖, sq_nonneg ‖c' 1‖],
        by nlinarith [sq_nonneg ‖c' 0‖, sq_nonneg ‖c' 1‖]⟩
    refine isRieszBasis_iff.mpr ⟨hriesz, ?_⟩
    have hspan : Submodule.span ℂ (Set.range (g_seq n)) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      have he0 : stdBasisFinTwoLp 0 ∈ Submodule.span ℂ (Set.range (g_seq n)) :=
        Submodule.subset_span ⟨0, rfl⟩
      have he1 : stdBasisFinTwoLp 1 ∈ Submodule.span ℂ (Set.range (g_seq n)) := by
        have h1 : (r : ℂ) • stdBasisFinTwoLp 1 ∈ Submodule.span ℂ (Set.range (g_seq n)) :=
          Submodule.subset_span ⟨1, rfl⟩
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have heq : stdBasisFinTwoLp 1 = (r : ℂ)⁻¹ • ((r : ℂ) • stdBasisFinTwoLp 1) := by
          rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
        rw [heq]
        exact Submodule.smul_mem _ _ h1
      rw [lp_finTwo_decomp f]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)
    rw [hspan]
    exact dense_univ
  · intro A B hb
    have hr := isRieszBasis_iff.mp hb
    have hlow := hr.1.le_norm_sum_sq {1} (fun _ ↦ (1 : ℂ))
    simp only [Finset.sum_singleton, norm_one, one_pow, one_smul, g_lim, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one] at hlow
    linarith [(isRieszSequence_iff.mp hr.1).1]

end Witnesses

end MeasureTheory
