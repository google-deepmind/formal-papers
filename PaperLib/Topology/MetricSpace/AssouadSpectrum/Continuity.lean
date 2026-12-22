module

public import PaperLib.Topology.MetricSpace.AssouadSpectrum.Basic

/-!
# Continuity, Boundary Limits, and Uniform Covering Bounds for the Assouad Spectrum

Establishes the analytic theory of `Metric.assouadSpectrum` and `Metric.upperAssouadSpectrum`
following Fraser--Yu, Fraser--Hare--Hare--Troscheit--Yu, and Banaji--Fraser:

## Main declarations

- `Metric.upperAssouadSpectrum_le_upperBoxDim_div`,
  `Metric.upperBoxDim_pos_of_quasiAssouadDim_pos`,
  `Metric.tendsto_upperAssouadSpectrum_nhdsGT_zero`, `Metric.tendsto_assouadSpectrum_nhdsGT_zero`:
  upper box-dimension upper bound, positivity transfer from $\dim_{\mathrm{qA}}(A) > 0$, and the
  $\theta \to 0^+$ limit $\overline{\dim}_{\mathrm{B}}(A)$.
- `Bornology.IsBounded.quasiAssouadDim_lt_top`, `Metric.assouadSpectrum_le_mul_of_le`,
  `Metric.upperAssouadSpectrum_le_mul_of_le`, `Metric.assouadSpectrum_le_convex_comb`,
  `Metric.continuousOn_assouadSpectrum_toReal`, `Metric.continuousOn_assouadSpectrum`,
  `Metric.continuousOn_upperAssouadSpectrum_toReal`, `Metric.continuousOn_upperAssouadSpectrum`:
  finiteness in doubling spaces, scaling/convexity bounds, and continuity on $(0, 1)$.
- `Metric.upperAssouadSpectrum_eq_iSup_assouadSpectrum`,
  `Metric.tendsto_upperAssouadSpectrum_nhdsLT_one`, `Metric.tendsto_assouadSpectrum_nhdsLT_one`,
  `Metric.assouadPhaseTransition_eq_sInf_upper`: supremum identity, $\theta \to 1^-$ convergence
  to $\dim_{\mathrm{qA}}(A)$, and phase-transition characterization.
- `Metric.exists_scale_uniform_upperAssouadSpectrum_closedBall_bound`,
  `Metric.exists_scale_uniform_upperAssouadSpectrum_bound`: uniform-scale covering bounds across
  $\theta \in (0, \beta]$.
-/

@[expose] public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

private lemma nnreal_rpow_pos' {x : ℝ≥0} (hx : 0 < x) (p : ℝ) : 0 < x ^ p := by
  rw [← NNReal.coe_pos, NNReal.coe_rpow]; exact Real.rpow_pos_of_pos hx p

private lemma rpow_inv_le_self' {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {R : ℝ≥0}
    (hR0 : 0 < R) (hR1 : R ≤ 1) : R ^ θ⁻¹ ≤ R := by
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow]
  simpa using Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1
    ((one_le_inv₀ hθ.1).mpr hθ.2.le)

private lemma pos_of_pos_le_rpow_inv' {θ : ℝ} (hθ : 0 < θ) {r R : ℝ≥0}
    (hr0 : 0 < r) (hrR : r ≤ R ^ θ⁻¹) : 0 < R :=
  pos_iff_ne_zero.mpr fun h0 ↦ by
    subst h0; rw [NNReal.zero_rpow (inv_ne_zero hθ.ne')] at hrR; exact (hr0.trans_le hrR).false

private lemma externalCoveringNumber_union_le' {X : Type*} [PseudoMetricSpace X] (r : ℝ≥0)
    (U V : Set X) :
    externalCoveringNumber r (U ∪ V) ≤ externalCoveringNumber r U + externalCoveringNumber r V := by
  by_cases hU : externalCoveringNumber r U = ⊤; · simp [hU]
  by_cases hV : externalCoveringNumber r V = ⊤; · simp [hV]
  have hex : ∀ {W : Set X}, externalCoveringNumber r W ≠ ⊤ →
      ∃ C : Set X, IsCover r W C ∧ C.encard = externalCoveringNumber r W := fun {W} hW ↦ by
    simp only [externalCoveringNumber, ne_eq, iInf_eq_top, encard_eq_top_iff, not_forall,
      not_infinite] at hW
    obtain ⟨C', hC'_cov, _⟩ := hW
    have : Nonempty { s : Set X // IsCover r W s } := ⟨C', hC'_cov⟩
    obtain ⟨C, hC⟩ :=
      ENat.exists_eq_iInf (fun C : { s : Set X // IsCover r W s } ↦ (C : Set X).encard)
    exact ⟨C, C.property, by rw [hC]; simp_rw [iInf_subtype]; rfl⟩
  obtain ⟨C₁, hC₁, hc₁⟩ := hex hU; obtain ⟨C₂, hC₂, hc₂⟩ := hex hV
  have hcov : IsCover r (U ∪ V) (C₁ ∪ C₂) := by
    rw [isCover_iff_subset_iUnion_closedBall] at hC₁ hC₂ ⊢
    rintro x (hx | hx)
    · rcases mem_iUnion₂.mp (hC₁ hx) with ⟨y, hy, hxy⟩; exact mem_iUnion₂.mpr ⟨y, .inl hy, hxy⟩
    · rcases mem_iUnion₂.mp (hC₂ hx) with ⟨y, hy, hxy⟩; exact mem_iUnion₂.mpr ⟨y, .inr hy, hxy⟩
  exact hcov.externalCoveringNumber_le_encard.trans
    ((encard_union_le C₁ C₂).trans_eq (by rw [hc₁, hc₂]))

private lemma externalCoveringNumber_biUnion_le' {X ι : Type*} [PseudoMetricSpace X] (r : ℝ≥0)
    (F : Finset ι) (S : ι → Set X) :
    externalCoveringNumber r (⋃ i ∈ F, S i) ≤ ∑ i ∈ F, externalCoveringNumber r (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (externalCoveringNumber_union_le' r _ _).trans (add_le_add le_rfl ih)

private lemma toENNReal_finset_sum' {ι : Type*} (F : Finset ι) (f : ι → ℕ∞) :
    ((∑ i ∈ F, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ F, (f i : ℝ≥0∞) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]

private lemma continuousOn_Ioo_of_modulus {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hmod : ∀ ⦃a b : ℝ⦄, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a ≤ b →
      |g a - g b| ≤ ((b - a) / (a * (1 - b))) * K) :
    ContinuousOn g (Ioo (0 : ℝ) 1) := by
  intro θ₀ hθ₀
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  let δ₀ : ℝ := min (θ₀ / 2) ((1 - θ₀) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hθ₀.1) (half_pos (sub_pos.mpr hθ₀.2))
  have hden0 : 0 < (θ₀ / 2) * ((1 - θ₀) / 2) :=
    mul_pos (half_pos hθ₀.1) (half_pos (sub_pos.mpr hθ₀.2))
  let M : ℝ := (K + 1) / ((θ₀ / 2) * ((1 - θ₀) / 2))
  have hM : 0 < M := div_pos (by linarith) hden0
  refine ⟨min δ₀ (ε / M), lt_min hδ₀ (div_pos hε hM), fun θ hθ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have habs := abs_lt.mp (hdist.trans_le (min_le_left _ _))
  have hθ_lb : θ₀ / 2 ≤ θ := by linarith [habs.1, min_le_left (θ₀ / 2) ((1 - θ₀) / 2)]
  have hθ_ub : (1 - θ₀) / 2 ≤ 1 - θ := by linarith [habs.2, min_le_right (θ₀ / 2) ((1 - θ₀) / 2)]
  have hbound : |g θ - g θ₀| ≤ |θ - θ₀| * M := by
    rcases le_total θ θ₀ with hle | hle
    · have hden : (θ₀ / 2) * ((1 - θ₀) / 2) ≤ θ * (1 - θ₀) :=
        mul_le_mul hθ_lb (by linarith [hθ₀.2]) (by linarith [hθ₀.2]) hθ.1.le
      refine (hmod hθ hθ₀ hle).trans ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact (mul_le_mul (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hden0 hden)
        (le_add_of_nonneg_right zero_le_one) hK (by positivity)).trans_eq (by dsimp [M]; ring)
    · have hden : (θ₀ / 2) * ((1 - θ₀) / 2) ≤ θ₀ * (1 - θ) :=
        mul_le_mul (by linarith [hθ₀.1]) hθ_ub (by linarith [hθ₀.2]) hθ₀.1.le
      have h := hmod hθ₀ hθ hle; rw [abs_sub_comm] at h
      refine h.trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (mul_le_mul (div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hden0 hden)
        (le_add_of_nonneg_right zero_le_one) hK (by positivity)).trans_eq (by dsimp [M]; ring)
  exact hbound.trans_lt <| (mul_lt_mul_of_pos_right (hdist.trans_le (min_le_right _ _)) hM).trans_eq
    (div_mul_cancel₀ ε hM.ne')

/-! ### Upper Box-Dimension Bound and `θ → 0⁺` Limits -/

section UpperBoxBoundAndZeroLimit
variable {X : Type*} [PseudoMetricSpace X]

/-- For every $\theta \in (0, 1)$ and $A \subseteq X$,
$\overline{\dim}_{\mathrm{A}}^\theta(A) \le \overline{\dim}_{\mathrm{B}}(A) / (1 - \theta)$. -/
theorem upperAssouadSpectrum_le_upperBoxDim_div {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (A : Set X) :
    upperAssouadSpectrum θ A ≤ upperBoxDim A / ENNReal.ofReal (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr h1θ).ne')
    (Or.inl ENNReal.ofReal_ne_top), upperBoxDim_def]
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  let q : ℝ≥0 := Real.toNNReal (1 - θ)
  have hq0 : 0 < q := Real.toNNReal_pos.mpr h1θ
  have hq_coe : (q : ℝ) = 1 - θ := Real.coe_toNNReal _ h1θ.le
  have hscale : HasUpperAssouadSpectrumScaling C θ (s / q) A := by
    refine ⟨hC.1, fun x _ r R hr0 hrR hR1 ↦ ?_⟩
    have hR0 : 0 < R := pos_of_pos_le_rpow_inv' hθ.1 hr0 hrR
    have hr1 : r ≤ 1 := (hrR.trans (rpow_inv_le_self' hθ hR0 hR1)).trans hR1
    have hpow : (r⁻¹ : ℝ≥0) ^ (s : ℝ) ≤ (R / r) ^ ((s / q : ℝ≥0) : ℝ) := by
      rw [← NNReal.coe_le_coe]; push_cast
      rw [hq_coe, div_eq_mul_inv (s : ℝ), mul_comm (s : ℝ),
        Real.rpow_mul (div_nonneg R.coe_nonneg r.coe_nonneg)]
      refine Real.rpow_le_rpow (by positivity) ?_ s.coe_nonneg
      have hr_pow : (r : ℝ) ^ θ ≤ (R : ℝ) := by
        have h1 := Real.rpow_le_rpow r.coe_nonneg (show (r : ℝ) ≤ (R : ℝ) ^ θ⁻¹ by
          exact_mod_cast hrR) hθ.1.le
        rwa [← Real.rpow_mul R.coe_nonneg, inv_mul_cancel₀ hθ.1.ne', Real.rpow_one] at h1
      have hdiv : ((r : ℝ)⁻¹) ^ (1 - θ) ≤ (R : ℝ) / (r : ℝ) := by
        rw [Real.inv_rpow r.coe_nonneg, Real.rpow_sub (NNReal.coe_pos.mpr hr0), Real.rpow_one,
          inv_div, div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hr_pow (inv_nonneg.mpr r.coe_nonneg)
      have h2 := Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.mpr h1θ.le)
      rwa [← Real.rpow_mul (inv_nonneg.mpr r.coe_nonneg), mul_inv_cancel₀ h1θ.ne',
        Real.rpow_one] at h2
    exact (ENat.toENNReal_mono ((externalCoveringNumber_mono_set inter_subset_left).trans
      (externalCoveringNumber_le_coveringNumber r A))).trans
      ((hC.2 hr0 hr1).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hpow zero_le)))
  calc upperAssouadSpectrum θ A * ENNReal.ofReal (1 - θ)
      ≤ ↑(s / q) * ↑q := by
        rw [ENNReal.ofReal]
        exact mul_le_mul_of_nonneg_right
          (upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling hscale) zero_le
    _ = (s : ℝ≥0∞) := by rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hq0.ne']

/-- If $\dim_{\mathrm{qA}}(A) > 0$, then $\overline{\dim}_{\mathrm{B}}(A) > 0$. -/
theorem upperBoxDim_pos_of_quasiAssouadDim_pos {A : Set X} (h : 0 < quasiAssouadDim A) :
    0 < upperBoxDim A := by
  by_contra h0
  have hB : upperBoxDim A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  exact h.ne' <| le_antisymm (quasiAssouadDim_le_iff.mpr fun θ hθ ↦ by
    simpa [hB] using upperAssouadSpectrum_le_upperBoxDim_div hθ A) zero_le

/-- In a doubling space, $\lim_{\theta \to 0^+} \overline{\dim}_{\mathrm{A}}^\theta(A) =
\overline{\dim}_{\mathrm{B}}(A)$. -/
theorem tendsto_upperAssouadSpectrum_nhdsGT_zero [IsDoubling X] (A : Set X) :
    Tendsto (fun θ ↦ upperAssouadSpectrum θ A) (𝓝[>] (0 : ℝ)) (𝓝 (upperBoxDim A)) := by
  by_cases hA : Bornology.IsBounded A
  · have h1 : Tendsto (fun θ : ℝ ↦ ENNReal.ofReal (1 - θ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun θ : ℝ ↦ ENNReal.ofReal (1 - θ)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hhi : Tendsto (fun θ : ℝ ↦ upperBoxDim A / ENNReal.ofReal (1 - θ)) (𝓝[>] (0 : ℝ))
        (𝓝 (upperBoxDim A)) := by
      simpa using ENNReal.Tendsto.div (tendsto_const_nhds (x := upperBoxDim A)) (Or.inr one_ne_zero)
        h1 (Or.inl ENNReal.one_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := upperBoxDim A))
      hhi ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
      exact (hA.upperBoxDim_le_assouadSpectrum hθ).trans
        (assouadSpectrum_le_upperAssouadSpectrum θ A)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
      exact upperAssouadSpectrum_le_upperBoxDim_div hθ A
  · rw [upperBoxDim_eq_top_of_not_isBounded hA]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun θ ↦
      (upperAssouadSpectrum_eq_top_of_not_isBounded hA θ).symm)

/-- In a doubling space, $\lim_{\theta \to 0^+} \dim_{\mathrm{A}}^\theta(A) =
\overline{\dim}_{\mathrm{B}}(A)$. -/
theorem tendsto_assouadSpectrum_nhdsGT_zero [IsDoubling X] (A : Set X) :
    Tendsto (fun θ ↦ assouadSpectrum θ A) (𝓝[>] (0 : ℝ)) (𝓝 (upperBoxDim A)) := by
  by_cases hA : Bornology.IsBounded A
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := upperBoxDim A))
      (tendsto_upperAssouadSpectrum_nhdsGT_zero A) ?_
      (Eventually.of_forall fun θ ↦ assouadSpectrum_le_upperAssouadSpectrum θ A)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    exact hA.upperBoxDim_le_assouadSpectrum hθ
  · rw [upperBoxDim_eq_top_of_not_isBounded hA]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun θ ↦
      (assouadSpectrum_eq_top_of_not_isBounded hA θ).symm)

end UpperBoxBoundAndZeroLimit

/-! ### Finiteness, Continuity on `(0, 1)`, Supremum Identity, and `θ → 1⁻` Limits -/

section ContinuityAndOneLimit
variable {X : Type*} [PseudoMetricSpace X]

/-- In a doubling space, every bounded subset has finite quasi-Assouad dimension. -/
theorem _root_.Bornology.IsBounded.quasiAssouadDim_lt_top [IsDoubling X] {A : Set X}
    (hA : Bornology.IsBounded A) : quasiAssouadDim A < ⊤ :=
  hA.quasiAssouadDim_le_assouadDim.trans_lt <| (assouadDim_mono (subset_univ A)).trans_lt <|
    isDoubling_iff_assouadDim_univ_lt_top.mp ‹IsDoubling X›

theorem _root_.Bornology.IsBounded.quasiAssouadDim_ne_top [IsDoubling X] {A : Set X}
    (hA : Bornology.IsBounded A) : quasiAssouadDim A ≠ ⊤ := hA.quasiAssouadDim_lt_top.ne

theorem _root_.Bornology.IsBounded.upperAssouadSpectrum_ne_top [IsDoubling X] {A : Set X}
    (hA : Bornology.IsBounded A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    upperAssouadSpectrum θ A ≠ ⊤ :=
  ((upperAssouadSpectrum_le_quasiAssouadDim hθ A).trans_lt hA.quasiAssouadDim_lt_top).ne

theorem _root_.Bornology.IsBounded.assouadSpectrum_ne_top [IsDoubling X] {A : Set X}
    (hA : Bornology.IsBounded A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    assouadSpectrum θ A ≠ ⊤ :=
  ((assouadSpectrum_le_upperAssouadSpectrum θ A).trans_lt
    ((upperAssouadSpectrum_le_quasiAssouadDim hθ A).trans_lt hA.quasiAssouadDim_lt_top)).ne

private lemma rpow_scale_ratio_eq {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Ioo (0 : ℝ) 1)
    {R : ℝ≥0} (hR0 : 0 < R) :
    (R / R ^ θ₁⁻¹ : ℝ≥0) =
      (R / R ^ θ₂⁻¹ : ℝ≥0) ^ ((θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂))) := by
  have h1 : 0 < 1 - θ₁ := sub_pos.mpr hθ₁.2; have h2 : 0 < 1 - θ₂ := sub_pos.mpr hθ₂.2
  have hdiv : ∀ θ : ℝ, (R : ℝ) / (R : ℝ) ^ θ⁻¹ = (R : ℝ) ^ (1 - θ⁻¹) := fun θ ↦ by
    rw [Real.rpow_sub (NNReal.coe_pos.mpr hR0), Real.rpow_one]
  ext; push_cast
  rw [hdiv θ₁, hdiv θ₂, ← Real.rpow_mul R.coe_nonneg]
  congr 1; field_simp [hθ₁.1.ne', hθ₂.1.ne', h1.ne', h2.ne']; ring

/-- Scaling upper bound relating $\dim_{\mathrm{A}}^{\theta_2}$ to $\dim_{\mathrm{A}}^{\theta_1}$
for $0 < \theta_1 \le \theta_2 < 1$. -/
theorem assouadSpectrum_le_mul_of_le {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1)
    (hθ₂ : θ₂ ∈ Ioo (0 : ℝ) 1) (h₁₂ : θ₁ ≤ θ₂) (A : Set X) :
    assouadSpectrum θ₂ A ≤
      ENNReal.ofReal ((θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂))) * assouadSpectrum θ₁ A := by
  have hμ_pos : 0 < (θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂)) :=
    div_pos (mul_pos hθ₂.1 (sub_pos.mpr hθ₁.2)) (mul_pos hθ₁.1 (sub_pos.mpr hθ₂.2))
  let μ : ℝ≥0 := Real.toNNReal ((θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂)))
  have hμ_coe : (μ : ℝ) = (θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂)) := Real.coe_toNNReal _ hμ_pos.le
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hμ_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top), le_assouadSpectrum_iff]
  intro s C hC
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hμ_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  have hscale : HasAssouadSpectrumScaling C θ₂ (μ * s) A := by
    refine ⟨hC.1, fun x hx R hR0 hR1 ↦ ?_⟩
    have hrle : R ^ θ₁⁻¹ ≤ R ^ θ₂⁻¹ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1 (inv_anti₀ hθ₁.1 h₁₂)
    refine (ENat.toENNReal_mono (externalCoveringNumber_anti hrle)).trans
      ((hC.2 hx hR0 hR1).trans_eq (congrArg ENNReal.ofNNReal ?_))
    rw [rpow_scale_ratio_eq hθ₁ hθ₂ hR0, ← NNReal.rpow_mul, NNReal.coe_mul, hμ_coe]
  exact (assouadSpectrum_le_of_hasAssouadSpectrumScaling hscale).trans_eq
    (by rw [ENNReal.ofReal, ENNReal.coe_mul, mul_comm])

/-- Scaling upper bound relating $\overline{\dim}_{\mathrm{A}}^{\theta_2}$ to
$\overline{\dim}_{\mathrm{A}}^{\theta_1}$ for $0 < \theta_1 \le \theta_2 < 1$. -/
theorem upperAssouadSpectrum_le_mul_of_le {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1)
    (hθ₂ : θ₂ ∈ Ioo (0 : ℝ) 1) (h₁₂ : θ₁ ≤ θ₂) (A : Set X) :
    upperAssouadSpectrum θ₂ A ≤
      ENNReal.ofReal ((θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂))) * upperAssouadSpectrum θ₁ A := by
  have hμ_pos : 0 < (θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂)) :=
    div_pos (mul_pos hθ₂.1 (sub_pos.mpr hθ₁.2)) (mul_pos hθ₁.1 (sub_pos.mpr hθ₂.2))
  let μ : ℝ≥0 := Real.toNNReal ((θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂)))
  have hμ_coe : (μ : ℝ) = (θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂)) := Real.coe_toNNReal _ hμ_pos.le
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hμ_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top), le_upperAssouadSpectrum_iff]
  intro s C hC
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hμ_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  have hscale : HasUpperAssouadSpectrumScaling C θ₂ (μ * s) A := by
    refine ⟨hC.1, fun x hx r R hr0 hrR hR1 ↦ ?_⟩
    have hR0 : 0 < R := pos_of_pos_le_rpow_inv' hθ₂.1 hr0 hrR
    by_cases hr1 : r ≤ R ^ θ₁⁻¹
    · have hge1 : 1 ≤ (R / r : ℝ≥0) :=
        (one_le_div hr0).mpr (hrR.trans (rpow_inv_le_self' hθ₂ hR0 hR1))
      have hμ1 : (1 : ℝ) ≤ μ := by
        rw [hμ_coe, one_le_div (mul_pos hθ₁.1 (sub_pos.mpr hθ₂.2))]; nlinarith
      exact (hC.2 hx hr0 hr1 hR1).trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
        (NNReal.rpow_le_rpow_of_exponent_le hge1 (by
          rw [NNReal.coe_mul]; exact le_mul_of_one_le_left s.coe_nonneg hμ1)) zero_le))
    · have hdiv_le : (R / R ^ θ₁⁻¹ : ℝ≥0) ^ (s : ℝ) ≤ (R / r : ℝ≥0) ^ ((μ * s : ℝ≥0) : ℝ) := by
        rw [rpow_scale_ratio_eq hθ₁ hθ₂ hR0, ← NNReal.rpow_mul, ← hμ_coe, ← NNReal.coe_mul]
        exact NNReal.rpow_le_rpow (div_le_div_of_nonneg_left zero_le hr0 hrR) (μ * s).coe_nonneg
      exact (ENat.toENNReal_mono (externalCoveringNumber_anti (not_le.mp hr1).le)).trans
        ((hC.2 hx (nnreal_rpow_pos' hR0 θ₁⁻¹) le_rfl hR1).trans
          (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hdiv_le zero_le)))
  exact (upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling hscale).trans_eq
    (by rw [ENNReal.ofReal, ENNReal.coe_mul, mul_comm])

/-- Convexity inequality relating $\dim_{\mathrm{A}}^{\theta_1}$ to $\dim_{\mathrm{A}}^{\theta_2}$
and $\dim_{\mathrm{A}}$ for $0 < \theta_1 \le \theta_2 < 1$. -/
theorem assouadSpectrum_le_convex_comb {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1)
    (hθ₂ : θ₂ ∈ Ioo (0 : ℝ) 1) (h₁₂ : θ₁ ≤ θ₂) (A : Set X) :
    assouadSpectrum θ₁ A ≤
      ENNReal.ofReal ((θ₁ * (1 - θ₂)) / (θ₂ * (1 - θ₁))) * assouadSpectrum θ₂ A +
        ENNReal.ofReal ((θ₂ - θ₁) / (θ₂ * (1 - θ₁))) * assouadDim A := by
  rcases eq_or_lt_of_le h₁₂ with rfl | hlt
  · have h1 : (θ₁ * (1 - θ₁)) / (θ₁ * (1 - θ₁)) = 1 :=
      div_self (mul_pos hθ₁.1 (sub_pos.mpr hθ₁.2)).ne'
    simp [h1]
  let l₁ : ℝ := (θ₁ * (1 - θ₂)) / (θ₂ * (1 - θ₁))
  let l₂ : ℝ := (θ₂ - θ₁) / (θ₂ * (1 - θ₁))
  have hdenom : 0 < θ₂ * (1 - θ₁) := mul_pos hθ₂.1 (sub_pos.mpr hθ₁.2)
  have hl₁_pos : 0 < l₁ := div_pos (mul_pos hθ₁.1 (sub_pos.mpr hθ₂.2)) hdenom
  have hl₂_pos : 0 < l₂ := div_pos (sub_pos.mpr hlt) hdenom
  let q₁ : ℝ≥0 := Real.toNNReal l₁; let q₂ : ℝ≥0 := Real.toNNReal l₂
  have hq₁ : (q₁ : ℝ) = l₁ := Real.coe_toNNReal _ hl₁_pos.le
  have hq₂ : (q₂ : ℝ) = l₂ := Real.coe_toNNReal _ hl₂_pos.le
  by_cases h2top : assouadSpectrum θ₂ A = ⊤
  · rw [h2top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hl₁_pos).ne', top_add]; exact le_top
  by_cases hDtop : assouadDim A = ⊤
  · rw [hDtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hl₂_pos).ne', add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ0 _ ↦ ?_
  have hlt2 : assouadSpectrum θ₂ A < assouadSpectrum θ₂ A + ↑(δ / (2 * q₁)) := by
    refine ENNReal.lt_add_right h2top ?_
    exact_mod_cast (div_pos hδ0 (mul_pos zero_lt_two (Real.toNNReal_pos.mpr hl₁_pos))).ne'
  have hltD : assouadDim A < assouadDim A + ↑(δ / (2 * q₂)) := by
    refine ENNReal.lt_add_right hDtop ?_
    exact_mod_cast (div_pos hδ0 (mul_pos zero_lt_two (Real.toNNReal_pos.mpr hl₂_pos))).ne'
  obtain ⟨s₂, hs₂, C₂, hC₂⟩ := exists_hasAssouadSpectrumScaling_of_assouadSpectrum_lt hlt2
  obtain ⟨s₀, hs₀, C₀, hC₀⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hltD
  have hscale : HasAssouadSpectrumScaling (C₂ * C₀ * (2 : ℝ≥0) ^ (s₀ : ℝ)) θ₁
      (q₁ * s₂ + q₂ * s₀) A := by
    refine ⟨hC₂.1, fun x hx R hR0 hR1 ↦ ?_⟩
    let R₂ : ℝ≥0 := R ^ θ₂⁻¹; let R₁ : ℝ≥0 := R ^ θ₁⁻¹
    have hR₂0 : 0 < R₂ := nnreal_rpow_pos' hR0 θ₂⁻¹
    have hR₁0 : 0 < R₁ := nnreal_rpow_pos' hR0 θ₁⁻¹
    have hR₁₂ : R₁ ≤ R₂ := by
      rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1 (inv_anti₀ hθ₁.1 h₁₂)
    have hcov_fin : coveringNumber (2 * R₂) (A ∩ closedBall x R) < ⊤ :=
      (coveringNumber_two_mul_le_externalCoveringNumber R₂ _).trans_lt <| by
        rw [← ENat.toENNReal_lt_top]; exact (hC₂.2 hx hR0 hR1).trans_lt ENNReal.coe_lt_top
    obtain ⟨D, hD_sub, hD_fin, hD_cov, hD_card⟩ := exists_set_encard_eq_coveringNumber hcov_fin.ne
    have hsub_D : A ∩ closedBall x (R : ℝ) ⊆
        ⋃ a ∈ hD_fin.toFinset, A ∩ closedBall a ((2 * R₂ : ℝ≥0) : ℝ) := fun z hz ↦
      let ⟨a, haD, hza⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp hD_cov hz)
      mem_iUnion₂.mpr ⟨a, hD_fin.mem_toFinset.mpr haD, hz.1, hza⟩
    have hD_le : (hD_fin.toFinset.card : ℝ≥0∞) ≤ ↑(C₂ * (R / R₂) ^ (s₂ : ℝ)) := by
      rw [show (hD_fin.toFinset.card : ℝ≥0∞) = (coveringNumber (2 * R₂) (A ∩ closedBall x R) :
        ℝ≥0∞) by simpa [hD_card] using
          congrArg ENat.toENNReal hD_fin.encard_eq_coe_toFinset_card.symm]
      exact (ENat.toENNReal_mono (coveringNumber_two_mul_le_externalCoveringNumber R₂ _)).trans
        (hC₂.2 hx hR0 hR1)
    have hsum_cov : (externalCoveringNumber R₁ (A ∩ closedBall x R) : ℝ≥0∞) ≤
        (hD_fin.toFinset.card : ℝ≥0∞) * ↑(C₀ * ((2 * R₂) / R₁) ^ (s₀ : ℝ)) := by
      refine (ENat.toENNReal_mono ((externalCoveringNumber_mono_set hsub_D).trans
        (externalCoveringNumber_biUnion_le' R₁ hD_fin.toFinset _))).trans ?_
      rw [toENNReal_finset_sum']
      refine (Finset.sum_le_sum (g := fun _ ↦ (↑(C₀ * ((2 * R₂) / R₁) ^ (s₀ : ℝ)) : ℝ≥0∞))
        fun a ha ↦ ?_).trans_eq (by simp)
      exact hC₀ (hD_sub (hD_fin.mem_toFinset.mp ha)).1 hR₁0
        (hR₁₂.trans (le_mul_of_one_le_left zero_le one_le_two))
    have hpow_eq : (R / R₂ : ℝ≥0) ^ (s₂ : ℝ) * ((2 * R₂) / R₁ : ℝ≥0) ^ (s₀ : ℝ) =
        (2 : ℝ≥0) ^ (s₀ : ℝ) * (R / R₁ : ℝ≥0) ^ ((q₁ * s₂ + q₂ * s₀ : ℝ≥0) : ℝ) := by
      have hdiv1 : ∀ a : ℝ, (R : ℝ) / (R : ℝ) ^ a = (R : ℝ) ^ (1 - a) := fun a ↦ by
        rw [Real.rpow_sub (NNReal.coe_pos.mpr hR0), Real.rpow_one]
      have hdiv : ∀ a b : ℝ, (R : ℝ) ^ a / (R : ℝ) ^ b = (R : ℝ) ^ (a - b) := fun a b ↦
        (Real.rpow_sub (NNReal.coe_pos.mpr hR0) a b).symm
      have h1 : (R / R₂ : ℝ≥0) = (R / R₁ : ℝ≥0) ^ l₁ := by
        ext; push_cast; dsimp [R₁, R₂, l₁]
        rw [hdiv1, hdiv1, ← Real.rpow_mul R.coe_nonneg]
        congr 1; field_simp [hθ₁.1.ne', hθ₂.1.ne', (sub_pos.mpr hθ₁.2).ne']; ring
      have h2 : (R₂ / R₁ : ℝ≥0) = (R / R₁ : ℝ≥0) ^ l₂ := by
        ext; push_cast; dsimp [R₁, R₂, l₂]
        rw [hdiv, hdiv1, ← Real.rpow_mul R.coe_nonneg]
        congr 1; field_simp [hθ₁.1.ne', hθ₂.1.ne', (sub_pos.mpr hθ₁.2).ne']; ring
      rw [mul_div_assoc, NNReal.mul_rpow, h1, h2, ← NNReal.rpow_mul, ← NNReal.rpow_mul,
        mul_left_comm, ← NNReal.rpow_add (div_pos hR0 hR₁0).ne']
      congr 2; push_cast; rw [hq₁, hq₂]
    refine hsum_cov.trans ((mul_le_mul_of_nonneg_right hD_le zero_le).trans_eq ?_)
    rw [← ENNReal.coe_mul]; congr 1
    calc C₂ * (R / R₂) ^ (s₂ : ℝ) * (C₀ * (2 * R₂ / R₁) ^ (s₀ : ℝ))
        = C₂ * C₀ * ((R / R₂) ^ (s₂ : ℝ) * (2 * R₂ / R₁) ^ (s₀ : ℝ)) := by ring
      _ = _ := by rw [hpow_eq]; ring
  have hle := assouadSpectrum_le_of_hasAssouadSpectrumScaling hscale
  have h1 : (q₁ : ℝ≥0∞) * (s₂ : ℝ≥0∞) ≤
      (q₁ : ℝ≥0∞) * assouadSpectrum θ₂ A + ↑(δ / 2) := by
    refine (mul_le_mul_of_nonneg_left hs₂.le zero_le).trans_eq ?_
    rw [mul_add, ← ENNReal.coe_mul]
    congr 1; apply ENNReal.coe_inj.mpr; ext; push_cast
    have hne : (q₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hl₁_pos).ne'
    field_simp
  have h2 : (q₂ : ℝ≥0∞) * (s₀ : ℝ≥0∞) ≤ (q₂ : ℝ≥0∞) * assouadDim A + ↑(δ / 2) := by
    refine (mul_le_mul_of_nonneg_left hs₀.le zero_le).trans_eq ?_
    rw [mul_add, ← ENNReal.coe_mul]
    congr 1; apply ENNReal.coe_inj.mpr; ext; push_cast
    have hne : (q₂ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hl₂_pos).ne'
    field_simp
  have hδhalf : (↑(δ / 2) : ℝ≥0∞) + ↑(δ / 2) = ↑δ := by
    rw [← ENNReal.coe_add, add_halves]
  calc assouadSpectrum θ₁ A ≤ (q₁ : ℝ≥0∞) * s₂ + (q₂ : ℝ≥0∞) * s₀ := by
        simpa [ENNReal.coe_add, ENNReal.coe_mul] using hle
    _ ≤ ((q₁ : ℝ≥0∞) * assouadSpectrum θ₂ A + ↑(δ / 2)) +
          ((q₂ : ℝ≥0∞) * assouadDim A + ↑(δ / 2)) := add_le_add h1 h2
    _ = ENNReal.ofReal l₁ * assouadSpectrum θ₂ A + ENNReal.ofReal l₂ * assouadDim A + ↑δ := by
        rw [ENNReal.ofReal, ENNReal.ofReal, add_add_add_comm, hδhalf]

/-- Continuity of $\theta \mapsto (\dim_{\mathrm{A}}^\theta(A)).\mathrm{toReal}$ on $(0, 1)$ in
doubling spaces. -/
theorem continuousOn_assouadSpectrum_toReal [IsDoubling X] (A : Set X) :
    ContinuousOn (fun θ ↦ (assouadSpectrum θ A).toReal) (Ioo (0 : ℝ) 1) := by
  by_cases hA : Bornology.IsBounded A
  · refine continuousOn_Ioo_of_modulus (K := (assouadDim A).toReal) ENNReal.toReal_nonneg
      fun θ₁ θ₂ hθ₁ hθ₂ h₁₂ ↦ ?_
    have hD_fin : assouadDim A ≠ ⊤ :=
      ((assouadDim_mono (subset_univ A)).trans_lt
        (isDoubling_iff_assouadDim_univ_lt_top.mp ‹IsDoubling X›)).ne
    have h1_fin := hA.assouadSpectrum_ne_top hθ₁; have h2_fin := hA.assouadSpectrum_ne_top hθ₂
    have h1_le_D : (assouadSpectrum θ₁ A).toReal ≤ (assouadDim A).toReal :=
      ENNReal.toReal_mono hD_fin <| (assouadSpectrum_le_upperAssouadSpectrum θ₁ A).trans
        ((upperAssouadSpectrum_le_quasiAssouadDim hθ₁ A).trans hA.quasiAssouadDim_le_assouadDim)
    have h2_le_D : (assouadSpectrum θ₂ A).toReal ≤ (assouadDim A).toReal :=
      ENNReal.toReal_mono hD_fin <| (assouadSpectrum_le_upperAssouadSpectrum θ₂ A).trans
        ((upperAssouadSpectrum_le_quasiAssouadDim hθ₂ A).trans hA.quasiAssouadDim_le_assouadDim)
    have hden1 : 0 < θ₁ * (1 - θ₂) := mul_pos hθ₁.1 (sub_pos.mpr hθ₂.2)
    have hden2 : 0 < θ₂ * (1 - θ₁) := mul_pos hθ₂.1 (sub_pos.mpr hθ₁.2)
    have hub1 : (assouadSpectrum θ₂ A).toReal - (assouadSpectrum θ₁ A).toReal ≤
        ((θ₂ - θ₁) / (θ₁ * (1 - θ₂))) * (assouadDim A).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1_fin)
        (assouadSpectrum_le_mul_of_le hθ₁ hθ₂ h₁₂ A)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hθ₂.1.le
        (sub_nonneg.mpr hθ₁.2.le)) hden1.le)] at h
      have hcoeff : (θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂)) - 1 = (θ₂ - θ₁) / (θ₁ * (1 - θ₂)) := by
        field_simp [hθ₁.1.ne', (sub_pos.mpr hθ₂.2).ne']; ring
      calc (assouadSpectrum θ₂ A).toReal - (assouadSpectrum θ₁ A).toReal
          ≤ ((θ₂ * (1 - θ₁)) / (θ₁ * (1 - θ₂)) - 1) * (assouadSpectrum θ₁ A).toReal := by linarith
        _ = ((θ₂ - θ₁) / (θ₁ * (1 - θ₂))) * (assouadSpectrum θ₁ A).toReal := by rw [hcoeff]
        _ ≤ ((θ₂ - θ₁) / (θ₁ * (1 - θ₂))) * (assouadDim A).toReal :=
            mul_le_mul_of_nonneg_left h1_le_D (div_nonneg (sub_nonneg.mpr h₁₂) hden1.le)
    have hub2 : (assouadSpectrum θ₁ A).toReal - (assouadSpectrum θ₂ A).toReal ≤
        ((θ₂ - θ₁) / (θ₁ * (1 - θ₂))) * (assouadDim A).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2_fin,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin⟩)
        (assouadSpectrum_le_convex_comb hθ₁ hθ₂ h₁₂ A)
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2_fin)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hθ₁.1.le (sub_nonneg.mpr hθ₂.2.le)) hden2.le),
        ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr h₁₂) hden2.le)] at h
      have hsum : (θ₁ * (1 - θ₂)) / (θ₂ * (1 - θ₁)) = 1 - (θ₂ - θ₁) / (θ₂ * (1 - θ₁)) := by
        field_simp [hθ₂.1.ne', (sub_pos.mpr hθ₁.2).ne']; ring
      have hle_den : θ₁ * (1 - θ₂) ≤ θ₂ * (1 - θ₁) := by nlinarith
      calc (assouadSpectrum θ₁ A).toReal - (assouadSpectrum θ₂ A).toReal
          ≤ ((θ₂ - θ₁) / (θ₂ * (1 - θ₁))) *
              ((assouadDim A).toReal - (assouadSpectrum θ₂ A).toReal) := by
            rw [hsum] at h; linarith
        _ ≤ ((θ₂ - θ₁) / (θ₂ * (1 - θ₁))) * (assouadDim A).toReal :=
            mul_le_mul_of_nonneg_left (sub_le_self _ ENNReal.toReal_nonneg)
              (div_nonneg (sub_nonneg.mpr h₁₂) hden2.le)
        _ ≤ ((θ₂ - θ₁) / (θ₁ * (1 - θ₂))) * (assouadDim A).toReal :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (sub_nonneg.mpr h₁₂) hden1 hle_den) ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith, hub2⟩
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun θ _ ↦ by
      simp [assouadSpectrum_eq_top_of_not_isBounded hA θ]

/-- Continuity of $\theta \mapsto \dim_{\mathrm{A}}^\theta(A)$ on $(0, 1)$ in doubling spaces. -/
theorem continuousOn_assouadSpectrum [IsDoubling X] (A : Set X) :
    ContinuousOn (fun θ ↦ assouadSpectrum θ A) (Ioo (0 : ℝ) 1) := by
  by_cases hA : Bornology.IsBounded A
  · exact (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_assouadSpectrum_toReal A)).congr fun θ hθ ↦
      (ENNReal.ofReal_toReal (hA.assouadSpectrum_ne_top hθ)).symm
  · exact continuousOn_const.congr fun θ _ ↦ assouadSpectrum_eq_top_of_not_isBounded hA θ

/-- Continuity of $\theta \mapsto (\overline{\dim}_{\mathrm{A}}^\theta(A)).\mathrm{toReal}$ on
$(0, 1)$ in doubling spaces. -/
theorem continuousOn_upperAssouadSpectrum_toReal [IsDoubling X] (A : Set X) :
    ContinuousOn (fun θ ↦ (upperAssouadSpectrum θ A).toReal) (Ioo (0 : ℝ) 1) := by
  by_cases hA : Bornology.IsBounded A
  · refine continuousOn_Ioo_of_modulus (K := (quasiAssouadDim A).toReal) ENNReal.toReal_nonneg
      fun a b ha hb hab ↦ ?_
    have hmono : (upperAssouadSpectrum a A).toReal ≤ (upperAssouadSpectrum b A).toReal :=
      ENNReal.toReal_mono (hA.upperAssouadSpectrum_ne_top hb)
        (upperAssouadSpectrum_monoOn A ha hb hab)
    have ha_le : (upperAssouadSpectrum a A).toReal ≤ (quasiAssouadDim A).toReal :=
      ENNReal.toReal_mono hA.quasiAssouadDim_ne_top (upperAssouadSpectrum_le_quasiAssouadDim ha A)
    have hden : 0 < a * (1 - b) := mul_pos ha.1 (sub_pos.mpr hb.2)
    have hmul := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hA.upperAssouadSpectrum_ne_top ha))
      (upperAssouadSpectrum_le_mul_of_le ha hb hab A)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hb.1.le
      (sub_nonneg.mpr ha.2.le)) hden.le)] at hmul
    have hcoeff : (b * (1 - a)) / (a * (1 - b)) - 1 = (b - a) / (a * (1 - b)) := by
      field_simp [ha.1.ne', (sub_pos.mpr hb.2).ne']; ring
    rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
    calc (upperAssouadSpectrum b A).toReal - (upperAssouadSpectrum a A).toReal
        ≤ ((b * (1 - a)) / (a * (1 - b)) - 1) * (upperAssouadSpectrum a A).toReal := by linarith
      _ = ((b - a) / (a * (1 - b))) * (upperAssouadSpectrum a A).toReal := by rw [hcoeff]
      _ ≤ ((b - a) / (a * (1 - b))) * (quasiAssouadDim A).toReal :=
          mul_le_mul_of_nonneg_left ha_le (div_nonneg (sub_nonneg.mpr hab) hden.le)
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun θ _ ↦ by
      simp [upperAssouadSpectrum_eq_top_of_not_isBounded hA θ]

/-- Continuity of $\theta \mapsto \overline{\dim}_{\mathrm{A}}^\theta(A)$ on $(0, 1)$ in doubling
spaces. -/
theorem continuousOn_upperAssouadSpectrum [IsDoubling X] (A : Set X) :
    ContinuousOn (fun θ ↦ upperAssouadSpectrum θ A) (Ioo (0 : ℝ) 1) := by
  by_cases hA : Bornology.IsBounded A
  · exact (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_upperAssouadSpectrum_toReal A)).congr fun θ hθ ↦
      (ENNReal.ofReal_toReal (hA.upperAssouadSpectrum_ne_top hθ)).symm
  · exact continuousOn_const.congr fun θ _ ↦ upperAssouadSpectrum_eq_top_of_not_isBounded hA θ

/-- Fraser--Hare--Hare--Troscheit--Yu supremum identity: in a doubling space, for every
$\theta \in (0, 1)$, $\overline{\dim}_{\mathrm{A}}^\theta(A) =
\sup_{\varphi \in (0, \theta]} \dim_{\mathrm{A}}^\varphi(A)$. -/
theorem upperAssouadSpectrum_eq_iSup_assouadSpectrum [IsDoubling X] {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (A : Set X) :
    upperAssouadSpectrum θ A = ⨆ φ ∈ Ioc (0 : ℝ) θ, assouadSpectrum φ A := by
  refine le_antisymm ?_ (iSup₂_le fun φ hφ ↦ (assouadSpectrum_le_upperAssouadSpectrum φ A).trans
    (upperAssouadSpectrum_monoOn A ⟨hφ.1, hφ.2.trans_lt hθ.2⟩ hθ hφ.2))
  by_cases hA : Bornology.IsBounded A
  · let S : ℝ≥0∞ := ⨆ φ ∈ Ioc (0 : ℝ) θ, assouadSpectrum φ A
    have hS_fin : S < ⊤ := (iSup₂_le fun φ hφ ↦ (assouadSpectrum_le_upperAssouadSpectrum φ A).trans
      (upperAssouadSpectrum_monoOn A ⟨hφ.1, hφ.2.trans_lt hθ.2⟩ hθ hφ.2)).trans_lt
      (lt_top_iff_ne_top.mpr (hA.upperAssouadSpectrum_ne_top hθ))
    refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
    by_cases hutop : u = ⊤; · exact hutop ▸ le_top
    lift u to ℝ≥0 using hutop
    have hS_lt_u : S.toNNReal < u := by
      have : (S.toNNReal : ℝ≥0∞) < u := by rwa [ENNReal.coe_toNNReal hS_fin.ne]
      exact_mod_cast this
    let t : ℝ≥0 := (S.toNNReal + u) / 2
    have hS_lt_u_real : S.toReal < (u : ℝ) := NNReal.coe_lt_coe.mpr hS_lt_u
    have ht_coe : (t : ℝ) = (S.toReal + (u : ℝ)) / 2 := by dsimp [t]; push_cast; rfl
    have hSt : S < t := by
      rw [← ENNReal.coe_toNNReal hS_fin.ne]; exact_mod_cast (by
        rw [← NNReal.coe_lt_coe, ht_coe]; change S.toReal < _; linarith)
    have htu : t < u := by
      rw [← NNReal.coe_lt_coe, ht_coe]; linarith
    have ht_pos : (0 : ℝ) < t := by
      rw [ht_coe]; linarith [ENNReal.toReal_nonneg (a := S)]
    let φ₀ : ℝ := min (θ / 2) ((1 - (t : ℝ) / (u : ℝ)) / 2)
    have hφ₀_pos : 0 < φ₀ := lt_min (half_pos hθ.1)
      (half_pos (sub_pos.mpr ((div_lt_one (ht_pos.trans htu)).mpr htu)))
    have hφ₀_lt : φ₀ < θ := (min_le_left _ _).trans_lt (half_lt_self hθ.1)
    have hφ₀_mem : φ₀ ∈ Ioo (0 : ℝ) 1 := ⟨hφ₀_pos, hφ₀_lt.trans hθ.2⟩
    have hlow_lt : upperAssouadSpectrum φ₀ A < u := by
      have hB_le : upperBoxDim A ≤ S := (hA.upperBoxDim_le_assouadSpectrum hφ₀_mem).trans
        (le_iSup₂ (f := fun φ (_ : φ ∈ Ioc 0 θ) ↦ assouadSpectrum φ A) φ₀ ⟨hφ₀_pos, hφ₀_lt.le⟩)
      refine (upperAssouadSpectrum_le_upperBoxDim_div hφ₀_mem A).trans_lt ?_
      rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr hφ₀_mem.2)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      refine hB_le.trans_lt (hSt.trans_le ?_)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul u.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hu_pos : (0 : ℝ) < u := ht_pos.trans htu
      have h2 : (t : ℝ) / (u : ℝ) ≤ 1 - φ₀ := by
        linarith [min_le_right (θ / 2) ((1 - (t : ℝ) / (u : ℝ)) / 2), (div_lt_one hu_pos).mpr htu]
      exact ((div_le_iff₀ hu_pos).mp h2).trans_eq (mul_comm _ _)
    obtain ⟨s_low, hs_low, C_low, hC_low⟩ :=
      exists_hasUpperAssouadSpectrumScaling_of_upperAssouadSpectrum_lt hlow_lt
    have hC_low' : HasUpperAssouadSpectrumScaling C_low φ₀ u A :=
      hC_low.mono_exp hφ₀_mem (by exact_mod_cast hs_low.le)
    let δ_step : ℝ := ((u : ℝ) / (t : ℝ) - 1) * φ₀ * (1 - θ)
    have hδ_pos : 0 < δ_step := mul_pos (mul_pos (sub_pos.mpr ((one_lt_div ht_pos).mpr htu))
      hφ₀_pos) (sub_pos.mpr hθ.2)
    obtain ⟨m, hm⟩ := exists_nat_gt ((θ - φ₀) / δ_step)
    have hm_pos : 0 < m := by exact_mod_cast (div_pos (sub_pos.mpr hφ₀_lt) hδ_pos).trans hm
    let step : ℝ := (θ - φ₀) / m
    have hstep_pos : 0 < step := div_pos (sub_pos.mpr hφ₀_lt) (Nat.cast_pos.mpr hm_pos)
    have hstep_le : step ≤ δ_step := (div_le_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr
      (((div_lt_iff₀ hδ_pos).mp hm).le.trans_eq (mul_comm _ _))
    let ψ : ℕ → ℝ := fun k ↦ φ₀ + k * step
    have hψ_mem : ∀ k < m, ψ k ∈ Ioc (0 : ℝ) θ := fun k hk ↦ ⟨by dsimp [ψ]; positivity, by
      dsimp [ψ, step]
      have h1 : (k : ℝ) * ((θ - φ₀) / m) ≤ θ - φ₀ := by
        rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le)
          (sub_nonneg.mpr hφ₀_lt.le)).trans_eq (mul_comm _ _)
      linarith⟩
    have hex_k : ∀ k : Fin m, ∃ C : ℝ≥0, HasAssouadSpectrumScaling C (ψ k) t A := fun k ↦ by
      obtain ⟨s', hs', C', hC'⟩ := exists_hasAssouadSpectrumScaling_of_assouadSpectrum_lt <|
        (le_iSup₂ (f := fun φ (_ : φ ∈ Ioc 0 θ) ↦ assouadSpectrum φ A) (ψ k)
          (hψ_mem k k.isLt)).trans_lt hSt
      exact ⟨C', hC'.mono_exp ⟨(hψ_mem k k.isLt).1, (hψ_mem k k.isLt).2.trans_lt hθ.2⟩
        (by exact_mod_cast hs'.le)⟩
    classical
    choose C_k hC_k using hex_k
    let C_max : ℝ≥0 := max C_low (Finset.univ.sup C_k)
    refine upperAssouadSpectrum_le_of_hasUpperAssouadSpectrumScaling (C := C_max)
      ⟨hA, fun x hx r R hr0 hrR hR1 ↦ ?_⟩
    by_cases hr_low : r ≤ R ^ φ₀⁻¹
    · exact (hC_low'.2 hx hr0 hr_low hR1).trans (ENNReal.coe_le_coe.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
    push Not at hr_low
    have hR0 : 0 < R := pos_of_pos_le_rpow_inv' hθ.1 hr0 hrR
    have hR_lt1 : (R : ℝ) < 1 := lt_of_le_of_ne hR1 fun hEq ↦ by
      have h1 : R = 1 := NNReal.coe_eq_one.mp hEq
      subst h1; rw [NNReal.one_rpow] at hr_low hrR; exact (hr_low.trans_le hrR).false
    have hlogR_neg : Real.log (R : ℝ) < 0 := Real.log_neg (NNReal.coe_pos.mpr hR0) hR_lt1
    have hlogr_neg : Real.log (r : ℝ) < 0 := Real.log_neg (NNReal.coe_pos.mpr hr0)
      ((show (r : ℝ) ≤ (R : ℝ) by exact_mod_cast hrR.trans (rpow_inv_le_self' hθ hR0 hR1)).trans_lt
        hR_lt1)
    let φ : ℝ := Real.log (R : ℝ) / Real.log (r : ℝ)
    have hφ_gt : φ₀ < φ := by
      have h1 := Real.log_lt_log (NNReal.coe_pos.mpr (nnreal_rpow_pos' hR0 φ₀⁻¹)) hr_low
      rw [NNReal.coe_rpow, Real.log_rpow (NNReal.coe_pos.mpr hR0)] at h1
      dsimp [φ]; rw [lt_div_iff_of_neg hlogr_neg]
      have := (mul_lt_mul_iff_right₀ hφ₀_pos).mpr h1
      rwa [mul_inv_cancel_left₀ hφ₀_pos.ne'] at this
    have hφ_le : φ ≤ θ := by
      have h1 := Real.log_le_log (NNReal.coe_pos.mpr hr0)
        (show (r : ℝ) ≤ (R : ℝ) ^ θ⁻¹ by exact_mod_cast hrR)
      rw [Real.log_rpow (NNReal.coe_pos.mpr hR0)] at h1
      dsimp [φ]; rw [div_le_iff_of_neg hlogr_neg]
      have := (mul_le_mul_iff_right₀ hθ.1).mpr h1
      rwa [mul_inv_cancel_left₀ hθ.1.ne'] at this
    have hR_φ : R ^ φ⁻¹ = r := by
      ext; rw [NNReal.coe_rpow, Real.rpow_def_of_pos (NNReal.coe_pos.mpr hR0)]
      dsimp [φ]; rw [inv_div, mul_div_cancel₀ _ hlogR_neg.ne, Real.exp_log (NNReal.coe_pos.mpr hr0)]
    let idx : ℕ := min (m - 1) ⌊(φ - φ₀) / step⌋₊
    let k : Fin m := ⟨idx, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm_pos Nat.zero_lt_one)⟩
    have hψk_le : ψ k ≤ φ := by
      dsimp [ψ, k]
      have h1 : (idx : ℝ) ≤ (φ - φ₀) / step :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr hφ_gt.le) hstep_pos.le))
      linarith [(le_div_iff₀ hstep_pos).mp h1]
    have hφ_le_succ : φ ≤ ψ k + step := by
      by_cases hfl : ⌊(φ - φ₀) / step⌋₊ ≤ m - 1
      · dsimp [ψ, k]; rw [show idx = ⌊(φ - φ₀) / step⌋₊ from min_eq_right hfl]
        linarith [(div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((φ - φ₀) / step))]
      · dsimp [ψ, k]; rw [show idx = m - 1 from min_eq_left (by omega)]
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
        have hsum_eq : φ₀ + ((m - 1 : ℕ) : ℝ) * step + step = θ := by
          have hmul : ((m - 1 : ℕ) : ℝ) * step + step = (m : ℝ) * step := by
            rw [← add_one_mul, hm1]
          dsimp [step] at hmul ⊢
          rw [add_assoc, hmul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne']; ring
        linarith
    have hr_ge_ψ : R ^ (ψ k)⁻¹ ≤ r := by
      rw [← hR_φ, ← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1
        (inv_anti₀ (hψ_mem k k.isLt).1 hψk_le)
    have hpow_le : (R / R ^ (ψ k)⁻¹ : ℝ≥0) ^ (t : ℝ) ≤ (R / r : ℝ≥0) ^ (u : ℝ) := by
      have hψ_mem' : ψ k ∈ Ioo (0 : ℝ) 1 := ⟨(hψ_mem k k.isLt).1, (hψ_mem k k.isLt).2.trans_lt hθ.2⟩
      have hφ_mem' : φ ∈ Ioo (0 : ℝ) 1 := ⟨hφ₀_pos.trans hφ_gt, hφ_le.trans_lt hθ.2⟩
      rw [← hR_φ, rpow_scale_ratio_eq hψ_mem' hφ_mem' hR0, ← NNReal.rpow_mul]
      refine NNReal.rpow_le_rpow_of_exponent_le
        ((one_le_div (nnreal_rpow_pos' hR0 φ⁻¹)).mpr (rpow_inv_le_self' hφ_mem' hR0 hR1)) ?_
      have hfrac : (φ * (1 - ψ k)) / (ψ k * (1 - φ)) ≤ (u : ℝ) / (t : ℝ) := by
        have hid : (φ * (1 - ψ k)) / (ψ k * (1 - φ)) = 1 + (φ - ψ k) / (ψ k * (1 - φ)) := by
          field_simp [hψ_mem'.1.ne', (sub_pos.mpr hφ_mem'.2).ne']; ring
        rw [hid]
        have hden_ge : φ₀ * (1 - θ) ≤ ψ k * (1 - φ) :=
          mul_le_mul (by dsimp [ψ]; linarith [mul_nonneg (Nat.cast_nonneg idx) hstep_pos.le])
            (by linarith) (sub_nonneg.mpr hθ.2.le) hψ_mem'.1.le
        have hq := (div_le_div_of_nonneg_left (sub_nonneg.mpr hψk_le)
          (mul_pos hφ₀_pos (sub_pos.mpr hθ.2)) hden_ge).trans
          (div_le_div_of_nonneg_right ((by linarith : φ - ψ k ≤ step).trans hstep_le)
            (mul_pos hφ₀_pos (sub_pos.mpr hθ.2)).le)
        have hsimp : δ_step / (φ₀ * (1 - θ)) = (u : ℝ) / (t : ℝ) - 1 := by
          dsimp [δ_step]; field_simp [hφ₀_pos.ne', (sub_pos.mpr hθ.2).ne']
        linarith
      exact (mul_le_mul_of_nonneg_right hfrac ht_pos.le).trans_eq (div_mul_cancel₀ _ ht_pos.ne')
    refine (ENat.toENNReal_mono (externalCoveringNumber_anti hr_ge_ψ)).trans
      (((hC_k k).2 hx hR0 hR1).trans (ENNReal.coe_le_coe.mpr ?_))
    exact mul_le_mul ((Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _))
      hpow_le zero_le zero_le
  · rw [upperAssouadSpectrum_eq_top_of_not_isBounded hA θ]
    exact (assouadSpectrum_eq_top_of_not_isBounded hA θ).symm.trans_le
      (le_iSup₂ (f := fun φ (_ : φ ∈ Ioc 0 θ) ↦ assouadSpectrum φ A) θ ⟨hθ.1, le_rfl⟩)

/-- For every $A \subseteq X$, $\lim_{\theta \to 1^-} \overline{\dim}_{\mathrm{A}}^\theta(A) =
\dim_{\mathrm{qA}}(A)$. -/
theorem tendsto_upperAssouadSpectrum_nhdsLT_one (A : Set X) :
    Tendsto (fun θ ↦ upperAssouadSpectrum θ A) (𝓝[<] (1 : ℝ)) (𝓝 (quasiAssouadDim A)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨θ₀, hθ₀, ha₀⟩ := lt_quasiAssouadDim_iff.mp ha
    filter_upwards [Ioo_mem_nhdsLT hθ₀.2] with θ hθ
    exact ha₀.trans_le (upperAssouadSpectrum_monoOn A hθ₀ ⟨hθ₀.1.trans hθ.1, hθ.2⟩ hθ.1.le)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ
    exact (upperAssouadSpectrum_le_quasiAssouadDim hθ A).trans_lt hb

private lemma exists_iter_cover_of_internal_scaling {A : Set X} {C s : ℝ≥0} {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hC : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ 1 →
      (coveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞) ≤ ↑(C * (R / R ^ θ⁻¹) ^ (s : ℝ))) :
    ∀ m : ℕ, ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ 1 →
      ∃ D : Set X, D ⊆ A ∧ D.Finite ∧ IsCover (R ^ (θ⁻¹ ^ m)) (A ∩ closedBall x R) D ∧
        (D.encard : ℝ≥0∞) ≤ ↑(C ^ m * (R / R ^ (θ⁻¹ ^ m)) ^ (s : ℝ)) := by
  intro m; induction m with
  | zero =>
    intro x hx R hR0 _
    refine ⟨{x}, singleton_subset_iff.mpr hx, finite_singleton x, ?_, by simp [div_self hR0.ne']⟩
    rw [pow_zero, NNReal.rpow_one, isCover_iff_subset_iUnion_closedBall]
    exact fun z hz ↦ mem_iUnion₂.mpr ⟨x, mem_singleton x, hz.2⟩
  | succ m ih =>
    intro x hx R hR0 hR1
    let R₁ : ℝ≥0 := R ^ θ⁻¹; have hR₁0 : 0 < R₁ := nnreal_rpow_pos' hR0 θ⁻¹
    have hR₁1 : R₁ ≤ 1 := (rpow_inv_le_self' hθ hR0 hR1).trans hR1
    have hcov_fin : coveringNumber R₁ (A ∩ closedBall x R) < ⊤ := by
      rw [← ENat.toENNReal_lt_top]; exact (hC hx hR0 hR1).trans_lt ENNReal.coe_lt_top
    obtain ⟨D₀, hD₀_sub, hD₀_fin, hD₀_cov, hD₀_card⟩ :=
      exists_set_encard_eq_coveringNumber hcov_fin.ne
    have hstep : ∀ a : hD₀_fin.toFinset, ∃ E : Set X, E ⊆ A ∧ E.Finite ∧
        IsCover (R₁ ^ (θ⁻¹ ^ m)) (A ∩ closedBall (a : X) R₁) E ∧
        (E.encard : ℝ≥0∞) ≤ ↑(C ^ m * (R₁ / R₁ ^ (θ⁻¹ ^ m)) ^ (s : ℝ)) :=
      fun a ↦ ih (hD₀_sub (hD₀_fin.mem_toFinset.mp a.property)).1 hR₁0 hR₁1
    classical
    choose E hE_sub hE_fin hE_cov hE_card using hstep
    have hrad_eq : R₁ ^ (θ⁻¹ ^ m) = R ^ (θ⁻¹ ^ (m + 1)) := by
      dsimp [R₁]; rw [← NNReal.rpow_mul, pow_succ']
    let D : Set X := ⋃ a : hD₀_fin.toFinset, E a
    refine ⟨D, iUnion_subset hE_sub, finite_iUnion hE_fin, ?_, ?_⟩
    · rw [isCover_iff_subset_iUnion_closedBall] at hD₀_cov ⊢
      intro z hz
      rcases mem_iUnion₂.mp (hD₀_cov hz) with ⟨a, haD, hza⟩
      have haF : a ∈ hD₀_fin.toFinset := hD₀_fin.mem_toFinset.mpr haD
      rcases mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp
        (hE_cov ⟨a, haF⟩) ⟨hz.1, hza⟩) with ⟨w, hwE, hzw⟩
      exact mem_iUnion₂.mpr ⟨w, mem_iUnion.mpr ⟨⟨a, haF⟩, hwE⟩, hrad_eq ▸ hzw⟩
    · have henc : (D.encard : ℝ≥0∞) ≤ ∑ a : hD₀_fin.toFinset, ((E a).encard : ℝ≥0∞) := by
        have h1 : D.encard ≤ ∑ a ∈ (Finset.univ : Finset hD₀_fin.toFinset), (E a).encard := by
          rw [show D = ⋃ a ∈ (Finset.univ : Finset hD₀_fin.toFinset), E a by simp [D]]
          exact Finset.univ.induction_on (by simp) fun a F ha ih' ↦ by
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            exact (encard_union_le _ _).trans (add_le_add le_rfl ih')
        exact (ENat.toENNReal_mono h1).trans_eq (toENNReal_finset_sum' _ _)
      have hcard₀ : (hD₀_fin.toFinset.card : ℝ≥0∞) ≤ ↑(C * (R / R₁) ^ (s : ℝ)) := by
        rw [show (hD₀_fin.toFinset.card : ℝ≥0∞) = (coveringNumber R₁ (A ∩ closedBall x R) : ℝ≥0∞) by
          simpa [hD₀_card] using congrArg ENat.toENNReal hD₀_fin.encard_eq_coe_toFinset_card.symm]
        exact hC hx hR0 hR1
      have hsum : (D.encard : ℝ≥0∞) ≤
          (hD₀_fin.toFinset.card : ℝ≥0∞) * ↑(C ^ m * (R₁ / R₁ ^ (θ⁻¹ ^ m)) ^ (s : ℝ)) :=
        henc.trans ((Finset.sum_le_sum (g := fun _ ↦
          (↑(C ^ m * (R₁ / R₁ ^ (θ⁻¹ ^ m)) ^ (s : ℝ)) : ℝ≥0∞)) fun a _ ↦ hE_card a).trans_eq
            (by simp))
      refine hsum.trans ((mul_le_mul_of_nonneg_right hcard₀ zero_le).trans_eq ?_)
      rw [← ENNReal.coe_mul, ← hrad_eq]; congr 1
      have hdiv : (R / R₁) * (R₁ / R₁ ^ (θ⁻¹ ^ m)) = R / R₁ ^ (θ⁻¹ ^ m) := by
        ext; push_cast; field_simp [(NNReal.coe_pos.mpr hR₁0).ne']
      calc C * (R / R₁) ^ (s : ℝ) * (C ^ m * (R₁ / R₁ ^ (θ⁻¹ ^ m)) ^ (s : ℝ))
          = (C * C ^ m) * ((R / R₁) ^ (s : ℝ) * (R₁ / R₁ ^ (θ⁻¹ ^ m)) ^ (s : ℝ)) := by ring
        _ = C ^ (m + 1) * (R / R₁ ^ (θ⁻¹ ^ m)) ^ (s : ℝ) := by
            rw [← NNReal.mul_rpow, hdiv, pow_succ']

/-- In a doubling space, $\lim_{\theta \to 1^-} \dim_{\mathrm{A}}^\theta(A) =
\dim_{\mathrm{qA}}(A)$. -/
theorem tendsto_assouadSpectrum_nhdsLT_one [IsDoubling X] (A : Set X) :
    Tendsto (fun θ ↦ assouadSpectrum θ A) (𝓝[<] (1 : ℝ)) (𝓝 (quasiAssouadDim A)) := by
  by_cases hA : Bornology.IsBounded A
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨θ₀, hθ₀, ha₀⟩ := lt_quasiAssouadDim_iff.mp ha
      rw [upperAssouadSpectrum_eq_iSup_assouadSpectrum hθ₀ A] at ha₀
      simp only [lt_iSup_iff, exists_prop] at ha₀
      obtain ⟨φ, hφ, haφ⟩ := ha₀
      have hφ_mem : φ ∈ Ioo (0 : ℝ) 1 := ⟨hφ.1, hφ.2.trans_lt hθ₀.2⟩
      have hlim_factor : Tendsto (fun θ : ℝ ↦
          ENNReal.ofReal ((1 - θ * φ) / (θ * (1 - φ)))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        have hc : ContinuousAt (fun θ : ℝ ↦ ENNReal.ofReal ((1 - θ * φ) / (θ * (1 - φ)))) 1 :=
          ENNReal.continuous_ofReal.continuousAt.comp
            ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).div
              (continuousAt_id.mul continuousAt_const) (by simp [(sub_pos.mpr hφ_mem.2).ne']))
        have h1 : ENNReal.ofReal ((1 - 1 * φ) / (1 * (1 - φ))) = 1 := by
          rw [one_mul, one_mul, div_self (sub_pos.mpr hφ_mem.2).ne', ENNReal.ofReal_one]
        exact (h1 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
      have hdiv_tendsto : Tendsto (fun θ : ℝ ↦
          assouadSpectrum φ A / ENNReal.ofReal ((1 - θ * φ) / (θ * (1 - φ))))
          (𝓝[<] (1 : ℝ)) (𝓝 (assouadSpectrum φ A)) := by
        simpa using ENNReal.Tendsto.div (tendsto_const_nhds (x := assouadSpectrum φ A))
          (Or.inr one_ne_zero) hlim_factor (Or.inl ENNReal.one_ne_top)
      filter_upwards [Ioo_mem_nhdsLT hφ_mem.2, hdiv_tendsto.eventually (eventually_gt_nhds haφ)]
        with θ hθ hgt
      have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 := ⟨hφ_mem.1.trans hθ.1, hθ.2⟩
      have hfac_pos : 0 < (1 - θ * φ) / (θ * (1 - φ)) :=
        div_pos (sub_pos.mpr (by nlinarith [hθ_mem.1, hθ_mem.2, hφ_mem.1, hφ_mem.2]))
          (mul_pos hθ_mem.1 (sub_pos.mpr hφ_mem.2))
      refine hgt.trans_le ?_
      rw [assouadSpectrum_eq_iInf_coveringNumber θ A]
      refine le_iInf₂ fun s ⟨C, hAbdd, hC⟩ ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hfac_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt φ⁻¹ ((one_lt_inv₀ hθ_mem.1).mpr hθ_mem.2)
      have hex_m : ∃ n : ℕ, φ⁻¹ ≤ (θ⁻¹) ^ n := ⟨m, hm.le⟩
      classical
      let n : ℕ := Nat.find hex_m
      have hn_ge : φ⁻¹ ≤ (θ⁻¹) ^ n := Nat.find_spec hex_m
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, pow_zero] at hn_ge; exact ((one_lt_inv₀ hφ_mem.1).mpr hφ_mem.2).not_ge hn_ge
      have hn_lt : (θ⁻¹) ^ (n - 1) < φ⁻¹ :=
        not_le.mp (Nat.find_min hex_m (Nat.sub_lt hn_pos Nat.zero_lt_one))
      have hn_ub : (θ⁻¹) ^ n ≤ (θ * φ)⁻¹ := by
        rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn_pos).symm, pow_succ, mul_inv]
        exact (mul_le_mul_of_nonneg_right hn_lt.le (inv_nonneg.mpr hθ_mem.1.le)).trans_eq
          (mul_comm _ _)
      let μ : ℝ≥0 := Real.toNNReal ((1 - θ * φ) / (θ * (1 - φ)))
      have hμ_coe : (μ : ℝ) = (1 - θ * φ) / (θ * (1 - φ)) := Real.coe_toNNReal _ hfac_pos.le
      have hscale : HasAssouadSpectrumScaling (C ^ n) φ (μ * s) A := by
        refine ⟨hAbdd, fun x hx R hR0 hR1 ↦ ?_⟩
        obtain ⟨D, _, _, hD_cov, hD_card⟩ :=
          exists_iter_cover_of_internal_scaling hθ_mem hC n hx hR0 hR1
        have hrad_le : R ^ (θ⁻¹ ^ n) ≤ R ^ φ⁻¹ := by
          rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]
          exact Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1 hn_ge
        have hpow_le : (R / R ^ (θ⁻¹ ^ n) : ℝ≥0) ^ (s : ℝ) ≤
            (R / R ^ φ⁻¹ : ℝ≥0) ^ ((μ * s : ℝ≥0) : ℝ) := by
          have hdiv : ∀ a : ℝ, (R : ℝ) / (R : ℝ) ^ a = (R : ℝ) ^ (1 - a) := fun a ↦ by
            rw [Real.rpow_sub (NNReal.coe_pos.mpr hR0), Real.rpow_one]
          rw [← NNReal.coe_le_coe]; push_cast
          rw [hdiv, hdiv, ← Real.rpow_mul R.coe_nonneg, ← Real.rpow_mul R.coe_nonneg]
          refine Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR0) hR1 ?_
          rw [hμ_coe]
          have h1 : (1 - φ⁻¹) * ((1 - θ * φ) / (θ * (1 - φ))) = 1 - (θ * φ)⁻¹ := by
            field_simp [hφ_mem.1.ne', hθ_mem.1.ne', (sub_pos.mpr hφ_mem.2).ne']; ring
          rw [← mul_assoc, h1]; nlinarith [s.coe_nonneg]
        exact (ENat.toENNReal_mono ((externalCoveringNumber_anti hrad_le).trans
          hD_cov.externalCoveringNumber_le_encard)).trans
          (hD_card.trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hpow_le zero_le)))
      exact (assouadSpectrum_le_of_hasAssouadSpectrumScaling hscale).trans_eq
        (by rw [ENNReal.ofReal, ENNReal.coe_mul, mul_comm])
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with θ hθ
      exact ((assouadSpectrum_le_upperAssouadSpectrum θ A).trans
        (upperAssouadSpectrum_le_quasiAssouadDim hθ A)).trans_lt hb
  · rw [quasiAssouadDim_eq_top_of_not_isBounded hA]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun θ ↦
      (assouadSpectrum_eq_top_of_not_isBounded hA θ).symm)

/-- In a doubling space, the Assouad phase transition equals the infimum of parameters where the
upper Assouad spectrum attains $\dim_{\mathrm{qA}}(A)$. -/
theorem assouadPhaseTransition_eq_sInf_upper [IsDoubling X] (A : Set X) :
    assouadPhaseTransition A =
      sInf (insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 | upperAssouadSpectrum θ A = quasiAssouadDim A}) := by
  let SA : Set ℝ := insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 | assouadSpectrum θ A = quasiAssouadDim A}
  let SU : Set ℝ :=
    insert (1 : ℝ) {θ ∈ Ioo (0 : ℝ) 1 | upperAssouadSpectrum θ A = quasiAssouadDim A}
  rw [assouadPhaseTransition_def]
  change sInf SA = sInf SU
  have hSA_lb : BddBelow SA := ⟨0, by rintro θ (rfl | ⟨hθ, _⟩); exacts [zero_le_one, hθ.1.le]⟩
  have hSU_lb : BddBelow SU := ⟨0, by rintro θ (rfl | ⟨hθ, _⟩); exacts [zero_le_one, hθ.1.le]⟩
  have hsub : SA ⊆ SU := by
    rintro θ (rfl | ⟨hθ, heq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hθ, le_antisymm (upperAssouadSpectrum_le_quasiAssouadDim hθ A)
        (heq.symm.trans_le (assouadSpectrum_le_upperAssouadSpectrum θ A))⟩
  refine le_antisymm (le_csInf ⟨1, Or.inl rfl⟩ ?_) (csInf_le_csInf hSU_lb ⟨1, Or.inl rfl⟩ hsub)
  rintro θ (rfl | ⟨hθ, hUeq⟩)
  · exact csInf_le hSA_lb (Or.inl rfl)
  by_cases hA : Bornology.IsBounded A
  · by_cases hEq : upperBoxDim A = quasiAssouadDim A
    · have hSA_eq : SA = Ioc (0 : ℝ) 1 := by
        ext φ; constructor
        · rintro (rfl | ⟨hφ, _⟩); exacts [⟨zero_lt_one, le_rfl⟩, ⟨hφ.1, hφ.2.le⟩]
        · rintro ⟨h0, h1⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨h0, hlt⟩, le_antisymm
              ((assouadSpectrum_le_upperAssouadSpectrum φ A).trans
                (upperAssouadSpectrum_le_quasiAssouadDim ⟨h0, hlt⟩ A))
              (hEq ▸ hA.upperBoxDim_le_assouadSpectrum ⟨h0, hlt⟩)⟩
      rw [hSA_eq, csInf_Ioc zero_lt_one]; exact hθ.1.le
    · have hBlt : upperBoxDim A < quasiAssouadDim A :=
        lt_of_le_of_ne ((hA.upperBoxDim_le_assouadSpectrum hθ).trans
          ((assouadSpectrum_le_upperAssouadSpectrum θ A).trans
            (upperAssouadSpectrum_le_quasiAssouadDim hθ A))) hEq
      obtain ⟨m, hBm, hmQ⟩ := exists_between hBlt
      have hev := eventually_nhdsWithin_iff.mp
        ((tendsto_assouadSpectrum_nhdsGT_zero A).eventually (eventually_lt_nhds hBm))
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hev
      let δ₁ : ℝ := min (δ / 2) (θ / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) (half_pos hθ.1)
      have hδ₁_lt : δ₁ < θ := (min_le_right _ _).trans_lt (half_lt_self hθ.1)
      have hsub_Ioo : Icc δ₁ θ ⊆ Ioo (0 : ℝ) 1 := fun φ hφ ↦
        ⟨hδ₁_pos.trans_le hφ.1, hφ.2.trans_lt hθ.2⟩
      obtain ⟨φ₀, hφ₀_mem, hφ₀_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨δ₁, left_mem_Icc.mpr hδ₁_lt.le⟩ ((continuousOn_assouadSpectrum A).mono hsub_Ioo)
      have hlt_m : ∀ φ ∈ Ioo (0 : ℝ) δ₁, assouadSpectrum φ A < m := fun φ hφ ↦ by
        refine hδ_lt ?_ hφ.1
        rw [Real.dist_eq, sub_zero, abs_of_pos hφ.1]
        exact hφ.2.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
      have hφ₀_eq : assouadSpectrum φ₀ A = quasiAssouadDim A := by
        refine le_antisymm ((assouadSpectrum_le_upperAssouadSpectrum φ₀ A).trans
          (upperAssouadSpectrum_le_quasiAssouadDim (hsub_Ioo hφ₀_mem) A)) ?_
        rw [← hUeq, upperAssouadSpectrum_eq_iSup_assouadSpectrum hθ A]
        refine iSup₂_le fun φ hφ ↦ ?_
        by_cases hφδ : φ < δ₁
        · have hlt_max : m < assouadSpectrum φ₀ A := by
            by_contra hle; push Not at hle
            have hU_le : upperAssouadSpectrum θ A ≤ m := by
              rw [upperAssouadSpectrum_eq_iSup_assouadSpectrum hθ A]
              refine iSup₂_le fun ψ hψ ↦ ?_
              by_cases hψδ : ψ < δ₁
              · exact (hlt_m ψ ⟨hψ.1, hψδ⟩).le
              · exact (hφ₀_max ⟨not_lt.mp hψδ, hψ.2⟩).trans hle
            exact (hUeq ▸ hmQ).not_ge hU_le
          exact ((hlt_m φ ⟨hφ.1, hφδ⟩).trans hlt_max).le
        · exact hφ₀_max ⟨not_lt.mp hφδ, hφ.2⟩
      exact (csInf_le hSA_lb (Or.inr ⟨hsub_Ioo hφ₀_mem, hφ₀_eq⟩)).trans hφ₀_mem.2
  · exact csInf_le hSA_lb (Or.inr ⟨hθ, by
      rw [assouadSpectrum_eq_top_of_not_isBounded hA θ,
        quasiAssouadDim_eq_top_of_not_isBounded hA]⟩)

end ContinuityAndOneLimit

/-! ### Uniform Covering Bounds Across Scales -/

section UniformCoveringBound
variable {X : Type*} [PseudoMetricSpace X]

/-- Uniform-scale covering bound (closed-ball version): on a bounded subset $A$ of a doubling
space, for any $\varepsilon > 0$ and $\beta \in (0, 1)$, there exists $R_0 \in (0, 1)$ below which
the covering constant is absorbed into $(R / r)^\varepsilon$ uniformly over
$\theta \in (0, \beta]$. -/
theorem exists_scale_uniform_upperAssouadSpectrum_closedBall_bound [IsDoubling X] {A : Set X}
    (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∃ R₀ ∈ Ioo (0 : ℝ) 1, ∀ ⦃θ : ℝ⦄, θ ∈ Ioc (0 : ℝ) β → ∀ ⦃x : X⦄, x ∈ A →
      ∀ ⦃r R : ℝ≥0⦄, 0 < r → (r : ℝ) ≤ (R : ℝ) ^ θ⁻¹ → (R : ℝ) ≤ R₀ →
        (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) ≤
          ENNReal.ofReal (((R : ℝ) / r) ^ ((upperAssouadSpectrum θ A).toReal + ε)) := by
  let f : ℝ → ℝ := fun θ ↦
    if θ = 0 then (upperBoxDim A).toReal else (upperAssouadSpectrum θ A).toReal
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) β) := by
    intro θ hθ
    by_cases h0 : θ = 0
    · subst h0
      have hB_fin : upperBoxDim A ≠ ⊤ :=
        ((hA.upperBoxDim_le_assouadSpectrum hβ).trans_lt
          (lt_top_iff_ne_top.mpr (hA.assouadSpectrum_ne_top hβ))).ne
      have hlim : Tendsto (fun t ↦ (upperAssouadSpectrum t A).toReal) (𝓝[>] (0 : ℝ))
          (𝓝 (upperBoxDim A).toReal) :=
        (ENNReal.continuousAt_toReal hB_fin).tendsto.comp
          (tendsto_upperAssouadSpectrum_nhdsGT_zero A)
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun δ hδ ↦ ?_
      obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim δ hδ
      refine ⟨η, hη, fun t ht htd ↦ ?_⟩
      by_cases ht0 : t = 0
      · simp [f, ht0, hδ]
      · simpa [f, ht0] using hη_bd (lt_of_le_of_ne ht.1 (Ne.symm ht0)) htd
    · have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hθ.1 (Ne.symm h0), hθ.2.trans_lt hβ.2⟩
      have hca : ContinuousWithinAt (fun t ↦ (upperAssouadSpectrum t A).toReal) (Icc 0 β) θ :=
        ((continuousOn_upperAssouadSpectrum_toReal A).continuousAt
          (isOpen_Ioo.mem_nhds hθ_mem)).continuousWithinAt
      refine hca.congr_of_eventuallyEq ?_ (by simp [f, h0])
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hθ_mem.1)] with t ht
      simp [f, ht.ne']
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont) (ε / 3) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (β / δ)
  have hm_pos : 0 < m := by exact_mod_cast (div_pos hβ.1 hδ_pos).trans hm
  let step : ℝ := β / m
  have hstep_pos : 0 < step := div_pos hβ.1 (Nat.cast_pos.mpr hm_pos)
  have hstep_lt : step < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr
    (((div_lt_iff₀ hδ_pos).mp hm).trans_eq (mul_comm _ _))
  let θi : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ) * step
  have hθi_Icc : ∀ i : Fin m, θi i ∈ Icc (0 : ℝ) β := fun i ↦ ⟨by dsimp [θi]; positivity, by
    dsimp [θi, step]
    have hi : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    exact (mul_le_mul_of_nonneg_right hi hβ.1.le).trans_eq (mul_comm _ _)⟩
  have hθi_mem : ∀ i : Fin m, θi i ∈ Ioo (0 : ℝ) 1 := fun i ↦
    ⟨by dsimp [θi]; positivity, (hθi_Icc i).2.trans_lt hβ.2⟩
  have hex_i : ∀ i : Fin m, ∃ C : ℝ≥0, ∃ s : ℝ≥0, (s : ℝ) < f (θi i) + ε / 3 ∧
      HasUpperAssouadSpectrumScaling C (θi i) s A := fun i ↦ by
    have hlt : upperAssouadSpectrum (θi i) A <
        ENNReal.ofReal ((upperAssouadSpectrum (θi i) A).toReal + ε / 3) :=
      (ENNReal.ofReal_toReal (hA.upperAssouadSpectrum_ne_top (hθi_mem i))).symm.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    obtain ⟨s, hs, C, hC⟩ := exists_hasUpperAssouadSpectrumScaling_of_upperAssouadSpectrum_lt hlt
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hs
    exact ⟨C, s, by simpa [f, (hθi_mem i).1.ne'] using hs, hC⟩
  classical
  choose C_i s_i hs_i hC_i using hex_i
  let C_max : ℝ≥0 := max 1 (Finset.univ.sup C_i)
  have hC_ge1 : (1 : ℝ) ≤ C_max := by exact_mod_cast le_max_left 1 _
  let exp_β : ℝ := (β⁻¹ - 1) * (ε / 3)
  have hexp_pos : 0 < exp_β := mul_pos (sub_pos.mpr ((one_lt_inv₀ hβ.1).mpr hβ.2)) (by positivity)
  let R₀ : ℝ := min (1 / 2) ((C_max : ℝ) ^ (-exp_β⁻¹))
  have hR₀_pos : 0 < R₀ :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hC_ge1) _)
  have hR₀_lt1 : R₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨R₀, ⟨hR₀_pos, hR₀_lt1⟩, fun θ hθ x hx r R hr0 hrR hRR₀ ↦ ?_⟩
  have hR_le1 : R ≤ 1 := by exact_mod_cast hRR₀.trans hR₀_lt1.le
  have hR_pos : 0 < R := pos_of_pos_le_rpow_inv' hθ.1 hr0 (by exact_mod_cast hrR)
  let idx : ℕ := min (m - 1) ⌊θ / step⌋₊
  let i : Fin m := ⟨idx, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm_pos Nat.zero_lt_one)⟩
  have hθ_le_i : θ ≤ θi i := by
    by_cases hfl : ⌊θ / step⌋₊ ≤ m - 1
    · dsimp [θi, i]; rw [show idx = ⌊θ / step⌋₊ from min_eq_right hfl]; push_cast
      linarith [(div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one (θ / step))]
    · dsimp [θi, i]; rw [show idx = m - 1 from min_eq_left (by omega)]
      have hm1 : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
      have h1 : ((m - 1 + 1 : ℕ) : ℝ) * step = β := by
        dsimp [step]; rw [hm1, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm_pos).ne']
      exact hθ.2.trans_eq h1.symm
  have hdist_i : dist (θi i) θ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ_le_i)]
    have hlow : (idx : ℝ) * step ≤ θ := (le_div_iff₀ hstep_pos).mp
      ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg hθ.1.le hstep_pos.le)))
    have hdiff : θi i - θ ≤ step := by dsimp [θi, i]; push_cast; linarith
    exact hdiff.trans_lt hstep_lt
  have hsi_le : (s_i i : ℝ) ≤ (upperAssouadSpectrum θ A).toReal + 2 * (ε / 3) := by
    have h := hδ_uc (θi i) (hθi_Icc i) θ ⟨hθ.1.le, hθ.2⟩ hdist_i
    rw [Real.dist_eq] at h
    have hfθ : f θ = (upperAssouadSpectrum θ A).toReal := by simp [f, hθ.1.ne']
    linarith [hs_i i, (le_abs_self _).trans_lt h]
  have hrR_i : r ≤ R ^ (θi i)⁻¹ := (show r ≤ R ^ θ⁻¹ by exact_mod_cast hrR).trans <| by
    rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR_pos) hR_le1
      (inv_anti₀ hθ.1 hθ_le_i)
  have hdiv_ge1 : 1 ≤ (R : ℝ) / r := (one_le_div (NNReal.coe_pos.mpr hr0)).mpr (by
    exact_mod_cast (show r ≤ R ^ θ⁻¹ by exact_mod_cast hrR).trans
      (rpow_inv_le_self' ⟨hθ.1, hθ.2.trans_lt hβ.2⟩ hR_pos hR_le1))
  have hC_absorb : (C_max : ℝ) ≤ ((R : ℝ) / r) ^ (ε / 3) := by
    have h1 : (C_max : ℝ) ≤ (R : ℝ) ^ (-exp_β) := by
      have h2 := Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr hR_pos)
        (hRR₀.trans (min_le_right _ _)) (neg_nonpos.mpr hexp_pos.le)
      rwa [← Real.rpow_mul (zero_lt_one.trans_le hC_ge1).le, neg_mul_neg,
        inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one] at h2
    refine h1.trans ?_
    have hRβ : (r : ℝ) ≤ (R : ℝ) ^ β⁻¹ := hrR.trans
      (Real.rpow_le_rpow_of_exponent_ge (NNReal.coe_pos.mpr hR_pos) hR_le1 (inv_anti₀ hθ.1 hθ.2))
    have hdiv_lb : (R : ℝ) ^ (1 - β⁻¹) ≤ (R : ℝ) / r := by
      rw [Real.rpow_sub (NNReal.coe_pos.mpr hR_pos), Real.rpow_one]
      exact div_le_div_of_nonneg_left R.coe_nonneg (NNReal.coe_pos.mpr hr0) hRβ
    have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR_pos) _).le hdiv_lb
      (by positivity : 0 ≤ ε / 3)
    rwa [← Real.rpow_mul R.coe_nonneg, show (1 - β⁻¹) * (ε / 3) = -exp_β by dsimp [exp_β]; ring]
      at h2
  refine ((hC_i i).2 hx hr0 hrR_i hR_le1).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_; push_cast
  calc (C_i i : ℝ) * ((R : ℝ) / r) ^ (s_i i : ℝ)
      ≤ (C_max : ℝ) * ((R : ℝ) / r) ^ ((upperAssouadSpectrum θ A).toReal + 2 * (ε / 3)) :=
        mul_le_mul (by exact_mod_cast (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))
          (Real.rpow_le_rpow_of_exponent_le hdiv_ge1 hsi_le) (by positivity) (by positivity)
    _ ≤ ((R : ℝ) / r) ^ (ε / 3) *
          ((R : ℝ) / r) ^ ((upperAssouadSpectrum θ A).toReal + 2 * (ε / 3)) :=
        mul_le_mul_of_nonneg_right hC_absorb (by positivity)
    _ = ((R : ℝ) / r) ^ ((upperAssouadSpectrum θ A).toReal + ε) := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hdiv_ge1)]; congr 1; ring

/-- Uniform-scale covering bound (open-ball version): uniform-scale covering bound across
$\theta \in (0, \beta]$ on bounded subsets of doubling spaces. -/
theorem exists_scale_uniform_upperAssouadSpectrum_bound [IsDoubling X] {A : Set X}
    (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∃ R₀ ∈ Ioo (0 : ℝ) 1, ∀ ⦃θ : ℝ⦄, θ ∈ Ioc (0 : ℝ) β → ∀ ⦃x : X⦄, x ∈ A →
      ∀ ⦃r R : ℝ≥0⦄, 0 < r → (r : ℝ) ≤ (R : ℝ) ^ θ⁻¹ → (R : ℝ) ≤ R₀ →
        (externalCoveringNumber r (A ∩ ball x R) : ℝ≥0∞) ≤
          ENNReal.ofReal (((R : ℝ) / r) ^ ((upperAssouadSpectrum θ A).toReal + ε)) := by
  obtain ⟨R₀, hR₀, hbd⟩ := exists_scale_uniform_upperAssouadSpectrum_closedBall_bound hA hε hβ
  exact ⟨R₀, hR₀, fun _ hθ _ hx _ _ hr0 hrR hRR₀ ↦
    (ENat.toENNReal_mono (externalCoveringNumber_mono_set
      (inter_subset_inter_right A ball_subset_closedBall))).trans (hbd hθ hx hr0 hrR hRR₀)⟩

end UniformCoveringBound

end Metric

end
