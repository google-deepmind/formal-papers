module

public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance
public import TauCeti.Analysis.Normed.Algebra.GelfandRadius
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import PaperLib.Analysis.Spectral.RieszPerturbation
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Operator-Norm Perturbation Theory for Compact Operators

Ahues--Largillier--Limaye / Osborn quantitative operator-norm perturbation theory for compact
operators on complex Banach and Hilbert spaces: norm-limit collective compactness, uniform resolvent
and Riesz projection Lipschitz bounds, full-spectrum Hausdorff and spectral-radius continuity
(including `0`), quantitative `O(‖A₀ - A n‖ ^ (1 / p))` and Osborn arithmetic-mean eigenvalue
convergence rates at ascent `p`, Hilbert projection-gap rates, sharp constant-`1` self-adjoint Weyl
bounds, and concrete `EuclideanSpace ℂ (Fin 2)` / `ℓ²(ℕ, ℂ)` witnesses.

## Main declarations

* `isCollectivelyCompact_of_tendsto_norm`, `eventually_norm_resolvent_sub_le_of_tendsto_norm`,
  `eventually_norm_rieszProjection_sub_le_of_tendsto_norm`,
  `iteratedKernel_le_range_rieszProjection_of_mem`,
  `exists_norm_pointRieszProjection_sub_le_of_mem_iteratedKernel`.
* `mem_spectrum_of_tendsto_of_tendsto_norm`, `mem_spectrum_of_subseq_tendsto_of_tendsto_norm`,
  `isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero`,
  `eventually_exists_mem_spectrum_ball_of_isCompactOperator`,
  `exists_tendsto_mem_spectrum_of_isCompactOperator_of_tendsto_norm`,
  `tendsto_hausdorffDist_spectrum_of_isCompactOperator`,
  `tendsto_gelfandRadius_of_isCompactOperator_of_tendsto_norm`,
  `tendsto_gelfandRadius_real_of_isCompactOperator_of_tendsto_norm`.
* `exists_tendsto_mem_spectrum_norm_sub_le_of_hasAscent_of_tendsto_norm`,
  `exists_tendsto_eigenvalue_cluster_of_hasAscent_of_tendsto_norm`,
  `exists_tendsto_mem_spectrum_norm_sub_le_of_hasAscent_one`.
* `eventually_projectionGap_rieszProjection_le_of_tendsto_norm`,
  `IsSelfAdjoint.mul_norm_le_norm_sub_apply`, `IsSelfAdjoint.infDist_spectrum_le_norm_sub`,
  `IsSelfAdjoint.hausdorffDist_spectrum_le_norm_sub`,
  `exists_pos_selfAdjoint_eigenvalue_sub_le_norm_sub`.
* `jordanPerturbFin2`, `jordanPerturbFin2_def`, `jordanPerturbFin2_apply`,
  `jordanPerturbFin2_sharpness_witness`, `compactDiagWitnessSeq`, `compactDiagWitnessOp`,
  `compactDiagWitnessOp_def`, `compactDiagWitnessOp_witness`.

## References

* Oscar F. Bandtlow, Wolfram Just, Julia Slipantschuk, *EDMD for expanding circle maps and their
  complex perturbations*, arXiv:2308.01467 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti TauCeti.Contour
open scoped BigOperators ENNReal Interval NNReal Real

namespace ContinuousLinearMap

/-! ### 1. Collective Compactness and Quantitative Riesz Projection Lipschitz Stability -/

section CollectiveAndLipschitz

/-- An operator-norm convergent sequence of compact operators into a complete space has a compact
limit and a collectively compact range. -/
theorem isCollectivelyCompact_of_tendsto_norm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {T : ℕ → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT : ∀ n, IsCompactOperator (T n))
    (hlim : Tendsto (fun n ↦ ‖T n - T₀‖) atTop (𝓝 0)) :
    IsCompactOperator T₀ ∧ IsCollectivelyCompact (Set.range T) := by
  have hT₀ : IsCompactOperator T₀ :=
    isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hlim) (.of_forall hT)
  refine ⟨hT₀, ?_⟩
  rw [isCollectivelyCompact_iff, Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  obtain ⟨s₀, hs₀_fin, hs₀⟩ := Metric.totallyBounded_iff.mp
    (hT₀.totallyBounded_image_closedBall 1) (ε / 2) (half_pos hε)
  have htb_fin : ∀ n : Fin N, ∃ s : Set F, s.Finite ∧
      ((T n : E → F) '' Metric.closedBall 0 1) ⊆ ⋃ y ∈ s, Metric.ball y ε := fun n ↦
    Metric.totallyBounded_iff.mp ((hT n).totallyBounded_image_closedBall 1) ε hε
  choose s_fin hs_fin hs_cov using htb_fin
  refine ⟨s₀ ∪ ⋃ n : Fin N, s_fin n, hs₀_fin.union (finite_iUnion hs_fin), fun y hy ↦ ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩ := mem_iUnion₂.mp hy
  by_cases hn : n < N
  · obtain ⟨z, hz, hdz⟩ := mem_iUnion₂.mp (hs_cov ⟨n, hn⟩ ⟨x, hx, rfl⟩)
    exact mem_iUnion₂.mpr ⟨z, Or.inr (mem_iUnion.mpr ⟨⟨n, hn⟩, hz⟩), hdz⟩
  · have hnorm : ‖T n - T₀‖ < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN n (not_lt.mp hn)
    obtain ⟨z, hz, hdz⟩ := mem_iUnion₂.mp (hs₀ ⟨x, hx, rfl⟩)
    refine mem_iUnion₂.mpr ⟨z, Or.inl hz, ?_⟩
    rw [Metric.mem_ball] at hdz ⊢
    calc dist (T n x) z ≤ ‖(T n - T₀) x‖ + dist (T₀ x) z := by
          simpa [dist_eq_norm, sub_apply] using dist_triangle (T n x) (T₀ x) z
      _ ≤ ‖T n - T₀‖ * ‖x‖ + dist (T₀ x) z := by gcongr; exact (T n - T₀).le_opNorm x
      _ < (ε / 2) * 1 + ε / 2 := add_lt_add_of_le_of_lt
          (mul_le_mul hnorm.le (mem_closedBall_zero_iff.mp hx) (norm_nonneg _) (by positivity)) hdz
      _ = ε := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma continuousOn_resolvent_of_subset' {A : E →L[ℂ] E} {S : Set ℂ}
    (hS : S ⊆ resolventSet ℂ A) : ContinuousOn (resolvent A) S :=
  ((A.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
    fun z hz ↦ (mem_continuousResolventSet_toPMap_top_iff A z).mpr (hS hz)).congr
    fun _ hz ↦ (resolvent_toPMap_top A (hS hz)).symm

private lemma exists_pos_norm_resolvent_le_on_compact' {A₀ : E →L[ℂ] E} {K : Set ℂ}
    (hK : IsCompact K) (hKR : K ⊆ resolventSet ℂ A₀) :
    ∃ M > 0, ∀ z ∈ K, ‖resolvent A₀ z‖ ≤ M := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_resolvent_of_subset' hKR)
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun z hz ↦ (hC z hz).trans (le_max_left C 1)⟩

/-- **Quantitative uniform resolvent perturbation bound:** if `‖A n - A₀‖ → 0` and
`K ⊆ resolventSet ℂ A₀` is compact, then there exists `C > 0` such that eventually
`K ⊆ resolventSet ℂ (A n)` and `‖resolvent (A n) z - resolvent A₀ z‖ ≤ C * ‖A n - A₀‖`
uniformly for `z ∈ K`. -/
theorem eventually_norm_resolvent_sub_le_of_tendsto_norm {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {K : Set ℂ} (hK : IsCompact K)
    (hKR : K ⊆ resolventSet ℂ A₀) :
    ∃ C > 0, ∀ᶠ n in atTop, K ⊆ resolventSet ℂ (A n) ∧
      ∀ z ∈ K, ‖resolvent (A n) z - resolvent A₀ z‖ ≤ C * ‖A n - A₀‖ := by
  obtain ⟨M, hMpos, hM⟩ := exists_pos_norm_resolvent_le_on_compact' hK hKR
  refine ⟨2 * M ^ 2, by positivity, ?_⟩
  filter_upwards [hlim.eventually (Iio_mem_nhds (inv_pos.mpr (by positivity : 0 < 2 * M)))]
    with n hn
  have hmul : ‖A n - A₀‖ * M < 1 / 2 :=
    (mul_lt_mul_of_pos_right hn hMpos).trans_eq (by field_simp [hMpos.ne'])
  refine ⟨fun z hz ↦ mem_resolventSet_of_norm_sub_mul_lt (hKR hz) (hM z hz)
      (hmul.trans (by norm_num)), fun z hz ↦ ?_⟩
  calc ‖resolvent (A n) z - resolvent A₀ z‖
      ≤ M ^ 2 * ‖A n - A₀‖ / (1 - ‖A n - A₀‖ * M) :=
        norm_resolvent_sub_resolvent_le_of_norm_sub_mul_lt (hKR hz) (hM z hz)
          (hmul.trans (by norm_num))
    _ ≤ M ^ 2 * ‖A n - A₀‖ / (1 / 2) := by gcongr; linarith
    _ = (2 * M ^ 2) * ‖A n - A₀‖ := by ring

/-- **Operator-norm Lipschitz bound for Riesz projections:** if `‖A n - A₀‖ → 0` and
`C.IsIn (resolventSet ℂ A₀)`, then there exists `K > 0` such that eventually
`C.IsIn (resolventSet ℂ (A n))` and
`‖A₀.rieszProjection C - (A n).rieszProjection C‖ ≤ K * ‖A₀ - A n‖`. -/
theorem eventually_norm_rieszProjection_sub_le_of_tendsto_norm {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ A₀)) :
    ∃ K > 0, ∀ᶠ n in atTop, C.IsIn (resolventSet ℂ (A n)) ∧
      ‖(A₀.toLinearMap.toPMap ⊤).rieszProjection C -
          ((A n).toLinearMap.toPMap ⊤).rieszProjection C‖ ≤
        K * ‖A₀ - A n‖ := by
  obtain ⟨C₀, _, hev⟩ := eventually_norm_resolvent_sub_le_of_tendsto_norm hlim
    (Cycle.isCompact_trace C) (Cycle.isIn_iff.mp hC)
  let L : ℝ := ∑ γ ∈ FreeAddCommGroup.support C,
    |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖
  refine ⟨max 1 ((2 * Real.pi)⁻¹ * L * C₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hev] with n ⟨hn_res, hn_bd⟩
  have hn_C : C.IsIn (resolventSet ℂ (A n)) := Cycle.isIn_iff.mpr hn_res
  refine ⟨hn_C, ?_⟩
  have hP_eq : ∀ {T : E →L[ℂ] E}, C.IsIn (resolventSet ℂ T) →
      (T.toLinearMap.toPMap ⊤).rieszProjection C =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral (resolvent T) C := fun {T} hCT ↦ by
    rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def]; congr 1
    exact Cycle.integral_congr fun z hz ↦ by
      rw [one_smul, resolvent_toPMap_top T (Cycle.isIn_iff.mp hCT hz)]
  rw [norm_sub_rev ((A₀.toLinearMap.toPMap ⊤).rieszProjection C), hP_eq hn_C, hP_eq hC,
    ← smul_sub, ← Cycle.integral_sub (continuousOn_resolvent_of_subset' hn_res)
      (continuousOn_resolvent_of_subset' (Cycle.isIn_iff.mp hC)), norm_smul, norm_inv,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hint := Cycle.norm_integral_le_of_norm_le_const
    (f := fun z ↦ resolvent (A n) z - resolvent A₀ z) (C := C) hn_bd
  calc (2 * Real.pi)⁻¹ * ‖Cycle.integral (fun z ↦ resolvent (A n) z - resolvent A₀ z) C‖
      ≤ (2 * Real.pi)⁻¹ * (L * (C₀ * ‖A n - A₀‖)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = ((2 * Real.pi)⁻¹ * L * C₀) * ‖A₀ - A n‖ := by rw [norm_sub_rev]; ring
    _ ≤ max 1 ((2 * Real.pi)⁻¹ * L * C₀) * ‖A₀ - A n‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Any generalized eigenvector of `S` at a spectral point `ν` isolated inside `W` by a spectral
cycle `C` belongs to the range of `S.rieszProjection C`. -/
theorem iteratedKernel_le_range_rieszProjection_of_mem {S : E →L[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : (S.toLinearMap.toPMap ⊤).IsSpectralCycle W C) {ν : ℂ} (hν : ν ∈ W) (k : ℕ) :
    iteratedKernel S ν k ≤
      LinearMap.range ((S.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap := by
  let P := (S.toLinearMap.toPMap ⊤).rieszProjection C
  let N := LinearMap.ker P.toLinearMap
  have hP_comm : Commute P S := ContinuousLinearMap.ext fun v ↦
    LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨v, Submodule.mem_top⟩
  have hνN : ν ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
    by_contra hnot
    rw [← LinearPMap.mem_spectrum_iff, LinearPMap.spectrum_spectralPartOnKer hC,
      spectrum_toPMap_top] at hnot
    exact hnot.2 hν
  have hinj_N : ∀ v ∈ N, shiftedCLM S ν v = 0 → v = 0 := fun v hv hSv ↦ by
    let v' : (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain :=
      ⟨⟨v, hv⟩, (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 trivial⟩
    exact congrArg (fun z : N ↦ (z : E)) <| congrArg Subtype.val <|
      LinearPMap.eq_zero_of_apply_eq_smul hνN v' <| Subtype.ext <| by
        rw [LinearPMap.coe_spectralPartOnKer_apply]; exact (sub_eq_zero.mp hSv).symm
  have hN_pow : ∀ m : ℕ, ∀ v ∈ N, (shiftedCLM S ν ^ m) v = 0 → v = 0 := fun m ↦ by
    induction m with
    | zero => intro v _ hv; simpa using hv
    | succ m ih =>
      intro v hv hvm
      have hmem_m : (shiftedCLM S ν) v ∈ N := by
        change P (shiftedCLM S ν v) = 0
        have hc : Commute P (shiftedCLM S ν) :=
          ((Commute.one_right P).smul_right ν).sub_right hP_comm
        rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp]
        change shiftedCLM S ν (P v) = 0; rw [show P v = 0 from hv, map_zero]
      exact hinj_N v hv (ih _ hmem_m (by rwa [pow_succ, mul_apply_eq_comp] at hvm))
  intro w hw
  have hw_ker : w - P w ∈ N := by
    change P (w - P w) = 0; rw [P.map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]
  have hw_pow : (shiftedCLM S ν ^ k) (w - P w) = 0 := by
    have hPc : Commute P (shiftedCLM S ν ^ k) :=
      (((Commute.one_right P).smul_right ν).sub_right hP_comm).pow_right k
    rw [map_sub, ← mul_apply_eq_comp, ← hPc.eq, mul_apply_eq_comp,
      mem_iteratedKernel_iff.mp hw, map_zero, sub_zero]
  exact ⟨w, (sub_eq_zero.mp (hN_pow k (w - P w) hw_ker hw_pow)).symm⟩

/-- An isolated nonzero spectral value `μ` of a compact operator `T` on a complex Banach space is an
isolated spectral point in the sense of `LinearPMap.IsIsolatedSpectralPoint`. -/
theorem isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ := by
  have hnot : ¬ AccPt μ (𝓟 (spectrum ℂ T)) := fun hacc ↦ hμ0 (hT.eq_zero_of_accPt_spectrum hacc)
  rw [accPt_iff_frequently_nhdsNE, not_frequently] at hnot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnot)
  refine LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, ?_⟩
  rw [spectrum_toPMap_top]; ext z; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
  exact ⟨fun ⟨hzb, hzs⟩ ↦ by_contra fun hne ↦ hball (mem_ball.mpr hzb) hne hzs,
    fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr, hμ⟩⟩

/-- **Quantitative generalized-eigenvector projection error bound:** if `‖A n - A₀‖ → 0` on a
complex Banach space `E`, `A₀` is compact, and `lam ∈ spectrum ℂ A₀ \ {0}`, then there exist
`r > 0` and `C > 0` such that eventually every generalized eigenvector `w` of `A n` at any
`μn ∈ Metric.ball lam r` satisfies
`‖A₀.pointRieszProjection lam w - w‖ ≤ C * ‖A₀ - A n‖ * ‖w‖`. -/
theorem exists_norm_pointRieszProjection_sub_le_of_mem_iteratedKernel
    {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA₀ : IsCompactOperator A₀)
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam : lam ∈ spectrum ℂ A₀) :
    ∃ r > 0, ∃ C > 0, ∀ᶠ n in atTop, ∀ (μn : ℂ) (k : ℕ) (w : E),
      μn ∈ Metric.ball lam r → w ∈ iteratedKernel (A n) μn k →
        ‖(A₀.toLinearMap.toPMap ⊤).pointRieszProjection lam w - w‖ ≤ C * ‖A₀ - A n‖ * ‖w‖ := by
  have hiso := isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero hA₀ hlam0 hlam
  obtain ⟨r₀, hr₀, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hiso
  let ρ := min (r₀ / 2) (‖lam‖ / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos hr₀) (half_pos (norm_pos_iff.mpr hlam0))
  let Cyc : Cycle := circleCycle lam ρ
  have hC₀ : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle {lam} Cyc :=
    LinearPMap.isSpectralCycle_circleCycle hball hρ0 ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hP₀_eq := LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC₀
  have hCyc_res : Cyc.IsIn (resolventSet ℂ A₀) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_continuousResolventSet_toPMap_top_iff A₀ z).mp (Cycle.isIn_iff.mp hC₀.isIn_resolventSet hz)
  obtain ⟨K, hKpos, hev_P⟩ := eventually_norm_rieszProjection_sub_le_of_tendsto_norm hlim hCyc_res
  refine ⟨ρ / 2, half_pos hρ0, K, hKpos, ?_⟩
  filter_upwards [hev_P, eventually_isSpectralCycle_of_tendsto
    (tendsto_iff_norm_sub_tendsto_zero.mpr hlim) hC₀] with n ⟨_, hPn_bd⟩ hCn μn k w hμn hw
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hμn_spec : μn ∈ spectrum ℂ (A n) := by
    by_contra hnot
    have hu := spectrum.notMem_iff.mp hnot
    have heq := DFunLike.congr_fun (hu.pow k).val_inv_mul w
    change ((↑((hu.pow k).unit⁻¹) : E →L[ℂ] E) * shiftedCLM (A n) μn ^ k) w = w at heq
    rw [mul_apply_eq_comp, mem_iteratedKernel_iff.mp hw, map_zero] at heq
    exact hw0 heq.symm
  have hμn_dist : dist μn lam < ρ := (Metric.mem_ball.mp hμn).trans (half_lt_self hρ0)
  have hμn_W : μn ∈ spectrum ℂ (A n) ∩
      {z : ℂ | z ∉ Cycle.trace Cyc ∧ Cycle.windingNumber z Cyc = 1} :=
    ⟨hμn_spec, by
      rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere]; exact hμn_dist.ne,
      Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hμn_dist⟩
  obtain ⟨u, hu⟩ := iteratedKernel_le_range_rieszProjection_of_mem hCn hμn_W k hw
  have hPn_w : ((A n).toLinearMap.toPMap ⊤).rieszProjection Cyc w = w := by
    rw [← hu]; exact LinearPMap.rieszProjection_apply_idem hCn u
  rw [hP₀_eq, show (A₀.toLinearMap.toPMap ⊤).rieszProjection Cyc w - w =
      ((A₀.toLinearMap.toPMap ⊤).rieszProjection Cyc -
        ((A n).toLinearMap.toPMap ⊤).rieszProjection Cyc) w from (by rw [sub_apply, hPn_w])]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right hPn_bd (norm_nonneg _))

end CollectiveAndLipschitz

/-! ### 2. Spectral Continuity, Persistence (Including Zero), and Hausdorff Convergence -/

section SpectralContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma mem_spectrum_of_tendsto_norm_filter {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → E →L[ℂ] E} {A₀ : E →L[ℂ] E} {lam : ι → ℂ} {μ : ℂ}
    (hlim : Tendsto (fun i ↦ ‖A i - A₀‖) l (𝓝 0))
    (hmem : ∀ᶠ i in l, lam i ∈ spectrum ℂ (A i)) (hlam : Tendsto lam l (𝓝 μ)) :
    μ ∈ spectrum ℂ A₀ := by
  by_contra hnot
  have hres₀ : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ - A₀) := spectrum.notMem_iff.mp hnot
  have hdiff_lim : Tendsto (fun i ↦ algebraMap ℂ (E →L[ℂ] E) (lam i) - A i) l
      (𝓝 (algebraMap ℂ (E →L[ℂ] E) μ - A₀)) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (hlam.smul tendsto_const_nhds).sub (tendsto_iff_norm_sub_tendsto_zero.mpr hlim)
  obtain ⟨i, hi_mem, hi_unit⟩ :=
    (hmem.and (hdiff_lim.eventually (Units.isOpen.mem_nhds hres₀))).exists
  exact hi_mem hi_unit

/-- **Spectral upper semicontinuity along sequences:** if `‖A n - A₀‖ → 0` and `lam n ∈ σ(A n)`
converges to `μ`, then `μ ∈ σ(A₀)`. -/
theorem mem_spectrum_of_tendsto_of_tendsto_norm {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    {lam : ℕ → ℂ} {μ : ℂ} (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0))
    (hmem : ∀ n, lam n ∈ spectrum ℂ (A n)) (hlam : Tendsto lam atTop (𝓝 μ)) :
    μ ∈ spectrum ℂ A₀ :=
  mem_spectrum_of_tendsto_norm_filter hlim (.of_forall hmem) hlam

/-- **Spectral upper semicontinuity along subsequences:** if `‖A n - A₀‖ → 0`,
`lam k ∈ σ(A (φ k))` with `φ → ∞`, and `lam k → μ`, then `μ ∈ σ(A₀)`. -/
theorem mem_spectrum_of_subseq_tendsto_of_tendsto_norm {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E}
    {φ : ℕ → ℕ} {lam : ℕ → ℂ} {μ : ℂ} (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0))
    (hφ : Tendsto φ atTop atTop) (hmem : ∀ k, lam k ∈ spectrum ℂ (A (φ k)))
    (hlam : Tendsto lam atTop (𝓝 μ)) :
    μ ∈ spectrum ℂ A₀ :=
  mem_spectrum_of_tendsto_norm_filter (hlim.comp hφ) (.of_forall hmem) hlam

omit [CompleteSpace E] in
private lemma zero_mem_spectrum_of_infiniteDimensional {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) (hinf : ¬ FiniteDimensional ℂ E) : (0 : ℂ) ∈ spectrum ℂ T := by
  by_contra hnot
  have hu := spectrum.notMem_iff.mp hnot
  have hI : (1 : E →L[ℂ] E) = T * (-((hu.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) := by
    ext x
    have hz : ∀ y : E, (algebraMap ℂ (E →L[ℂ] E) 0) y = 0 := fun y ↦ by simp
    have hx : -T (((hu.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) x) = x := by
      have h1 := DFunLike.congr_fun hu.mul_val_inv x
      change ((algebraMap ℂ (E →L[ℂ] E) 0 - T) *
        ((hu.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) x = x at h1
      rw [mul_apply_eq_comp, sub_apply, hz, zero_sub] at h1
      exact h1
    change x = (T * (-((hu.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E))) x
    rw [mul_apply_eq_comp, neg_apply, map_neg, hx]
  have hcomp : IsCompactOperator (1 : E →L[ℂ] E) := by
    rw [hI]; exact hT.mul_right _
  exact hinf (FiniteDimensional.of_isCompactOperator_id hcomp)

private lemma isSpectralCycle_circleCycle_zero {T : E →L[ℂ] E} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hsph : Metric.sphere (0 : ℂ) ρ ∩ spectrum ℂ T = ∅) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T ∩ Metric.ball (0 : ℂ) ρ)
      (circleCycle 0 ρ) := by
  have heq : spectrum ℂ T ∩ Metric.ball (0 : ℂ) ρ = spectrum ℂ T ∩ Metric.closedBall (0 : ℂ) ρ := by
    ext z; simp only [mem_inter_iff, Metric.mem_ball, Metric.mem_closedBall]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 fun heq ↦
      (Set.ext_iff.mp hsph z).mp ⟨Metric.mem_sphere.mpr heq, h1⟩⟩⟩
  refine
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_continuousResolventSet_toPMap_top_iff T z).mpr <| spectrum.notMem_iff.mp fun hzs ↦ by
          rw [Cycle.trace_circleCycle, abs_of_pos hρ0] at hz
          exact (Set.ext_iff.mp hsph z).mp ⟨hz, hzs⟩
      subset_spectrum := by rw [spectrum_toPMap_top]; exact inter_subset_left
      isCompact := heq ▸ (isCompact_closedBall 0 ρ).inter_left (spectrum.isClosed ℂ T)
      isClosed_sdiff := by
        rw [spectrum_toPMap_top, show spectrum ℂ T \ (spectrum ℂ T ∩ Metric.ball (0 : ℂ) ρ) =
            spectrum ℂ T ∩ (Metric.ball (0 : ℂ) ρ)ᶜ by ext z; simp]
        exact (spectrum.isClosed ℂ T).inter Metric.isOpen_ball.isClosed_compl
      windingNumber_eq_one := fun _ hz ↦ Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hz.2
      windingNumber_eq_zero := fun z hz ↦ by
        rw [spectrum_toPMap_top] at hz
        exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
          (lt_of_le_of_ne (not_lt.mp fun hlt ↦ hz.2 ⟨hz.1, hlt⟩) fun heq ↦
            (Set.ext_iff.mp hsph z).mp ⟨Metric.mem_sphere.mpr heq.symm, hz.1⟩) }

private lemma rieszProjection_circleCycle_zero_ne_zero {T : E →L[ℂ] E} (hT : IsCompactOperator T)
    (hinf : ¬ FiniteDimensional ℂ E) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hsph : Metric.sphere (0 : ℂ) ρ ∩ spectrum ℂ T = ∅) :
    (T.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 ρ) ≠ 0 := by
  let W₀ := spectrum ℂ T ∩ Metric.ball (0 : ℂ) ρ
  let W_out := spectrum ℂ T ∩ (Metric.ball (0 : ℂ) ρ)ᶜ
  have hC₀ := isSpectralCycle_circleCycle_zero hρ0 hsph
  have hW_out_compact : IsCompact W_out :=
    (spectrum.isCompact ℂ T).inter_right Metric.isOpen_ball.isClosed_compl
  obtain ⟨C_out, hC_out_in, hC_out_null, hC_out_one⟩ :=
    hW_out_compact.exists_cycle_windingNumber_eq_one hC₀.isCompact.isClosed.isOpen_compl
      fun z hz h0 ↦ hz.2 h0.2
  have hC_out : (T.toLinearMap.toPMap ⊤).IsSpectralCycle W_out C_out :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_continuousResolventSet_toPMap_top_iff T z).mpr <| spectrum.notMem_iff.mp fun hzs ↦ by
          by_cases hzb : z ∈ Metric.ball (0 : ℂ) ρ
          · exact (Cycle.isIn_iff.mp hC_out_in hz).1 ⟨hzs, hzb⟩
          · exact (Cycle.isIn_iff.mp hC_out_in hz).2 ⟨hzs, hzb⟩
      subset_spectrum := by rw [spectrum_toPMap_top]; exact inter_subset_left
      isCompact := hW_out_compact
      isClosed_sdiff := by
        rw [spectrum_toPMap_top, show spectrum ℂ T \ W_out = W₀ by
          ext z; dsimp only [W_out, W₀]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by_contra fun hnb ↦ h2 ⟨h1, hnb⟩⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hnb⟩ ↦ hnb h2⟩⟩]
        exact hC₀.isCompact.isClosed
      windingNumber_eq_one := hC_out_one
      windingNumber_eq_zero := fun z hz ↦ by
        rw [spectrum_toPMap_top] at hz
        exact Cycle.isNullHomologous_iff.mp hC_out_null z fun hnot ↦
          hnot ⟨hz.1, by_contra fun hnb ↦ hz.2 ⟨hz.1, hnb⟩⟩ }
  have hsum_cyc : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T)
      (circleCycle 0 ρ + C_out) :=
    (by ext z; simp only [mem_union, W₀, W_out, mem_inter_iff, mem_compl_iff]; tauto :
      W₀ ∪ W_out = spectrum ℂ T) ▸ hC₀.add hC_out (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
  have hsum_eq : (T.toLinearMap.toPMap ⊤).rieszProjection (circleCycle 0 ρ) +
      (T.toLinearMap.toPMap ⊤).rieszProjection C_out = 1 := by
    rw [← LinearPMap.rieszProjection_add_cycle, rieszProjection_spectrum_eq_one hsum_cyc]
  intro hzero; rw [hzero, zero_add] at hsum_eq
  have h0_mem := zero_mem_spectrum_of_infiniteDimensional hT hinf
  have hP_out_comp : IsCompactOperator ((T.toLinearMap.toPMap ⊤).rieszProjection C_out) := by
    rw [rieszProjection_eq_mul_rieszIntegral_inv
      (Cycle.isIn_iff.mpr fun z hz ↦ (mem_continuousResolventSet_toPMap_top_iff T z).mp
        (Cycle.isIn_iff.mp hC_out.isIn_resolventSet hz))
      (fun h0 ↦ (Cycle.isIn_iff.mp hC_out_in h0).1 ⟨h0_mem, Metric.mem_ball_self hρ0⟩)
      (Cycle.isNullHomologous_iff.mp hC_out_null 0
        (not_not.mpr ⟨h0_mem, Metric.mem_ball_self hρ0⟩))]
    exact hT.mul_right _
  exact hinf (FiniteDimensional.of_isCompactOperator_id
    (by rw [show (id : E → E) = (1 : E →L[ℂ] E) from rfl, ← hsum_eq]; exact hP_out_comp))

/-- **Full-spectrum persistence under operator-norm convergence to a compact operator** (including
`lam = 0`, and without requiring the approximants `A n` to be compact): for any `lam ∈ σ(A₀)`
and `r > 0`, eventually `Metric.ball lam r ∩ σ(A n)` is nonempty. -/
theorem eventually_exists_mem_spectrum_ball_of_isCompactOperator
    {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA₀ : IsCompactOperator A₀)
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {lam : ℂ} (hlam : lam ∈ spectrum ℂ A₀)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∃ ν ∈ spectrum ℂ (A n), ν ∈ Metric.ball lam r := by
  have hA_lim : Tendsto A atTop (𝓝 A₀) := tendsto_iff_norm_sub_tendsto_zero.mpr hlim
  by_cases hlam0 : lam ≠ 0
  · have hiso := isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero hA₀ hlam0 hlam
    obtain ⟨r₀, hr₀, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hiso
    let ρ := min (r₀ / 2) (r / 2)
    have hρ0 : 0 < ρ := lt_min (half_pos hr₀) (half_pos hr)
    let Cyc : Cycle := circleCycle lam ρ
    have hC₀ : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle {lam} Cyc :=
      LinearPMap.isSpectralCycle_circleCycle hball hρ0
        ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    have hCyc_res : Cyc.IsIn (resolventSet ℂ A₀) := Cycle.isIn_iff.mpr fun z hz ↦
      (mem_continuousResolventSet_toPMap_top_iff A₀ z).mp
        (Cycle.isIn_iff.mp hC₀.isIn_resolventSet hz)
    have hP₀_ne : (A₀.toLinearMap.toPMap ⊤).rieszProjection Cyc ≠ 0 := by
      rw [← LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC₀]
      exact LinearPMap.pointRieszProjection_ne_zero hiso
    filter_upwards [eventually_isSpectralCycle_of_tendsto hA_lim hC₀,
      (tendsto_rieszProjection_of_tendsto hA_lim hCyc_res).eventually_ne hP₀_ne] with n hCn hPn_ne
    by_contra hno; push Not at hno
    exact hPn_ne (rieszProjection_eq_zero_of_windingNumber_eq_zero
      (Cycle.isIn_iff.mpr fun z hz ↦
        (mem_continuousResolventSet_toPMap_top_iff (A n) z).mp
          (Cycle.isIn_iff.mp hCn.isIn_resolventSet hz))
      fun z hz ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
        (lt_of_not_ge fun hle ↦ hno z hz (Metric.mem_ball.mpr
          (hle.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))))))
  · push Not at hlam0; subst hlam0
    by_cases hfin : FiniteDimensional ℂ E
    · filter_upwards [eventually_rel_roots_charpoly_of_tendsto hA_lim hr] with n hn
      obtain ⟨d, a, b, ha, hb, hrel⟩ := (Multiset.rel_iff_exists_fin).mp hn
      have h0_mem : (0 : ℂ) ∈ A₀.toLinearMap.charpoly.roots :=
        (mem_spectrum_iff_mem_roots_charpoly A₀ 0).mp hlam
      rw [ha, Multiset.mem_map] at h0_mem
      obtain ⟨i, _, hi⟩ := h0_mem
      refine ⟨b i, (mem_spectrum_iff_mem_roots_charpoly (A n) (b i)).mpr
        (hb ▸ Multiset.mem_map_of_mem b (Finset.mem_def.mp (Finset.mem_univ i))), ?_⟩
      simpa [Metric.mem_ball, dist_zero_right, hi, norm_sub_rev] using hrel i
    · have hnorm_fin : ((fun z : ℂ ↦ ‖z‖) ''
          {z : ℂ | z ∈ spectrum ℂ A₀ ∧ r / 2 ≤ ‖z‖}).Finite :=
        (hA₀.finite_spectrum_norm_ge (half_pos hr)).image _
      obtain ⟨ρ, hρ_mem, hρ_not⟩ := ((Set.Ioo_infinite (half_lt_self hr)).sdiff hnorm_fin).nonempty
      have hρ0 : 0 < ρ := (half_pos hr).trans hρ_mem.1
      have hsph : Metric.sphere (0 : ℂ) ρ ∩ spectrum ℂ A₀ = ∅ := by
        ext z; simp only [mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_empty_iff_false,
          iff_false]
        rintro ⟨hz_eq, hz_spec⟩; exact hρ_not ⟨z, ⟨hz_spec, by linarith [hρ_mem.1]⟩, hz_eq⟩
      let Cyc := circleCycle 0 ρ
      have hP₀_ne := rieszProjection_circleCycle_zero_ne_zero hA₀ hfin hρ0 hsph
      have hC₀ := isSpectralCycle_circleCycle_zero hρ0 hsph
      have hCyc_res : Cyc.IsIn (resolventSet ℂ A₀) := Cycle.isIn_iff.mpr fun z hz ↦
        (mem_continuousResolventSet_toPMap_top_iff A₀ z).mp
          (Cycle.isIn_iff.mp hC₀.isIn_resolventSet hz)
      filter_upwards [eventually_isSpectralCycle_of_tendsto hA_lim hC₀,
        (tendsto_rieszProjection_of_tendsto hA_lim hCyc_res).eventually_ne hP₀_ne] with n hCn hPn_ne
      by_contra hno; push Not at hno
      exact hPn_ne (rieszProjection_eq_zero_of_windingNumber_eq_zero
        (Cycle.isIn_iff.mpr fun z hz ↦
          (mem_continuousResolventSet_toPMap_top_iff (A n) z).mp
            (Cycle.isIn_iff.mp hCn.isIn_resolventSet hz))
        fun z hz ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
          (lt_of_not_ge fun hle ↦ hno z hz (Metric.mem_ball.mpr (hle.trans_lt hρ_mem.2))))

private lemma exists_closest_mem_spectrum (S : E →L[ℂ] E) (hS_ne : (spectrum ℂ S).Nonempty)
    (lam : ℂ) : ∃ ν ∈ spectrum ℂ S, ∀ z ∈ spectrum ℂ S, dist ν lam ≤ dist z lam :=
  (spectrum.isCompact ℂ S).exists_isMinOn hS_ne (continuous_id.dist continuous_const).continuousOn

/-- **Existence of an approximating sequence of spectral points (including `lam = 0`):** if
`∀ n, IsCompactOperator (A n)`, `‖A n - A₀‖ → 0`, and `lam ∈ σ(A₀)`, then there exists a sequence
`lam_n : ℕ → ℂ` with `lam_n n ∈ σ(A n)` for every `n` and `lam_n n → lam`. -/
theorem exists_tendsto_mem_spectrum_of_isCompactOperator_of_tendsto_norm [Nontrivial E]
    {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA : ∀ n, IsCompactOperator (A n))
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ A₀) :
    ∃ lam_n : ℕ → ℂ, (∀ n, lam_n n ∈ spectrum ℂ (A n)) ∧ Tendsto lam_n atTop (𝓝 lam) := by
  have hA₀ : IsCompactOperator A₀ := (isCollectivelyCompact_of_tendsto_norm hA hlim).1
  choose lam_n hmem hmin using
    fun n ↦ exists_closest_mem_spectrum (A n) (spectrum.nonempty (A n)) lam
  refine ⟨lam_n, hmem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_exists_mem_spectrum_ball_of_isCompactOperator hA₀ hlim hlam hε)
  exact ⟨N, fun n hn ↦ let ⟨ν, hν, hνb⟩ := hN n hn; (hmin n ν hν).trans_lt (Metric.mem_ball.mp hνb)⟩

/-- **Hausdorff continuity of the spectrum at a compact operator:** if `A₀` is compact on a
complex Banach space and `‖A n - A₀‖ → 0` (without requiring `A n` to be compact),
then `hausdorffDist (σ(A n)) (σ(A₀)) → 0`. -/
theorem tendsto_hausdorffDist_spectrum_of_isCompactOperator
    {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA₀ : IsCompactOperator A₀)
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.hausdorffDist (spectrum ℂ (A n)) (spectrum ℂ A₀)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let U : Set ℂ := ⋃ μ ∈ spectrum ℂ A₀, Metric.ball μ (ε / 2)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU_sub : spectrum ℂ A₀ ⊆ U := fun μ hμ ↦
    mem_biUnion hμ (Metric.mem_ball_self (half_pos hε))
  have hsub_ev : ∀ᶠ n in atTop, spectrum ℂ (A n) ⊆ U := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mpr hlim).eventually <|
      upperHemicontinuous_spectrum ℂ (E →L[ℂ] E) A₀ U (hU_open.mem_nhdsSet.mpr hU_sub)]
      with n hn
    exact subset_of_mem_nhdsSet hn
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hsub_ev
  obtain ⟨t, ht_cov⟩ := (spectrum.isCompact ℂ A₀).elim_finite_subcover
    (fun μ : spectrum ℂ A₀ ↦ Metric.ball (μ : ℂ) (ε / 4)) (fun _ ↦ Metric.isOpen_ball)
    fun μ hμ ↦ mem_iUnion.mpr ⟨⟨μ, hμ⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (t.eventually_all.mpr fun μ _ ↦
    eventually_exists_mem_spectrum_ball_of_isCompactOperator hA₀ hlim μ.property
      (by positivity : (0 : ℝ) < ε / 4))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  have h1 : ∀ ν ∈ spectrum ℂ (A n), ∃ μ ∈ spectrum ℂ A₀, dist ν μ ≤ ε / 2 := fun ν hν ↦ by
    obtain ⟨μ, hμ, hball⟩ := mem_iUnion₂.mp (hN₁ n ((le_max_left N₁ N₂).trans hn) hν)
    exact ⟨μ, hμ, (Metric.mem_ball.mp hball).le⟩
  have h2 : ∀ μ ∈ spectrum ℂ A₀, ∃ ν ∈ spectrum ℂ (A n), dist μ ν ≤ ε / 2 := fun μ hμ ↦ by
    obtain ⟨μ₀, hμ₀t, hμ_ball⟩ := mem_iUnion₂.mp (ht_cov hμ)
    obtain ⟨ν, hν_spec, hν_ball⟩ := hN₂ n ((le_max_right N₁ N₂).trans hn) μ₀ hμ₀t
    exact ⟨ν, hν_spec, (dist_triangle μ (μ₀ : ℂ) ν).trans <| by
      linarith [Metric.mem_ball.mp hμ_ball, dist_comm ν (μ₀ : ℂ) ▸ Metric.mem_ball.mp hν_ball]⟩
  exact (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le h1 h2).trans_lt (half_lt_self hε)

private lemma norm_le_gelfandRadius_of_mem_spectrum {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) : ‖μ‖ ≤ gelfandRadius T := by
  have hsr : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
    rw [spectralRadius_eq_of_unital]; exact le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  rwa [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.coe_nnreal_eq,
    ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg T), coe_nnNorm] at hsr

private lemma exists_norm_eq_gelfandRadius_mem_spectrum [Nontrivial E] (T : E →L[ℂ] E) :
    ∃ μ ∈ spectrum ℂ T, ‖μ‖ = gelfandRadius T := by
  obtain ⟨μ, hμ_spec, hμ_sr⟩ := spectrum.exists_eNorm_eq_spectralRadius T
  rw [spectrum.spectralRadius_eq_gelfandRadius, ← ofReal_norm] at hμ_sr
  exact ⟨μ, hμ_spec,
    (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg μ) (gelfandRadius_nonneg T)).mp hμ_sr⟩

/-- **Gelfand spectral radius continuity under operator-norm convergence (complex case):** holds
at any compact limit operator `A₀` without requiring `A n` to be compact. -/
theorem tendsto_gelfandRadius_of_isCompactOperator_of_tendsto_norm
    {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA₀ : IsCompactOperator A₀)
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ gelfandRadius (A n)) atTop (𝓝 (gelfandRadius A₀)) := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp only [fun T : E →L[ℂ] E ↦
      (Subsingleton.elim T 0 ▸ gelfandRadius_zero : gelfandRadius T = 0)]
    exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_hausdorffDist_spectrum_of_isCompactOperator hA₀ hlim) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hhd : Metric.hausdorffDist (spectrum ℂ (A n)) (spectrum ℂ A₀) < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hN n hn
  have hfin_ed : Metric.hausdorffEDist (spectrum ℂ (A n)) (spectrum ℂ A₀) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (spectrum.nonempty (A n)) (spectrum.nonempty A₀)
      (spectrum.isCompact ℂ (A n)).isBounded (spectrum.isCompact ℂ A₀).isBounded
  obtain ⟨ν₁, hν₁_spec, hν₁_norm⟩ := exists_norm_eq_gelfandRadius_mem_spectrum (A n)
  obtain ⟨μ₁, hμ₁_spec, hdist₁⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hν₁_spec hhd hfin_ed
  have hup : gelfandRadius (A n) ≤ gelfandRadius A₀ + ε / 2 := by
    linarith [norm_le_gelfandRadius_of_mem_spectrum hμ₁_spec,
      (norm_sub_norm_le ν₁ μ₁).trans (by simpa [dist_eq_norm] using hdist₁.le)]
  obtain ⟨μ₂, hμ₂_spec, hμ₂_norm⟩ := exists_norm_eq_gelfandRadius_mem_spectrum A₀
  obtain ⟨ν₂, hν₂_spec, hdist₂⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hμ₂_spec hhd hfin_ed
  have hlo : gelfandRadius A₀ ≤ gelfandRadius (A n) + ε / 2 := by
    linarith [norm_le_gelfandRadius_of_mem_spectrum hν₂_spec,
      (norm_sub_norm_le μ₂ ν₂).trans (by simpa [dist_eq_norm, norm_sub_rev] using hdist₂.le)]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Gelfand spectral radius continuity under operator-norm convergence (real Banach spaces):**
lifted via `TauCeti.Complexification`. -/
theorem tendsto_gelfandRadius_real_of_isCompactOperator_of_tendsto_norm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {A : ℕ → X →L[ℝ] X}
    {A₀ : X →L[ℝ] X} (hA₀ : IsCompactOperator A₀)
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ gelfandRadius (A n)) atTop (𝓝 (gelfandRadius A₀)) := by
  have hlim_c : Tendsto (fun n ↦ ‖(A n).complexify - A₀.complexify‖) atTop (𝓝 0) := by
    simpa only [← complexify_sub, ContinuousLinearMap.norm_complexify] using hlim
  simpa only [ContinuousLinearMap.gelfandRadius_complexify] using
    tendsto_gelfandRadius_of_isCompactOperator_of_tendsto_norm
      (IsCompactOperator.complexify hA₀) hlim_c

end SpectralContinuity

/-! ### 3. Quantitative Eigenvalue Convergence Rates at Ascent `p` -/

section EigenvalueRates

private lemma pow_sub_pow_eq_sum' {R : Type*} [Ring R] (A B : R) (k : ℕ) :
    A ^ k - B ^ k = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A - B) * B ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum : ∑ j ∈ Finset.range k, A ^ (k - j) * (A - B) * B ^ j =
        A * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A - B) * B ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show k - j = (k - 1 - j) + 1 by have := Finset.mem_range.mp hj; omega,
        pow_succ', mul_assoc, mul_assoc, mul_assoc]
    rw [show A ^ (k + 1) - B ^ (k + 1) = A * (A ^ k - B ^ k) + (A - B) * B ^ k by
      rw [pow_succ', pow_succ']; noncomm_ring, ih, ← hsum]

private lemma norm_pow_apply_le' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (k : ℕ) (x : X) : ‖(A ^ k) x‖ ≤ ‖A‖ ^ k * ‖x‖ := by
  have hpow : ‖A ^ k‖ ≤ ‖A‖ ^ k := match k with
    | 0 => by rw [pow_zero, pow_zero]; exact opNorm_le_bound _ zero_le_one fun v ↦ by simp
    | k + 1 => norm_pow_le' A (Nat.succ_pos k)
  exact ((A ^ k).le_opNorm x).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg x))

private lemma norm_sub_pow_mul_norm_proj_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T Tn P : E →L[ℂ] E} {μ μn : ℂ} {p : ℕ} {w : E} (hcomm : Commute P T)
    (hPrange : P.range ≤ iteratedKernel T μ p) (hw : Tn w = μn • w) :
    ‖μ - μn‖ ^ p * ‖P w‖ ≤
      (∑ j ∈ Finset.range p, ‖μ - μn‖ ^ (p - 1 - j) * ‖shiftedCLM T μ‖ ^ j) *
        ‖P ((T - Tn) w)‖ := by
  set A : E →L[ℂ] E := shiftedCLM T μ; set s : ℂ := μ - μn
  have hcomm_A : Commute P A := ((Commute.one_right P).smul_right μ).sub_right hcomm
  have hstep : (s • (1 : E →L[ℂ] E) - A) (P w) = P ((T - Tn) w) := by
    have hPA : A (P w) = P (A w) := DFunLike.congr_fun hcomm_A.eq.symm w
    rw [show (s • (1 : E →L[ℂ] E) - A) (P w) = s • P w - P (A w) by simp [hPA],
      ← map_smul, ← map_sub]
    congr 1; simp only [A, s, shiftedCLM_apply, sub_apply, hw, sub_smul]; abel
  have heval : (s ^ p) • P w = ∑ j ∈ Finset.range p,
      ((s • (1 : E →L[ℂ] E)) ^ (p - 1 - j) * (s • (1 : E →L[ℂ] E) - A) * A ^ j) (P w) := by
    simpa [sub_apply, smul_pow, one_pow, smul_apply, one_apply_eq_self,
      show (A ^ p) (P w) = 0 from hPrange ⟨w, rfl⟩, FunLike.coe_sum, Finset.sum_apply] using
      DFunLike.congr_fun (pow_sub_pow_eq_sum' (s • (1 : E →L[ℂ] E)) A p) (P w)
  have hcomm_diff : Commute (s • (1 : E →L[ℂ] E) - A) A :=
    ((Commute.one_left A).smul_left s).sub_left (Commute.refl A)
  rw [← norm_pow, ← norm_smul, heval, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [show ((s • (1 : E →L[ℂ] E)) ^ (p - 1 - j) * (s • (1 : E →L[ℂ] E) - A) * A ^ j) (P w) =
      (s ^ (p - 1 - j)) • ((A ^ j) (P ((T - Tn) w))) by
    rw [mul_assoc, (hcomm_diff.pow_right j).eq, ← mul_assoc, smul_pow, one_pow]
    simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, hstep],
    norm_smul, norm_pow, mul_assoc]
  gcongr; exact norm_pow_apply_le' A j _

private lemma rieszProjection_eq_of_isCompactOperator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T P : E →L[ℂ] E} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ T) {p : ℕ} (hp : HasAscent T μ p)
    (hP_idem : IsIdempotentElem P) (hP_range : P.range = generalizedEigenspace T μ p)
    (hP_ker : P.ker = LinearMap.range ((shiftedCLM T μ ^ p : E →L[ℂ] E) : E →ₗ[ℂ] E)) :
    P = (T.toLinearMap.toPMap ⊤).pointRieszProjection μ := by
  have hiso := isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero hT hμ0 hμ
  obtain ⟨Cyc, hCyc⟩ := hiso.exists_isSpectralCycle
  let P₀ := (T.toLinearMap.toPMap ⊤).pointRieszProjection μ
  have hP₀_eq := LinearPMap.pointRieszProjection_eq_rieszProjection hiso hCyc
  have hP₀_range : LinearMap.range P₀.toLinearMap = generalizedEigenspace T μ p := by
    dsimp only [P₀]; rw [hP₀_eq]
    exact range_rieszProjection_eq_generalizedEigenspace hT hμ0 hp (by ext z; simp [hμ]) hCyc
  have hP₀_comm : Commute P₀ T := by
    dsimp only [P₀]; rw [hP₀_eq]
    exact ContinuousLinearMap.ext fun x ↦
      LinearPMap.rieszProjection_apply_comm hCyc.isIn_resolventSet ⟨x, Submodule.mem_top⟩
  have hker_sub : P.ker ≤ P₀.ker := by
    intro z hz; rw [hP_ker] at hz; obtain ⟨y, rfl⟩ := hz
    rw [LinearMap.mem_ker, coe_coe]
    have hcomm_p : Commute P₀ (shiftedCLM T μ ^ p) :=
      (((Commute.one_right P₀).smul_right μ).sub_right hP₀_comm).pow_right p
    change P₀ ((shiftedCLM T μ ^ p) y) = 0
    rw [← mul_apply_eq_comp, hcomm_p.eq, mul_apply_eq_comp]
    have hy_mem : P₀ y ∈ iteratedKernel T μ p := by
      rw [← generalizedEigenspace_def, ← hP₀_range]; exact ⟨y, rfl⟩
    exact mem_iteratedKernel_iff.mp hy_mem
  ext x
  have h1 : P₀ (P x) = P x := by
    obtain ⟨u, hu⟩ := show P x ∈ LinearMap.range P₀.toLinearMap by
      rw [hP₀_range, ← hP_range]; exact ⟨x, rfl⟩
    rw [← hu]; exact DFunLike.congr_fun (LinearPMap.pointRieszProjection_mul_self hiso) u
  have h2 : P₀ (x - P x) = 0 := hker_sub (by
    rw [LinearMap.mem_ker, coe_coe, map_sub, ← mul_apply_eq_comp, hP_idem.eq, sub_self])
  calc P x = P₀ (P x) + P₀ (x - P x) := by rw [h1, h2, add_zero]
    _ = P₀ x := by rw [← map_add, add_sub_cancel]

private lemma pos_ascent_of_mem_spectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsCompactOperator T) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam : lam ∈ spectrum ℂ T) {p : ℕ} (hp : HasAscent T lam p) : 1 ≤ p := by
  have hiso := isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero hT hlam0 hlam
  obtain ⟨Cyc, hCyc⟩ := hiso.exists_isSpectralCycle
  have hP_range : LinearMap.range ((T.toLinearMap.toPMap ⊤).pointRieszProjection lam).toLinearMap =
      generalizedEigenspace T lam p := by
    rw [LinearPMap.pointRieszProjection_eq_rieszProjection hiso hCyc]
    exact range_rieszProjection_eq_generalizedEigenspace hT hlam0 hp (by ext z; simp [hlam]) hCyc
  refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hp0 ↦
    LinearPMap.pointRieszProjection_ne_zero hiso ?_)
  subst hp0; rw [generalizedEigenspace_def, iteratedKernel_zero] at hP_range
  ext x; simpa using (hP_range ▸ ⟨x, rfl⟩ : _ ∈ (⊥ : Submodule ℂ E))

private lemma eventually_circleCycle_rieszProjection_finrank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A : ℕ → E →L[ℂ] E} {A₀ P₀ : E →L[ℂ] E}
    (hA₀ : IsCompactOperator A₀) (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0))
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam : lam ∈ spectrum ℂ A₀) {p : ℕ}
    (hP₀_range : P₀.range = generalizedEigenspace A₀ lam p)
    (hP₀_eq : P₀ = (A₀.toLinearMap.toPMap ⊤).pointRieszProjection lam) {ρ : ℝ}
    (hC₀ : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle {lam} (circleCycle lam ρ)) :
    ∀ᶠ n in atTop,
      ((A n).toLinearMap.toPMap ⊤).IsSpectralCycle
          (spectrum ℂ (A n) ∩ {z : ℂ | z ∉ Cycle.trace (circleCycle lam ρ) ∧
            Cycle.windingNumber z (circleCycle lam ρ) = 1}) (circleCycle lam ρ) ∧
        ‖((A n).toLinearMap.toPMap ⊤).rieszProjection (circleCycle lam ρ) - P₀‖ ≤ 1 / 2 ∧
        FiniteDimensional ℂ (LinearMap.range
          (((A n).toLinearMap.toPMap ⊤).rieszProjection (circleCycle lam ρ)).toLinearMap) := by
  have hiso := isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero hA₀ hlam0 hlam
  have hP₀_cyc : P₀ = (A₀.toLinearMap.toPMap ⊤).rieszProjection (circleCycle lam ρ) := by
    rw [hP₀_eq, LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC₀]
  have hCyc_res : (circleCycle lam ρ).IsIn (resolventSet ℂ A₀) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_continuousResolventSet_toPMap_top_iff A₀ z).mp (Cycle.isIn_iff.mp hC₀.isIn_resolventSet hz)
  have hE₀_fin : FiniteDimensional ℂ (LinearMap.range P₀.toLinearMap) := by
    rw [show LinearMap.range P₀.toLinearMap = P₀.range from rfl, hP₀_range]
    exact finiteDimensional_iteratedKernel_of_isCompactOperator hA₀ hlam0 p
  have hA_lim : Tendsto A atTop (𝓝 A₀) := tendsto_iff_norm_sub_tendsto_zero.mpr hlim
  have hP_lim : Tendsto (fun n ↦ ((A n).toLinearMap.toPMap ⊤).rieszProjection (circleCycle lam ρ))
      atTop (𝓝 P₀) := by rw [hP₀_cyc]; exact tendsto_rieszProjection_of_tendsto hA_lim hCyc_res
  let B : ℝ := max 1 (‖P₀‖ + 1)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [eventually_isSpectralCycle_of_tendsto hA_lim hC₀,
    (tendsto_iff_norm_sub_tendsto_zero.mp hP_lim).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_iff_norm_sub_tendsto_zero.mp hP_lim).eventually (Iio_mem_nhds (inv_pos.mpr hB))]
    with n hCn hhalf hnorm_inv
  let Pn := ((A n).toLinearMap.toPMap ⊤).rieszProjection (circleCycle lam ρ)
  have hPn_idem := LinearPMap.rieszProjection_mul_self hCn
  have hPn_le : ‖Pn‖ ≤ ‖P₀‖ + 1 := by
    have h1 : ‖Pn - P₀‖ ≤ 1 / 2 := hhalf
    linarith [norm_sub_norm_le Pn P₀]
  have hmul_lt : ‖(P₀ - Pn) * Pn‖ < 1 := by
    calc ‖(P₀ - Pn) * Pn‖ ≤ ‖P₀ - Pn‖ * ‖Pn‖ := norm_mul_le _ _
      _ ≤ ‖Pn - P₀‖ * (‖P₀‖ + 1) := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hPn_le (norm_nonneg _)
      _ ≤ ‖Pn - P₀‖ * B := mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      _ < B⁻¹ * B := mul_lt_mul_of_pos_right hnorm_inv hB
      _ = 1 := inv_mul_cancel₀ hB.ne'
  let f : LinearMap.range Pn.toLinearMap →ₗ[ℂ] LinearMap.range P₀.toLinearMap :=
    { toFun := fun x ↦ ⟨P₀ x, ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (P₀.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (P₀.map_smul c x) }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hPx0 : P₀ (x : E) = 0 := congrArg Subtype.val hx
    obtain ⟨u, hu⟩ := x.property
    have hPnx : Pn (x : E) = (x : E) := hu ▸ DFunLike.congr_fun hPn_idem u
    have hx_eq : (x : E) = -(((P₀ - Pn) * Pn) (x : E)) := by
      simp only [mul_apply_eq_comp, sub_apply, hPx0, hPnx, zero_sub, neg_neg]
    have hle : ‖(x : E)‖ ≤ ‖(P₀ - Pn) * Pn‖ * ‖(x : E)‖ :=
      ((congrArg norm hx_eq).trans (norm_neg _)).trans_le (((P₀ - Pn) * Pn).le_opNorm (x : E))
    exact Subtype.ext (norm_eq_zero.mp (by
      by_contra hne; have := lt_of_le_of_ne (norm_nonneg (x : E)) (Ne.symm hne); nlinarith))
  exact ⟨hCn, hhalf, Module.Finite.of_injective f hf_inj⟩

/-- **Quantitative Banach-space eigenvalue convergence rate at nonzero `lam` of ascent `p`:**
if `A₀` is compact on a complex Banach space `E`, `‖A n - A₀‖ → 0` (without requiring `A n`
compact), and `lam ∈ σ(A₀) \ {0}` has Riesz ascent `p`, then there exist `C > 0` and a sequence
`lam_n n ∈ σ(A n)` with `lam_n n → lam` and eventually `‖lam - lam_n n‖ ≤ C * ‖A₀ - A n‖ ^ (1 / p)`.
-/
theorem exists_tendsto_mem_spectrum_norm_sub_le_of_hasAscent_of_tendsto_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA₀ : IsCompactOperator A₀)
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam : lam ∈ spectrum ℂ A₀) {p : ℕ} (hp : HasAscent A₀ lam p) :
    ∃ (C : ℝ) (lam_n : ℕ → ℂ), 0 < C ∧ (∀ n, lam_n n ∈ spectrum ℂ (A n)) ∧
      Tendsto lam_n atTop (𝓝 lam) ∧
      ∀ᶠ n in atTop, ‖lam - lam_n n‖ ≤ C * ‖A₀ - A n‖ ^ ((1 : ℝ) / (p : ℝ)) := by
  have hNontriv : Nontrivial E := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    simp [spectrum.of_subsingleton] at hlam
  have hp1 : 1 ≤ p := pos_ascent_of_mem_spectrum hA₀ hlam0 hlam hp
  have hiso := isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero hA₀ hlam0 hlam
  obtain ⟨r₀, hr₀, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hiso
  obtain ⟨P₀, γ, hP₀_idem, hP₀_comm, hP₀_range, hP₀_ker, hγ, _⟩ :=
    exists_rieszProjection_and_spectralGap_of_isCompactOperator hA₀ hlam0 hp
  have hP₀_eq :=
    rieszProjection_eq_of_isCompactOperator hA₀ hlam0 hlam hp hP₀_idem hP₀_range hP₀_ker
  let ρ := min (r₀ / 2) (min (‖lam‖ / 2) (γ / 4))
  have hρ0 : 0 < ρ :=
    lt_min (half_pos hr₀) (lt_min (half_pos (norm_pos_iff.mpr hlam0)) (by positivity))
  let Cyc : Cycle := circleCycle lam ρ
  have hC₀ : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle {lam} Cyc :=
    LinearPMap.isSpectralCycle_circleCycle hball hρ0 ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  choose lam_n hlam_mem hlam_min using
    fun n ↦ exists_closest_mem_spectrum (A n) (spectrum.nonempty (A n)) lam
  have hlam_tendsto : Tendsto lam_n atTop (𝓝 lam) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_exists_mem_spectrum_ball_of_isCompactOperator hA₀ hlim hlam hε)
    exact ⟨N, fun n hn ↦ let ⟨ν, hν, hνb⟩ := hN n hn;
      (hlam_min n ν hν).trans_lt (Metric.mem_ball.mp hνb)⟩
  let R₀ : ℝ := ∑ j ∈ Finset.range p, ρ ^ (p - 1 - j) * ‖shiftedCLM A₀ lam‖ ^ j
  have hR₀_nn : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  let C_pow : ℝ := 2 * R₀ * ‖P₀‖ + 1
  have hC_pow_pos : 0 < C_pow := by positivity
  let C : ℝ := C_pow ^ ((1 : ℝ) / (p : ℝ))
  refine ⟨C, lam_n, Real.rpow_pos_of_pos hC_pow_pos _, hlam_mem, hlam_tendsto, ?_⟩
  filter_upwards [hlam_tendsto.eventually (Metric.ball_mem_nhds lam hρ0),
    eventually_circleCycle_rieszProjection_finrank hA₀ hlim hlam0 hlam hP₀_range hP₀_eq hC₀]
    with n hball_n ⟨hCn, hhalf_n, hfin_Pn⟩
  let Pn := ((A n).toLinearMap.toPMap ⊤).rieszProjection Cyc
  have hlam_spec_range : lam_n n ∈ spectrum ℂ (LinearPMap.spectralPartOnRange hCn) := by
    rw [LinearPMap.spectrum_spectralPartOnRange hCn]
    have hdist : dist (lam_n n) lam < ρ := Metric.mem_ball.mp hball_n
    refine ⟨hlam_mem n, ?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hdist⟩
    rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere]; exact hdist.ne
  obtain ⟨w_sub, hw_eig, hw_ne⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly
      (LinearPMap.spectralPartOnRange hCn).toLinearMap (lam_n n)).mpr
        (Polynomial.isRoot_of_mem_roots
          ((mem_spectrum_iff_mem_roots_charpoly _ _).mp hlam_spec_range))).exists_hasEigenvector
  have hw_eq : A n (w_sub : E) = lam_n n • (w_sub : E) := by
    have h := congrArg Subtype.val (Module.End.mem_genEigenspace_one.mp hw_eig)
    simpa [LinearPMap.coe_spectralPartOnRange_apply] using h
  have hPnw : Pn (w_sub : E) = (w_sub : E) := by
    obtain ⟨u, hu⟩ := w_sub.property; rw [← hu]; exact LinearPMap.rieszProjection_apply_idem hCn u
  have hPw_low : (1 / 2 : ℝ) * ‖(w_sub : E)‖ ≤ ‖P₀ (w_sub : E)‖ := by
    have h1 : ‖(w_sub : E) - P₀ (w_sub : E)‖ ≤ (1 / 2) * ‖(w_sub : E)‖ := by
      rw [show (w_sub : E) - P₀ (w_sub : E) = (Pn - P₀) (w_sub : E) from (by rw [sub_apply, hPnw])]
      exact ((Pn - P₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hhalf_n (norm_nonneg _))
    have htri : ‖(w_sub : E)‖ ≤ ‖P₀ (w_sub : E)‖ + ‖(w_sub : E) - P₀ (w_sub : E)‖ :=
      (congrArg norm (by abel :
        (w_sub : E) = P₀ (w_sub : E) + ((w_sub : E) - P₀ (w_sub : E)))).trans_le (norm_add_le _ _)
    linarith
  have hPw_pos : 0 < ‖P₀ (w_sub : E)‖ := lt_of_lt_of_le
    (mul_pos (by positivity) (norm_pos_iff.mpr fun h ↦ hw_ne (Subtype.ext h))) hPw_low
  have hpow_le : ‖lam - lam_n n‖ ^ p ≤ C_pow * ‖A₀ - A n‖ := by
    have hdist_le : ‖lam - lam_n n‖ ≤ ρ := by
      simpa [dist_eq_norm, norm_sub_rev] using (Metric.mem_ball.mp hball_n).le
    have hmain := norm_sub_pow_mul_norm_proj_le' (p := p) hP₀_comm
      (le_of_eq (hP₀_range.trans (generalizedEigenspace_def A₀ lam p))) hw_eq
    have hsum_le : ∑ j ∈ Finset.range p, ‖lam - lam_n n‖ ^ (p - 1 - j) * ‖shiftedCLM A₀ lam‖ ^ j ≤
        R₀ := Finset.sum_le_sum fun j _ ↦ by gcongr
    have hPerr_le : ‖P₀ ((A₀ - A n) (w_sub : E))‖ ≤ 2 * ‖P₀‖ * ‖A₀ - A n‖ * ‖P₀ (w_sub : E)‖ :=
      calc ‖P₀ ((A₀ - A n) (w_sub : E))‖
          ≤ ‖P₀‖ * (‖A₀ - A n‖ * ‖(w_sub : E)‖) := (P₀.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((A₀ - A n).le_opNorm _) (norm_nonneg _))
        _ ≤ ‖P₀‖ * (‖A₀ - A n‖ * (2 * ‖P₀ (w_sub : E)‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) (norm_nonneg _)
        _ = 2 * ‖P₀‖ * ‖A₀ - A n‖ * ‖P₀ (w_sub : E)‖ := by ring
    have hcoeff : R₀ * (2 * ‖P₀‖) ≤ C_pow := by dsimp only [C_pow]; linarith
    refine le_of_mul_le_mul_right ?_ hPw_pos
    calc ‖lam - lam_n n‖ ^ p * ‖P₀ (w_sub : E)‖
        ≤ R₀ * (2 * ‖P₀‖ * ‖A₀ - A n‖ * ‖P₀ (w_sub : E)‖) :=
          hmain.trans (mul_le_mul hsum_le hPerr_le (norm_nonneg _) hR₀_nn)
      _ = (R₀ * (2 * ‖P₀‖)) * ‖A₀ - A n‖ * ‖P₀ (w_sub : E)‖ := by ring
      _ ≤ C_pow * ‖A₀ - A n‖ * ‖P₀ (w_sub : E)‖ := by gcongr
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ‖lam - lam_n n‖
      = (‖lam - lam_n n‖ ^ p : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_ne,
          Real.rpow_one]
    _ ≤ (C_pow * ‖A₀ - A n‖) ^ ((1 : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
    _ = C * ‖A₀ - A n‖ ^ ((1 : ℝ) / (p : ℝ)) := Real.mul_rpow hC_pow_pos.le (norm_nonneg _)

/-- **Hilbert-space cluster and arithmetic-mean convergence rate via Osborn's theorem:**
for a compact operator `A₀` on a complex Hilbert space `H`, `‖A n - A₀‖ → 0`, `lam ∈ σ(A₀) \ {0}`
of Riesz ascent `p` and algebraic multiplicity `m = algebraicMultiplicity A₀ lam p`, for every
`r > 0` there exists `C > 0` such that eventually `A n` has `m` eigenvalues `μn : Fin m → ℂ`
in `Metric.ball lam r` (with algebraic multiplicity) satisfying both
`‖lam - eigenvalueArithmeticMean μn‖ ≤ C * ‖A₀ - A n‖` and
`‖lam - μn i‖ ≤ C * ‖A₀ - A n‖ ^ (1 / p)`. -/
theorem exists_tendsto_eigenvalue_cluster_of_hasAscent_of_tendsto_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : ℕ → H →L[ℂ] H} {A₀ : H →L[ℂ] H} (hA₀ : IsCompactOperator A₀)
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam : lam ∈ spectrum ℂ A₀) {p : ℕ} (hp : HasAscent A₀ lam p) {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ᶠ n in atTop,
      ∃ μn : Fin (algebraicMultiplicity A₀ lam p) → ℂ,
        (∀ i, Module.End.HasEigenvalue (A n : H →ₗ[ℂ] H) (μn i) ∧ μn i ∈ Metric.ball lam r) ∧
        ‖lam - eigenvalueArithmeticMean μn‖ ≤ C * ‖A₀ - A n‖ ∧
        ∀ i, ‖lam - μn i‖ ≤ C * ‖A₀ - A n‖ ^ ((1 : ℝ) / (p : ℝ)) := by
  have hp1 : 1 ≤ p := pos_ascent_of_mem_spectrum hA₀ hlam0 hlam hp
  have hiso := isIsolatedSpectralPoint_of_isCompactOperator_of_ne_zero hA₀ hlam0 hlam
  obtain ⟨r₀, hr₀, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp hiso
  obtain ⟨P₀, γ, hP₀_idem, hP₀_comm, hP₀_range, hP₀_ker, hγ, hgap⟩ :=
    exists_rieszProjection_and_spectralGap_of_isCompactOperator hA₀ hlam0 hp
  have hP₀_eq :=
    rieszProjection_eq_of_isCompactOperator hA₀ hlam0 hlam hp hP₀_idem hP₀_range hP₀_ker
  let E_sub := generalizedEigenspace A₀ lam p
  let E_star := adjointGeneralizedEigenspace A₀ lam p
  have hE_fin : FiniteDimensional ℂ E_sub := by
    change FiniteDimensional ℂ (generalizedEigenspace A₀ lam p)
    rw [generalizedEigenspace_def]
    exact finiteDimensional_iteratedKernel_of_isCompactOperator hA₀ hlam0 p
  have hdim_ne : Module.finrank ℂ E_sub ≠ 0 := by
    intro h0
    have hbot : E_sub = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hP₀_z : P₀ = 0 := by
      ext x
      have hx : P₀ x ∈ E_sub := by dsimp only [E_sub]; rw [← hP₀_range]; exact ⟨x, rfl⟩
      simpa using (hbot ▸ hx : P₀ x ∈ (⊥ : Submodule ℂ H))
    exact LinearPMap.pointRieszProjection_ne_zero hiso (hP₀_eq ▸ hP₀_z)
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hosb⟩ := osborn_eigenvalue_cluster_bound_of_splits (E_star := E_star)
    hp1 hdim_ne hP₀_idem hP₀_comm hP₀_range
    (le_of_eq (range_adjoint_eq_adjointGeneralizedEigenspace hP₀_idem hP₀_ker)) le_rfl hγ hgap
    (by norm_num : (1 / 2 : ℝ) < 1)
  let C : ℝ := max (2 * C₀) ((2 * C₀) ^ ((1 : ℝ) / (p : ℝ)))
  let ρ := min (r₀ / 2) (‖lam‖ / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos hr₀) (half_pos (norm_pos_iff.mpr hlam0))
  let Cyc : Cycle := circleCycle lam ρ
  have hC₀_cyc : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle {lam} Cyc :=
    LinearPMap.isSpectralCycle_circleCycle hball hρ0 ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hnorm_small : ∀ᶠ n in atTop, ‖A₀ - A n‖ ≤ min δ₀ 1 := by
    filter_upwards [hlim.eventually (Iic_mem_nhds (lt_min hδ₀ zero_lt_one))] with n hn
    simpa [norm_sub_rev] using hn
  have hnorm_r : ∀ᶠ n in atTop, C * ‖A₀ - A n‖ ^ ((1 : ℝ) / (p : ℝ)) < r := by
    have hpow := (Real.continuous_rpow_const
      (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))).continuousAt.tendsto.comp
      (show Tendsto (fun n ↦ ‖A₀ - A n‖) atTop (𝓝 0) by simpa [norm_sub_rev] using hlim)
    rw [Real.zero_rpow (by positivity)] at hpow
    have hmul := (tendsto_const_nhds (x := C)).mul hpow
    rw [mul_zero] at hmul; exact hmul.eventually (Iio_mem_nhds hr)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  filter_upwards [eventually_circleCycle_rieszProjection_finrank hA₀ hlim hlam0 hlam hP₀_range
    hP₀_eq hC₀_cyc, hnorm_small, hnorm_r] with n ⟨hCn, hhalf_n, hfin_Pn⟩ hsmall_n hr_n
  let Pn := ((A n).toLinearMap.toPMap ⊤).rieszProjection Cyc
  have hcomm_n : Commute Pn (A n) := ContinuousLinearMap.ext fun v ↦
    LinearPMap.rieszProjection_apply_comm hCn.isIn_resolventSet ⟨v, Submodule.mem_top⟩
  obtain ⟨μn, heig, hmean, hind⟩ := hosb (A n) Pn (LinearPMap.rieszProjection_mul_self hCn)
    hcomm_n (by rwa [norm_sub_rev]) (hsmall_n.trans (min_le_left _ _)) (IsAlgClosed.splits _)
  have hosb_le : osbornApproximationError A₀ (A n) E_sub E_star ≤ 2 * ‖A₀ - A n‖ := by
    have h1 : dualPairingSup (A₀ - A n) E_sub E_star ≤ ‖A₀ - A n‖ := by
      rw [dualPairingSup_eq_sSup_closedBall]
      refine Real.sSup_le (fun _ ⟨x, _, y, _, hx1, hy1, hxy⟩ ↦ hxy ▸
        (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (((A₀ - A n).le_opNorm x).trans
          (mul_le_of_le_one_right (norm_nonneg _) hx1)) (norm_nonneg y)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hy1))) (norm_nonneg _)
    have h2 : ‖(A₀ - A n).comp E_sub.subtypeL‖ ≤ ‖A₀ - A n‖ :=
      (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) E_sub.norm_subtypeL_le)
    have h3 : ‖(adjoint A₀ - adjoint (A n)).comp E_star.subtypeL‖ ≤ ‖A₀ - A n‖ := by
      rw [← map_sub]
      refine (opNorm_comp_le _ _).trans ?_
      exact (mul_le_mul (LinearIsometryEquiv.norm_map _ _).le E_star.norm_subtypeL_le
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    have hnorm1 : ‖A₀ - A n‖ ≤ 1 := hsmall_n.trans (min_le_right _ _)
    rw [osbornApproximationError_def]
    calc _ ≤ ‖A₀ - A n‖ + ‖A₀ - A n‖ * ‖A₀ - A n‖ := by gcongr
      _ ≤ ‖A₀ - A n‖ + 1 * ‖A₀ - A n‖ := by gcongr
      _ = 2 * ‖A₀ - A n‖ := by ring
  have hind' : ∀ i, ‖lam - μn i‖ ≤ C * ‖A₀ - A n‖ ^ ((1 : ℝ) / (p : ℝ)) := fun i ↦ by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_rhs :
        C₀ * osbornApproximationError A₀ (A n) E_sub E_star ≤ (2 * C₀) * ‖A₀ - A n‖ :=
      (mul_le_mul_of_nonneg_left hosb_le hC₀.le).trans_eq (by ring)
    calc ‖lam - μn i‖
        = (‖lam - μn i‖ ^ p : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_ne,
            Real.rpow_one]
      _ ≤ ((2 * C₀) * ‖A₀ - A n‖) ^ ((1 : ℝ) / (p : ℝ)) :=
          Real.rpow_le_rpow (by positivity) ((hind i).trans hpow_rhs) (by positivity)
      _ = (2 * C₀) ^ ((1 : ℝ) / (p : ℝ)) * ‖A₀ - A n‖ ^ ((1 : ℝ) / (p : ℝ)) :=
          Real.mul_rpow (by positivity) (norm_nonneg _)
      _ ≤ C * ‖A₀ - A n‖ ^ ((1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨μn, fun i ↦ ⟨heig i, Metric.mem_ball.mpr ?_⟩, ?_, hind'⟩
  · rw [dist_comm, dist_eq_norm]; exact (hind' i).trans_lt hr_n
  · calc ‖lam - eigenvalueArithmeticMean μn‖
        ≤ C₀ * osbornApproximationError A₀ (A n) E_sub E_star := hmean
      _ ≤ (2 * C₀) * ‖A₀ - A n‖ := by
          simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hosb_le hC₀.le
      _ ≤ C * ‖A₀ - A n‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- **Linear convergence rate at simple spectral poles (`p = 1`):** specialization of
`exists_tendsto_mem_spectrum_norm_sub_le_of_hasAscent_of_tendsto_norm` to ascent `1`. -/
theorem exists_tendsto_mem_spectrum_norm_sub_le_of_hasAscent_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : ℕ → E →L[ℂ] E} {A₀ : E →L[ℂ] E} (hA₀ : IsCompactOperator A₀)
    (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam : lam ∈ spectrum ℂ A₀) (hp : HasAscent A₀ lam 1) :
    ∃ (C : ℝ) (lam_n : ℕ → ℂ), 0 < C ∧ (∀ n, lam_n n ∈ spectrum ℂ (A n)) ∧
      Tendsto lam_n atTop (𝓝 lam) ∧ ∀ᶠ n in atTop, ‖lam - lam_n n‖ ≤ C * ‖A₀ - A n‖ := by
  obtain ⟨C, lam_n, hC, hmem, hlim_lam, hrate⟩ :=
    exists_tendsto_mem_spectrum_norm_sub_le_of_hasAscent_of_tendsto_norm hA₀ hlim hlam0 hlam hp
  exact ⟨C, lam_n, hC, hmem, hlim_lam, by filter_upwards [hrate] with n hn; simpa using hn⟩

end EigenvalueRates

/-! ### 4. Hilbert-Space Projection Gap Rate and Sharp Self-Adjoint Weyl Bounds -/

section HilbertAndSelfAdjoint

/-- **Linear projection-gap convergence rate for Riesz spectral subspaces:** on a complex Hilbert
space `H`, if `‖A n - A₀‖ → 0` and `C` is a spectral cycle for `A₀`, then there exists `K > 0`
such that eventually the projection gap between the closures of the Riesz projection ranges is at
most `K * ‖A₀ - A n‖`. -/
theorem eventually_projectionGap_rieszProjection_le_of_tendsto_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : ℕ → H →L[ℂ] H}
    {A₀ : H →L[ℂ] H} (hlim : Tendsto (fun n ↦ ‖A n - A₀‖) atTop (𝓝 0)) {W : Set ℂ} {C : Cycle}
    (hC : (A₀.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    ∃ K > 0, ∀ᶠ n in atTop,
      ((LinearMap.range (((A n).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
        |>.topologicalClosure).projectionGap
        ((LinearMap.range ((A₀.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap)
          |>.topologicalClosure) ≤ K * ‖A₀ - A n‖ := by
  have hC_res : C.IsIn (resolventSet ℂ A₀) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_continuousResolventSet_toPMap_top_iff A₀ z).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  obtain ⟨K, hKpos, hev⟩ := eventually_norm_rieszProjection_sub_le_of_tendsto_norm hlim hC_res
  refine ⟨K, hKpos, ?_⟩
  let P₀ := (A₀.toLinearMap.toPMap ⊤).rieszProjection C
  have hP₀_cl : (LinearMap.range P₀.toLinearMap).topologicalClosure =
      LinearMap.range P₀.toLinearMap :=
    (LinearPMap.isClosed_range_rieszProjection hC).submodule_topologicalClosure_eq
  filter_upwards [hev, eventually_isSpectralCycle_of_tendsto
    (tendsto_iff_norm_sub_tendsto_zero.mpr hlim) hC] with n ⟨_, hbd⟩ hCn
  let Pn := ((A n).toLinearMap.toPMap ⊤).rieszProjection C
  have hPn_cl : (LinearMap.range Pn.toLinearMap).topologicalClosure =
      LinearMap.range Pn.toLinearMap :=
    (LinearPMap.isClosed_range_rieszProjection hCn).submodule_topologicalClosure_eq
  have : (LinearMap.range Pn.toLinearMap).HasOrthogonalProjection := by
    rw [← hPn_cl]; infer_instance
  have : (LinearMap.range P₀.toLinearMap).HasOrthogonalProjection := by
    rw [← hP₀_cl]; infer_instance
  rw [show (LinearMap.range Pn.toLinearMap).topologicalClosure.projectionGap
        (LinearMap.range P₀.toLinearMap).topologicalClosure =
      (LinearMap.range Pn.toLinearMap).projectionGap (LinearMap.range P₀.toLinearMap) by congr 1]
  exact (Submodule.projectionGap_range_le_norm_sub_of_isIdempotentElem
    (LinearPMap.rieszProjection_mul_self hCn) (LinearPMap.rieszProjection_mul_self hC)).trans
    (by rwa [norm_sub_rev])

end HilbertAndSelfAdjoint

end ContinuousLinearMap

namespace IsSelfAdjoint

section SelfAdjointWeyl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma spectrum_subset_approximatePointSpectrum {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    spectrum ℂ A ⊆ A.approximatePointSpectrum := fun z hz ↦ by
  refine ContinuousLinearMap.frontier_spectrum_subset_approximatePointSpectrum A
    ⟨subset_closure hz, ?_⟩
  rw [mem_interior_iff_mem_nhds]; intro hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem : z + ((ε / 2 : ℝ) : ℂ) * Complex.I ∈ spectrum ℂ A := hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε)
  have him := hA.im_eq_zero_of_mem_spectrum hmem
  have him_z := hA.im_eq_zero_of_mem_spectrum hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, him_z, zero_add] at him
  linarith [half_pos hε]

/-- **Self-adjoint resolvent lower bound:** if `T : H →L[ℂ] H` is self-adjoint and every
`λ ∈ σ(T)` satisfies `d ≤ ‖ν - λ‖` (`0 < d`), then `d * ‖v‖ ≤ ‖(ν • 1 - T) v‖` for all `v : H`. -/
theorem mul_norm_le_norm_sub_apply {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {ν : ℂ} {d : ℝ}
    (hd : 0 < d) (hsep : ∀ lam ∈ spectrum ℂ T, d ≤ ‖ν - lam‖) (v : H) :
    d * ‖v‖ ≤ ‖(ν • (1 : H →L[ℂ] H) - T) v‖ := by
  have hν_res : ν ∈ resolventSet ℂ T := spectrum.notMem_iff.mp fun hmem ↦ by
    linarith [hsep ν hmem, show ‖ν - ν‖ = 0 by simp]
  let B : H →L[ℂ] H := resolvent T ν
  let u : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) ν - T
  have huB : u * B = 1 := by
    change (algebraMap ℂ (H →L[ℂ] H) ν - T) * resolvent T ν = 1
    rw [spectrum.resolvent_eq hν_res]; exact hν_res.mul_val_inv
  have hBu : B * u = 1 := by
    change resolvent T ν * (algebraMap ℂ (H →L[ℂ] H) ν - T) = 1
    rw [spectrum.resolvent_eq hν_res]; exact hν_res.val_inv_mul
  have hcomm_u : Commute u (star u) := by
    have hstar_u : star u = algebraMap ℂ (H →L[ℂ] H) (star ν) - T := by
      simp only [u, star_sub, hT.star_eq, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    rw [hstar_u]
    have h1 : Commute T (algebraMap ℂ (H →L[ℂ] H) (star ν) - T) :=
      (Algebra.commute_algebraMap_right (star ν) T).sub_right (Commute.refl T)
    exact (Algebra.commute_algebraMap_left ν _).sub_left h1
  have hB_normal : IsStarNormal B := ⟨by
    have hL : (star B * B) * (u * star u) = 1 := by
      calc (star B * B) * (u * star u) = star B * (B * u) * star u := by simp only [mul_assoc]
        _ = 1 := by rw [hBu, mul_one, ← star_mul, huB, star_one]
    have hR : (u * star u) * (B * star B) = 1 := by
      calc (u * star u) * (B * star B) = (star u * u) * (B * star B) := by rw [hcomm_u.eq]
        _ = star u * (u * B) * star B := by simp only [mul_assoc]
        _ = 1 := by rw [huB, mul_one, ← star_mul, hBu, star_one]
    calc star B * B = (star B * B) * ((u * star u) * (B * star B)) := by rw [hR, mul_one]
      _ = ((star B * B) * (u * star u)) * (B * star B) := by simp only [mul_assoc]
      _ = B * star B := by rw [hL, one_mul]⟩
  have hB_sr_le : spectralRadius ℂ B ≤ ENNReal.ofReal d⁻¹ := by
    rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · simp [hz0]
    have hz_spec : ν - z⁻¹ ∈ spectrum ℂ T := fun hu_sub ↦ hz <| by
      have hfac : algebraMap ℂ (H →L[ℂ] H) z - B =
          (z • B) * (algebraMap ℂ (H →L[ℂ] H) (ν - z⁻¹) - T) := by
        calc algebraMap ℂ (H →L[ℂ] H) z - B
            = z • (B * u - B * algebraMap ℂ (H →L[ℂ] H) z⁻¹) := by
              simp only [Algebra.algebraMap_eq_smul_one, hBu, smul_sub, mul_smul_comm, mul_one,
                smul_smul, mul_inv_cancel₀ hz0, one_smul]
          _ = (z • B) * (algebraMap ℂ (H →L[ℂ] H) (ν - z⁻¹) - T) := by
              rw [smul_mul_assoc, ← mul_sub]; congr 1; simp only [u, map_sub]; abel_nf
      have hzB_unit : IsUnit (z • B) := ⟨⟨z • B, z⁻¹ • u, by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, hBu], by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul, huB]⟩, rfl⟩
      change IsUnit (algebraMap ℂ (H →L[ℂ] H) z - B)
      rw [hfac]; exact hzB_unit.mul hu_sub
    have hsep_z : d ≤ ‖z‖⁻¹ := by simpa [sub_sub_cancel, norm_inv] using hsep (ν - z⁻¹) hz_spec
    have hz_le : ‖z‖ ≤ d⁻¹ := (le_inv_comm₀ hd (norm_pos_iff.mpr hz0)).mp hsep_z
    exact (ENNReal.coe_le_coe.mpr (show ‖z‖₊ ≤ ⟨d⁻¹, by positivity⟩ from hz_le)).trans_eq
      (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hB_norm : ‖B‖ ≤ d⁻¹ := by
    have h := hB_normal.spectralRadius_eq_nnNorm.symm.trans_le hB_sr_le
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    simpa using h
  calc d * ‖v‖ = d * ‖B ((ν • (1 : H →L[ℂ] H) - T) v)‖ := by
        congr 2
        simpa [u, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp] using
          (DFunLike.congr_fun hBu v).symm
    _ ≤ d * (‖B‖ * ‖(ν • (1 : H →L[ℂ] H) - T) v‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm _) hd.le
    _ ≤ d * (d⁻¹ * ‖(ν • (1 : H →L[ℂ] H) - T) v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _)) hd.le
    _ = ‖(ν • (1 : H →L[ℂ] H) - T) v‖ := by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

/-- **Self-adjoint approximate-point spectral distance bound:** if `T : H →L[ℂ] H` is
self-adjoint and `ν` lies in the approximate-point spectrum of `S : H →L[ℂ] H`, then
`Metric.infDist ν (spectrum ℂ T) ≤ ‖S - T‖`. -/
theorem infDist_spectrum_le_norm_sub [Nontrivial H] {T S : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {ν : ℂ} (hν : ν ∈ S.approximatePointSpectrum) :
    Metric.infDist ν (spectrum ℂ T) ≤ ‖S - T‖ := by
  by_cases hmem : ν ∈ spectrum ℂ T
  · rw [Metric.infDist_zero_of_mem hmem]; exact norm_nonneg _
  have hd_pos : 0 < Metric.infDist ν (spectrum ℂ T) :=
    ((spectrum.isClosed ℂ T).notMem_iff_infDist_pos (spectrum.nonempty T)).mp hmem
  have hsep : ∀ lam ∈ spectrum ℂ T, Metric.infDist ν (spectrum ℂ T) ≤ ‖ν - lam‖ := fun lam hlam ↦
    (Metric.infDist_le_dist_of_mem hlam).trans_eq (dist_eq_norm ν lam)
  rw [ContinuousLinearMap.mem_approximatePointSpectrum_iff_forall_pos] at hν
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨x, hx1, hxres⟩ := hν ε hε
  have h1 := hT.mul_norm_le_norm_sub_apply hd_pos hsep x
  rw [hx1, mul_one] at h1
  have h2 : ‖(ν • (1 : H →L[ℂ] H) - T) x‖ ≤ ‖S x - ν • x‖ + ‖S - T‖ := by
    rw [show (ν • (1 : H →L[ℂ] H) - T) x = (S - T) x - (S x - ν • x) by
      simp only [sub_apply, smul_apply, one_apply_eq_self]; abel]
    calc ‖(S - T) x - (S x - ν • x)‖ ≤ ‖(S - T) x‖ + ‖S x - ν • x‖ := norm_sub_le _ _
      _ ≤ ‖S - T‖ * ‖x‖ + ‖S x - ν • x‖ := by gcongr; exact (S - T).le_opNorm x
      _ = ‖S x - ν • x‖ + ‖S - T‖ := by rw [hx1, mul_one, add_comm]
  linarith

/-- **Weyl Hausdorff bound for self-adjoint operators:** for any two self-adjoint operators
`S, T : H →L[ℂ] H` on a complex Hilbert space `H`, `hausdorffDist (σ(S)) (σ(T)) ≤ ‖S - T‖`. -/
theorem hausdorffDist_spectrum_le_norm_sub {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) :
    Metric.hausdorffDist (spectrum ℂ S) (spectrum ℂ T) ≤ ‖S - T‖ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · simp [spectrum.of_subsingleton]
  have hbound : ∀ (A B : H →L[ℂ] H), IsSelfAdjoint A → IsSelfAdjoint B →
      ∀ z ∈ spectrum ℂ A, ∃ w ∈ spectrum ℂ B, dist z w ≤ ‖A - B‖ := fun A B hA hB z hz ↦ by
    obtain ⟨w, hw, hw_min⟩ := (spectrum.isCompact ℂ B).exists_isMinOn (spectrum.nonempty B)
      ((continuous_const (y := z)).dist continuous_id).continuousOn
    have hinf_eq : Metric.infDist z (spectrum ℂ B) = dist z w :=
      le_antisymm (Metric.infDist_le_dist_of_mem hw)
        ((Metric.le_infDist (spectrum.nonempty B)).mpr fun u hu ↦ hw_min hu)
    exact ⟨w, hw, hinf_eq ▸
      hB.infDist_spectrum_le_norm_sub (hA.spectrum_subset_approximatePointSpectrum hz)⟩
  refine Metric.hausdorffDist_le_of_mem_dist (norm_nonneg _) (hbound S T hS hT) fun w hw ↦ ?_
  simpa only [norm_sub_rev] using hbound T S hT hS w hw

end SelfAdjointWeyl

end IsSelfAdjoint

namespace ContinuousLinearMap

section SelfAdjointCompact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Sharp constant-`1` eigenvalue bound for self-adjoint perturbations of compact self-adjoint
operators:** if `T` is self-adjoint with `Metric.ball μ r ∩ σ(T) = {μ}` (`r > 0`),
then for every self-adjoint operator `S` and every `ν ∈ σ(S) ∩ Metric.ball μ (r / 2)`,
`‖μ - ν‖ ≤ ‖S - T‖`. -/
theorem exists_pos_selfAdjoint_eigenvalue_sub_le_norm_sub {T S : H →L[ℂ] H}
    (hT_sa : IsSelfAdjoint T) (hS_sa : IsSelfAdjoint S) {μ : ℂ} {r : ℝ} (_hr : 0 < r)
    (hiso : Metric.ball μ r ∩ spectrum ℂ T = {μ}) {ν : ℂ} (hνS : ν ∈ spectrum ℂ S)
    (hν_ball : ν ∈ Metric.ball μ (r / 2)) :
    ‖μ - ν‖ ≤ ‖S - T‖ := by
  have hNontriv : Nontrivial H := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    simp [spectrum.of_subsingleton] at hνS
  have hμT : μ ∈ spectrum ℂ T := ((Set.ext_iff.mp hiso μ).mpr rfl).2
  have hinf :=
    hT_sa.infDist_spectrum_le_norm_sub (hS_sa.spectrum_subset_approximatePointSpectrum hνS)
  obtain ⟨w, hwT, hw_min⟩ := (spectrum.isCompact ℂ T).exists_isMinOn (spectrum.nonempty T)
    ((continuous_const (y := ν)).dist continuous_id).continuousOn
  have hw_eq : w = μ := by
    by_contra hne
    have hw_out : r ≤ dist w μ := by
      by_contra hlt; push Not at hlt
      exact hne (Set.mem_singleton_iff.mp
        ((Set.ext_iff.mp hiso w).mp ⟨Metric.mem_ball.mpr hlt, hwT⟩))
    have hdist_νμ : dist ν μ < r / 2 := Metric.mem_ball.mp hν_ball
    have hdist_νw : dist ν μ < dist ν w := by
      have htri := dist_triangle w ν μ; rw [dist_comm w ν] at htri; linarith
    exact absurd (hw_min hμT) hdist_νw.not_ge
  have hinf_eq : Metric.infDist ν (spectrum ℂ T) = dist ν μ :=
    le_antisymm (Metric.infDist_le_dist_of_mem hμT)
      (hw_eq ▸ (Metric.le_infDist (spectrum.nonempty T)).mpr fun u hu ↦ hw_min hu)
  rwa [hinf_eq, dist_comm, dist_eq_norm] at hinf

end SelfAdjointCompact

/-! ### 5. Concrete Jordan-Sharpness and `ℓ²(ℕ, ℂ)` Witnesses -/

section Witnesses

/-- Perturbed `2 × 2` Jordan block `(x₀, x₁) ↦ (μ x₀ + x₁, ε x₀ + μ x₁)` on
`EuclideanSpace ℂ (Fin 2)`. -/
def jordanPerturbFin2 (μ ε : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  μ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
    (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℂ) 1).smulRight (EuclideanSpace.single 0 1) +
    (ε • PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℂ) 0).smulRight (EuclideanSpace.single 1 1)

/-- Unfolding lemma for `ContinuousLinearMap.jordanPerturbFin2`. -/
theorem jordanPerturbFin2_def (μ ε : ℂ) : jordanPerturbFin2 μ ε =
    μ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℂ) 1).smulRight (EuclideanSpace.single 0 1) +
      (ε • PiLp.proj (p := 2) (fun _ : Fin 2 ↦ ℂ) 0).smulRight (EuclideanSpace.single 1 1) := rfl

/-- Coordinate action of `ContinuousLinearMap.jordanPerturbFin2`. -/
@[simp]
theorem jordanPerturbFin2_apply (μ ε : ℂ) (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    jordanPerturbFin2 μ ε x i = if i = 0 then μ * x 0 + x 1 else ε * x 0 + μ * x 1 := by
  fin_cases i <;> simp [jordanPerturbFin2, EuclideanSpace.single]; ring

/-- **Sharpness witness at ascent `p = 2` on `EuclideanSpace ℂ (Fin 2)`:** for `μ ≠ 0`,
`T₀ = jordanPerturbFin2 μ 0` has exact ascent `2` at `μ`,
`T n = jordanPerturbFin2 μ ((n + 1)⁻¹ ^ 2)` satisfies `‖T n - T₀‖ = (n + 1)⁻¹ ^ 2 → 0`, and
`μ ± (n + 1)⁻¹ ∈ σ(T n)` achieve exact rate `‖T n - T₀‖ ^ (1 / 2)` with arithmetic mean `μ`. -/
theorem jordanPerturbFin2_sharpness_witness {μ : ℂ} (_ : μ ≠ 0) :
    let T₀ := jordanPerturbFin2 μ 0
    let T : ℕ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      fun n ↦ jordanPerturbFin2 μ (((n : ℂ) + 1)⁻¹ ^ 2)
    IsCompactOperator T₀ ∧ HasAscent T₀ μ 2 ∧ ¬ HasAscent T₀ μ 1 ∧
      Tendsto (fun n ↦ ‖T n - T₀‖) atTop (𝓝 0) ∧
      (∀ n, ‖T n - T₀‖ = ((n : ℝ) + 1)⁻¹ ^ 2) ∧
      (∀ n, μ + ((n : ℂ) + 1)⁻¹ ∈ spectrum ℂ (T n) ∧
        μ - ((n : ℂ) + 1)⁻¹ ∈ spectrum ℂ (T n) ∧
        ‖μ - (μ + ((n : ℂ) + 1)⁻¹)‖ = ‖T n - T₀‖ ^ ((1 : ℝ) / 2) ∧
        eigenvalueArithmeticMean ![μ + ((n : ℂ) + 1)⁻¹, μ - ((n : ℂ) + 1)⁻¹] = μ) := by
  intro T₀ T
  have hT₀_comp : IsCompactOperator T₀ :=
    (isCompactOperator_id (E := EuclideanSpace ℂ (Fin 2))).clm_comp _
  have hsq : shiftedCLM T₀ μ ^ 2 = 0 := by
    ext x i; rw [pow_two, mul_apply_eq_comp]; fin_cases i <;> simp [T₀]
  have hasc2 : HasAscent T₀ μ 2 := by
    have hker2 : iteratedKernel T₀ μ 2 = ⊤ := by ext x; simp [mem_iteratedKernel_iff, hsq]
    have hker3 : iteratedKernel T₀ μ 3 = ⊤ :=
      eq_top_iff.mpr (hker2 ▸ iteratedKernel_mono T₀ μ (by omega : 2 ≤ 3))
    refine ⟨by rw [hker2, hker3], fun k hk ↦ ?_⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [iteratedKernel_zero, bot_lt_iff_ne_bot]; intro hbot
      have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ iteratedKernel T₀ μ 1 := by
        rw [mem_iteratedKernel_iff, pow_one]
        ext i; fin_cases i <;> simp [T₀, EuclideanSpace.single]
      rw [hbot, Submodule.mem_bot] at hmem
      simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hmem
    · rw [hker2, lt_top_iff_ne_top]; intro htop
      have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ iteratedKernel T₀ μ 1 :=
        htop.symm ▸ trivial
      rw [mem_iteratedKernel_iff, pow_one] at hmem
      simpa [T₀, EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hmem
  have hnot1 : ¬ HasAscent T₀ μ 1 := fun h ↦ by have := hasc2.unique h; omega
  have hcnorm : ∀ m : ℕ, ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := fun m ↦ by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  have hnorm_eq : ∀ n : ℕ, ‖T n - T₀‖ = ((n : ℝ) + 1)⁻¹ ^ 2 := fun n ↦ by
    have hsub : ∀ x : EuclideanSpace ℂ (Fin 2),
        (T n - T₀) x = (((n : ℂ) + 1)⁻¹ ^ 2 * x 0) • EuclideanSpace.single 1 1 := fun x ↦ by
      ext i; fin_cases i <;> simp [T, T₀, EuclideanSpace.single]
    have hsingle : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℂ) :
        EuclideanSpace ℂ (Fin 2))‖ = 1 := by simp
    have hsingle0 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℂ) :
        EuclideanSpace ℂ (Fin 2))‖ = 1 := by simp
    refine le_antisymm (opNorm_le_bound _ (by positivity) fun x ↦ ?_) ?_
    · rw [hsub, norm_smul, hsingle, mul_one, norm_mul, norm_pow, norm_inv, hcnorm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (by positivity)
    · have he := (T n - T₀).le_opNorm (EuclideanSpace.single 0 1)
      rw [hsub, hsingle0, mul_one, norm_smul, hsingle, mul_one,
        show (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) 0 = 1 by
          simp [EuclideanSpace.single], mul_one, norm_pow, norm_inv, hcnorm] at he
      exact he
  have hlim : Tendsto (fun n ↦ ‖T n - T₀‖) atTop (𝓝 0) := by
    simp only [hnorm_eq]
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).pow 2
    simpa using h0
  refine ⟨hT₀_comp, hasc2, hnot1, hlim, hnorm_eq, fun n ↦ ?_⟩
  let c : ℂ := ((n : ℂ) + 1)⁻¹
  let v : ℂ → EuclideanSpace ℂ (Fin 2) := fun s ↦
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) + (s * c) • EuclideanSpace.single 1 1
  have heig_pm : ∀ s : ℂ, s ^ 2 = 1 → T n (v s) = (μ + s * c) • v s := fun s hs ↦ by
    have hv0 : v s 0 = 1 := by simp [v, EuclideanSpace.single]
    have hv1 : v s 1 = s * c := by simp [v, EuclideanSpace.single]
    ext i; fin_cases i
    · change T n (v s) 0 = ((μ + s * c) • v s) 0; simp [T, hv0, hv1]
    · change T n (v s) 1 = ((μ + s * c) • v s) 1
      rw [show T n = jordanPerturbFin2 μ (((n : ℂ) + 1)⁻¹ ^ 2) from rfl, jordanPerturbFin2_apply]
      simp only [one_ne_zero, ↓reduceIte, hv0, hv1, PiLp.smul_apply, smul_eq_mul, mul_one]
      dsimp only [c]
      calc ((n : ℂ) + 1)⁻¹ ^ 2 + μ * (s * ((n : ℂ) + 1)⁻¹)
          = (s ^ 2) * ((n : ℂ) + 1)⁻¹ ^ 2 + μ * (s * ((n : ℂ) + 1)⁻¹) := by rw [hs, one_mul]
        _ = (μ + s * ((n : ℂ) + 1)⁻¹) * (s * ((n : ℂ) + 1)⁻¹) := by ring
  have hv_ne : ∀ s : ℂ, v s ≠ 0 := fun s h0 ↦ by
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h0
    simp [v, EuclideanSpace.single] at h
  have hspec_pm : ∀ s : ℂ, s ^ 2 = 1 → μ + s * c ∈ spectrum ℂ (T n) := fun s hs ↦ by
    simpa [ContinuousLinearMap.spectrum_eq] using (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (heig_pm s hs), hv_ne s⟩).mem_spectrum
  have hrate_eq : ‖μ - (μ + c)‖ = ‖T n - T₀‖ ^ ((1 : ℝ) / 2) := by
    have hc_norm : ‖c‖ = ((n : ℝ) + 1)⁻¹ := by dsimp only [c]; rw [norm_inv, hcnorm]
    rw [sub_add_cancel_left, norm_neg, hnorm_eq, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity), hc_norm]
  have hmean_eq : eigenvalueArithmeticMean ![μ + c, μ - c] = μ := by
    rw [eigenvalueArithmeticMean_def, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  exact ⟨by simpa using hspec_pm 1 (by norm_num),
    by simpa [sub_eq_add_neg] using hspec_pm (-1) (by norm_num), hrate_eq, hmean_eq⟩

/-- Decaying geometric sequence `(2⁻ⁿ)` in `lp (fun _ : ℕ ↦ ℂ) ⊤` used by
`compactDiagWitnessOp`. -/
def compactDiagWitnessSeq : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  lp.ofAntitone ℂ (c := fun n ↦ ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩) fun _ _ hmn ↦
    NNReal.coe_le_coe.mp (pow_le_pow_of_le_one (by positivity) (by norm_num) hmn)

/-- Compact diagonal operator `(xₖ) ↦ (2⁻ᵏ xₖ)` on `ℓ²(ℕ, ℂ)`. -/
def compactDiagWitnessOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) compactDiagWitnessSeq

/-- Unfolding lemma for `ContinuousLinearMap.compactDiagWitnessOp`. -/
theorem compactDiagWitnessOp_def :
    compactDiagWitnessOp = lp.diagonalCLM (p := 2) compactDiagWitnessSeq := rfl

/-- **Infinite-dimensional `ℓ²(ℕ, ℂ)` witness:** `compactDiagWitnessOp` is compact, its
finite-rank coordinate truncations converge to it in operator norm at rate `2⁻ⁿ`, and non-compact
perturbations `compactDiagWitnessOp + (n + 1)⁻¹ • 1` converge in operator norm, preserving Hausdorff
spectral continuity and Gelfand spectral radius continuity (while `anseloneNegSeq` shows strong
convergence without norm convergence fails Hausdorff spectral continuity). -/
theorem compactDiagWitnessOp_witness :
    let D₀ := compactDiagWitnessOp
    let D_trunc : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      fun n ↦ lp.diagonalTruncation (p := 2) compactDiagWitnessSeq (Finset.range n)
    let S_noncomp : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      fun n ↦ D₀ + ((n : ℂ) + 1)⁻¹ • 1
    IsCompactOperator D₀ ∧
      (∀ n, ‖D₀ - D_trunc n‖ ≤ (2 : ℝ)⁻¹ ^ n) ∧
      (∀ n, ¬ IsCompactOperator (S_noncomp n)) ∧
      Tendsto (fun n ↦ Metric.hausdorffDist (spectrum ℂ (S_noncomp n)) (spectrum ℂ D₀))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ gelfandRadius (S_noncomp n)) atTop (𝓝 (gelfandRadius D₀)) ∧
      (∀ n, Metric.hausdorffDist (spectrum ℂ (anseloneNegSeq n))
        (spectrum ℂ (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) = 1) := by
  intro D₀ D_trunc S_noncomp
  have hseq : ∀ k, ‖compactDiagWitnessSeq k‖ = (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    dsimp only [compactDiagWitnessSeq]
    exact (lp.norm_ofAntitone_apply ℂ _ k).trans rfl
  have hdecay : Tendsto (fun n ↦ ‖compactDiagWitnessSeq n‖) atTop (𝓝 0) := by
    simp_rw [hseq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hD₀_comp : IsCompactOperator D₀ :=
    lp.isCompactOperator_diagonalCLM compactDiagWitnessSeq (Nat.cofinite_eq_atTop ▸ hdecay)
  have htrunc_le : ∀ n, ‖D₀ - D_trunc n‖ ≤ (2 : ℝ)⁻¹ ^ n := fun n ↦ by
    have h := lp.nnnorm_diagonalCLM_sub_diagonalTruncation_range_le (p := 2) compactDiagWitnessSeq
      (fun _ _ hmn ↦ by
        simp only [hseq]
        exact _root_.pow_le_pow_of_le_one (by positivity) (by norm_num) hmn) n
    simpa [D₀, D_trunc, compactDiagWitnessOp_def, hseq] using NNReal.coe_le_coe.mpr h
  have hnot_fin : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦ by
    let m := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) + 1
    let f : Fin m → lp (fun _ : ℕ ↦ ℂ) 2 := fun i ↦ lp.single 2 (i : ℕ) (1 : ℂ)
    have horth : Orthonormal ℂ f := orthonormal_iff_ite.mpr fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [f]
      · dsimp only [f]; rw [lp.inner_single_left]
        simp [lp.single_apply, hij, (Fin.val_injective.ne hij).symm]
    have hcard := horth.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_fin, m] at hcard; omega
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
      simpa using congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h⟩⟩
  have h1norm : ‖(1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 :=
    le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ by simp) (by simp)
  have hcnorm : ∀ n : ℕ, ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := fun n ↦ by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  have hS_not_comp : ∀ n, ¬ IsCompactOperator (S_noncomp n) := fun n hcomp ↦ by
    have hsub : IsCompactOperator
        (((n : ℂ) + 1)⁻¹ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :=
      (show ((n : ℂ) + 1)⁻¹ • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
        S_noncomp n - D₀ by simp [S_noncomp]) ▸ hcomp.sub hD₀_comp
    have hc_ne : (n : ℂ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcomp_id : IsCompactOperator (id : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2) := by
      rw [show (id : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2) =
          ↑((n : ℂ) + 1) • (((n : ℂ) + 1)⁻¹ •
            (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) from ?_]
      · exact hsub.smul ((n : ℂ) + 1)
      · ext x; simp [smul_smul, mul_inv_cancel₀ hc_ne]
    exact hnot_fin (FiniteDimensional.of_isCompactOperator_id hcomp_id)
  have hS_lim : Tendsto (fun n ↦ ‖S_noncomp n - D₀‖) atTop (𝓝 0) := by
    have hnorm : ∀ n, ‖S_noncomp n - D₀‖ = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      rw [show S_noncomp n - D₀ = ((n : ℂ) + 1)⁻¹ • 1 from (by simp [S_noncomp]), norm_smul,
        h1norm, mul_one, norm_inv, hcnorm]
    simp only [hnorm]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hhd_neg : ∀ n, Metric.hausdorffDist (spectrum ℂ (anseloneNegSeq n))
      (spectrum ℂ (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) = 1 := fun n ↦ by
    have hrad := anselone_negative_l2_witness.2.2.2.1 n
    obtain ⟨ν, hν_spec, hν_norm⟩ :=
      @exists_norm_eq_gelfandRadius_mem_spectrum _ _ _ _ hnt (anseloneNegSeq n)
    rw [hrad] at hν_norm
    have hspec0 : spectrum ℂ (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = {0} := by
      ext z; simp only [mem_singleton_iff, spectrum.mem_iff, sub_zero]; constructor
      · intro hz; by_contra hz0; exact hz ((isUnit_iff_ne_zero.mpr hz0).map (algebraMap ℂ _))
      · rintro rfl h0
        have hz : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2,
            (algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) 0) y = 0 :=
          fun y ↦ by simp
        have hzero := DFunLike.congr_fun h0.mul_val_inv (lp.single 2 0 (1 : ℂ))
        rw [mul_apply_eq_comp, hz] at hzero
        simpa using congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) hzero
    rw [hspec0]
    refine le_antisymm (Metric.hausdorffDist_le_of_mem_dist zero_le_one
        (fun z hz ↦ ⟨0, mem_singleton 0, by
          simpa [dist_zero_right, hrad] using norm_le_gelfandRadius_of_mem_spectrum hz⟩)
        (fun z hz ↦ ⟨ν, hν_spec, by rw [mem_singleton_iff.mp hz, dist_zero_left, hν_norm]⟩)) ?_
    have hfin_ed : Metric.hausdorffEDist (spectrum ℂ (anseloneNegSeq n)) ({0} : Set ℂ) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨ν, hν_spec⟩ (by simp)
        (spectrum.isCompact ℂ _).isBounded (Metric.isBounded_iff_subset_closedBall 0 |>.mpr
          ⟨1, fun z hz ↦ by simp [mem_singleton_iff.mp hz]⟩)
    exact (by simpa [Metric.infDist_singleton, dist_zero_right] using hν_norm :
      Metric.infDist ν ({0} : Set ℂ) = 1) ▸ Metric.infDist_le_hausdorffDist_of_mem hν_spec hfin_ed
  exact ⟨hD₀_comp, htrunc_le, hS_not_comp,
    tendsto_hausdorffDist_spectrum_of_isCompactOperator hD₀_comp hS_lim,
    tendsto_gelfandRadius_of_isCompactOperator_of_tendsto_norm hD₀_comp hS_lim, hhd_neg⟩

end Witnesses
end ContinuousLinearMap
end
