module

public import PaperLib.Analysis.EllipticPDE.BoundaryInterp
public import PaperLib.Analysis.EllipticPDE.BoundaryLocal

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Bootstrap
import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Regularity
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Global Boundary Calderón–Zygmund `W^{2,p}` A Priori Estimate

This module assembles the local boundary Hessian estimate from
`PaperLib.Analysis.EllipticPDE.BoundaryLocal` and odd-reflection gradient interpolation from
`PaperLib.Analysis.EllipticPDE.BoundaryInterp` together with the interior Calderón–Zygmund
estimate and Haar-measure scaling to establish the global boundary `W^{2,p}` a priori estimate on
bounded `C^{1,1}` domains for any additive Haar measure `μ`:

* `TauCeti.PDE.exists_global_grad_interp_of_hasZeroDirichletTrace`: global `W^{2,p}` gradient
  interpolation `‖∇u‖ ≤ ε ‖D²u‖ + C_ε ‖u‖` for zero-trace `u ∈ W^{2,p}(Ω)`.
* `TauCeti.PDE.calderonZygmund_global_w2p_volume_estimate`: global `W^{2,p}` a priori estimate
  for Lebesgue measure `volume`.
* `TauCeti.PDE.calderonZygmund_global_w2p_estimate_aux`: full global `W^{2,p}` a priori estimate
  for any additive Haar measure `μ`, matching the exact signature of
  `TauCeti.PDE.calderonZygmund_global_w2p_estimate`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Gradient ContDiff

namespace TauCeti.PDE

/-! ### Private `Lᵖ` finite-cover and Haar-measure transfer helpers -/

section Helpers

/-- Subadditivity of `lpNorm` over an interior set `S` plus a finite family `T x` (`x ∈ t`)
covering `Ω`. -/
private lemma lpNorm_le_add_sum_of_subset_union_biUnion {E G ι : Type*}
    [MeasurableSpace E] [NormedAddCommGroup G]
    {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω S : Set E}
    {t : Finset ι} {T : ι → Set E}
    (hcover : Ω ⊆ S ∪ ⋃ x ∈ t, T x) (hS : S ⊆ Ω) (hT : ∀ x ∈ t, T x ⊆ Ω)
    {g : E → G} (hg : MemLp g p (μ.restrict Ω)) :
    lpNorm g p (μ.restrict Ω) ≤
      lpNorm g p (μ.restrict S) + ∑ x ∈ t, lpNorm g p (μ.restrict (T x)) := by
  have hp1 : 1 ≤ p := Fact.out
  have hS_fin : eLpNorm g p (μ.restrict S) ≠ ⊤ :=
    (hg.mono_measure (Measure.restrict_mono hS le_rfl)).eLpNorm_ne_top
  have hT_fin : ∀ x ∈ t, eLpNorm g p (μ.restrict (T x)) ≠ ⊤ := fun x hx ↦
    (hg.mono_measure (Measure.restrict_mono (hT x hx) le_rfl)).eLpNorm_ne_top
  have hsum_fin : ∑ x ∈ t, eLpNorm g p (μ.restrict (T x)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 hT_fin
  have hle : eLpNorm g p (μ.restrict Ω) ≤
      eLpNorm g p (μ.restrict S) + ∑ x ∈ t, eLpNorm g p (μ.restrict (T x)) := by
    calc eLpNorm g p (μ.restrict Ω)
        ≤ eLpNorm g p (μ.restrict (S ∪ ⋃ x ∈ t, T x)) :=
          eLpNorm_mono_measure g (Measure.restrict_mono hcover le_rfl)
      _ ≤ eLpNorm g p (μ.restrict S + μ.restrict (⋃ x ∈ t, T x)) :=
          eLpNorm_mono_measure g (Measure.restrict_union_le _ _)
      _ ≤ eLpNorm g p (μ.restrict S) + eLpNorm g p (μ.restrict (⋃ x ∈ t, T x)) :=
          eLpNorm_add_measure_le g hp1
      _ ≤ eLpNorm g p (μ.restrict S) + ∑ x ∈ t, eLpNorm g p (μ.restrict (T x)) :=
          add_le_add le_rfl (eLpNorm_restrict_biUnion_finset_le g hp1 t T)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  simp_rw [← toReal_eLpNorm]
  rw [← ENNReal.toReal_sum hT_fin, ← ENNReal.toReal_add hS_fin hsum_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS_fin, hsum_fin⟩) hle

/-- Weak Fréchet derivatives are invariant under changing between two additive Haar measures. -/
private lemma hasWeakFDerivOn_of_isAddHaarMeasure {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure E} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {Ω : Opens E} {u : E → F} {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) : HasWeakFDerivOn ν Ω u U := by
  rw [hasWeakFDerivOn_iff] at h ⊢
  intro v
  have hv := h v
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨hv.completeSpace, hv.locallyIntegrableOn.of_isAddHaarMeasure ν,
    hv.locallyIntegrableOn_deriv.of_isAddHaarMeasure ν, fun φ ↦ ?_⟩
  have hibp := hv.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hpos : (0 : ℝ) < (Measure.addHaarScalarFactor μ ν : ℝ) :=
    NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν)
  rw [Measure.isAddLeftInvariant_eq_smul μ ν, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, ← smul_neg] at hibp
  exact smul_right_injective F hpos.ne' hibp

/-- Transfer an `Lᵖ(Ω, μ)` function to `Lᵖ(Ω, volume)` for any additive Haar measure `μ`,
preserving representatives a.e. and scaling the norm by `s > 0`. -/
private lemma toVolLp_mem {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞}
    (g : Lp G p (mu.restrict Omega)) :
    MemLp (g : E → G) p ((volume : Measure E).restrict Omega) := by
  rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure E) mu, Measure.restrict_smul]
  exact (Lp.memLp g).smul_measure_nnreal

/-- Exact norm scaling between `Lᵖ(Ω, μ)` and `Lᵖ(Ω, volume)` for an additive Haar
measure `μ`. -/
private lemma norm_eq_haarScale_mul_toVolLp {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞}
    (g : Lp G p (mu.restrict Omega)) :
    ‖g‖ = (((Measure.addHaarScalarFactor mu (volume : Measure E) : ℝ≥0∞) ^
      (1 / p).toReal).toReal) * ‖(toVolLp_mem g).toLp g‖ := by
  let α : ℝ≥0 := Measure.addHaarScalarFactor mu (volume : Measure E)
  have hα0 : (α : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu volume).ne'
  rw [Lp.norm_def, Lp.norm_toLp]
  have hmu :
      mu.restrict (Omega : Set E) = (α : ℝ≥0∞) • (volume.restrict (Omega : Set E)) := by
    rw [Measure.isAddLeftInvariant_eq_smul mu (volume : Measure E), Measure.restrict_smul,
      ENNReal.smul_def]
  have h1 : eLpNorm (g : E → G) p (mu.restrict (Omega : Set E)) =
      eLpNorm (g : E → G) p ((α : ℝ≥0∞) • (volume.restrict (Omega : Set E))) :=
    congrArg (fun ν ↦ eLpNorm (g : E → G) p ν) hmu
  rw [h1, eLpNorm_smul_measure_of_ne_zero hα0, smul_eq_mul, ENNReal.toReal_mul]

/-- Almost-everywhere equality under `mu.restrict Ω` is equivalent to almost-everywhere equality
under `volume.restrict Ω` for any additive Haar measure `mu`. -/
private lemma ae_restrict_volume_iff_ae_restrict_haar {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {P : E → Prop} :
    (∀ᵐ x ∂(volume.restrict (Omega : Set E)), P x) ↔
      (∀ᵐ x ∂(mu.restrict (Omega : Set E)), P x) := by
  let α : ℝ≥0 := Measure.addHaarScalarFactor mu (volume : Measure E)
  have hα0 : α ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu volume).ne'
  have hmu : mu.restrict (Omega : Set E) = α • (volume.restrict (Omega : Set E)) := by
    rw [Measure.isAddLeftInvariant_eq_smul mu (volume : Measure E), Measure.restrict_smul]
  rw [hmu, Measure.ae_smul_measure_iff hα0]

end Helpers

/-! ### Global gradient interpolation for `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` -/

section GlobalGradInterp

/-- **Global `W^{2,p}` gradient interpolation on bounded `C^{1,1}` domains with zero trace.**
For every bounded `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), `1 ≤ p < ∞`, and `ε > 0`, there
exists `C_ε ≥ 0` such that every `u ∈ W^{2,p}(Ω)` with `Wkp.firstOrder 1 u ∈ W^{1,p}_0(Ω)`
satisfies `‖∇u‖ ≤ ε ‖D²u‖ + C_ε ‖u‖`. -/
theorem exists_global_grad_interp_of_hasZeroDirichletTrace
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 ≤ C_ε ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
          ε * ‖Wkp.iteratedGradient 1 u‖ + C_ε * ‖Wkp.value 2 u‖ := by
  -- Cover `frontier Ω` by finitely many local boundary interpolation neighborhoods.
  have hloc : ∀ x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (A₁ A₂ A₃ : ℝ),
        IsOpen W ∧ x₀ ∈ W ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
        ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2),
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
          ∀ {δ : ℝ}, 0 < δ →
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
              (volume.restrict ((Omega : Set _) ∩ W)) ≤
            δ * (A₁ * ‖Wkp.iteratedGradient 1 u‖ +
              A₂ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
              A₃ * ‖Wkp.value 2 u‖) +
            (A₃ / δ) * ‖Wkp.value 2 u‖ :=
    fun x₀ hx₀ ↦ exists_local_boundary_grad_interp hn hp_top hΩ hx₀
  choose! W A₁ A₂ A₃ hWo hxW hA₁ hA₂ hA₃ hbd using hloc
  have hF_cpt : IsCompact (frontier (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, htF, hF_cov⟩ := hF_cpt.elim_nhds_subcover W
    (fun x hx ↦ (hWo x hx).mem_nhds (hxW x hx))
  let U_bd : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ t, W x
  have hU_bd_open : IsOpen U_bd := isOpen_biUnion fun x hx ↦ hWo x (htF x hx)
  let K_int : Set (EuclideanSpace ℝ (Fin n)) := closure (Omega : Set _) \ U_bd
  have hK_cpt : IsCompact K_int := hΩ.isCompact_closure.diff hU_bd_open
  have hK_sub : K_int ⊆ (Omega : Set _) := by
    intro x hx
    have hnotF : x ∉ frontier (Omega : Set _) := fun hxf ↦ hx.2 (hF_cov hxf)
    rw [frontier, Omega.isOpen.interior_eq] at hnotF
    by_contra hnotΩ
    exact hnotF ⟨hx.1, hnotΩ⟩
  -- Smooth cutoff `η` equal to `1` on an open neighborhood `S_int ⊇ K_int` inside `Ω`.
  obtain ⟨η, hη_cd, hη_range, hη_one, hη_cpt, hη_ts⟩ :=
    hK_cpt.exists_contDiff_cutoff Omega.isOpen hK_sub
  let S_int : Set (EuclideanSpace ℝ (Fin n)) := interior (η ⁻¹' {1})
  have hS_open : IsOpen S_int := isOpen_interior
  have hS_eq1 : EqOn η 1 S_int := fun x hx ↦ interior_subset hx
  have hS_sub : S_int ⊆ (Omega : Set _) := fun x hx ↦
    hη_ts (subset_tsupport η (by simp [hS_eq1 hx]))
  have hη_abs : ∀ x, |η x| ≤ 1 := fun x ↦ by
    have hr := hη_range (mem_range_self x)
    rw [abs_of_nonneg hr.1]; exact hr.2
  have hgrad_cd : ContDiff ℝ ∞ (∇ η) := hη_cd.gradient_right (m := ∞) (by simp)
  have hgrad_cpt : HasCompactSupport (∇ η) := by
    have heq : (∇ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        fun x ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ η x) :=
      rfl
    rw [heq]
    exact (hη_cpt.fderiv ℝ).comp_left (map_zero _)
  obtain ⟨c₁', hc₁'⟩ :=
    hgrad_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hgrad_cpt.norm
  obtain ⟨c₂', hc₂'⟩ :=
    (hgrad_cd.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (hgrad_cpt.fderiv ℝ).norm
  let c₁ : ℝ := max c₁' 0
  let c₂ : ℝ := max c₂' 0
  have hc₁ : ∀ x, ‖∇ η x‖ ≤ c₁ :=
    fun x ↦ (hc₁' ⟨x, rfl⟩).trans (le_max_left _ _)
  have hc₂ : ∀ x, ‖fderiv ℝ (∇ η) x‖ ≤ c₂ :=
    fun x ↦ (hc₂' ⟨x, rfl⟩).trans (le_max_left _ _)
  -- Combine interior and boundary constants.
  let B₁ : ℝ := 1 + ∑ x ∈ t, A₁ x
  let B₂ : ℝ := 2 * c₁ + ∑ x ∈ t, A₂ x
  let B₃ : ℝ := c₂ + ∑ x ∈ t, A₃ x
  let B₄ : ℝ := (n : ℝ) ^ 2 + ∑ x ∈ t, A₃ x
  have hB₁_pos : 0 < B₁ := by
    have hsum : 0 ≤ ∑ x ∈ t, A₁ x := Finset.sum_nonneg fun x hx ↦ hA₁ x (htF x hx)
    linarith
  have hB₂_nn : 0 ≤ B₂ := by
    have hsum : 0 ≤ ∑ x ∈ t, A₂ x := Finset.sum_nonneg fun x hx ↦ hA₂ x (htF x hx)
    have hc₁0 : 0 ≤ c₁ := le_max_right _ _
    linarith
  have hB₃_nn : 0 ≤ B₃ := by
    have hsum : 0 ≤ ∑ x ∈ t, A₃ x := Finset.sum_nonneg fun x hx ↦ hA₃ x (htF x hx)
    have hc₂0 : 0 ≤ c₂ := le_max_right _ _
    linarith
  have hB₄_nn : 0 ≤ B₄ := by
    have hsum : 0 ≤ ∑ x ∈ t, A₃ x := Finset.sum_nonneg fun x hx ↦ hA₃ x (htF x hx)
    exact add_nonneg (sq_nonneg _) hsum
  -- Choose `δ > 0` so `δ * B₁ ≤ ε / 2` and `δ * B₂ ≤ 1 / 2`.
  let δ : ℝ := min (ε / (2 * B₁)) (1 / (2 * (B₂ + 1)))
  have hδ_pos : 0 < δ := lt_min (div_pos hε (mul_pos zero_lt_two hB₁_pos))
    (div_pos one_pos (mul_pos zero_lt_two (by linarith)))
  have hδB₁ : δ * B₁ ≤ ε / 2 := by
    calc δ * B₁ ≤ (ε / (2 * B₁)) * B₁ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hB₁_pos.le
      _ = ε / 2 := by field_simp
  have hδB₂ : δ * B₂ ≤ 1 / 2 := by
    calc δ * B₂ ≤ (1 / (2 * (B₂ + 1))) * B₂ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hB₂_nn
      _ ≤ (1 / (2 * (B₂ + 1))) * (B₂ + 1) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  let C_ε : ℝ := 2 * (δ * B₃ + B₄ / δ)
  have hC_ε0 : 0 ≤ C_ε := mul_nonneg zero_le_two
    (add_nonneg (mul_nonneg hδ_pos.le hB₃_nn) (div_nonneg hB₄_nn hδ_pos.le))
  refine ⟨C_ε, hC_ε0, fun u hu0 ↦ ?_⟩
  have hΩ_cov : (Omega : Set _) ⊆ S_int ∪ ⋃ x ∈ t, ((Omega : Set _) ∩ W x) := by
    intro x hx
    by_cases hxU : x ∈ U_bd
    · right
      rcases mem_iUnion₂.1 hxU with ⟨y, hyt, hxy⟩
      exact mem_iUnion₂.2 ⟨y, hyt, hx, hxy⟩
    · left
      exact hη_one ⟨subset_closure hx, hxU⟩
  have hsubadd := lpNorm_le_add_sum_of_subset_union_biUnion hΩ_cov hS_sub
    (fun _ _ ↦ inter_subset_left) (Lp.memLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)))
  have hint_S := Wkp.lpNorm_gradient_le_of_cutoff hp_top (u := u) hS_open hη_cd hη_cpt hη_ts
    hη_abs hS_eq1 hc₁ hc₂ hδ_pos
  rw [finrank_euclideanSpace_fin] at hint_S
  have hbd_sum : ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
        (volume.restrict ((Omega : Set _) ∩ W x)) ≤
      δ * ((∑ x ∈ t, A₁ x) * ‖Wkp.iteratedGradient 1 u‖ +
        (∑ x ∈ t, A₂ x) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        (∑ x ∈ t, A₃ x) * ‖Wkp.value 2 u‖) +
      ((∑ x ∈ t, A₃ x) / δ) * ‖Wkp.value 2 u‖ := by
    calc ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
            (volume.restrict ((Omega : Set _) ∩ W x))
        ≤ ∑ x ∈ t, (δ * (A₁ x * ‖Wkp.iteratedGradient 1 u‖ +
            A₂ x * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
            A₃ x * ‖Wkp.value 2 u‖) + (A₃ x / δ) * ‖Wkp.value 2 u‖) :=
          Finset.sum_le_sum fun x hx ↦ hbd x (htF x hx) u hu0 hδ_pos
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            ← Finset.sum_div]
  have hgrad_le : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      δ * (B₁ * ‖Wkp.iteratedGradient 1 u‖ +
        B₂ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        B₃ * ‖Wkp.value 2 u‖) + (B₄ / δ) * ‖Wkp.value 2 u‖ := by
    have hnorm_grad : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ =
        lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
          (volume.restrict (Omega : Set _)) := by
      rw [Lp.norm_def, toReal_eLpNorm]
    have hsum_all := hsubadd.trans (add_le_add hint_S hbd_sum)
    calc ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
        = lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
            (volume.restrict (Omega : Set _)) := hnorm_grad
      _ ≤ _ := hsum_all
      _ = _ := by simp only [B₁, B₂, B₃, B₄]; ring
  have h1 : δ * B₁ * ‖Wkp.iteratedGradient 1 u‖ ≤
      (ε / 2) * ‖Wkp.iteratedGradient 1 u‖ :=
    mul_le_mul_of_nonneg_right hδB₁ (norm_nonneg _)
  have h2 : δ * B₂ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      (1 / 2) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ :=
    mul_le_mul_of_nonneg_right hδB₂ (norm_nonneg _)
  have hgrad_lin : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      (ε / 2) * ‖Wkp.iteratedGradient 1 u‖ +
        (1 / 2) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        (δ * B₃ + B₄ / δ) * ‖Wkp.value 2 u‖ := by
    calc ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
        ≤ δ * B₁ * ‖Wkp.iteratedGradient 1 u‖ +
            δ * B₂ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
            (δ * B₃ + B₄ / δ) * ‖Wkp.value 2 u‖ := by
          linarith [hgrad_le]
      _ ≤ _ := by linarith [h1, h2]
  simp only [C_ε]
  linarith

end GlobalGradInterp

/-! ### Global `W^{2,p}` a priori estimate for Lebesgue measure `volume` -/

section GlobalVolumeEstimate

/-- **Global boundary Calderón–Zygmund `W^{2,p}` estimate for Lebesgue measure `volume`.** -/
theorem calderonZygmund_global_w2p_volume_estimate
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ}
        (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
        AEStronglyMeasurable b (volume.restrict (Omega : Set _)) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set _)), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (Omega : Set _)) →
        (∀ᵐ x ∂(volume.restrict (Omega : Set _)), |c x| ≤ γ) →
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        strongNonDivergenceOp a b c u =ᵐ[volume.restrict Omega] f →
        ‖Wkp.iteratedGradient 1 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
          C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  -- Cover `frontier Ω` by finitely many local boundary Hessian neighborhoods.
  have hloc : ∀ x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (C : ℝ), IsOpen W ∧ x₀ ∈ W ∧ 0 ≤ C ∧
        ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
          {c : EuclideanSpace ℝ (Fin n) → ℝ}
          (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
          (f : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
          (∀ᵐ x ∂(volume.restrict (Omega : Set _)), ‖b x‖ ≤ β) →
          (∀ᵐ x ∂(volume.restrict (Omega : Set _)), |c x| ≤ γ) →
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
          strongNonDivergenceOp a b c u =ᵐ[volume.restrict Omega] f →
          lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict ((Omega : Set _) ∩ W)) ≤
            C * (‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
              ‖Wkp.value 2 u‖) :=
    fun x₀ hx₀ ↦
      exists_local_boundary_hessian_estimate hn hp hp_top hΩ ha_cont ha_ell hβ hγ hx₀
  choose! W C_bd hWo hxW hC_bd hbd using hloc
  have hF_cpt : IsCompact (frontier (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, htF, hF_cov⟩ := hF_cpt.elim_nhds_subcover W
    (fun x hx ↦ (hWo x hx).mem_nhds (hxW x hx))
  let U_bd : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ t, W x
  have hU_bd_open : IsOpen U_bd := isOpen_biUnion fun x hx ↦ hWo x (htF x hx)
  let K_int : Set (EuclideanSpace ℝ (Fin n)) := closure (Omega : Set _) \ U_bd
  have hK_cpt : IsCompact K_int := hΩ.isCompact_closure.diff hU_bd_open
  have hK_sub : K_int ⊆ (Omega : Set _) := by
    intro x hx
    have hnotF : x ∉ frontier (Omega : Set _) := fun hxf ↦ hx.2 (hF_cov hxf)
    rw [frontier, Omega.isOpen.interior_eq] at hnotF
    by_contra hnotΩ
    exact hnotF ⟨hx.1, hnotΩ⟩
  -- Interior Calderón–Zygmund estimate on `K_int` with `b = 0, c = 0` so `C_int` is
  -- completely independent of `b, c`.
  have ha_cont_Ω : ContinuousOn a (Omega : Set _) := ha_cont.mono subset_closure
  have ha_meas : AEStronglyMeasurable a (volume.restrict (Omega : Set _)) :=
    ha_cont_Ω.aestronglyMeasurable Omega.isOpen.measurableSet
  have ha_ell_K : ∀ x ∈ K_int, ∃ lam' : ℝ, 0 < lam' ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n), lam' * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ :=
    fun x hx ↦ ⟨lam, (uniformlyEllipticOn_iff.1 ha_ell).1,
      ((uniformlyEllipticOn_iff.1 ha_ell).2.2 (hK_sub hx)).1⟩
  obtain ⟨C_int_raw, hint⟩ :=
    exists_lpNorm_iteratedGradient_le_of_sum_mul_inner_add_inner_add_mul_eq_of_continuousAt
      hp hp_top hK_cpt hK_sub ha_meas
      (fun x hx ↦ ha_cont_Ω.continuousAt (Omega.isOpen.mem_nhds (hK_sub hx))) ha_ell_K
      (b := fun _ ↦ 0) (β := 0) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ by simp)
      (c := fun _ ↦ 0) (γ := 0) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  let C_int : ℝ := max C_int_raw 0
  have hC_int0 : 0 ≤ C_int := le_max_right _ _
  let C_H : ℝ := C_int * (1 + β + (γ + 1)) + ∑ x ∈ t, C_bd x
  have hC_H0 : 0 ≤ C_H := by
    have hsum : 0 ≤ ∑ x ∈ t, C_bd x := Finset.sum_nonneg fun x hx ↦ hC_bd x (htF x hx)
    exact add_nonneg (mul_nonneg hC_int0 (by linarith)) hsum
  -- Global gradient interpolation with `ε = 1 / (2 * (C_H + 1))`.
  let ε : ℝ := 1 / (2 * (C_H + 1))
  have hε_pos : 0 < ε := div_pos one_pos (mul_pos zero_lt_two (by linarith))
  obtain ⟨C_ε, hC_ε0, hgrad_interp⟩ :=
    exists_global_grad_interp_of_hasZeroDirichletTrace hn hp_top hΩ hε_pos
  let C_final : ℝ := 4 * C_H * (C_ε + 1) + C_ε + 1
  have hC_final_pos : 0 < C_final := by positivity
  refine ⟨C_final, hC_final_pos, fun {b c} u f hb hbβ hc hcγ hu0 heq ↦ ?_⟩
  -- Build interior RHS `g_int = f - ⟪b, ∇u⟫ - c u ∈ Lᵖ(Ω)`.
  have hbu_meas : AEStronglyMeasurable
      (fun x ↦ ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ)
      (volume.restrict (Omega : Set _)) :=
    hb.inner (Lp.aestronglyMeasurable _)
  have hbu_mem : MemLp (fun x ↦ ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ) p
      (volume.restrict (Omega : Set _)) := by
    refine ((Lp.memLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).norm.const_mul β).mono'
      hbu_meas ?_
    filter_upwards [hbβ] with x hbx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))
  have hbu_norm :
      ‖hbu_mem.toLp _‖ ≤ β * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have h := lpNorm_le_mul_lpNorm_of_ae_le_mul hbu_meas
      (Lp.memLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)))
      (by
        filter_upwards [hbβ] with x hbx
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _)))
    have hnorm : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
        (volume.restrict (Omega : Set _)) = ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
      rw [Lp.norm_def, toReal_eLpNorm]
    rwa [hnorm] at h
  have hcu_meas : AEStronglyMeasurable (fun x ↦ c x * Wkp.value 2 u x)
      (volume.restrict (Omega : Set _)) :=
    hc.mul (Lp.aestronglyMeasurable _)
  have hcu_mem : MemLp (fun x ↦ c x * Wkp.value 2 u x) p (volume.restrict (Omega : Set _)) := by
    refine ((Lp.memLp (Wkp.value 2 u)).norm.const_mul γ).mono' hcu_meas ?_
    filter_upwards [hcγ] with x hcx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)
  have hcu_norm : ‖hcu_mem.toLp _‖ ≤ γ * ‖Wkp.value 2 u‖ := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have h := lpNorm_le_mul_lpNorm_of_ae_le_mul hcu_meas (Lp.memLp (Wkp.value 2 u))
      (by
        filter_upwards [hcγ] with x hcx
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _))
    have hnorm :
        lpNorm (Wkp.value 2 u) p (volume.restrict (Omega : Set _)) = ‖Wkp.value 2 u‖ := by
      rw [Lp.norm_def, toReal_eLpNorm]
    rwa [hnorm] at h
  let g_int : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    f - hbu_mem.toLp _ - hcu_mem.toLp _
  have hg_int_eq : ∀ᵐ x ∂(volume.restrict (Omega : Set _)),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ +
        ⟪(0 : EuclideanSpace ℝ (Fin n)), Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
        (0 : ℝ) * Wkp.value 2 u x = g_int x := by
    filter_upwards [heq, Lp.coeFn_sub (f - hbu_mem.toLp _) (hcu_mem.toLp _),
      Lp.coeFn_sub f (hbu_mem.toLp _), hbu_mem.coeFn_toLp, hcu_mem.coeFn_toLp]
      with x hx hsub1 hsub2 hbu hcu
    rw [strongNonDivergenceOp_apply] at hx
    simp only [inner_zero_left, zero_mul, add_zero]
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hbu, hcu]
    linarith
  have hg_int_norm : ‖g_int‖ ≤
      ‖f‖ + β * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
        γ * ‖Wkp.value 2 u‖ := by
    calc ‖g_int‖ ≤ ‖f - hbu_mem.toLp _‖ + ‖hcu_mem.toLp _‖ := norm_sub_le _ _
      _ ≤ (‖f‖ + ‖hbu_mem.toLp _‖) + ‖hcu_mem.toLp _‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖f‖ + β * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
            γ * ‖Wkp.value 2 u‖ := by
          linarith [hbu_norm, hcu_norm]
  -- Interior Hessian bound on `K_int`.
  let S_u := ‖f‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ + ‖Wkp.value 2 u‖
  have hK_hess : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K_int) ≤
      C_int * (1 + β + (γ + 1)) * S_u := by
    have h1 := (hint u g_int hg_int_eq).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_int_raw 0) (by positivity))
    have hf_le : ‖f‖ ≤ S_u := by
      linarith [norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)),
        norm_nonneg (Wkp.value 2 u)]
    have hgu_le : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤ S_u := by
      linarith [norm_nonneg f, norm_nonneg (Wkp.value 2 u)]
    have hu_le : ‖Wkp.value 2 u‖ ≤ S_u := by
      linarith [norm_nonneg f, norm_nonneg (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))]
    have h2 : ‖g_int‖ + ‖Wkp.value 2 u‖ ≤ (1 + β + (γ + 1)) * S_u := by
      calc ‖g_int‖ + ‖Wkp.value 2 u‖
          ≤ ‖f‖ + β * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
              (γ + 1) * ‖Wkp.value 2 u‖ := by linarith [hg_int_norm]
        _ ≤ S_u + β * S_u + (γ + 1) * S_u := by gcongr
        _ = (1 + β + (γ + 1)) * S_u := by ring
    calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K_int)
        ≤ C_int * (‖g_int‖ + ‖Wkp.value 2 u‖) := h1
      _ ≤ C_int * ((1 + β + (γ + 1)) * S_u) := mul_le_mul_of_nonneg_left h2 hC_int0
      _ = C_int * (1 + β + (γ + 1)) * S_u := by ring
  -- Combine interior and boundary Hessian estimates.
  have hΩ_cov : (Omega : Set _) ⊆ K_int ∪ ⋃ x ∈ t, ((Omega : Set _) ∩ W x) := by
    intro x hx
    by_cases hxU : x ∈ U_bd
    · right
      rcases mem_iUnion₂.1 hxU with ⟨y, hyt, hxy⟩
      exact mem_iUnion₂.2 ⟨y, hyt, hx, hxy⟩
    · left
      exact ⟨subset_closure hx, hxU⟩
  have hsubadd := lpNorm_le_add_sum_of_subset_union_biUnion hΩ_cov hK_sub
    (fun _ _ ↦ inter_subset_left) (Lp.memLp (Wkp.iteratedGradient 1 u))
  have hbd_sum : ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 1 u) p
        (volume.restrict ((Omega : Set _) ∩ W x)) ≤
      (∑ x ∈ t, C_bd x) * S_u := by
    calc ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 1 u) p
            (volume.restrict ((Omega : Set _) ∩ W x))
        ≤ ∑ x ∈ t, C_bd x * S_u :=
          Finset.sum_le_sum fun x hx ↦ hbd x (htF x hx) u f hbβ hcγ hu0 heq
      _ = (∑ x ∈ t, C_bd x) * S_u := (Finset.sum_mul _ _ _).symm
  have hD2_le : ‖Wkp.iteratedGradient 1 u‖ ≤ C_H * S_u := by
    rw [Lp.norm_def, toReal_eLpNorm]
    calc lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (Omega : Set _))
        ≤ lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict K_int) +
            ∑ x ∈ t, lpNorm (Wkp.iteratedGradient 1 u) p
              (volume.restrict ((Omega : Set _) ∩ W x)) := hsubadd
      _ ≤ C_int * (1 + β + (γ + 1)) * S_u + (∑ x ∈ t, C_bd x) * S_u :=
          add_le_add hK_hess hbd_sum
      _ = C_H * S_u := by simp only [C_H]; ring
  -- Absorb `‖∇u‖` via global gradient interpolation.
  have hgrad := hgrad_interp u hu0
  have hCH_eps : C_H * ε ≤ 1 / 2 := by
    calc C_H * ε = C_H / (2 * (C_H + 1)) := by simp only [ε]; ring
      _ ≤ (C_H + 1) / (2 * (C_H + 1)) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  have hD2_abs : ‖Wkp.iteratedGradient 1 u‖ ≤
      2 * C_H * ‖f‖ + 2 * C_H * (C_ε + 1) * ‖Wkp.value 2 u‖ := by
    have h1 : C_H * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
        (1 / 2) * ‖Wkp.iteratedGradient 1 u‖ + C_H * C_ε * ‖Wkp.value 2 u‖ := by
      calc C_H * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
          ≤ C_H * (ε * ‖Wkp.iteratedGradient 1 u‖ + C_ε * ‖Wkp.value 2 u‖) :=
            mul_le_mul_of_nonneg_left hgrad hC_H0
        _ = (C_H * ε) * ‖Wkp.iteratedGradient 1 u‖ + C_H * C_ε * ‖Wkp.value 2 u‖ := by
              ring
        _ ≤ (1 / 2) * ‖Wkp.iteratedGradient 1 u‖ + C_H * C_ε * ‖Wkp.value 2 u‖ := by
              gcongr
    have h2 : ‖Wkp.iteratedGradient 1 u‖ ≤
        C_H * ‖f‖ + C_H * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
          C_H * ‖Wkp.value 2 u‖ := by
      simpa only [S_u, mul_add] using hD2_le
    linarith
  have hε_le1 : ε ≤ 1 := by
    rw [show ε = 1 / (2 * (C_H + 1)) from rfl, div_le_one (by positivity)]
    linarith
  have hgrad_final : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
      ‖Wkp.iteratedGradient 1 u‖ + C_ε * ‖Wkp.value 2 u‖ := by
    calc ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖
        ≤ ε * ‖Wkp.iteratedGradient 1 u‖ + C_ε * ‖Wkp.value 2 u‖ := hgrad
      _ ≤ 1 * ‖Wkp.iteratedGradient 1 u‖ + C_ε * ‖Wkp.value 2 u‖ := by gcongr
      _ = ‖Wkp.iteratedGradient 1 u‖ + C_ε * ‖Wkp.value 2 u‖ := by ring
  have hf_nn : 0 ≤ ‖f‖ := norm_nonneg f
  have hu_nn : 0 ≤ ‖Wkp.value 2 u‖ := norm_nonneg _
  have hCH_f : 4 * C_H * ‖f‖ ≤ C_final * ‖f‖ := by
    refine mul_le_mul_of_nonneg_right ?_ hf_nn
    simp only [C_final]
    nlinarith
  have hCH_u :
      (4 * C_H * (C_ε + 1) + C_ε) * ‖Wkp.value 2 u‖ ≤ C_final * ‖Wkp.value 2 u‖ := by
    refine mul_le_mul_of_nonneg_right ?_ hu_nn
    simp only [C_final]
    linarith
  linarith

end GlobalVolumeEstimate

/-! ### Global `W^{2,p}` a priori estimate for arbitrary additive Haar measure `μ` -/

section GlobalHaarEstimate

/-- Continuous linear map transferring `W^{1,p}(Ω, μ)` to `W^{1,p}(Ω, volume)` for any additive
Haar measure `μ`, preserving representatives a.e. and mapping `W^{1,p}_0(Ω, μ)` into
`W^{1,p}_0(Ω, volume)`. -/
private def w1pToVolumeL {n : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p mu Omega p →L[ℝ] W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p := by
  let α : ℝ≥0 := Measure.addHaarScalarFactor mu (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hα_pos : 0 < α := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu volume
  let s : ℝ := ((α : ℝ≥0∞) ^ (1 / p).toReal).toReal
  have hs_pos : 0 < s := by
    refine ENNReal.toReal_pos ?_ ?_
    · exact (ENNReal.rpow_pos_of_nonneg (ENNReal.coe_pos.2 hα_pos) ENNReal.toReal_nonneg).ne'
    · exact (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top).ne
  let toFun : W1p mu Omega p → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
    fun w ↦ W1p.mk ((toVolLp_mem (W1p.value w)).toLp (W1p.value w))
      ((toVolLp_mem (W1p.gradient w)).toLp (W1p.gradient w))
      (((hasWeakFDerivOn_of_isAddHaarMeasure (W1p.hasWeakFDerivOn w)).congr_ae
        (toVolLp_mem (W1p.value w)).coeFn_toLp.symm).congr_ae_deriv (by
          filter_upwards [(toVolLp_mem (W1p.gradient w)).coeFn_toLp] with x hx
          rw [hx]))
  let L : W1p mu Omega p →ₗ[ℝ] W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
    { toFun := toFun
      map_add' := fun w₁ w₂ ↦ by
        refine W1p.ext_value (Lp.ext ?_)
        have hval : ∀ w, W1p.value (toFun w) = (toVolLp_mem (W1p.value w)).toLp (W1p.value w) :=
          fun _ ↦ W1p.value_mk _ _ _
        filter_upwards [W1p.value_add_ae (toFun w₁) (toFun w₂),
          (toVolLp_mem (W1p.value (w₁ + w₂))).coeFn_toLp,
          (toVolLp_mem (W1p.value w₁)).coeFn_toLp, (toVolLp_mem (W1p.value w₂)).coeFn_toLp,
          ae_restrict_volume_iff_ae_restrict_haar.2 (W1p.value_add_ae w₁ w₂)]
          with x hadd h1 h3 h4 h5
        rw [hadd, Pi.add_apply, hval, hval, hval, h1, h3, h4, h5, Pi.add_apply]
      map_smul' := fun r w ↦ by
        refine W1p.ext_value (Lp.ext ?_)
        have hval : ∀ v, W1p.value (toFun v) = (toVolLp_mem (W1p.value v)).toLp (W1p.value v) :=
          fun _ ↦ W1p.value_mk _ _ _
        simp only [RingHom.id_apply]
        filter_upwards [W1p.value_smul_ae r (toFun w),
          (toVolLp_mem (W1p.value (r • w))).coeFn_toLp,
          (toVolLp_mem (W1p.value w)).coeFn_toLp,
          ae_restrict_volume_iff_ae_restrict_haar.2 (W1p.value_smul_ae r w)]
          with x hsmul h1 h3 h4
        rw [hsmul, Pi.smul_apply, hval, hval, h1, h3, h4, Pi.smul_apply] }
  refine L.mkContinuous (2 / s) fun w ↦ ?_
  have hv_eq : ‖W1p.value w‖ = s * ‖(toVolLp_mem (W1p.value w)).toLp (W1p.value w)‖ :=
    norm_eq_haarScale_mul_toVolLp (W1p.value w)
  have hg_eq :
      ‖W1p.gradient w‖ = s * ‖(toVolLp_mem (W1p.gradient w)).toLp (W1p.gradient w)‖ :=
    norm_eq_haarScale_mul_toVolLp (W1p.gradient w)
  have hv_le : ‖(toVolLp_mem (W1p.value w)).toLp (W1p.value w)‖ ≤ s⁻¹ * ‖w‖ := by
    rw [le_inv_mul_iff₀ hs_pos, ← hv_eq]
    exact W1p.norm_value_le w
  have hg_le : ‖(toVolLp_mem (W1p.gradient w)).toLp (W1p.gradient w)‖ ≤ s⁻¹ * ‖w‖ := by
    rw [le_inv_mul_iff₀ hs_pos, ← hg_eq]
    exact W1p.norm_gradient_le w
  calc ‖L w‖ ≤ ‖W1p.value (L w)‖ + ‖W1p.gradient (L w)‖ :=
        W1p.norm_le_norm_value_add_norm_gradient (L w)
    _ = ‖(toVolLp_mem (W1p.value w)).toLp (W1p.value w)‖ +
          ‖(toVolLp_mem (W1p.gradient w)).toLp (W1p.gradient w)‖ := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, toFun, W1p.value_mk, W1p.gradient_mk]
    _ ≤ s⁻¹ * ‖w‖ + s⁻¹ * ‖w‖ := add_le_add hv_le hg_le
    _ = 2 / s * ‖w‖ := by ring

private lemma w1pToVolumeL_value {n : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin n))}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (w : W1p mu Omega p) :
    W1p.value (w1pToVolumeL w) = (toVolLp_mem (W1p.value w)).toLp (W1p.value w) :=
  W1p.value_mk _ _ _

private lemma w1pToVolumeL_gradient {n : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin n))}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (w : W1p mu Omega p) :
    W1p.gradient (w1pToVolumeL w) = (toVolLp_mem (W1p.gradient w)).toLp (W1p.gradient w) :=
  W1p.gradient_mk _ _ _

private lemma w1pToVolumeL_mem_w1p0Submodule {n : ℕ} {mu : Measure (EuclideanSpace ℝ (Fin n))}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {w : W1p mu Omega p} (hw : w ∈ w1p0Submodule mu Omega p) :
    w1pToVolumeL w ∈ w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p := by
  have hsub : (w1p0Submodule mu Omega p : Set (W1p mu Omega p)) ⊆
      w1pToVolumeL ⁻¹' (w1p0Submodule (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :
        Set (W1p volume Omega p)) := by
    refine w1p0Submodule_subset_of_isClosed
      ((w1p0Submodule volume Omega p).isClosed.preimage w1pToVolumeL.continuous) fun φ ↦ ?_
    have heq : w1pToVolumeL (W1p.ofTestFunctionₗ mu Omega p φ) =
        W1p.ofTestFunctionₗ volume Omega p φ := by
      refine W1p.ext_value (Lp.ext ?_)
      rw [w1pToVolumeL_value]
      filter_upwards [(toVolLp_mem (W1p.value (W1p.ofTestFunctionₗ mu Omega p φ))).coeFn_toLp,
        ae_restrict_volume_iff_ae_restrict_haar.2
          (W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) φ),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) φ] with x h1 h2 h3
      rw [h1, h2, h3]
    rw [mem_preimage, SetLike.mem_coe, heq]
    exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  exact hsub hw

/-- **Global boundary Calderón–Zygmund `W^{2,p}` a priori estimate for any additive Haar measure
`μ`** (auxiliary implementation backing `TauCeti.PDE.calderonZygmund_global_w2p_estimate`). -/
theorem calderonZygmund_global_w2p_estimate_aux
    {n : ℕ} (hn : 0 < n) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ}
        (u : Wkp mu Omega p 2) (f : Lp ℝ p (mu.restrict Omega)),
        AEStronglyMeasurable b (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) →
        (∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ) →
        Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega p →
        strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f →
        ‖u‖ ≤ C * (‖f‖ + ‖Wkp.value 2 u‖) := by
  obtain ⟨C₀, hC₀, hvol⟩ :=
    calderonZygmund_global_w2p_volume_estimate hn hp hp_top hΩ ha_cont ha_ell hβ hγ
  let α : ℝ≥0 := Measure.addHaarScalarFactor mu (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hα_pos : 0 < α := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu volume
  let s : ℝ := ((α : ℝ≥0∞) ^ (1 / p).toReal).toReal
  have hs_pos : 0 < s := by
    refine ENNReal.toReal_pos ?_ ?_
    · exact (ENNReal.rpow_pos_of_nonneg (ENNReal.coe_pos.2 hα_pos) ENNReal.toReal_nonneg).ne'
    · exact (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top).ne
  refine ⟨C₀ + 1, by linarith, fun {b c} u f hb hbβ hc hcγ hu0 heq ↦ ?_⟩
  -- Transfer `u` to `u_vol : Wkp volume Omega p 2` via `Wkp.mk`.
  let u₁_vol : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
    w1pToVolumeL (Wkp.firstOrder 1 u)
  let D_vol : Lp (IteratedGradient (EuclideanSpace ℝ (Fin n)) 1) p (volume.restrict Omega) :=
    (toVolLp_mem (Wkp.iteratedGradient 1 u)).toLp (Wkp.iteratedGradient 1 u)
  have hu₁_grad_eq : Wkp.iteratedGradient 0 u₁_vol =
      (toVolLp_mem (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).toLp
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) :=
    (Wkp.iteratedGradient_zero (u := u₁_vol)).trans (by
      change W1p.gradient (w1pToVolumeL (Wkp.firstOrder 1 u)) = _
      rw [w1pToVolumeL_gradient, Wkp.gradient_firstOrder_one])
  have hweak_D : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega
      (Wkp.iteratedGradient 0 u₁_vol) D_vol := by
    have horig := hasWeakFDerivOn_of_isAddHaarMeasure (ν := volume)
      (Wkp.hasWeakFDerivOn_iteratedGradient 0 u)
    refine (horig.congr_ae ?_).congr_ae_deriv ?_
    · rw [hu₁_grad_eq]
      exact (toVolLp_mem (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).coeFn_toLp.symm
    · exact (toVolLp_mem (Wkp.iteratedGradient 1 u)).coeFn_toLp.symm
  let u_vol : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2 :=
    Wkp.mk 0 u₁_vol D_vol hweak_D
  let f_vol : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    (toVolLp_mem f).toLp f
  have hlo : Wkp.lowerOrder 1 u_vol = u₁_vol := Wkp.lowerOrder_mk 0 u₁_vol D_vol hweak_D
  have hu_vol_val : Wkp.value 2 u_vol = (toVolLp_mem (Wkp.value 2 u)).toLp (Wkp.value 2 u) := by
    rw [← Wkp.value_lowerOrder_one u_vol, hlo]
    change W1p.value (w1pToVolumeL (Wkp.firstOrder 1 u)) = _
    rw [w1pToVolumeL_value, Wkp.value_firstOrder]
  have hu_vol_grad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_vol) =
      (toVolLp_mem (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).toLp
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) := by
    rw [hlo]
    exact hu₁_grad_eq
  have hu_vol_D2 : Wkp.iteratedGradient 1 u_vol = D_vol := Wkp.iteratedGradient_mk 0 _ _ _
  have hu_vol_0 : Wkp.firstOrder 1 u_vol ∈ w1p0Submodule volume Omega p := by
    have hfo : Wkp.firstOrder 1 u_vol = u₁_vol := by
      rw [Wkp.firstOrder_one, hlo]
    rw [hfo]
    exact w1pToVolumeL_mem_w1p0Submodule hu0
  have hb_vol : AEStronglyMeasurable b (volume.restrict (Omega : Set _)) := by
    rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure _) mu, Measure.restrict_smul]
    exact hb.smul_measure _
  have hc_vol : AEStronglyMeasurable c (volume.restrict (Omega : Set _)) := by
    rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure _) mu, Measure.restrict_smul]
    exact hc.smul_measure _
  have hbβ_vol : ∀ᵐ x ∂(volume.restrict (Omega : Set _)), ‖b x‖ ≤ β :=
    ae_restrict_volume_iff_ae_restrict_haar.2 hbβ
  have hcγ_vol : ∀ᵐ x ∂(volume.restrict (Omega : Set _)), |c x| ≤ γ :=
    ae_restrict_volume_iff_ae_restrict_haar.2 hcγ
  have heq_vol : strongNonDivergenceOp a b c u_vol =ᵐ[volume.restrict Omega] f_vol := by
    filter_upwards [ae_restrict_volume_iff_ae_restrict_haar.2 heq,
      (toVolLp_mem (Wkp.value 2 u)).coeFn_toLp,
      (toVolLp_mem (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))).coeFn_toLp,
      (toVolLp_mem (Wkp.iteratedGradient 1 u)).coeFn_toLp,
      (toVolLp_mem f).coeFn_toLp] with x hx hv hg hD hf'
    rw [strongNonDivergenceOp_apply, hu_vol_val, hu_vol_grad, hu_vol_D2]
    rw [hv, hg, hD, hf', ← strongNonDivergenceOp_apply]
    exact hx
  have hest_vol := hvol u_vol f_vol hb_vol hbβ_vol hc_vol hcγ_vol hu_vol_0 heq_vol
  -- Multiply by `s > 0` to restore `μ`-norms.
  have hD2_sc : ‖Wkp.iteratedGradient 1 u‖ = s * ‖Wkp.iteratedGradient 1 u_vol‖ := by
    rw [hu_vol_D2]; exact norm_eq_haarScale_mul_toVolLp (Wkp.iteratedGradient 1 u)
  have hgrad_sc : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ =
      s * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u_vol)‖ := by
    rw [hu_vol_grad]
    exact norm_eq_haarScale_mul_toVolLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
  have hval_sc : ‖Wkp.value 2 u‖ = s * ‖Wkp.value 2 u_vol‖ := by
    rw [hu_vol_val]; exact norm_eq_haarScale_mul_toVolLp (Wkp.value 2 u)
  have hf_sc : ‖f‖ = s * ‖f_vol‖ := norm_eq_haarScale_mul_toVolLp f
  have hsum_mu :
      ‖Wkp.iteratedGradient 1 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ ≤
        C₀ * (‖f‖ + ‖Wkp.value 2 u‖) := by
    have hmul := mul_le_mul_of_nonneg_left hest_vol hs_pos.le
    rw [hD2_sc, hgrad_sc, hf_sc, hval_sc]
    linarith
  -- Bound `‖u‖ ≤ ‖Wkp.value 2 u‖ + ‖∇u‖ + ‖D²u‖`.
  have hu_le : ‖u‖ ≤ ‖Wkp.value 2 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
      ‖Wkp.iteratedGradient 1 u‖ := by
    have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u
    have h0 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (Wkp.lowerOrder 1 u)
    have hval_eq : Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u) = Wkp.value 2 u := by
      rw [← Wkp.value_zero (Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u)), ← Wkp.value_succ,
        ← Wkp.value_succ]
    rw [hval_eq] at h0
    linarith
  have hf_nn : 0 ≤ ‖f‖ := norm_nonneg f
  linarith

end GlobalHaarEstimate

end TauCeti.PDE
