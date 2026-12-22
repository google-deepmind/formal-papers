module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.Sobolev.Local.Basic

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Local.W1p
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.LocallyAEConst

/-!
# Planar Mumford–Shah Functional: Core Definitions and Energy API

Foundational analytic framework for the two-dimensional Mumford–Shah functional on `ℂ`, built on
`TauCeti.HasWeakFDerivOn`, `TauCeti.MemWkpLoc`, and Mathlib's Hausdorff measure `μH[1]`.

## Main declarations

- `MeasureTheory.volume_eq_zero_of_hausdorffMeasure_one_ne_top`: sets of finite `μH[1]` have zero
  planar Lebesgue measure.
- `MeasureTheory.dirichletEnergyOn`: weak planar Dirichlet energy on `Ω : Opens ℂ`, with witness
  independence, `C¹` agreement, monotonicity, a.e. congruence, additivity, zero-energy constancy on
  preconnected open subdomains, affine isometry invariance, and Mumford–Shah rescaling
  (`msRescaleFun`, `msRescaleSet`, `dirichletEnergyOn_rescale`).
- `MeasureTheory.mumfordShahEnergy`, `MeasureTheory.IsMSAdmissible`,
  `MeasureTheory.AgreesOutsideCompactIn`, `MeasureTheory.IsAbsoluteGlobalMinimizer`: planar
  Mumford–Shah functional, local `W^{1,2}` admissibility, compact-perturbation relation, and
  absolute global minimizers, with energy and admissibility invariance lemmas.
- `MeasureTheory.IsNormalizedSet`, `MeasureTheory.msDirichletEnergy`,
  `MeasureTheory.IsMSDirichletAdmissible`, `MeasureTheory.IsMSDirichletMinimizer`,
  `MeasureTheory.IsNormalizedMSDirichletMinimizer`: normalized crack sets and Dirichlet minimizers.

## References

* Francesco Deangelis, Camillo De Lellis, Matteo Focardi, *A remark on the global minimality of
  the cracktip*, arXiv:2610.33900 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### Hausdorff-zero planar volume and weak Dirichlet energy -/

/-- Any planar subset of finite one-dimensional Hausdorff measure has zero Lebesgue measure. -/
theorem volume_eq_zero_of_hausdorffMeasure_one_ne_top {K : Set ℂ} (hK : μH[1] K ≠ ⊤) :
    volume K = 0 := by
  have h2 : (μH[2] : Measure ℂ) K = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2) K).resolve_right hK
  have hfin : (Module.finrank ℝ ℂ : ℝ) = 2 := by rw [Complex.finrank_real_complex]; norm_num
  have hHaar : (μH[2] : Measure ℂ).IsAddHaarMeasure := by
    rw [← hfin]; exact isAddHaarMeasure_hausdorffMeasure
  have hvol : (volume : Measure ℂ) =
      Measure.addHaarScalarFactor (volume : Measure ℂ) (μH[2] : Measure ℂ) • (μH[2] : Measure ℂ) :=
    Measure.isAddLeftInvariant_eq_smul (volume : Measure ℂ) (μH[2] : Measure ℂ)
  rw [hvol, smul_apply, h2, smul_zero]

/-- The planar weak Dirichlet energy of `u : ℂ → ℝ` over a subset `s` relative to an open domain
`Ω ⊆ ℂ`, defined as `∫⁻ z in s, ‖Du z‖² ∂volume` when `u` admits a weak Fréchet derivative `Du`
on `Ω`, and `⊤` otherwise. -/
noncomputable def dirichletEnergyOn (Ω : Opens ℂ) (u : ℂ → ℝ) (s : Set ℂ) : ℝ≥0∞ :=
  let _ := Classical.propDecidable (∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D)
  if h : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D then
    ∫⁻ z in s, ENNReal.ofReal (‖h.choose z‖ ^ 2) ∂volume
  else ⊤

/-- Definitional unfolding of `dirichletEnergyOn`. -/
theorem dirichletEnergyOn_def (Ω : Opens ℂ) (u : ℂ → ℝ) (s : Set ℂ)
    [Decidable (∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D)] :
    dirichletEnergyOn Ω u s =
      if h : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D then
        ∫⁻ z in s, ENNReal.ofReal (‖h.choose z‖ ^ 2) ∂volume
      else ⊤ := by
  unfold dirichletEnergyOn; dsimp only; split_ifs <;> rfl

section DirichletEnergy

variable {Ω Ω₁ Ω₂ : Opens ℂ} {u v : ℂ → ℝ} {s s₁ s₂ : Set ℂ}

/-- When `u` admits no weak Fréchet derivative on `Ω`, its Dirichlet energy on `Ω` is `⊤`. -/
theorem dirichletEnergyOn_eq_top_of_not_exists
    (h : ¬ ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D) :
    dirichletEnergyOn Ω u s = ⊤ := by
  classical
  rw [dirichletEnergyOn_def, dite_eq_right_iff.2 fun hex ↦ (h hex).elim]

/-- Finite Dirichlet energy on `Ω` guarantees the existence of a weak Fréchet derivative on `Ω`. -/
theorem exists_hasWeakFDerivOn_of_dirichletEnergyOn_ne_top (h : dirichletEnergyOn Ω u s ≠ ⊤) :
    ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D := by
  by_contra hnot; exact h (dirichletEnergyOn_eq_top_of_not_exists hnot)

/-- For any weak Fréchet derivative `D` of `u` on `Ω` and any `s ⊆ Ω`, the weak Dirichlet energy
equals `∫⁻ z in s, ‖D z‖² ∂volume`, independent of the chosen representative. -/
theorem dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn {D : ℂ → ℂ →L[ℝ] ℝ}
    (hD : TauCeti.HasWeakFDerivOn volume Ω u D) (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω u s = ∫⁻ z in s, ENNReal.ofReal (‖D z‖ ^ 2) ∂volume := by
  classical
  have hex : ∃ D' : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D' := ⟨D, hD⟩
  rw [dirichletEnergyOn_def, dite_eq_left_of_eq_true (eq_true hex)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) (hex.choose_spec.ae_eq hD)] with z hz
  rw [hz]

/-- On an open domain where `u` is `C¹`, the weak Dirichlet energy over `s ⊆ Ω` coincides with the
integral of the squared norm of its classical Fréchet derivative. -/
theorem dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn (hu : ContDiffOn ℝ 1 u Ω)
    (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω u s = ∫⁻ z in s, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume := by
  have hD : ContDiffOn ℝ 0 (fderiv ℝ u) (Ω : Set ℂ) := hu.fderiv_of_isOpen Ω.isOpen (by simp)
  have hweak : TauCeti.HasWeakFDerivOn volume Ω u (fderiv ℝ u) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hD.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) fun z hz ↦
        (hu.differentiableOn (by simp)).differentiableAt (Ω.isOpen.mem_nhds hz)
  exact dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hweak hs

/-- The weak Dirichlet energy is monotone with respect to the integration domain `s`. -/
theorem dirichletEnergyOn_mono_set (hs : s₁ ⊆ s₂) :
    dirichletEnergyOn Ω u s₁ ≤ dirichletEnergyOn Ω u s₂ := by
  classical
  rw [dirichletEnergyOn_def, dirichletEnergyOn_def]
  split_ifs; · exact lintegral_mono_set hs
  · exact le_rfl

/-- Sets agreeing almost everywhere have the same weak Dirichlet energy. -/
theorem dirichletEnergyOn_congr_set_ae (hs : s₁ =ᵐ[volume] s₂) :
    dirichletEnergyOn Ω u s₁ = dirichletEnergyOn Ω u s₂ := by
  classical
  rw [dirichletEnergyOn_def, dirichletEnergyOn_def]
  split_ifs; · exact setLIntegral_congr hs
  · rfl

/-- Functions agreeing almost everywhere on `Ω` have the same weak Dirichlet energy on `s ⊆ Ω`. -/
theorem dirichletEnergyOn_congr_ae (huv : u =ᵐ[volume.restrict Ω] v) (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω u s = dirichletEnergyOn Ω v s := by
  by_cases h : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D
  · obtain ⟨D, hD⟩ := h
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD hs,
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn (hD.congr_ae huv) hs]
  · have hv : ¬ ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω v D :=
      fun ⟨D, hD⟩ ↦ h ⟨D, hD.congr_ae huv.symm⟩
    rw [dirichletEnergyOn_eq_top_of_not_exists h, dirichletEnergyOn_eq_top_of_not_exists hv]

/-- Restricting the open ambient domain `Ω` does not increase the weak Dirichlet energy on
subsets of the smaller domain. -/
theorem dirichletEnergyOn_mono_opens (hΩ : Ω₁ ≤ Ω₂) (hs : s ⊆ Ω₁) :
    dirichletEnergyOn Ω₁ u s ≤ dirichletEnergyOn Ω₂ u s := by
  by_cases h : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω₂ u D
  · obtain ⟨D, hD⟩ := h
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn (hD.mono hΩ) hs,
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD (hs.trans hΩ)]
  · rw [dirichletEnergyOn_eq_top_of_not_exists h]; exact le_top

/-- When `u` admits a weak Fréchet derivative on `Ω₂`, shrinking the domain to `Ω₁ ≤ Ω₂` leaves
the Dirichlet energy over `s ⊆ Ω₁` unchanged. -/
theorem dirichletEnergyOn_eq_of_le_opens (hΩ : Ω₁ ≤ Ω₂)
    (hu : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω₂ u D) (hs : s ⊆ Ω₁) :
    dirichletEnergyOn Ω₁ u s = dirichletEnergyOn Ω₂ u s := by
  obtain ⟨D, hD⟩ := hu
  rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn (hD.mono hΩ) hs,
    dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD (hs.trans hΩ)]

/-- Every constant function has zero weak Dirichlet energy on every subset `s ⊆ Ω`. -/
@[simp]
theorem dirichletEnergyOn_const_eq_zero (Ω : Opens ℂ) (c : ℝ) (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω (fun _ ↦ c) s = 0 := by
  have hD : TauCeti.HasWeakFDerivOn volume Ω (fun _ ↦ c) 0 :=
    TauCeti.hasWeakFDerivOn_iff.2 fun _ ↦ TauCeti.hasWeakLineDerivOn_const c
  rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD hs]; simp

/-- Adding a constant to `u` does not change its weak Dirichlet energy on `s ⊆ Ω`. -/
theorem dirichletEnergyOn_add_const (Ω : Opens ℂ) (u : ℂ → ℝ) (c : ℝ) (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω (fun z ↦ u z + c) s = dirichletEnergyOn Ω u s := by
  have hconst : TauCeti.HasWeakFDerivOn volume Ω (fun _ ↦ c) 0 :=
    TauCeti.hasWeakFDerivOn_iff.2 fun _ ↦ TauCeti.hasWeakLineDerivOn_const c
  by_cases h : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D
  · obtain ⟨D, hD⟩ := h
    have hD' : TauCeti.HasWeakFDerivOn volume Ω (fun z ↦ u z + c) D := by
      convert hD.add hconst using 1; exact (add_zero D).symm
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD' hs,
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD hs]
  · have h' : ¬ ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω (fun z ↦ u z + c) D := by
      rintro ⟨D, hD⟩
      refine h ⟨D, ?_⟩
      convert hD.sub hconst using 1
      · funext z; simp
      · exact (sub_zero D).symm
    rw [dirichletEnergyOn_eq_top_of_not_exists h', dirichletEnergyOn_eq_top_of_not_exists h]

/-- Scaling `u` by a nonzero scalar `c : ℝ` scales its weak Dirichlet energy by `c ^ 2`. -/
theorem dirichletEnergyOn_const_smul (Ω : Opens ℂ) (u : ℂ → ℝ) {c : ℝ} (hc : c ≠ 0) (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω (fun z ↦ c * u z) s = ENNReal.ofReal (c ^ 2) * dirichletEnergyOn Ω u s := by
  by_cases h : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D
  · obtain ⟨D, hD⟩ := h
    have hD' : TauCeti.HasWeakFDerivOn volume Ω (fun z ↦ c * u z) (c • D) := hD.const_smul c
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD' hs,
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD hs, ← lintegral_const_mul'']
    · exact lintegral_congr fun z ↦ by
        rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          ENNReal.ofReal_mul (sq_nonneg c)]
    · exact ((hD.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hs le_rfl)).norm.pow 2).aemeasurable.ennreal_ofReal
  · have h' : ¬ ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω (fun z ↦ c * u z) D := by
      rintro ⟨D, hD⟩
      exact h ⟨c⁻¹ • D, by convert hD.const_smul c⁻¹ using 1; ext z; simp [hc]⟩
    rw [dirichletEnergyOn_eq_top_of_not_exists h', dirichletEnergyOn_eq_top_of_not_exists h,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (sq_pos_of_ne_zero hc)).ne']

/-- Negation preserves the weak Dirichlet energy on `s ⊆ Ω`. -/
theorem dirichletEnergyOn_neg (Ω : Opens ℂ) (u : ℂ → ℝ) (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω (-u) s = dirichletEnergyOn Ω u s := by
  have h := dirichletEnergyOn_const_smul Ω u (c := -1) (by norm_num) hs
  have heq : (fun z ↦ (-1 : ℝ) * u z) = -u := funext fun z ↦ by simp
  rw [heq] at h; simpa using h

/-- Multiplying by a sign `σ : ℝ` with `|σ| = 1` preserves the weak Dirichlet energy on `s ⊆ Ω`. -/
theorem dirichletEnergyOn_smul_sign (Ω : Opens ℂ) (u : ℂ → ℝ) {σ : ℝ} (hσ : |σ| = 1) (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω (fun z ↦ σ * u z) s = dirichletEnergyOn Ω u s := by
  have hσ0 : σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
  have hsq : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rw [dirichletEnergyOn_const_smul Ω u hσ0 hs, hsq, ENNReal.ofReal_one, one_mul]

/-- The weak Dirichlet energy is finitely additive over disjoint subsets of `Ω` when `u` admits a
weak Fréchet derivative on `Ω`. -/
theorem dirichletEnergyOn_union_disjoint
    (hu : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D)
    (hs₁ : s₁ ⊆ Ω) (hs₂ : s₂ ⊆ Ω) (hd : Disjoint s₁ s₂) (hm₂ : MeasurableSet s₂) :
    dirichletEnergyOn Ω u (s₁ ∪ s₂) = dirichletEnergyOn Ω u s₁ + dirichletEnergyOn Ω u s₂ := by
  obtain ⟨D, hD⟩ := hu
  rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD (union_subset hs₁ hs₂),
    dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD hs₁,
    dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD hs₂, lintegral_union hm₂ hd]

/-- **Zero Dirichlet energy implies constancy on connected open subdomains.** If
`u ∈ W^{1,2}_loc(Ω)` and the weak Dirichlet energy of `u` vanishes on an open preconnected subset
`D ⊆ Ω`, then `u` agrees almost everywhere on `D` with a real constant. -/
theorem exists_ae_eq_const_of_dirichletEnergyOn_eq_zero {D : Set ℂ}
    (hDo : IsOpen D) (hDc : IsPreconnected D) (hDΩ : D ⊆ Ω)
    (hu : TauCeti.MemWkpLoc 2 (Ω : Set ℂ) 1 u) (h0 : dirichletEnergyOn Ω u D = 0) :
    ∃ c : ℝ, u =ᵐ[volume.restrict D] fun _ ↦ c := by
  obtain ⟨Du, hDu, -⟩ := hu.exists_weakFDeriv_of_isOpen
  rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hDΩ] at h0
  have hmeas : AEMeasurable (fun z ↦ ENNReal.ofReal (‖Du z‖ ^ 2)) (volume.restrict D) :=
    ((hDu.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hDΩ le_rfl)).norm.pow 2).aemeasurable.ennreal_ofReal
  have hDu0 : ∀ᵐ z ∂volume.restrict D, Du z = 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hmeas).1 h0] with z hz
    have hsq0 : ‖Du z‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hz
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg (Du z)])
  refine hDc.exists_ae_eq_const_of_forall_nhds
    (HereditarilyLindelofSpace.isLindelof D) fun x hx ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hDo x hx
  set W : Opens ℂ := ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
  have hWcl : closure (W : Set ℂ) ⊆ D := (closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (half_lt_self hr))).trans hball
  have hWc : IsCompact (closure (W : Set ℂ)) := (isCompact_closedBall x (r / 2)).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨v, hv, hvg⟩ :=
    (TauCeti.memWkpLoc_one_iff_memW1pLoc.mp hu).exists_w1p hDu hWc (hWcl.trans hDΩ)
  have hgrad0 : TauCeti.W1p.gradient v = 0 := by
    apply Lp.ext
    filter_upwards [hvg, ae_mono (Measure.restrict_mono (subset_closure.trans hWcl) le_rfl) hDu0,
      Lp.coeFn_zero ℂ 2 (volume.restrict (W : Set ℂ))] with z hzv hz0 hzero
    rw [hzv, hz0, map_zero, hzero, Pi.zero_apply]
  obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (convex_ball x (r / 2)).isPreconnected hgrad0
  exact ⟨c, (W : Set ℂ), Metric.ball_mem_nhds x (half_pos hr), hv.symm.trans hc⟩

end DirichletEnergy

/-! ### Planar affine isometry and Mumford–Shah scaling invariance -/

private theorem affineIsometryEquiv_apply (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (z : ℂ) :
    e z = e.linearIsometryEquiv.toContinuousLinearEquiv z + e 0 := by simpa using e.map_vadd 0 z

private theorem measurePreserving_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    MeasurePreserving e volume volume := by
  have heq : (e : ℂ → ℂ) = (fun w ↦ w + e 0) ∘ (e.linearIsometryEquiv : ℂ → ℂ) :=
    funext fun z ↦ affineIsometryEquiv_apply e z
  rw [heq]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

/-- Precomposing with a planar affine isometry preserves the weak Dirichlet energy. -/
theorem dirichletEnergyOn_comp_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ) {Ω : Opens ℂ}
    {u : ℂ → ℝ} {s : Set ℂ} (hs : s ⊆ Ω) :
    dirichletEnergyOn (Ω.comap (⟨e, e.continuous⟩ : C(ℂ, ℂ))) (u ∘ e) (e ⁻¹' s) =
      dirichletEnergyOn Ω u s := by
  set A : ℂ ≃L[ℝ] ℂ := e.linearIsometryEquiv.toContinuousLinearEquiv
  set Ω' : Opens ℂ := Ω.comap (⟨e, e.continuous⟩ : C(ℂ, ℂ))
  by_cases hex : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D
  · obtain ⟨D, hD⟩ := hex
    have hmaps : MapsTo (fun z ↦ A z + e 0) (Ω' : Set ℂ) (Ω : Set ℂ) := fun z hz ↦ by
      dsimp only; rw [← affineIsometryEquiv_apply e z]; exact hz
    have hD' : TauCeti.HasWeakFDerivOn volume Ω' (u ∘ e)
        (fun z ↦ (D (e z)).comp (A : ℂ →L[ℝ] ℂ)) := by
      convert hD.comp_continuousLinearEquiv_add (U := Ω') A (e 0) hmaps using 1
      · funext z; exact congrArg u (affineIsometryEquiv_apply e z)
      · funext z; rw [← affineIsometryEquiv_apply e z]
    have hs' : e ⁻¹' s ⊆ (Ω' : Set ℂ) := preimage_mono hs
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD' hs',
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD hs]
    have hnorm : ∀ z : ℂ, ‖(D (e z)).comp (A : ℂ →L[ℝ] ℂ)‖ = ‖D (e z)‖ := fun z ↦
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (D (e z)) e.linearIsometryEquiv
    simp_rw [hnorm]
    exact (measurePreserving_affineIsometryEquiv e).setLIntegral_comp_preimage_emb
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun w ↦ ENNReal.ofReal (‖D w‖ ^ 2)) s
  · have hex' : ¬ ∃ D' : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω' (u ∘ e) D' := by
      rintro ⟨D', hD'⟩
      set B : ℂ ≃L[ℝ] ℂ := e.symm.linearIsometryEquiv.toContinuousLinearEquiv
      have hmaps : MapsTo (fun w ↦ B w + e.symm 0) (Ω : Set ℂ) (Ω' : Set ℂ) := fun w hw ↦ by
        change e (B w + e.symm 0) ∈ (Ω : Set ℂ)
        rw [← affineIsometryEquiv_apply e.symm w, e.apply_symm_apply]; exact hw
      have hu := hD'.comp_continuousLinearEquiv_add (U := Ω) B (e.symm 0) hmaps
      have hcomp : (fun w ↦ (u ∘ e) (B w + e.symm 0)) = u := funext fun w ↦ by
        change u (e (B w + e.symm 0)) = u w
        rw [← affineIsometryEquiv_apply e.symm w, e.apply_symm_apply]
      rw [hcomp] at hu; exact hex ⟨_, hu⟩
    rw [dirichletEnergyOn_eq_top_of_not_exists hex', dirichletEnergyOn_eq_top_of_not_exists hex]

/-- The Mumford–Shah blow-up rescaling of a function `u : ℂ → ℝ` centered at `p` at scale `r`:
`z ↦ r ^ (-1 / 2) * u (p + r * z)`. -/
noncomputable def msRescaleFun (p : ℂ) (r : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  r ^ (-(1 / 2 : ℝ)) * u (p + (r : ℂ) * z)

/-- Definitional unfolding of `MeasureTheory.msRescaleFun`. -/
theorem msRescaleFun_def (p : ℂ) (r : ℝ) (u : ℂ → ℝ) :
    msRescaleFun p r u = fun z ↦ r ^ (-(1 / 2 : ℝ)) * u (p + (r : ℂ) * z) := by rfl

@[simp]
theorem msRescaleFun_apply (p : ℂ) (r : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    msRescaleFun p r u z = r ^ (-(1 / 2 : ℝ)) * u (p + (r : ℂ) * z) := by rfl

/-- The Mumford–Shah blow-up rescaling of a planar set `K` centered at `p` at scale `r`:
`(fun z ↦ p + r * z) ⁻¹' K`. -/
def msRescaleSet (p : ℂ) (r : ℝ) (K : Set ℂ) : Set ℂ :=
  (fun z : ℂ ↦ p + (r : ℂ) * z) ⁻¹' K

/-- Definitional unfolding of `MeasureTheory.msRescaleSet`. -/
theorem msRescaleSet_def (p : ℂ) (r : ℝ) (K : Set ℂ) :
    msRescaleSet p r K = (fun z : ℂ ↦ p + (r : ℂ) * z) ⁻¹' K := by rfl

@[simp]
theorem mem_msRescaleSet {p : ℂ} {r : ℝ} {K : Set ℂ} {z : ℂ} :
    z ∈ msRescaleSet p r K ↔ p + (r : ℂ) * z ∈ K := Iff.rfl

@[simp] theorem msRescaleSet_empty (p : ℂ) (r : ℝ) : msRescaleSet p r ∅ = ∅ := by rfl

@[simp] theorem msRescaleSet_compl (p : ℂ) (r : ℝ) (K : Set ℂ) :
    msRescaleSet p r Kᶜ = (msRescaleSet p r K)ᶜ := by rfl

@[simp] theorem msRescaleSet_inter (p : ℂ) (r : ℝ) (K O : Set ℂ) :
    msRescaleSet p r (K ∩ O) = msRescaleSet p r K ∩ msRescaleSet p r O := by rfl

@[simp] theorem msRescaleSet_sdiff (p : ℂ) (r : ℝ) (K O : Set ℂ) :
    msRescaleSet p r (K \ O) = msRescaleSet p r K \ msRescaleSet p r O := by rfl

private theorem msRescale_arg_inv (p : ℂ) {r : ℝ} (hr : r ≠ 0) (w : ℂ) :
    p + (r : ℂ) * (-((r⁻¹ : ℝ) * p) + (r⁻¹ : ℝ) * w) = w := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  rw [Complex.ofReal_inv]; field_simp [hrC]; ring

private theorem msRescale_arg_inv_left (p : ℂ) {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    -((r⁻¹ : ℝ) * p) + (r⁻¹ : ℝ) * (p + (r : ℂ) * z) = z := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  rw [Complex.ofReal_inv]; field_simp [hrC]; ring

private noncomputable def msRescaleHomeomorph (p : ℂ) {r : ℝ} (hr : r ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := p + (r : ℂ) * z
  invFun w := -((r⁻¹ : ℝ) * p) + (r⁻¹ : ℝ) * w
  left_inv := msRescale_arg_inv_left p hr
  right_inv := msRescale_arg_inv p hr
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Rescaling by `(p, r)` and then by `(-r⁻¹ * p, r⁻¹)` recovers the original set. -/
theorem msRescaleSet_inv (p : ℂ) {r : ℝ} (hr : r ≠ 0) (K : Set ℂ) :
    msRescaleSet (-((r⁻¹ : ℝ) * p)) r⁻¹ (msRescaleSet p r K) = K := by
  ext w; rw [mem_msRescaleSet, mem_msRescaleSet, msRescale_arg_inv p hr w]

/-- Rescaling by `(-r⁻¹ * p, r⁻¹)` and then by `(p, r)` recovers the original set. -/
theorem msRescaleSet_inv_left (p : ℂ) {r : ℝ} (hr : r ≠ 0) (K : Set ℂ) :
    msRescaleSet p r (msRescaleSet (-((r⁻¹ : ℝ) * p)) r⁻¹ K) = K := by
  ext z; rw [mem_msRescaleSet, mem_msRescaleSet, msRescale_arg_inv_left p hr z]

/-- Rescaling `u` by `(p, r)` and then by `(-r⁻¹ * p, r⁻¹)` recovers `u` for `0 < r`. -/
theorem msRescaleFun_inv (p : ℂ) {r : ℝ} (hr : 0 < r) (u : ℂ → ℝ) :
    msRescaleFun (-((r⁻¹ : ℝ) * p)) r⁻¹ (msRescaleFun p r u) = u := funext fun w ↦ by
  simp only [msRescaleFun_apply, msRescale_arg_inv p hr.ne' w, ← mul_assoc, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le, neg_neg, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Rescaling `u` by `(-r⁻¹ * p, r⁻¹)` and then by `(p, r)` recovers `u` for `0 < r`. -/
theorem msRescaleFun_inv_left (p : ℂ) {r : ℝ} (hr : 0 < r) (u : ℂ → ℝ) :
    msRescaleFun p r (msRescaleFun (-((r⁻¹ : ℝ) * p)) r⁻¹ u) = u := funext fun z ↦ by
  simp only [msRescaleFun_apply, msRescale_arg_inv_left p hr.ne' z, ← mul_assoc,
    Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, one_mul]

/-- Rescaling a bounded planar set by any nonzero scale `r` yields a bounded set. -/
theorem isBounded_msRescaleSet (p : ℂ) {r : ℝ} (hr : r ≠ 0) {B : Set ℂ}
    (hBb : Bornology.IsBounded B) : Bornology.IsBounded (msRescaleSet p r B) := by
  have himg : msRescaleSet p r B = (fun w : ℂ ↦ -((r⁻¹ : ℝ) * p) + (r⁻¹ : ℝ) * w) '' B := by
    ext z; simp only [mem_msRescaleSet, mem_image]
    exact ⟨fun hz ↦ ⟨_, hz, msRescale_arg_inv_left p hr z⟩,
      fun ⟨w, hw, hwz⟩ ↦ hwz ▸ (msRescale_arg_inv p hr w).symm ▸ hw⟩
  rw [himg]
  exact (LipschitzWith.of_dist_le_mul (K := ⟨|r⁻¹|, abs_nonneg _⟩) fun w₁ w₂ ↦ by
    simp only [Complex.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]; exact le_rfl).isBounded_image hBb

private theorem measurePreserving_msRescale (p : ℂ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun z : ℂ ↦ p + (r : ℂ) * z) volume
      (ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℂ)) := by
  refine ⟨by fun_prop, ?_⟩
  have hsmul : Measure.map (fun z : ℂ ↦ r • z) (volume : Measure ℂ) =
      ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℂ) := by
    rw [Measure.map_addHaar_smul (volume : Measure ℂ) hr.ne', Complex.finrank_real_complex,
      abs_of_pos (inv_pos.2 (sq_pos_of_pos hr))]
  have hcomp : (fun z : ℂ ↦ p + (r : ℂ) * z) = (fun w : ℂ ↦ p + w) ∘ (fun z : ℂ ↦ r • z) :=
    funext fun z ↦ by simp [Complex.real_smul]
  rw [hcomp, ← Measure.map_map (continuous_const_add p).measurable
    (continuous_const_smul r).measurable, hsmul, Measure.map_smul,
    (measurePreserving_add_left (volume : Measure ℂ) p).map_eq]
  fun_prop

/-- Rescaling a planar set by `r > 0` scales its one-dimensional Hausdorff measure by `r⁻¹`. -/
theorem hausdorffMeasure_one_msRescaleSet (p : ℂ) {r : ℝ} (hr : 0 < r) (K : Set ℂ) :
    μH[1] (msRescaleSet p r K) = ENNReal.ofReal r⁻¹ * μH[1] K := by
  have hpre : msRescaleSet p r K = (r⁻¹ : ℝ) • ((IsometryEquiv.addLeft p) ⁻¹' K) := by
    ext z; simp only [mem_msRescaleSet, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'),
      inv_inv, mem_preimage, IsometryEquiv.addLeft_apply, Complex.real_smul]
  rw [hpre, Measure.hausdorffMeasure_smul₀ zero_le_one (inv_ne_zero hr.ne'),
    (IsometryEquiv.addLeft p).hausdorffMeasure_preimage 1 K]
  simp only [ENNReal.smul_def, smul_eq_mul, NNReal.rpow_one,
    Real.nnNorm_of_nonneg (inv_nonneg.2 hr.le), ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.2 hr.le)]

/-- Mumford–Shah rescaling of `u` and `s` at scale `r > 0` scales the planar weak Dirichlet energy
by `r⁻¹`. -/
theorem dirichletEnergyOn_rescale (p : ℂ) {r : ℝ} (hr : 0 < r) {Ω : Opens ℂ}
    {u : ℂ → ℝ} {s : Set ℂ} (hs : s ⊆ Ω) :
    dirichletEnergyOn (Ω.comap ⟨fun z : ℂ ↦ p + (r : ℂ) * z, by fun_prop⟩)
        (msRescaleFun p r u) (msRescaleSet p r s) =
      ENNReal.ofReal r⁻¹ * dirichletEnergyOn Ω u s := by
  set Φ : C(ℂ, ℂ) := ⟨fun z : ℂ ↦ p + (r : ℂ) * z, by fun_prop⟩
  set Ω' : Opens ℂ := Ω.comap Φ
  set A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ r hr.ne').toContinuousLinearEquiv
  have hΦ : ∀ z : ℂ, Φ z = A z + p := fun z ↦ by simp [Φ, A, Complex.real_smul, add_comm]
  have hsq : (r ^ (-(1 / 2 : ℝ)) * r) ^ 2 = r := by
    rw [mul_pow, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le]; norm_num
    rw [Real.rpow_neg_one, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hr.ne']
  by_cases hex : ∃ D : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω u D
  · obtain ⟨D, hD⟩ := hex
    have hmaps : MapsTo (fun z ↦ A z + p) (Ω' : Set ℂ) (Ω : Set ℂ) :=
      fun z hz ↦ by dsimp only; rw [← hΦ z]; exact hz
    have hD1 : TauCeti.HasWeakFDerivOn volume Ω' (fun z ↦ u (Φ z))
        (fun z ↦ (D (Φ z)).comp (A : ℂ →L[ℝ] ℂ)) := by
      simpa [hΦ] using hD.comp_continuousLinearEquiv_add (U := Ω') A p hmaps
    have hD2 : TauCeti.HasWeakFDerivOn volume Ω' (msRescaleFun p r u)
        (fun z ↦ (r ^ (-(1 / 2 : ℝ)) * r) • D (Φ z)) := by
      convert hD1.const_smul (r ^ (-(1 / 2 : ℝ))) using 1
      · funext z; simp [msRescaleFun_apply, Φ]
      · funext z; ext v
        simp only [Pi.smul_apply, FunLike.coe_smul, ContinuousLinearMap.comp_apply,
          smul_eq_mul, mul_assoc]
        congr 1; exact (map_smul (D (Φ z)) r v).symm
    have hs' : msRescaleSet p r s ⊆ (Ω' : Set ℂ) := preimage_mono hs
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD2 hs',
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hD hs]
    have hlint : ∫⁻ z in Φ ⁻¹' s, ENNReal.ofReal (‖D (Φ z)‖ ^ 2) ∂volume =
        ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ w in s, ENNReal.ofReal (‖D w‖ ^ 2) ∂volume := by
      have h := (measurePreserving_msRescale p hr).setLIntegral_comp_preimage_emb
        (msRescaleHomeomorph p hr.ne').toMeasurableEquiv.measurableEmbedding
        (fun w ↦ ENNReal.ofReal (‖D w‖ ^ 2)) s
      change ∫⁻ a in (fun z : ℂ ↦ p + (r : ℂ) * z) ⁻¹' s,
        ENNReal.ofReal (‖D (p + (r : ℂ) * a)‖ ^ 2) ∂volume = _
      simpa [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] using h
    have hmeasD : AEMeasurable (fun z ↦ ENNReal.ofReal (‖D (Φ z)‖ ^ 2))
        (volume.restrict (Φ ⁻¹' s)) := by
      have h1 := ((hD2.locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hs' le_rfl)).norm.pow 2).aemeasurable.ennreal_ofReal
      have hconst : (fun z ↦ ENNReal.ofReal (‖D (Φ z)‖ ^ 2)) = fun z ↦ ENNReal.ofReal r⁻¹ *
          ENNReal.ofReal (‖(r ^ (-(1 / 2 : ℝ)) * r) • D (Φ z)‖ ^ 2) := funext fun z ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsq,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      rw [hconst]; exact h1.const_mul _
    calc ∫⁻ z in msRescaleSet p r s,
            ENNReal.ofReal (‖(r ^ (-(1 / 2 : ℝ)) * r) • D (Φ z)‖ ^ 2) ∂volume
        = ∫⁻ z in Φ ⁻¹' s, ENNReal.ofReal r * ENNReal.ofReal (‖D (Φ z)‖ ^ 2) ∂volume :=
          lintegral_congr fun z ↦ by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsq, ENNReal.ofReal_mul hr.le]
      _ = ENNReal.ofReal r * ∫⁻ z in Φ ⁻¹' s, ENNReal.ofReal (‖D (Φ z)‖ ^ 2) ∂volume :=
          lintegral_const_mul'' _ hmeasD
      _ = ENNReal.ofReal r *
            (ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ w in s, ENNReal.ofReal (‖D w‖ ^ 2) ∂volume) := by
          rw [hlint]
      _ = ENNReal.ofReal r⁻¹ * ∫⁻ w in s, ENNReal.ofReal (‖D w‖ ^ 2) ∂volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hr.le, sq, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ hr.ne', one_mul]
  · have hex' :
        ¬ ∃ D' : ℂ → ℂ →L[ℝ] ℝ, TauCeti.HasWeakFDerivOn volume Ω' (msRescaleFun p r u) D' := by
      rintro ⟨D', hD'⟩
      set B : ℂ ≃L[ℝ] ℂ :=
        (LinearEquiv.smulOfNeZero ℝ ℂ r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearEquiv
      have hΦinv : ∀ w : ℂ, p + (r : ℂ) * (B w + -((r⁻¹ : ℝ) * p)) = w := fun w ↦ by
        simpa [B, Complex.real_smul, add_comm] using msRescale_arg_inv p hr.ne' w
      have hmaps' : MapsTo (fun w ↦ B w + -((r⁻¹ : ℝ) * p)) (Ω : Set ℂ) (Ω' : Set ℂ) :=
        fun w hw ↦ by change p + (r : ℂ) * (B w + -((r⁻¹ : ℝ) * p)) ∈ (Ω : Set ℂ); rwa [hΦinv w]
      have hu1 := (hD'.comp_continuousLinearEquiv_add (U := Ω) B (-((r⁻¹ : ℝ) * p))
        hmaps').const_smul (r ^ (1 / 2 : ℝ))
      have hEq : (r ^ (1 / 2 : ℝ)) •
          (fun w ↦ msRescaleFun p r u (B w + -((r⁻¹ : ℝ) * p))) = u := funext fun w ↦ by
        change r ^ (1 / 2 : ℝ) * msRescaleFun p r u (B w + -((r⁻¹ : ℝ) * p)) = u w
        rw [msRescaleFun_apply, hΦinv w, ← mul_assoc, ← Real.rpow_add hr,
          add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hEq] at hu1; exact hex ⟨_, hu1⟩
    rw [dirichletEnergyOn_eq_top_of_not_exists hex', dirichletEnergyOn_eq_top_of_not_exists hex,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hr)).ne']

/-! ### Planar Mumford–Shah energy, admissible pairs, and absolute global minimizers -/

/-- The planar Mumford–Shah energy of a pair `(u, K)` inside a region `O ⊆ ℂ`:
`E(u, K; O) = ∫_{O \ K} ‖∇u‖² + μH[1] (K ∩ O)`. -/
noncomputable def mumfordShahEnergy (u : ℂ → ℝ) (K O : Set ℂ) : ℝ≥0∞ :=
  dirichletEnergyOn (Opens.interior Kᶜ) u (O \ K) + μH[1] (K ∩ O)

/-- Definitional unfolding of `MeasureTheory.mumfordShahEnergy`. -/
theorem mumfordShahEnergy_def (u : ℂ → ℝ) (K O : Set ℂ) :
    mumfordShahEnergy u K O =
      dirichletEnergyOn (Opens.interior Kᶜ) u (O \ K) + μH[1] (K ∩ O) := by rfl

private theorem sdiff_subset_interior_compl_of_isClosed {K O : Set ℂ} (hK : IsClosed K) :
    O \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
  change O \ K ⊆ interior Kᶜ; rw [hK.isOpen_compl.interior_eq]; exact sdiff_subset_compl O K

section MumfordShahEnergy

variable {u v : ℂ → ℝ} {K O O₁ O₂ : Set ℂ}

/-- The Mumford–Shah energy is monotone with respect to the region `O`. -/
theorem mumfordShahEnergy_mono_set (hO : O₁ ⊆ O₂) :
    mumfordShahEnergy u K O₁ ≤ mumfordShahEnergy u K O₂ :=
  add_le_add (dirichletEnergyOn_mono_set (sdiff_subset_sdiff_left hO))
    (measure_mono (inter_subset_inter_right K hO))

/-- Constant functions with empty crack set have zero Mumford–Shah energy on every region. -/
@[simp] theorem mumfordShahEnergy_const_empty (c : ℝ) (O : Set ℂ) :
    mumfordShahEnergy (fun _ ↦ c) ∅ O = 0 := by
  rw [mumfordShahEnergy_def, dirichletEnergyOn_const_eq_zero _ c
    (sdiff_subset_interior_compl_of_isClosed isClosed_empty)]; simp

/-- For closed `K`, modifying `u` on a null set of `Kᶜ` preserves the Mumford–Shah energy. -/
theorem mumfordShahEnergy_congr_ae (hK : IsClosed K) (huv : u =ᵐ[volume.restrict Kᶜ] v) :
    mumfordShahEnergy u K O = mumfordShahEnergy v K O := by
  have huv' : u =ᵐ[volume.restrict (Opens.interior Kᶜ : Set ℂ)] v := by
    rwa [show (Opens.interior Kᶜ : Set ℂ) = Kᶜ from hK.isOpen_compl.interior_eq]
  rw [mumfordShahEnergy_def, mumfordShahEnergy_def,
    dirichletEnergyOn_congr_ae huv' (sdiff_subset_interior_compl_of_isClosed hK)]

/-- For closed `K`, adding a constant to `u` preserves the Mumford–Shah energy. -/
theorem mumfordShahEnergy_add_const (hK : IsClosed K) (c : ℝ) :
    mumfordShahEnergy (fun z ↦ u z + c) K O = mumfordShahEnergy u K O := by
  rw [mumfordShahEnergy_def, mumfordShahEnergy_def,
    dirichletEnergyOn_add_const _ u c (sdiff_subset_interior_compl_of_isClosed hK)]

/-- For closed `K`, negating `u` preserves the Mumford–Shah energy. -/
theorem mumfordShahEnergy_neg (hK : IsClosed K) :
    mumfordShahEnergy (-u) K O = mumfordShahEnergy u K O := by
  rw [mumfordShahEnergy_def, mumfordShahEnergy_def,
    dirichletEnergyOn_neg _ u (sdiff_subset_interior_compl_of_isClosed hK)]

/-- For closed `K`, multiplying `u` by a sign `σ` (`|σ| = 1`) preserves the Mumford–Shah energy. -/
theorem mumfordShahEnergy_smul_sign (hK : IsClosed K) {σ : ℝ} (hσ : |σ| = 1) :
    mumfordShahEnergy (fun z ↦ σ * u z) K O = mumfordShahEnergy u K O := by
  rw [mumfordShahEnergy_def, mumfordShahEnergy_def,
    dirichletEnergyOn_smul_sign _ u hσ (sdiff_subset_interior_compl_of_isClosed hK)]

/-- Planar affine isometries preserve the Mumford–Shah energy for closed crack sets `K`. -/
theorem mumfordShahEnergy_comp_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (hK : IsClosed K) :
    mumfordShahEnergy (u ∘ e) (e ⁻¹' K) (e ⁻¹' O) = mumfordShahEnergy u K O := by
  have hOeq : Opens.interior (e ⁻¹' K)ᶜ =
      (Opens.interior Kᶜ).comap (⟨e, e.continuous⟩ : C(ℂ, ℂ)) := by
    ext z; simp [hK.isOpen_compl.interior_eq, (hK.preimage e.continuous).isOpen_compl.interior_eq]
  have hH : μH[1] (e ⁻¹' (K ∩ O)) = μH[1] (K ∩ O) :=
    e.toIsometryEquiv.hausdorffMeasure_preimage 1 (K ∩ O)
  rw [mumfordShahEnergy_def, mumfordShahEnergy_def, hOeq, ← preimage_sdiff, ← preimage_inter,
    dirichletEnergyOn_comp_affineIsometryEquiv e (sdiff_subset_interior_compl_of_isClosed hK), hH]

/-- Mumford–Shah rescaling at scale `r > 0` scales the Mumford–Shah energy by `r⁻¹`. -/
theorem mumfordShahEnergy_rescale (p : ℂ) {r : ℝ} (hr : 0 < r) (hK : IsClosed K) :
    mumfordShahEnergy (msRescaleFun p r u) (msRescaleSet p r K) (msRescaleSet p r O) =
      ENNReal.ofReal r⁻¹ * mumfordShahEnergy u K O := by
  set Φ : C(ℂ, ℂ) := ⟨fun z : ℂ ↦ p + (r : ℂ) * z, by fun_prop⟩
  have hK' : IsClosed (msRescaleSet p r K) := hK.preimage Φ.continuous
  have hOeq : Opens.interior (msRescaleSet p r K)ᶜ = (Opens.interior Kᶜ).comap Φ := by
    ext z; simp [Φ, hK.isOpen_compl.interior_eq, hK'.isOpen_compl.interior_eq]
  rw [mumfordShahEnergy_def, mumfordShahEnergy_def, hOeq, ← msRescaleSet_sdiff,
    ← msRescaleSet_inter, dirichletEnergyOn_rescale p hr
      (sdiff_subset_interior_compl_of_isClosed hK),
    hausdorffMeasure_one_msRescaleSet p hr (K ∩ O), mul_add]

end MumfordShahEnergy

/-- Admissibility of a pair `(u, K)` for the planar Mumford–Shah problem: `K` is closed,
`u ∈ W^{1,2}_loc(ℂ \ K)`, and `mumfordShahEnergy u K B < ⊤` on every bounded open set `B`. -/
def IsMSAdmissible (u : ℂ → ℝ) (K : Set ℂ) : Prop :=
  IsClosed K ∧ TauCeti.MemWkpLoc 2 Kᶜ 1 u ∧
    ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B → mumfordShahEnergy u K B < ⊤

/-- Definitional unfolding of `MeasureTheory.IsMSAdmissible`. -/
theorem isMSAdmissible_def (u : ℂ → ℝ) (K : Set ℂ) :
    IsMSAdmissible u K ↔
      IsClosed K ∧ TauCeti.MemWkpLoc 2 Kᶜ 1 u ∧
        ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B → mumfordShahEnergy u K B < ⊤ := Iff.rfl

section Admissible

variable {u v w : ℂ → ℝ} {K J L B B₁ B₂ : Set ℂ}

theorem isMSAdmissible_iff :
    IsMSAdmissible u K ↔
      IsClosed K ∧ TauCeti.MemWkpLoc 2 Kᶜ 1 u ∧
        ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B → mumfordShahEnergy u K B < ⊤ := Iff.rfl

/-- The crack set of a Mumford–Shah admissible pair is closed. -/
theorem IsMSAdmissible.isClosed (h : IsMSAdmissible u K) : IsClosed K := h.1

/-- The function of a Mumford–Shah admissible pair belongs to `W^{1,2}_loc(ℂ \ K)`. -/
theorem IsMSAdmissible.memWkpLoc (h : IsMSAdmissible u K) : TauCeti.MemWkpLoc 2 Kᶜ 1 u := h.2.1

/-- A Mumford–Shah admissible pair has finite energy on every bounded open set `B`. -/
theorem IsMSAdmissible.mumfordShahEnergy_lt_top (h : IsMSAdmissible u K)
    (hBo : IsOpen B) (hBb : Bornology.IsBounded B) : mumfordShahEnergy u K B < ⊤ := h.2.2 B hBo hBb

/-- A Mumford–Shah admissible pair has finite weak Dirichlet energy on `B \ K` for every bounded
open set `B`. -/
theorem IsMSAdmissible.dirichletEnergyOn_lt_top (h : IsMSAdmissible u K)
    (hBo : IsOpen B) (hBb : Bornology.IsBounded B) :
    dirichletEnergyOn (Opens.interior Kᶜ) u (B \ K) < ⊤ :=
  lt_of_le_of_lt le_self_add (h.mumfordShahEnergy_lt_top hBo hBb)

/-- The crack set of a Mumford–Shah admissible pair has finite `μH[1]`-measure inside every bounded
open set `B`. -/
theorem IsMSAdmissible.hausdorffMeasure_inter_lt_top (h : IsMSAdmissible u K)
    (hBo : IsOpen B) (hBb : Bornology.IsBounded B) : μH[1] (K ∩ B) < ⊤ :=
  lt_of_le_of_lt le_add_self (h.mumfordShahEnergy_lt_top hBo hBb)

/-- The crack set of any Mumford–Shah admissible pair has zero planar Lebesgue measure. -/
theorem IsMSAdmissible.volume_eq_zero (h : IsMSAdmissible u K) : volume K = 0 := by
  have hcov : K = ⋃ n : ℕ, K ∩ Metric.ball (0 : ℂ) (n + 1) := by
    ext z; simp only [mem_iUnion, mem_inter_iff, Metric.mem_ball, dist_zero_right]
    refine ⟨fun hz ↦ ?_, fun ⟨_, hz, _⟩ ↦ hz⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖; exact ⟨n, hz, by linarith⟩
  rw [hcov]
  exact measure_iUnion_null fun _ ↦ volume_eq_zero_of_hausdorffMeasure_one_ne_top
    (h.hausdorffMeasure_inter_lt_top Metric.isOpen_ball Metric.isBounded_ball).ne

/-- Every constant function paired with the empty crack set is Mumford–Shah admissible. -/
@[simp] theorem isMSAdmissible_const_empty (c : ℝ) : IsMSAdmissible (fun _ ↦ c) ∅ :=
  ⟨isClosed_empty, TauCeti.memWkpLoc_const c, fun _ _ _ ↦ by simp⟩

/-- Modifying `u` on a Lebesgue-null subset of `Kᶜ` preserves Mumford–Shah admissibility. -/
theorem IsMSAdmissible.congr_ae (h : IsMSAdmissible u K) (huv : u =ᵐ[volume.restrict Kᶜ] v) :
    IsMSAdmissible v K :=
  ⟨h.isClosed, h.memWkpLoc.congr_ae huv, fun _ hBo hBb ↦ by
    rw [← mumfordShahEnergy_congr_ae h.isClosed huv]; exact h.mumfordShahEnergy_lt_top hBo hBb⟩

/-- Adding a real constant to `u` preserves Mumford–Shah admissibility. -/
theorem IsMSAdmissible.add_const (h : IsMSAdmissible u K) (c : ℝ) :
    IsMSAdmissible (fun z ↦ u z + c) K :=
  ⟨h.isClosed, h.memWkpLoc.add (TauCeti.memWkpLoc_const c), fun _ hBo hBb ↦ by
    rw [mumfordShahEnergy_add_const h.isClosed c]; exact h.mumfordShahEnergy_lt_top hBo hBb⟩

/-- Negating `u` preserves Mumford–Shah admissibility. -/
theorem IsMSAdmissible.neg (h : IsMSAdmissible u K) : IsMSAdmissible (-u) K :=
  ⟨h.isClosed, h.memWkpLoc.neg, fun _ hBo hBb ↦ by
    rw [mumfordShahEnergy_neg h.isClosed]; exact h.mumfordShahEnergy_lt_top hBo hBb⟩

/-- Multiplying `u` by a sign `σ : ℝ` (`|σ| = 1`) preserves Mumford–Shah admissibility. -/
theorem IsMSAdmissible.smul_sign (h : IsMSAdmissible u K) {σ : ℝ} (hσ : |σ| = 1) :
    IsMSAdmissible (fun z ↦ σ * u z) K :=
  ⟨h.isClosed, h.memWkpLoc.const_smul σ, fun _ hBo hBb ↦ by
    rw [mumfordShahEnergy_smul_sign h.isClosed hσ]; exact h.mumfordShahEnergy_lt_top hBo hBb⟩

/-- Precomposition with a planar affine isometry preserves Mumford–Shah admissibility. -/
theorem IsMSAdmissible.comp_affineIsometryEquiv (h : IsMSAdmissible u K) (e : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    IsMSAdmissible (u ∘ e) (e ⁻¹' K) := by
  set A : ℂ ≃L[ℝ] ℂ := e.linearIsometryEquiv.toContinuousLinearEquiv
  refine ⟨h.isClosed.preimage e.continuous, ?_, fun B hBo hBb ↦ ?_⟩
  · have hmaps : MapsTo (fun z ↦ A z + e 0) (e ⁻¹' K)ᶜ Kᶜ := fun z hz ↦ by
      dsimp only; rw [← affineIsometryEquiv_apply e z]; exact hz
    have hcomp := h.memWkpLoc.comp_continuousLinearEquiv_add A (e 0) hmaps
    have heq : (fun z ↦ u (A z + e 0)) = u ∘ e :=
      funext fun z ↦ congrArg u (affineIsometryEquiv_apply e z).symm
    rwa [heq] at hcomp
  · rw [← e.injective.preimage_image B, mumfordShahEnergy_comp_affineIsometryEquiv e h.isClosed]
    exact h.mumfordShahEnergy_lt_top (e.toHomeomorph.isOpenMap B hBo)
      (e.isometry.lipschitzWith.isBounded_image hBb)

/-- Mumford–Shah blow-up rescaling at center `p` and scale `r > 0` preserves admissibility. -/
theorem IsMSAdmissible.rescale (h : IsMSAdmissible u K) (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsMSAdmissible (msRescaleFun p r u) (msRescaleSet p r K) := by
  set A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ r hr.ne').toContinuousLinearEquiv
  have hΦ : ∀ z : ℂ, p + (r : ℂ) * z = A z + p := fun z ↦ by simp [A, Complex.real_smul, add_comm]
  refine ⟨h.isClosed.preimage (by fun_prop), ?_, fun B hBo hBb ↦ ?_⟩
  · have hmaps : MapsTo (fun z ↦ A z + p) (msRescaleSet p r K)ᶜ Kᶜ := fun z hz ↦ by
      simpa [mem_msRescaleSet, hΦ z] using hz
    have hcomp := (h.memWkpLoc.comp_continuousLinearEquiv_add A p hmaps).const_smul
      (r ^ (-(1 / 2 : ℝ)))
    have heq : (r ^ (-(1 / 2 : ℝ))) • (fun z ↦ u (A z + p)) = msRescaleFun p r u :=
      funext fun z ↦ by simp [msRescaleFun_apply, hΦ z]
    rwa [heq] at hcomp
  · rw [← msRescaleSet_inv_left p hr.ne' B, mumfordShahEnergy_rescale p hr h.isClosed]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (h.mumfordShahEnergy_lt_top (hBo.preimage (by fun_prop))
        (isBounded_msRescaleSet (-((r⁻¹ : ℝ) * p)) (inv_ne_zero hr.ne') hBb))

/-- Two pairs `(u, K)` and `(v, J)` agree outside a compact subset of `B` when there exists a
compact `C ⊆ B` with `J \ C = K \ C` and `v = u` almost everywhere on `Cᶜ \ K`. -/
def AgreesOutsideCompactIn (u : ℂ → ℝ) (K : Set ℂ) (v : ℂ → ℝ) (J : Set ℂ) (B : Set ℂ) : Prop :=
  ∃ C : Set ℂ, IsCompact C ∧ C ⊆ B ∧ J \ C = K \ C ∧ v =ᵐ[volume.restrict (Cᶜ \ K)] u

/-- Definitional unfolding of `MeasureTheory.AgreesOutsideCompactIn`. -/
theorem agreesOutsideCompactIn_def (u : ℂ → ℝ) (K : Set ℂ) (v : ℂ → ℝ) (J : Set ℂ) (B : Set ℂ) :
    AgreesOutsideCompactIn u K v J B ↔
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ B ∧ J \ C = K \ C ∧ v =ᵐ[volume.restrict (Cᶜ \ K)] u := Iff.rfl

theorem agreesOutsideCompactIn_iff :
    AgreesOutsideCompactIn u K v J B ↔
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ B ∧ J \ C = K \ C ∧ v =ᵐ[volume.restrict (Cᶜ \ K)] u := Iff.rfl

@[simp] theorem agreesOutsideCompactIn_refl (u : ℂ → ℝ) (K B : Set ℂ) :
    AgreesOutsideCompactIn u K u K B := ⟨∅, isCompact_empty, empty_subset B, rfl, EventuallyEq.rfl⟩

/-- Symmetry of `MeasureTheory.AgreesOutsideCompactIn`. -/
theorem AgreesOutsideCompactIn.symm (h : AgreesOutsideCompactIn u K v J B) :
    AgreesOutsideCompactIn v J u K B := by
  obtain ⟨C, hCc, hCB, hJK, huv⟩ := h
  have hdom : Cᶜ \ J = Cᶜ \ K := by
    ext z; simp only [Set.mem_sdiff, mem_compl_iff]
    exact ⟨fun ⟨hzC, hzJ⟩ ↦ ⟨hzC, fun hzK ↦ hzJ (hJK.symm.subset ⟨hzK, hzC⟩).1⟩,
      fun ⟨hzC, hzK⟩ ↦ ⟨hzC, fun hzJ ↦ hzK (hJK.subset ⟨hzJ, hzC⟩).1⟩⟩
  exact ⟨C, hCc, hCB, hJK.symm, hdom ▸ huv.symm⟩

/-- Transitivity of `MeasureTheory.AgreesOutsideCompactIn`. -/
theorem AgreesOutsideCompactIn.trans (h₁ : AgreesOutsideCompactIn u K v J B)
    (h₂ : AgreesOutsideCompactIn v J w L B) : AgreesOutsideCompactIn u K w L B := by
  obtain ⟨C₁, hC₁c, hC₁B, hJK, huv⟩ := h₁
  obtain ⟨C₂, hC₂c, hC₂B, hLJ, hvw⟩ := h₂
  refine ⟨C₁ ∪ C₂, hC₁c.union hC₂c, union_subset hC₁B hC₂B, ?_, ?_⟩
  · ext z; simp only [Set.mem_sdiff, mem_union, not_or]
    exact ⟨fun ⟨hzL, hz₁, hz₂⟩ ↦ ⟨(hJK.subset ⟨(hLJ.subset ⟨hzL, hz₂⟩).1, hz₁⟩).1, hz₁, hz₂⟩,
      fun ⟨hzK, hz₁, hz₂⟩ ↦ ⟨(hLJ.symm.subset ⟨(hJK.symm.subset ⟨hzK, hz₁⟩).1, hz₂⟩).1, hz₁, hz₂⟩⟩
  · have hsub1 : (C₁ ∪ C₂)ᶜ \ K ⊆ C₁ᶜ \ K :=
      sdiff_subset_sdiff_left (compl_subset_compl.2 subset_union_left)
    have hsub2 : (C₁ ∪ C₂)ᶜ \ K ⊆ C₂ᶜ \ J := fun z ⟨hzC, hzK⟩ ↦
      ⟨fun h ↦ hzC (Or.inr h), fun hzJ ↦ hzK (hJK.subset ⟨hzJ, fun h ↦ hzC (Or.inl h)⟩).1⟩
    exact Filter.EventuallyEq.trans
      (ae_mono (Measure.restrict_mono hsub2 le_rfl) hvw)
      (ae_mono (Measure.restrict_mono hsub1 le_rfl) huv)

/-- Monotonicity of `MeasureTheory.AgreesOutsideCompactIn` in the ambient set `B`. -/
theorem AgreesOutsideCompactIn.mono (h : AgreesOutsideCompactIn u K v J B₁) (hB : B₁ ⊆ B₂) :
    AgreesOutsideCompactIn u K v J B₂ :=
  let ⟨C, hCc, hCB, hJK, huv⟩ := h; ⟨C, hCc, hCB.trans hB, hJK, huv⟩

/-- An **absolute global minimizer** of the planar Mumford–Shah functional: an admissible pair
`(u, K)` minimizing `mumfordShahEnergy` on every bounded open set `B` against all admissible
competitors `(v, J)` agreeing with `(u, K)` outside a compact subset of `B`. -/
def IsAbsoluteGlobalMinimizer (u : ℂ → ℝ) (K : Set ℂ) : Prop :=
  IsMSAdmissible u K ∧
    ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
      ∀ v J, IsMSAdmissible v J → AgreesOutsideCompactIn u K v J B →
        mumfordShahEnergy u K B ≤ mumfordShahEnergy v J B

/-- Definitional unfolding of `MeasureTheory.IsAbsoluteGlobalMinimizer`. -/
theorem isAbsoluteGlobalMinimizer_def (u : ℂ → ℝ) (K : Set ℂ) :
    IsAbsoluteGlobalMinimizer u K ↔
      IsMSAdmissible u K ∧
        ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
          ∀ v J, IsMSAdmissible v J → AgreesOutsideCompactIn u K v J B →
            mumfordShahEnergy u K B ≤ mumfordShahEnergy v J B := Iff.rfl

theorem isAbsoluteGlobalMinimizer_iff :
    IsAbsoluteGlobalMinimizer u K ↔
      IsMSAdmissible u K ∧
        ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
          ∀ v J, IsMSAdmissible v J → AgreesOutsideCompactIn u K v J B →
            mumfordShahEnergy u K B ≤ mumfordShahEnergy v J B := Iff.rfl

/-- Every absolute global minimizer is Mumford–Shah admissible. -/
theorem IsAbsoluteGlobalMinimizer.isMSAdmissible (h : IsAbsoluteGlobalMinimizer u K) :
    IsMSAdmissible u K := h.1

/-- The crack set of any absolute global minimizer is closed. -/
theorem IsAbsoluteGlobalMinimizer.isClosed (h : IsAbsoluteGlobalMinimizer u K) :
    IsClosed K := h.1.isClosed

/-- Every absolute global minimizer belongs to `W^{1,2}_loc(ℂ \ K)`. -/
theorem IsAbsoluteGlobalMinimizer.memWkpLoc (h : IsAbsoluteGlobalMinimizer u K) :
    TauCeti.MemWkpLoc 2 Kᶜ 1 u := h.1.memWkpLoc

/-- Energy comparison inequality for an absolute global minimizer against any admissible compact
perturbation in a bounded open set `B`. -/
theorem IsAbsoluteGlobalMinimizer.energy_le (h : IsAbsoluteGlobalMinimizer u K)
    (hBo : IsOpen B) (hBb : Bornology.IsBounded B) (hvJ : IsMSAdmissible v J)
    (hagree : AgreesOutsideCompactIn u K v J B) :
    mumfordShahEnergy u K B ≤ mumfordShahEnergy v J B := h.2 B hBo hBb v J hvJ hagree

/-- Every constant function with empty crack set is an absolute global minimizer of the planar
Mumford–Shah functional. -/
@[simp] theorem isAbsoluteGlobalMinimizer_const_empty (c : ℝ) :
    IsAbsoluteGlobalMinimizer (fun _ ↦ c) ∅ :=
  ⟨isMSAdmissible_const_empty c, fun _ _ _ _ _ _ _ ↦ by rw [mumfordShahEnergy_const_empty]; simp⟩

end Admissible

/-! ### Normalized crack sets and Dirichlet Mumford–Shah minimizers -/

/-- A planar set `K` is **normalized** (reduced) if it is closed and every open ball centered at a
point of `K` meets `K` in a set of positive one-dimensional Hausdorff measure. -/
def IsNormalizedSet (K : Set ℂ) : Prop :=
  IsClosed K ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → 0 < μH[1] (K ∩ Metric.ball x r)

/-- Definitional unfolding of `MeasureTheory.IsNormalizedSet`. -/
theorem isNormalizedSet_def (K : Set ℂ) :
    IsNormalizedSet K ↔
      IsClosed K ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → 0 < μH[1] (K ∩ Metric.ball x r) := Iff.rfl

theorem isNormalizedSet_iff {K : Set ℂ} :
    IsNormalizedSet K ↔
      IsClosed K ∧ ∀ x ∈ K, ∀ r : ℝ, 0 < r → 0 < μH[1] (K ∩ Metric.ball x r) := Iff.rfl

/-- Every normalized set is closed. -/
theorem IsNormalizedSet.isClosed {K : Set ℂ} (hK : IsNormalizedSet K) : IsClosed K := hK.1

/-- Every open ball centered at a point of a normalized set `K` meets `K` in positive `μH[1]`. -/
theorem IsNormalizedSet.hausdorffMeasure_inter_ball_pos {K : Set ℂ} (hK : IsNormalizedSet K)
    {x : ℂ} (hx : x ∈ K) {r : ℝ} (hr : 0 < r) : 0 < μH[1] (K ∩ Metric.ball x r) := hK.2 x hx r hr

/-- The empty set is vacuously normalized. -/
@[simp] theorem isNormalizedSet_empty : IsNormalizedSet (∅ : Set ℂ) :=
  ⟨isClosed_empty, fun _ hx ↦ hx.elim⟩

private theorem piecewise_classical_eq (B : Set ℂ) [DecidablePred (· ∈ B)] (u g : ℂ → ℝ) :
    @Set.piecewise ℂ (fun _ ↦ ℝ) B u g (Classical.decPred (· ∈ B)) = Set.piecewise B u g :=
  funext fun _ ↦ by simp only [Set.piecewise]; split_ifs <;> rfl

/-- The Mumford–Shah energy for the Dirichlet problem on `B` with exterior boundary datum `g`:
the Dirichlet energy of `Set.piecewise B u g` on `B \ K` plus `μH[1] K`. -/
noncomputable def msDirichletEnergy (B : Set ℂ) (g u : ℂ → ℝ) (K : Set ℂ) : ℝ≥0∞ :=
  let _ := Classical.decPred (· ∈ B)
  dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B u g) (B \ K) + μH[1] K

/-- Definitional unfolding of `MeasureTheory.msDirichletEnergy`. -/
theorem msDirichletEnergy_def (B : Set ℂ) [DecidablePred (· ∈ B)] (g u : ℂ → ℝ) (K : Set ℂ) :
    msDirichletEnergy B g u K =
      dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B u g) (B \ K) + μH[1] K := by
  unfold msDirichletEnergy; dsimp only; rw [piecewise_classical_eq]

/-- Admissibility for the Dirichlet Mumford–Shah problem on `B` with boundary datum `g`:
`K` is closed and contained in `closure B`, the piecewise extension `Set.piecewise B u g` belongs
to `W^{1,2}_loc(ℂ \ K)`, and `msDirichletEnergy B g u K < ⊤`. -/
def IsMSDirichletAdmissible (B : Set ℂ) (g u : ℂ → ℝ) (K : Set ℂ) : Prop :=
  let _ := Classical.decPred (· ∈ B)
  IsClosed K ∧ K ⊆ closure B ∧ TauCeti.MemWkpLoc 2 Kᶜ 1 (Set.piecewise B u g) ∧
    msDirichletEnergy B g u K < ⊤

/-- Definitional unfolding of `MeasureTheory.IsMSDirichletAdmissible`. -/
theorem isMSDirichletAdmissible_def (B : Set ℂ) [DecidablePred (· ∈ B)]
    (g u : ℂ → ℝ) (K : Set ℂ) :
    IsMSDirichletAdmissible B g u K ↔
      IsClosed K ∧ K ⊆ closure B ∧ TauCeti.MemWkpLoc 2 Kᶜ 1 (Set.piecewise B u g) ∧
        msDirichletEnergy B g u K < ⊤ := by
  unfold IsMSDirichletAdmissible; dsimp only; rw [piecewise_classical_eq]

section DirichletMinimizer

variable {B K J : Set ℂ} {g u v : ℂ → ℝ}

theorem isMSDirichletAdmissible_iff [DecidablePred (· ∈ B)] :
    IsMSDirichletAdmissible B g u K ↔
      IsClosed K ∧ K ⊆ closure B ∧ TauCeti.MemWkpLoc 2 Kᶜ 1 (Set.piecewise B u g) ∧
        msDirichletEnergy B g u K < ⊤ := isMSDirichletAdmissible_def B g u K

/-- The crack set of a Dirichlet Mumford–Shah admissible pair is closed. -/
theorem IsMSDirichletAdmissible.isClosed (h : IsMSDirichletAdmissible B g u K) : IsClosed K :=
  let _ := Classical.decPred (· ∈ B); (isMSDirichletAdmissible_iff.1 h).1

/-- The crack set of a Dirichlet Mumford–Shah admissible pair on `B` lies in `closure B`. -/
theorem IsMSDirichletAdmissible.subset_closure (h : IsMSDirichletAdmissible B g u K) :
    K ⊆ closure B :=
  let _ := Classical.decPred (· ∈ B); (isMSDirichletAdmissible_iff.1 h).2.1

/-- The piecewise extension of a Dirichlet admissible pair belongs to `W^{1,2}_loc(ℂ \ K)`. -/
theorem IsMSDirichletAdmissible.memWkpLoc [DecidablePred (· ∈ B)]
    (h : IsMSDirichletAdmissible B g u K) : TauCeti.MemWkpLoc 2 Kᶜ 1 (Set.piecewise B u g) :=
  (isMSDirichletAdmissible_iff.1 h).2.2.1

/-- A Dirichlet Mumford–Shah admissible pair has finite Dirichlet Mumford–Shah energy. -/
theorem IsMSDirichletAdmissible.msDirichletEnergy_lt_top (h : IsMSDirichletAdmissible B g u K) :
    msDirichletEnergy B g u K < ⊤ :=
  let _ := Classical.decPred (· ∈ B); (isMSDirichletAdmissible_iff.1 h).2.2.2

/-- The crack set of any Dirichlet Mumford–Shah admissible pair has finite `μH[1]`-measure. -/
theorem IsMSDirichletAdmissible.hausdorffMeasure_lt_top (h : IsMSDirichletAdmissible B g u K) :
    μH[1] K < ⊤ := by
  classical
  have hlt := h.msDirichletEnergy_lt_top; rw [msDirichletEnergy_def] at hlt
  exact lt_of_le_of_lt le_add_self hlt

/-- A minimizer of the Dirichlet Mumford–Shah problem on `B` with boundary datum `g`. -/
def IsMSDirichletMinimizer (B : Set ℂ) (g u : ℂ → ℝ) (K : Set ℂ) : Prop :=
  IsMSDirichletAdmissible B g u K ∧
    ∀ v J, IsMSDirichletAdmissible B g v J →
      msDirichletEnergy B g u K ≤ msDirichletEnergy B g v J

/-- Definitional unfolding of `MeasureTheory.IsMSDirichletMinimizer`. -/
theorem isMSDirichletMinimizer_def (B : Set ℂ) (g u : ℂ → ℝ) (K : Set ℂ) :
    IsMSDirichletMinimizer B g u K ↔
      IsMSDirichletAdmissible B g u K ∧
        ∀ v J, IsMSDirichletAdmissible B g v J →
          msDirichletEnergy B g u K ≤ msDirichletEnergy B g v J := Iff.rfl

theorem isMSDirichletMinimizer_iff :
    IsMSDirichletMinimizer B g u K ↔
      IsMSDirichletAdmissible B g u K ∧
        ∀ v J, IsMSDirichletAdmissible B g v J →
          msDirichletEnergy B g u K ≤ msDirichletEnergy B g v J := Iff.rfl

/-- Every Dirichlet Mumford–Shah minimizer is Dirichlet admissible. -/
theorem IsMSDirichletMinimizer.isMSDirichletAdmissible (h : IsMSDirichletMinimizer B g u K) :
    IsMSDirichletAdmissible B g u K := h.1

/-- Energy comparison inequality for a Dirichlet Mumford–Shah minimizer against any Dirichlet
admissible competitor `(v, J)` on `(B, g)`. -/
theorem IsMSDirichletMinimizer.energy_le (h : IsMSDirichletMinimizer B g u K)
    (hvJ : IsMSDirichletAdmissible B g v J) :
    msDirichletEnergy B g u K ≤ msDirichletEnergy B g v J := h.2 v J hvJ

/-- A Dirichlet Mumford–Shah minimizer whose crack set `K` is normalized. -/
def IsNormalizedMSDirichletMinimizer (B : Set ℂ) (g u : ℂ → ℝ) (K : Set ℂ) : Prop :=
  IsNormalizedSet K ∧ IsMSDirichletMinimizer B g u K

/-- Definitional unfolding of `MeasureTheory.IsNormalizedMSDirichletMinimizer`. -/
theorem isNormalizedMSDirichletMinimizer_def (B : Set ℂ) (g u : ℂ → ℝ) (K : Set ℂ) :
    IsNormalizedMSDirichletMinimizer B g u K ↔
      IsNormalizedSet K ∧ IsMSDirichletMinimizer B g u K := Iff.rfl

theorem isNormalizedMSDirichletMinimizer_iff :
    IsNormalizedMSDirichletMinimizer B g u K ↔
      IsNormalizedSet K ∧ IsMSDirichletMinimizer B g u K := Iff.rfl

/-- The crack set of a normalized Dirichlet Mumford–Shah minimizer is normalized. -/
theorem IsNormalizedMSDirichletMinimizer.isNormalizedSet
    (h : IsNormalizedMSDirichletMinimizer B g u K) : IsNormalizedSet K := h.1

/-- Every normalized Dirichlet Mumford–Shah minimizer is a Dirichlet Mumford–Shah minimizer. -/
theorem IsNormalizedMSDirichletMinimizer.isMSDirichletMinimizer
    (h : IsNormalizedMSDirichletMinimizer B g u K) : IsMSDirichletMinimizer B g u K := h.2

end DirichletMinimizer

end MeasureTheory
