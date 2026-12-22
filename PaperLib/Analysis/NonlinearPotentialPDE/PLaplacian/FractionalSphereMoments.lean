module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Pointwise Fractional `p`-Laplacian, Spherical Beta Moments, and Mean-Value Constants

This module defines the principal-value fractional `p`-Laplacian `-(-\Delta)_p^s` and its
asymptotic mean-value expansions `\mathcal{M}_r^{s,p}`, `\mathcal{M}_{r,1}^p`, and
`\mathcal{M}_{r,2}^p`, computes the exact directional Beta moments on the unit sphere of any
finite-dimensional real inner product space `E`, and establishes the `p = 2` bridge to
`TauCeti.RealFracSobolev.fracLaplacianPointwise`.

## Main declarations

* `PDE.negFracPLaplacianPV`, `PDE.fracPLaplacianPV`,
  `PDE.symmSecondDiffPLap`.
* `PDE.unitSphereProjMoment`, `PDE.unitSphereProjMoment_eq_integral`,
  `PDE.unitSphereProjMoment_eq_one_of_finrank_eq_one`,
  `PDE.integral_uniformSphereMeasure_of_finrank_eq_one`,
  `PDE.unitSphereProjMoment_eq_beta_div`, `PDE.unitSphereProjMoment_pos`,
  `PDE.integrable_abs_inner_rpow_uniformSphereMeasure`,
  `PDE.integral_abs_inner_rpow_uniformSphereMeasure`.
* `PDE.kappaPLap`, `PDE.asympExpPLapConst`, `PDE.asympExpFracPLapConst`,
  `PDE.asympExpFracPLap`, `PDE.asympExpPLapSphere`,
  `PDE.asympExpPLapBall`,
  `PDE.asympExpPLapSphere_eq_of_finrank_eq_one`, `PDE.asympExpPLapSphere_eq_real`,
  `PDE.fracLaplacianPointwise_eq_kernelConst_mul_fracPLaplacianPV`,
  `PDE.fracLaplacianPointwise_eq_kernelConst_mul_fracPLaplacianPV_of_hasCompactSupport`.

## Formalization notes

None.

## References

* Félix del Teso, María Medina, Pablo Ochoa, *Higher-order asymptotic expansions and finite
  difference schemes for the fractional p-Laplacian*, arXiv:2303.02502 (2023) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Real Topology

namespace PDE

open TauCeti.PDE

/-! ### Pointwise fractional `p`-Laplacian and symmetric second differences -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Principal-value negated fractional `p`-Laplacian `-(-\Delta)_p^s \varphi(x)` defined as
the limit as `\varepsilon \to 0^+` of the exterior integral of
`J_p(\varphi(x+y)-\varphi(x)) / \|y\|^{d+sp}`. -/
def negFracPLaplacianPV (s p : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
    ∫ y in (Metric.ball (0 : E) ε)ᶜ,
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)

/-- Definitional unfolding of `negFracPLaplacianPV`. -/
theorem negFracPLaplacianPV_def (s p : ℝ) (φ : E → ℝ) (x : E) :
    negFracPLaplacianPV s p φ x = Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
      ∫ y in (Metric.ball (0 : E) ε)ᶜ,
        pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) := by
  rfl

/-- Principal-value fractional `p`-Laplacian
`(-\Delta)_p^s \varphi(x) = -(-(-\Delta)_p^s \varphi(x))`. -/
def fracPLaplacianPV (s p : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  -negFracPLaplacianPV s p φ x

/-- Definitional unfolding of `fracPLaplacianPV`. -/
theorem fracPLaplacianPV_def (s p : ℝ) (φ : E → ℝ) (x : E) :
    fracPLaplacianPV s p φ x = -negFracPLaplacianPV s p φ x := by
  rfl

@[simp]
theorem negFracPLaplacianPV_const (s p c : ℝ) (x : E) :
    negFracPLaplacianPV s p (fun _ : E ↦ c) x = 0 := by
  simp [negFracPLaplacianPV_def, tendsto_const_nhds.limUnder_eq]

@[simp]
theorem negFracPLaplacianPV_zero (s p : ℝ) (x : E) :
    negFracPLaplacianPV s p (0 : E → ℝ) x = 0 :=
  negFracPLaplacianPV_const s p 0 x

@[simp]
theorem negFracPLaplacianPV_add_const (s p : ℝ) (φ : E → ℝ) (c : ℝ) (x : E) :
    negFracPLaplacianPV s p (fun y ↦ φ y + c) x = negFracPLaplacianPV s p φ x := by
  simp [negFracPLaplacianPV_def]

@[simp]
theorem fracPLaplacianPV_const (s p c : ℝ) (x : E) :
    fracPLaplacianPV s p (fun _ : E ↦ c) x = 0 := by
  simp [fracPLaplacianPV_def]

@[simp]
theorem fracPLaplacianPV_zero (s p : ℝ) (x : E) :
    fracPLaplacianPV s p (0 : E → ℝ) x = 0 := by
  simp [fracPLaplacianPV_def]

@[simp]
theorem fracPLaplacianPV_add_const (s p : ℝ) (φ : E → ℝ) (c : ℝ) (x : E) :
    fracPLaplacianPV s p (fun y ↦ φ y + c) x = fracPLaplacianPV s p φ x := by
  simp [fracPLaplacianPV_def]

theorem negFracPLaplacianPV_neg_of_tendsto {s p : ℝ} {φ : E → ℝ} {x : E} {L : ℝ}
    (hL : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 L)) :
    negFracPLaplacianPV s p (-φ) x = -negFracPLaplacianPV s p φ x := by
  have heq : (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
      pLaplaceVec p ((-φ) (x + y) - (-φ) x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) =
      fun ε : ℝ ↦ -(∫ y in (Metric.ball (0 : E) ε)ᶜ,
        pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) := by
    ext ε
    simp_rw [Pi.neg_apply, neg_sub_neg, ← neg_sub (φ (x + _)) (φ x), pLaplaceVec_neg, neg_div,
      integral_neg]
  have hL' : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
      pLaplaceVec p ((-φ) (x + y) - (-φ) x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 (-L)) := heq ▸ hL.neg
  rw [negFracPLaplacianPV_def, negFracPLaplacianPV_def, hL'.limUnder_eq, hL.limUnder_eq]

theorem negFracPLaplacianPV_const_smul_of_pos_of_tendsto {s p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    {φ : E → ℝ} {x : E} {L : ℝ}
    (hL : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 L)) :
    negFracPLaplacianPV s p (c • φ) x = c ^ (p - 1) * negFracPLaplacianPV s p φ x := by
  have hsub (y : E) : pLaplaceVec p ((c • φ) (x + y) - (c • φ) x) =
      c ^ (p - 1) * pLaplaceVec p (φ (x + y) - φ x) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    simpa [smul_eq_mul] using pLaplaceVec_smul_of_nonneg hp hc.le (φ (x + y) - φ x)
  have heq : (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
      pLaplaceVec p ((c • φ) (x + y) - (c • φ) x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) =
      fun ε : ℝ ↦ c ^ (p - 1) * (∫ y in (Metric.ball (0 : E) ε)ᶜ,
        pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) := by
    ext ε
    simp_rw [hsub, mul_div_assoc, integral_const_mul]
  have hL' : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
      pLaplaceVec p ((c • φ) (x + y) - (c • φ) x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 (c ^ (p - 1) * L)) := heq ▸ hL.const_mul (c ^ (p - 1))
  rw [negFracPLaplacianPV_def, negFracPLaplacianPV_def, hL'.limUnder_eq, hL.limUnder_eq]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Symmetric nonlinear second-difference quotient
`D_y[\varphi](x) = (J_p(\varphi(x+y)-\varphi(x)) + J_p(\varphi(x-y)-\varphi(x))) / \|y\|^p`. -/
def symmSecondDiffPLap (p : ℝ) (φ : E → ℝ) (x y : E) : ℝ :=
  (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) / ‖y‖ ^ p

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `symmSecondDiffPLap`. -/
theorem symmSecondDiffPLap_def (p : ℝ) (φ : E → ℝ) (x y : E) :
    symmSecondDiffPLap p φ x y =
      (pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)) / ‖y‖ ^ p := by
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem symmSecondDiffPLap_zero (p : ℝ) (φ : E → ℝ) (x : E) :
    symmSecondDiffPLap p φ x 0 = 0 := by
  simp [symmSecondDiffPLap_def]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evenness in the increment `y`: `D_{-y}[\varphi](x) = D_y[\varphi](x)`. -/
@[simp]
theorem symmSecondDiffPLap_neg (p : ℝ) (φ : E → ℝ) (x y : E) :
    symmSecondDiffPLap p φ x (-y) = symmSecondDiffPLap p φ x y := by
  simp [symmSecondDiffPLap_def, ← sub_eq_add_neg, add_comm]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem symmSecondDiffPLap_const (p c : ℝ) (x y : E) :
    symmSecondDiffPLap p (fun _ : E ↦ c) x y = 0 := by
  simp [symmSecondDiffPLap_def]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem symmSecondDiffPLap_zero_fun (p : ℝ) (x y : E) :
    symmSecondDiffPLap p (0 : E → ℝ) x y = 0 :=
  symmSecondDiffPLap_const p 0 x y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem symmSecondDiffPLap_add_const (p : ℝ) (φ : E → ℝ) (c : ℝ) (x y : E) :
    symmSecondDiffPLap p (fun z ↦ φ z + c) x y = symmSecondDiffPLap p φ x y := by
  simp [symmSecondDiffPLap_def]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp, grind =]
theorem symmSecondDiffPLap_neg_fun (p : ℝ) (φ : E → ℝ) (x y : E) :
    symmSecondDiffPLap p (-φ) x y = -symmSecondDiffPLap p φ x y := by
  simp only [symmSecondDiffPLap_def, Pi.neg_apply, neg_sub_neg, ← neg_sub (φ _) (φ x),
    pLaplaceVec_neg]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem symmSecondDiffPLap_const_smul_of_pos {p c : ℝ} (hp : 1 < p) (hc : 0 < c) (φ : E → ℝ)
    (x y : E) :
    symmSecondDiffPLap p (c • φ) x y = c ^ (p - 1) * symmSecondDiffPLap p φ x y := by
  have hsub (z : E) : pLaplaceVec p ((c • φ) z - (c • φ) x) =
      c ^ (p - 1) * pLaplaceVec p (φ z - φ x) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    simpa [smul_eq_mul] using pLaplaceVec_smul_of_nonneg hp hc.le (φ z - φ x)
  rw [symmSecondDiffPLap_def, symmSecondDiffPLap_def, hsub (x + y), hsub (x - y)]
  ring

end Operators

/-! ### Directional moments on the unit sphere via Beta laws -/

section UnitSphereMoments

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Directional moment `\int_{\partial B_1} |\langle e, u \rangle|^\alpha \, d\sigma_0(u)` on
the unit sphere with respect to the normalized uniform probability measure, returning `0` in
dimension zero. -/
def unitSphereProjMoment (α : ℝ) : ℝ :=
  if h : 1 ≤ Module.finrank ℝ E then
    have : Nontrivial E := Module.nontrivial_of_finrank_pos h
    let e : E := Classical.choose (exists_norm_eq E zero_le_one)
    ∫ u : Metric.sphere (0 : E) 1,
      |⟪e, (u : E)⟫_ℝ| ^ α ∂TauCeti.Probability.uniformSphereMeasure E
  else 0

/-- Definitional unfolding of `unitSphereProjMoment`. -/
theorem unitSphereProjMoment_def (α : ℝ) :
    unitSphereProjMoment E α =
      if h : 1 ≤ Module.finrank ℝ E then
        have : Nontrivial E := Module.nontrivial_of_finrank_pos h
        let e : E := Classical.choose (exists_norm_eq E zero_le_one)
        ∫ u : Metric.sphere (0 : E) 1,
          |⟪e, (u : E)⟫_ℝ| ^ α ∂TauCeti.Probability.uniformSphereMeasure E
      else 0 := by
  rfl

variable {E}

private lemma integral_abs_inner_rpow_eq_of_norm_eq_one {e₁ e₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (α : ℝ) :
    ∫ u : Metric.sphere (0 : E) 1, |⟪e₁, (u : E)⟫_ℝ| ^ α ∂uniformSphereMeasure E =
      ∫ u : Metric.sphere (0 : E) 1, |⟪e₂, (u : E)⟫_ℝ| ^ α ∂uniformSphereMeasure E := by
  let T : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (e₁ - e₂))ᗮ
  have hTe : T e₁ = e₂ := Submodule.reflection_sub (he₁.trans he₂.symm)
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map T fun x hx ↦ by simpa using hx
  have hg : Measurable g := T.continuous.measurable.subtype_map _
  have hm : AEStronglyMeasurable (fun v : Metric.sphere (0 : E) 1 ↦ |⟪e₂, (v : E)⟫_ℝ| ^ α)
      ((uniformSphereMeasure E).map g) :=
    ((continuous_const.inner continuous_subtypeVal).abs.measurable.pow_const
      α).aestronglyMeasurable
  have hmap := integral_map hg.aemeasurable hm
  rw [T.map_uniformSphereMeasure] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change |⟪e₁, (u : E)⟫_ℝ| ^ α = |⟪e₂, T (u : E)⟫_ℝ| ^ α
  rw [← hTe, T.inner_map_map]

/-- Rotational invariance: `unitSphereProjMoment E \alpha` equals the sphere integral for any
unit vector `e` with `‖e‖ = 1`. -/
theorem unitSphereProjMoment_eq_integral {e : E} (he : ‖e‖ = 1) (α : ℝ) :
    unitSphereProjMoment E α =
      ∫ u : Metric.sphere (0 : E) 1, |⟪e, (u : E)⟫_ℝ| ^ α ∂uniformSphereMeasure E := by
  have hne : e ≠ 0 := fun h ↦ by simp [h] at he
  have : Nontrivial E := ⟨⟨e, 0, hne⟩⟩
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  rw [unitSphereProjMoment_def]
  split_ifs
  exact integral_abs_inner_rpow_eq_of_norm_eq_one
    (Classical.choose_spec (exists_norm_eq E zero_le_one)) he α

omit [MeasurableSpace E] [BorelSpace E] in
/-- In dimension `1`, every point on `Metric.sphere 0 1` equals `e` or `-e` for any unit vector
`e`. -/
theorem sphere_eq_pair_of_finrank_eq_one (hd : Module.finrank ℝ E = 1) {e : E}
    (he : ‖e‖ = 1) (u : Metric.sphere (0 : E) 1) : (u : E) = e ∨ (u : E) = -e := by
  have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
  have hspan : Submodule.span ℝ {e} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he0, hd])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : (u : E) ∈ _)
  have hc_abs : |c| = 1 := by
    have hnorm := congrArg norm hc
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, norm_eq_of_mem_sphere u] at hnorm
    exact hnorm
  rcases abs_eq zero_le_one |>.mp hc_abs with rfl | rfl
  · exact Or.inl (by simpa using hc.symm)
  · exact Or.inr (by simpa using hc.symm)

/-- In dimension `1`, `unitSphereProjMoment E \alpha = 1` for every `\alpha : \mathbb{R}`. -/
theorem unitSphereProjMoment_eq_one_of_finrank_eq_one (hd : Module.finrank ℝ E = 1) (α : ℝ) :
    unitSphereProjMoment E α = 1 := by
  have hpos : 0 < Module.finrank ℝ E := by rw [hd]; exact one_pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  rw [unitSphereProjMoment_eq_integral he α]
  have hconst : (fun u : Metric.sphere (0 : E) 1 ↦ |⟪e, (u : E)⟫_ℝ| ^ α) = fun _ ↦ (1 : ℝ) := by
    ext u
    rcases sphere_eq_pair_of_finrank_eq_one hd he u with h | h <;>
      simp [h, inner_neg_right, he]
  rw [hconst, integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
    ENNReal.toReal_one]

/-- In dimension `1`, integration against `uniformSphereMeasure E` is the symmetric two-point
average `(f u₁ + f u₂) / 2` over any antipodal unit pair `{e, -e}`. -/
theorem integral_uniformSphereMeasure_of_finrank_eq_one (hd : Module.finrank ℝ E = 1) {e : E}
    (he : ‖e‖ = 1) (f : Metric.sphere (0 : E) 1 → ℝ) :
    ∫ u : Metric.sphere (0 : E) 1, f u ∂uniformSphereMeasure E =
      (f ⟨e, mem_sphere_zero_iff_norm.mpr he⟩ +
        f ⟨-e, mem_sphere_zero_iff_norm.mpr (by simpa using he)⟩) / 2 := by
  have hpos : 0 < Module.finrank ℝ E := by rw [hd]; exact one_pos
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  let u₁ : Metric.sphere (0 : E) 1 := ⟨e, mem_sphere_zero_iff_norm.mpr he⟩
  let u₂ : Metric.sphere (0 : E) 1 := ⟨-e, mem_sphere_zero_iff_norm.mpr (by simpa using he)⟩
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have h2 : ‖e + e‖ = 0 := by
      have hcoe := congrArg Subtype.val h
      simp only [u₁, u₂] at hcoe
      have hzero : e + e = 0 := by
        calc e + e = e - (-e) := by abel
          _ = e - e := by rw [← hcoe]
          _ = 0 := sub_self e
      rw [hzero, norm_zero]
    rw [← two_smul ℝ e, norm_smul, Real.norm_of_nonneg zero_le_two, he, mul_one] at h2
    norm_num at h2
  have huniv : (Set.univ : Set (Metric.sphere (0 : E) 1)) = {u₁, u₂} := by
    ext u
    simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff, Subtype.ext_iff]
    exact sphere_eq_pair_of_finrank_eq_one hd he u
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) fun x hx ↦ by simpa using hx
  have hg : Measurable g := (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
  have hneg_map : (uniformSphereMeasure E).map g = uniformSphereMeasure E :=
    (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have hsing_eq : uniformSphereMeasure E {u₂} = uniformSphereMeasure E {u₁} := by
    have hpre : g ⁻¹' {u₂} = {u₁} := by
      ext u
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff]
      change -((u : E)) = -e ↔ (u : E) = e
      exact neg_inj
    calc uniformSphereMeasure E {u₂}
        = ((uniformSphereMeasure E).map g) {u₂} := by rw [hneg_map]
      _ = uniformSphereMeasure E {u₁} := by
        rw [Measure.map_apply hg (measurableSet_singleton _), hpre]
  have hsum : uniformSphereMeasure E {u₁} + uniformSphereMeasure E {u₂} = 1 := by
    have hdisj : Disjoint ({u₁} : Set (Metric.sphere (0 : E) 1)) {u₂} :=
      disjoint_singleton.mpr hne
    calc uniformSphereMeasure E {u₁} + uniformSphereMeasure E {u₂}
        = uniformSphereMeasure E ({u₁} ∪ {u₂}) :=
          (measure_union hdisj (measurableSet_singleton _)).symm
      _ = uniformSphereMeasure E Set.univ := by rw [← Set.insert_eq, ← huniv]
      _ = 1 := measure_univ
  have hhalf : uniformSphereMeasure E {u₁} = (2 : ℝ≥0∞)⁻¹ := by
    rw [hsing_eq, ← two_mul] at hsum
    have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero (by simp)
    rw [← h2] at hsum
    exact (ENNReal.mul_right_inj two_ne_zero (by simp)).mp hsum
  have hhalf_neg : uniformSphereMeasure E {u₂} = (2 : ℝ≥0∞)⁻¹ := hsing_eq.trans hhalf
  have hsplit : ∫ u : Metric.sphere (0 : E) 1, f u ∂uniformSphereMeasure E =
      (∫ u in ({u₁} : Set (Metric.sphere (0 : E) 1)), f u ∂uniformSphereMeasure E) +
        (∫ u in ({u₂} : Set (Metric.sphere (0 : E) 1)), f u ∂uniformSphereMeasure E) := by
    rw [← setIntegral_univ, huniv, Set.insert_eq,
      setIntegral_union (disjoint_singleton.mpr hne) (measurableSet_singleton _)
        (integrableOn_singleton (by simp)) (integrableOn_singleton (by simp))]
  rw [hsplit, Measure.restrict_singleton, Measure.restrict_singleton,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    hhalf, hhalf_neg]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma abs_rpow_eq_sq_rpow_half (t α : ℝ) : |t| ^ α = (t ^ 2) ^ (α / 2) := by
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases hα : α = 0
    · simp [hα]
    · simp [Real.zero_rpow hα, Real.zero_rpow (div_ne_zero hα two_ne_zero)]
  · rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
    congr 1; push_cast; ring

private lemma map_sq_inner_uniformSphereMeasure_unit (hd : 2 ≤ Module.finrank ℝ E) {e : E}
    (he : ‖e‖ = 1) :
    (uniformSphereMeasure E).map (fun u : Metric.sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ ^ 2) =
      betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  simpa [he] using TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd e

private lemma integrable_abs_inner_rpow_unit (hd : 1 ≤ Module.finrank ℝ E) {e : E}
    (he : ‖e‖ = 1) {α : ℝ} (hα : -1 < α) :
    Integrable (fun u : Metric.sphere (0 : E) 1 ↦ |⟪e, (u : E)⟫_ℝ| ^ α)
      (uniformSphereMeasure E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  rcases lt_or_eq_of_le hd with hd2 | hd1
  · have hmeas : Measurable (fun u : Metric.sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ ^ 2) := by
      fun_prop
    have hf : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (α / 2) * (1 - x) ^ (0 : ℝ))
        ((uniformSphereMeasure E).map (fun u : Metric.sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ ^ 2)) :=
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ (α / 2) * (1 - x) ^ (0 : ℝ)).aestronglyMeasurable
    have hd_real : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_le.mpr hd2
    have hint_beta : Integrable (fun x : ℝ ↦ x ^ (α / 2) * (1 - x) ^ (0 : ℝ))
        (betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
      rw [integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (by norm_num) (by linarith)]
      constructor <;> linarith
    rw [← map_sq_inner_uniformSphereMeasure_unit hd2 he] at hint_beta
    have hint_comp := (integrable_map_measure hf hmeas.aemeasurable).mp hint_beta
    refine hint_comp.congr (ae_of_all _ fun u ↦ ?_)
    simp [Function.comp_apply, abs_rpow_eq_sq_rpow_half]
  · have hconst : (fun u : Metric.sphere (0 : E) 1 ↦ |⟪e, (u : E)⟫_ℝ| ^ α) = fun _ ↦ (1 : ℝ) := by
      ext u
      rcases sphere_eq_pair_of_finrank_eq_one hd1.symm he u with h | h <;>
        simp [h, inner_neg_right, he]
    rw [hconst]
    exact integrable_const 1

private lemma integral_unit_abs_inner_rpow_eq_beta_div (hd : 2 ≤ Module.finrank ℝ E)
    {e : E} (he : ‖e‖ = 1) {α : ℝ} (hα : -1 < α) :
    ∫ u : Metric.sphere (0 : E) 1, |⟪e, (u : E)⟫_ℝ| ^ α ∂uniformSphereMeasure E =
      beta ((1 + α) / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2) /
        beta (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  have heq : (fun u : Metric.sphere (0 : E) 1 ↦ |⟪e, (u : E)⟫_ℝ| ^ α) =
      fun u : Metric.sphere (0 : E) 1 ↦
        (⟪e, (u : E)⟫_ℝ ^ 2) ^ (α / 2) * (1 - ⟪e, (u : E)⟫_ℝ ^ 2) ^ (0 : ℝ) := by
    ext u; simp [abs_rpow_eq_sq_rpow_half]
  have hd_real : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_le.mpr hd
  have hmap_int := integral_map (μ := uniformSphereMeasure E)
    (φ := fun u : Metric.sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ ^ 2)
    (f := fun x : ℝ ↦ x ^ (α / 2) * (1 - x) ^ (0 : ℝ))
    (by fun_prop : Measurable fun u : Metric.sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ ^ 2).aemeasurable
    (by fun_prop : Measurable fun x : ℝ ↦ x ^ (α / 2) * (1 - x) ^ (0 : ℝ)).aestronglyMeasurable
  rw [heq, ← hmap_int]
  rw [map_sq_inner_uniformSphereMeasure_unit hd he,
    integral_rpow_mul_one_sub_rpow_betaMeasure (by norm_num)
      (by linarith) (by linarith) (by linarith)]
  congr 2 <;> ring

/-- Beta-function formula for `unitSphereProjMoment E \alpha` when `2 \le \dim E` and
`-1 < \alpha`. -/
theorem unitSphereProjMoment_eq_beta_div (hd : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα : -1 < α) :
    unitSphereProjMoment E α =
      beta ((1 + α) / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2) /
        beta (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  have hpos : 0 < Module.finrank ℝ E := lt_of_lt_of_le (by omega) hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  rw [unitSphereProjMoment_eq_integral he α]
  exact integral_unit_abs_inner_rpow_eq_beta_div hd he hα

/-- Strict positivity of `unitSphereProjMoment E \alpha` for `1 \le \dim E` and `-1 < \alpha`. -/
theorem unitSphereProjMoment_pos (hd : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα : -1 < α) :
    0 < unitSphereProjMoment E α := by
  rcases lt_or_eq_of_le hd with hd2 | hd1
  · rw [unitSphereProjMoment_eq_beta_div hd2 hα]
    have h2 : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_le.mpr hd2
    have hb : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by linarith
    exact div_pos (beta_pos (by linarith) hb) (beta_pos (by norm_num) hb)
  · rw [unitSphereProjMoment_eq_one_of_finrank_eq_one hd1.symm α]
    exact one_pos

theorem unitSphereProjMoment_ne_zero (hd : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα : -1 < α) :
    unitSphereProjMoment E α ≠ 0 :=
  (unitSphereProjMoment_pos hd hα).ne'

/-- Integrability of `u \mapsto |\langle v, u \rangle|^\alpha` against `uniformSphereMeasure E`
for `-1 < \alpha` (with `v \neq 0` when `\alpha \le 0`). -/
theorem integrable_abs_inner_rpow_uniformSphereMeasure (hd : 1 ≤ Module.finrank ℝ E) {v : E}
    {α : ℝ} (hα : -1 < α) (hv : α ≤ 0 → v ≠ 0) :
    Integrable (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, (u : E)⟫_ℝ| ^ α)
      (uniformSphereMeasure E) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have hα_pos : 0 < α := lt_of_not_ge fun h ↦ hv h rfl
    simp [Real.zero_rpow hα_pos.ne']
  · let e : E := ‖v‖⁻¹ • v
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hvn.ne']
    have heq : (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, (u : E)⟫_ℝ| ^ α) =
        fun u : Metric.sphere (0 : E) 1 ↦ ‖v‖ ^ α * |⟪e, (u : E)⟫_ℝ| ^ α := by
      ext u
      have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hvn.ne']
      conv_lhs => rw [hv_eq, real_inner_smul_left, abs_mul, abs_of_nonneg hvn.le,
        Real.mul_rpow hvn.le (abs_nonneg _)]
    rw [heq]
    exact (integrable_abs_inner_rpow_unit hd he hα).const_mul (‖v‖ ^ α)

/-- Exact directional moment identity
`\int_{\partial B_1} |\langle v, u \rangle|^\alpha \, d\sigma_0(u) = \mu_\alpha \|v\|^\alpha`. -/
theorem integral_abs_inner_rpow_uniformSphereMeasure (hd : 1 ≤ Module.finrank ℝ E) {v : E}
    {α : ℝ} (hα : -1 < α) (hv : α ≤ 0 → v ≠ 0) :
    ∫ u : Metric.sphere (0 : E) 1, |⟪v, (u : E)⟫_ℝ| ^ α ∂uniformSphereMeasure E =
      unitSphereProjMoment E α * ‖v‖ ^ α := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have hα_pos : 0 < α := lt_of_not_ge fun h ↦ hv h rfl
    simp [Real.zero_rpow hα_pos.ne']
  · let e : E := ‖v‖⁻¹ • v
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hvn.ne']
    have heq : (fun u : Metric.sphere (0 : E) 1 ↦ |⟪v, (u : E)⟫_ℝ| ^ α) =
        fun u : Metric.sphere (0 : E) 1 ↦ ‖v‖ ^ α * |⟪e, (u : E)⟫_ℝ| ^ α := by
      ext u
      have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hvn.ne']
      conv_lhs => rw [hv_eq, real_inner_smul_left, abs_mul, abs_of_nonneg hvn.le,
        Real.mul_rpow hvn.le (abs_nonneg _)]
    rw [heq, integral_const_mul]
    rcases lt_or_eq_of_le hd with hd2 | hd1
    · rw [integral_unit_abs_inner_rpow_eq_beta_div hd2 he hα,
        ← unitSphereProjMoment_eq_beta_div hd2 hα, mul_comm]
    · rw [integral_uniformSphereMeasure_of_finrank_eq_one hd1.symm he]
      simp only [inner_neg_right, abs_neg, real_inner_self_eq_norm_sq, he, one_pow, abs_one,
        Real.one_rpow]
      rw [unitSphereProjMoment_eq_one_of_finrank_eq_one hd1.symm α]
      ring

end UnitSphereMoments

/-! ### Normalization constants, asymptotic expansions, and the `p = 2` bridge -/

section ConstantsAndExpansions

/-- Nonlocal Hessian-identity normalization constant
`a_{s,p,d} = (\frac{1}{p(1-s)} \int_{\partial B_1} |y_1|^p d\sigma(y))^{-1}`. -/
def asympExpFracPLapConst (s p : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  (1 / (p * (1 - s)) * ((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E p))⁻¹

variable (p : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalization constant `\kappa_{p,d} = 2 (\fint_{\partial B_1} |y_1|^p d\sigma(y))^{-1}`. -/
def kappaPLap : ℝ :=
  2 / unitSphereProjMoment E p

/-- Half-normalization constant
`a_{p,d} = \kappa_{p,d} / 2 = (\fint_{\partial B_1} |y_1|^p d\sigma(y))^{-1}`. -/
def asympExpPLapConst : ℝ :=
  (unitSphereProjMoment E p)⁻¹

variable {p E}

theorem kappaPLap_def : kappaPLap p E = 2 / unitSphereProjMoment E p := by rfl

theorem asympExpPLapConst_def : asympExpPLapConst p E = (unitSphereProjMoment E p)⁻¹ := by rfl

theorem asympExpFracPLapConst_def (s : ℝ) :
    asympExpFracPLapConst s p E =
      (1 / (p * (1 - s)) *
        ((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E p))⁻¹ := by
  rfl

theorem kappaPLap_eq_two_mul_asympExpPLapConst :
    kappaPLap p E = 2 * asympExpPLapConst p E := by
  rw [kappaPLap_def, asympExpPLapConst_def, div_eq_mul_inv]

theorem kappaPLap_eq_two_of_finrank_eq_one (hd : Module.finrank ℝ E = 1) (p : ℝ) :
    kappaPLap p E = 2 := by
  rw [kappaPLap_def, unitSphereProjMoment_eq_one_of_finrank_eq_one hd p, div_one]

theorem asympExpPLapConst_eq_one_of_finrank_eq_one (hd : Module.finrank ℝ E = 1) (p : ℝ) :
    asympExpPLapConst p E = 1 := by
  rw [asympExpPLapConst_def, unitSphereProjMoment_eq_one_of_finrank_eq_one hd p, inv_one]

theorem asympExpPLapConst_pos (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : -1 < p) :
    0 < asympExpPLapConst p E :=
  inv_pos.mpr (unitSphereProjMoment_pos hd hp)

theorem kappaPLap_pos (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : -1 < p) :
    0 < kappaPLap p E := by
  rw [kappaPLap_eq_two_mul_asympExpPLapConst]
  exact mul_pos two_pos (asympExpPLapConst_pos hd hp)

theorem toSphere_real_univ_pos (hd : 1 ≤ Module.finrank ℝ E) :
    0 < (volume : Measure E).toSphere.real Set.univ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
    (measure_ne_top (volume : Measure E).toSphere Set.univ)

theorem asympExpFracPLapConst_pos (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1)
    (hp : 0 < p) : 0 < asympExpFracPLapConst s p E := by
  rw [asympExpFracPLapConst_def]
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hsig : 0 < (volume : Measure E).toSphere.real Set.univ := toSphere_real_univ_pos hd
  have hmom : 0 < unitSphereProjMoment E p := unitSphereProjMoment_pos hd (by linarith)
  positivity

/-- Asymptotic expansion `\mathcal{M}_r^{s,p}[\varphi](x)` for `-(-\Delta)_p^s \varphi(x)`. -/
def asympExpFracPLap (s p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) : ℝ :=
  ((p + (Module.finrank ℝ E : ℝ)) /
      (p * (1 - s) * r ^ ((Module.finrank ℝ E : ℝ) + s * p))) *
      (∫ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x)) +
    ∫ y in (Metric.ball (0 : E) r)ᶜ,
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)

/-- Spherical mean-value expansion `\mathcal{M}_{r,1}^p[\varphi](x)` for `\Delta_p \varphi(x)`. -/
def asympExpPLapSphere (p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) : ℝ :=
  (kappaPLap p E / r ^ p) * ∫ u : Metric.sphere (0 : E) 1,
    pLaplaceVec p (φ (x + r • (u : E)) - φ x) ∂uniformSphereMeasure E

/-- Ball mean-value expansion `\mathcal{M}_{r,2}^p[\varphi](x)` for `\Delta_p \varphi(x)`. -/
def asympExpPLapBall (p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) : ℝ :=
  (((p + (Module.finrank ℝ E : ℝ)) * kappaPLap p E) / ((Module.finrank ℝ E : ℝ) * r ^ p)) *
    ⨍ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x)

theorem asympExpFracPLap_def (s p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) :
    asympExpFracPLap s p φ r x =
      ((p + (Module.finrank ℝ E : ℝ)) /
          (p * (1 - s) * r ^ ((Module.finrank ℝ E : ℝ) + s * p))) *
          (∫ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x)) +
        ∫ y in (Metric.ball (0 : E) r)ᶜ,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) := by
  rfl

theorem asympExpPLapSphere_def (p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) :
    asympExpPLapSphere p φ r x = (kappaPLap p E / r ^ p) * ∫ u : Metric.sphere (0 : E) 1,
      pLaplaceVec p (φ (x + r • (u : E)) - φ x) ∂uniformSphereMeasure E := by
  rfl

theorem asympExpPLapBall_def (p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) :
    asympExpPLapBall p φ r x =
      (((p + (Module.finrank ℝ E : ℝ)) * kappaPLap p E) / ((Module.finrank ℝ E : ℝ) * r ^ p)) *
        ⨍ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x) := by
  rfl

@[simp]
theorem asympExpFracPLap_const (s p c r : ℝ) (x : E) :
    asympExpFracPLap s p (fun _ : E ↦ c) r x = 0 := by
  simp [asympExpFracPLap_def]

@[simp]
theorem asympExpFracPLap_zero (s p r : ℝ) (x : E) :
    asympExpFracPLap s p (0 : E → ℝ) r x = 0 :=
  asympExpFracPLap_const s p 0 r x

@[simp]
theorem asympExpFracPLap_add_const (s p : ℝ) (φ : E → ℝ) (c r : ℝ) (x : E) :
    asympExpFracPLap s p (fun y ↦ φ y + c) r x = asympExpFracPLap s p φ r x := by
  simp [asympExpFracPLap_def]

@[simp, grind =]
theorem asympExpFracPLap_neg (s p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) :
    asympExpFracPLap s p (-φ) r x = -asympExpFracPLap s p φ r x := by
  have h1 (y : E) : pLaplaceVec p ((-φ) (x + y) - (-φ) x) = -pLaplaceVec p (φ (x + y) - φ x) := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (φ (x + y)) (φ x), pLaplaceVec_neg]
  rw [asympExpFracPLap_def, asympExpFracPLap_def]
  simp_rw [h1, neg_div, integral_neg]
  set I₁ := ∫ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x)
  set I₂ := ∫ y in (Metric.ball (0 : E) r)ᶜ,
    pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)
  ring

theorem asympExpFracPLap_const_smul_of_pos {s p c : ℝ} (hp : 1 < p) (hc : 0 < c) (φ : E → ℝ)
    (r : ℝ) (x : E) :
    asympExpFracPLap s p (c • φ) r x = c ^ (p - 1) * asympExpFracPLap s p φ r x := by
  have h1 (y : E) : pLaplaceVec p ((c • φ) (x + y) - (c • φ) x) =
      c ^ (p - 1) * pLaplaceVec p (φ (x + y) - φ x) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    simpa [smul_eq_mul] using pLaplaceVec_smul_of_nonneg hp hc.le (φ (x + y) - φ x)
  rw [asympExpFracPLap_def, asympExpFracPLap_def]
  simp_rw [h1, mul_div_assoc, integral_const_mul]
  set I₁ := ∫ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x)
  set I₂ := ∫ y in (Metric.ball (0 : E) r)ᶜ,
    pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)
  ring

@[simp]
theorem asympExpPLapSphere_const (p c r : ℝ) (x : E) :
    asympExpPLapSphere p (fun _ : E ↦ c) r x = 0 := by
  simp [asympExpPLapSphere_def]

@[simp]
theorem asympExpPLapSphere_zero (p r : ℝ) (x : E) :
    asympExpPLapSphere p (0 : E → ℝ) r x = 0 :=
  asympExpPLapSphere_const p 0 r x

@[simp]
theorem asympExpPLapSphere_add_const (p : ℝ) (φ : E → ℝ) (c r : ℝ) (x : E) :
    asympExpPLapSphere p (fun y ↦ φ y + c) r x = asympExpPLapSphere p φ r x := by
  simp [asympExpPLapSphere_def]

@[simp, grind =]
theorem asympExpPLapSphere_neg (p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) :
    asympExpPLapSphere p (-φ) r x = -asympExpPLapSphere p φ r x := by
  have h1 (u : Metric.sphere (0 : E) 1) :
      pLaplaceVec p ((-φ) (x + r • (u : E)) - (-φ) x) =
        -pLaplaceVec p (φ (x + r • (u : E)) - φ x) := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (φ _) (φ x), pLaplaceVec_neg]
  rw [asympExpPLapSphere_def, asympExpPLapSphere_def]
  simp_rw [h1, integral_neg]
  ring

theorem asympExpPLapSphere_const_smul_of_pos {p c : ℝ} (hp : 1 < p) (hc : 0 < c) (φ : E → ℝ)
    (r : ℝ) (x : E) :
    asympExpPLapSphere p (c • φ) r x = c ^ (p - 1) * asympExpPLapSphere p φ r x := by
  have hsub (u : E) : pLaplaceVec p ((c • φ) (x + r • u) - (c • φ) x) =
      c ^ (p - 1) * pLaplaceVec p (φ (x + r • u) - φ x) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    simpa [smul_eq_mul] using pLaplaceVec_smul_of_nonneg hp hc.le (φ (x + r • u) - φ x)
  rw [asympExpPLapSphere_def, asympExpPLapSphere_def]
  simp_rw [hsub, integral_const_mul]
  ring

@[simp]
theorem asympExpPLapBall_const (p c r : ℝ) (x : E) :
    asympExpPLapBall p (fun _ : E ↦ c) r x = 0 := by
  simp [asympExpPLapBall_def]

@[simp]
theorem asympExpPLapBall_zero (p r : ℝ) (x : E) :
    asympExpPLapBall p (0 : E → ℝ) r x = 0 :=
  asympExpPLapBall_const p 0 r x

@[simp]
theorem asympExpPLapBall_add_const (p : ℝ) (φ : E → ℝ) (c r : ℝ) (x : E) :
    asympExpPLapBall p (fun y ↦ φ y + c) r x = asympExpPLapBall p φ r x := by
  simp [asympExpPLapBall_def]

@[simp, grind =]
theorem asympExpPLapBall_neg (p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) :
    asympExpPLapBall p (-φ) r x = -asympExpPLapBall p φ r x := by
  have h1 (y : E) : pLaplaceVec p ((-φ) (x + y) - (-φ) x) = -pLaplaceVec p (φ (x + y) - φ x) := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub (φ (x + y)) (φ x), pLaplaceVec_neg]
  rw [asympExpPLapBall_def, asympExpPLapBall_def]
  simp_rw [h1, setAverage_eq, integral_neg, smul_neg]
  set I := ⨍ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x)
  ring

theorem asympExpPLapBall_const_smul_of_pos {p c : ℝ} (hp : 1 < p) (hc : 0 < c) (φ : E → ℝ)
    (r : ℝ) (x : E) :
    asympExpPLapBall p (c • φ) r x = c ^ (p - 1) * asympExpPLapBall p φ r x := by
  have hsub (y : E) : pLaplaceVec p ((c • φ) (x + y) - (c • φ) x) =
      c ^ (p - 1) * pLaplaceVec p (φ (x + y) - φ x) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    simpa [smul_eq_mul] using pLaplaceVec_smul_of_nonneg hp hc.le (φ (x + y) - φ x)
  rw [asympExpPLapBall_def, asympExpPLapBall_def]
  simp_rw [setAverage_eq, hsub, integral_const_mul, smul_eq_mul]
  set I := ∫ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x)
  ring

/-- In dimension `1`, `\mathcal{M}_{r,1}^p[\varphi](x)` collapses to the symmetric finite
difference `(J_p(\varphi(x + re) - \varphi(x)) + J_p(\varphi(x - re) - \varphi(x))) / r^p`. -/
theorem asympExpPLapSphere_eq_of_finrank_eq_one (hd : Module.finrank ℝ E = 1) {e : E}
    (he : ‖e‖ = 1) (p : ℝ) (φ : E → ℝ) (r : ℝ) (x : E) :
    asympExpPLapSphere p φ r x =
      (pLaplaceVec p (φ (x + r • e) - φ x) + pLaplaceVec p (φ (x - r • e) - φ x)) / r ^ p := by
  rw [asympExpPLapSphere_def, kappaPLap_eq_two_of_finrank_eq_one hd p,
    integral_uniformSphereMeasure_of_finrank_eq_one hd he]
  simp only [smul_neg, ← sub_eq_add_neg]
  ring

/-- On `E = \mathbb{R}`, `\mathcal{M}_{r,1}^p[\varphi](x)` equals
`(J_p(\varphi(x + r) - \varphi(x)) + J_p(\varphi(x - r) - \varphi(x))) / r^p`. -/
theorem asympExpPLapSphere_eq_real (p : ℝ) (φ : ℝ → ℝ) (r x : ℝ) :
    asympExpPLapSphere p φ r x =
      (pLaplaceVec p (φ (x + r) - φ x) + pLaplaceVec p (φ (x - r) - φ x)) / r ^ p := by
  simpa using asympExpPLapSphere_eq_of_finrank_eq_one (E := ℝ) (Module.finrank_self ℝ)
    (e := (1 : ℝ)) (by norm_num) p φ r x

private lemma setIntegral_compl_ball_symm_eq {f : E → ℝ} (r : ℝ) :
    ∫ y in (Metric.ball (0 : E) r)ᶜ, f y = ∫ y in (Metric.ball (0 : E) r)ᶜ, f (-y) := by
  have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun y : E ↦ -y) ⁻¹' (Metric.ball (0 : E) r)ᶜ = (Metric.ball (0 : E) r)ᶜ := by
    ext y; simp
  have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg E).measurableEmbedding f
    (Metric.ball (0 : E) r)ᶜ
  rw [hpre] at h
  exact h.symm

/-- For `p = 2`, `TauCeti.RealFracSobolev.fracLaplacianPointwise s \varphi x` agrees with
`MeasureTheory.fractionalKernelConst (dim E) (2 * s) * fracPLaplacianPV s 2 \varphi x`
whenever the symmetric second-difference kernel is globally integrable and the tail integrals
converge on `(B_\varepsilon)^c` for small `\varepsilon > 0`. -/
theorem fracLaplacianPointwise_eq_kernelConst_mul_fracPLaplacianPV [Nontrivial E]
    {s : ℝ} {φ : E → ℝ} {x : E}
    (hint_symm : Integrable (fun y : E ↦ (φ (x + y) + φ (x - y) - 2 * φ x) /
      ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hint_tail : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn
      (fun y : E ↦ (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (Metric.ball (0 : E) ε)ᶜ volume) :
    TauCeti.RealFracSobolev.fracLaplacianPointwise s φ x =
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        fracPLaplacianPV s 2 φ x := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  let F : E → ℝ := fun y ↦ (φ (x + y) + φ (x - y) - 2 * φ x) / ‖y‖ ^ α
  let f : E → ℝ := fun y ↦ (φ (x + y) - φ x) / ‖y‖ ^ α
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∫ y in (Metric.ball (0 : E) ε)ᶜ, f y = (1 / 2) * ∫ y in (Metric.ball (0 : E) ε)ᶜ, F y := by
    filter_upwards [hint_tail] with ε hε
    have hε_neg : IntegrableOn (fun y ↦ f (-y)) (Metric.ball (0 : E) ε)ᶜ := by
      have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (fun y : E ↦ -y) ⁻¹' (Metric.ball (0 : E) ε)ᶜ =
          (Metric.ball (0 : E) ε)ᶜ := by
        ext y; simp
      rw [← hpre]
      exact hmp.integrableOn_comp_preimage (MeasurableEquiv.neg E).measurableEmbedding |>.mpr hε
    have hsum : (fun y ↦ f y + f (-y)) = F := by
      ext y
      simp only [f, F, norm_neg, ← sub_eq_add_neg]
      ring
    have hadd : ∫ y in (Metric.ball (0 : E) ε)ᶜ, F y =
        (∫ y in (Metric.ball (0 : E) ε)ᶜ, f y) +
          ∫ y in (Metric.ball (0 : E) ε)ᶜ, f (-y) := by
      rw [← hsum]
      exact integral_add hε hε_neg
    rw [← setIntegral_compl_ball_symm_eq ε, ← two_mul] at hadd
    linarith
  have htend_F : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ, F y)
      (𝓝[>] 0) (𝓝 (∫ y : E, F y)) := by
    have hmeas : ∀ ε : ℝ, AEStronglyMeasurable
        ((Metric.ball (0 : E) ε)ᶜ.indicator F) volume := fun ε ↦
      hint_symm.aestronglyMeasurable.indicator isOpen_ball.measurableSet.compl
    have hbd : ∀ ε : ℝ, ∀ᵐ y ∂volume, ‖(Metric.ball (0 : E) ε)ᶜ.indicator F y‖ ≤ ‖F y‖ :=
      fun ε ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self F y
    have hlim : ∀ᵐ y ∂volume, Tendsto (fun ε : ℝ ↦ (Metric.ball (0 : E) ε)ᶜ.indicator F y)
        (𝓝[>] 0) (𝓝 (F y)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hy)] with ε hε
      simp [indicator_of_mem (show y ∈ (Metric.ball (0 : E) ε)ᶜ by simpa using hε.2.le)]
    exact (tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖F y‖)
      (Eventually.of_forall hmeas) (Eventually.of_forall hbd) hint_symm.norm hlim).congr fun ε ↦
        integral_indicator isOpen_ball.measurableSet.compl
  have htend_f : Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ, f y)
      (𝓝[>] 0) (𝓝 ((1 / 2) * ∫ y : E, F y)) :=
    (htend_F.const_mul (1 / 2)).congr' (heq.mono fun _ h ↦ h.symm)
  have hlim_eq : negFracPLaplacianPV s 2 φ x = (1 / 2) * ∫ y : E, F y := by
    rw [negFracPLaplacianPV_def]
    have htend_eq : (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
        pLaplaceVec 2 (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * 2)) =
        fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ, f y := by
      ext ε; simp [f, α, mul_comm s 2]
    rw [htend_eq]
    exact htend_f.limUnder_eq
  rw [fracPLaplacianPV_def, hlim_eq, TauCeti.RealFracSobolev.fracLaplacianPointwise_def]
  ring

/-- Specialization of `fracLaplacianPointwise_eq_kernelConst_mul_fracPLaplacianPV` to smooth
compactly supported test functions `\varphi`. -/
theorem fracLaplacianPointwise_eq_kernelConst_mul_fracPLaplacianPV_of_hasCompactSupport
    [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (x : E) :
    TauCeti.RealFracSobolev.fracLaplacianPointwise s φ x =
      MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) *
        fracPLaplacianPV s 2 φ x := by
  have hint_symm :=
    TauCeti.RealFracSobolev.integrable_second_diff_div_rpow (E := E) hs₀ hs₁ hφ hc x
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hint_tail : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn
      (fun y : E ↦ (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (Metric.ball (0 : E) ε)ᶜ volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hint_rpow : IntegrableOn (fun y : E ↦ ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
        (Metric.closedBall (0 : E) (ε / 2))ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (half_pos hε)).mpr (by linarith)
    have hint_ball : IntegrableOn
        (fun y : E ↦ (2 * M) * ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
        (Metric.ball (0 : E) ε)ᶜ volume :=
      IntegrableOn.mono_set (hint_rpow.const_mul (2 * M)) fun y hy ↦ by
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_ball] at hy ⊢
        have hε' : 0 < ε := hε
        linarith
    have hmeas : Measurable (fun y : E ↦ (φ (x + y) - φ x) /
        ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) :=
      ((hφ.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).measurable.div (measurable_norm.pow_const _)
    refine hint_ball.mono' hmeas.aestronglyMeasurable.restrict (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
      div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg y)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg y) _)
    calc |φ (x + y) - φ x| ≤ |φ (x + y)| + |φ x| := abs_sub _ _
      _ ≤ M + M := add_le_add (by simpa [Real.norm_eq_abs] using hM (x + y))
          (by simpa [Real.norm_eq_abs] using hM x)
      _ = 2 * M := (two_mul M).symm
  exact fracLaplacianPointwise_eq_kernelConst_mul_fracPLaplacianPV hint_symm hint_tail

end ConstantsAndExpansions

end PDE
