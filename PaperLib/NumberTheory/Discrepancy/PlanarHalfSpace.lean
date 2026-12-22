module

public import PaperLib.NumberTheory.Discrepancy.HalfSpace
public import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Planar Half-Space Slicing, Dihedral Reduction, and Midpoint Rule

This module develops the geometric and measure-theoretic reduction of two-dimensional ($d = 2$)
spherical $L^1$ half-space discrepancy for the centered regular subcube grid `centeredGrid 2 M`
inside the planar square `centeredCube 2` ($[-1, 1]^2$), following the planar slicing approach to
the discrepancy theorem of W. W. L. Chen and G. Travaglini, "An $L^1$ estimate for half-space
discrepancy", *Acta Arithmetica* 146 (2011), no. 3, 203–214 (`doi:10.4064/aa146-3-1`):

1. **Angular parameterization and 8-fold dihedral reduction (`planarAngleDiscrepancy`,
   `integral_abs_halfSpaceDiscrepancy_two_eq_four_div_pi_integral`)**: using invariance of
   `centeredCube 2` and `centeredGrid 2 M` under coordinate reflection and coordinate swap, the
   directional integral over $\mathbb{S}^1$ with respect to
   `TauCeti.Probability.uniformSphereMeasure` reduces to $(4 / \pi)$ times the angular integral
   over the fundamental octant $(0, \pi / 4)$.
2. **Clamped ramp and horizontal row slicing (`clampedRamp`,
   `card_filter_centeredGrid_two_eq_sum_clampedRamp`,
   `scaled_volume_halfSpaceCube_two_eq_integral_clampedRamp`)**: for directions
   $\theta(\varphi) = (\cos \varphi, \sin \varphi)$ with $\cos \varphi > 0$, both the grid-point
   count and the normalized slice area
   $\bigl(\frac{2M + 1}{2}\bigr)^2 \mathrm{vol}(P_{\theta, t})$
   decompose across horizontal rows in terms of the $1$-Lipschitz ramp
   $\mathrm{clamp}_L(u) = \max(0, \min(L, u))$ with $L = 2M + 1$.
3. **Midpoint quadrature bound (`abs_sum_clampedRamp_sub_integral_le_one`)**: for slopes
   $\alpha \in (0, 1)$, the midpoint sum of $x \mapsto \mathrm{clamp}_L(y_0 - \alpha x)$ over
   $k \in \{-M, \dots, M\}$ differs from its integral over $[-L / 2, L / 2]$ by at most $1$, since
   linearity makes midpoint quadrature exact on all unit subintervals except at most the two cells
   containing the kink points of $\mathrm{clamp}_L$.

## Main declarations

- `NumberTheory.Discrepancy.planarAngleDiscrepancy`,
  `NumberTheory.Discrepancy.intervalIntegrable_planarAngleDiscrepancy`,
  `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_two_eq_four_div_pi_integral`
- `NumberTheory.Discrepancy.clampedRamp`,
  `NumberTheory.Discrepancy.abs_clampedRamp_sub_clampedRamp_le`,
  `NumberTheory.Discrepancy.continuous_clampedRamp`
- `NumberTheory.Discrepancy.card_filter_centeredGrid_two_eq_sum_clampedRamp`,
  `NumberTheory.Discrepancy.scaled_volume_halfSpaceCube_two_eq_integral_clampedRamp`
- `NumberTheory.Discrepancy.abs_sum_clampedRamp_sub_integral_le_one`

## References

* Jonathan Niles-Weed, Jacob Shkrob, *Nearly sharp comparison results for sliced and max-sliced
  Wasserstein distances*, arXiv:2608.13374 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped BigOperators ENNReal InnerProductSpace Interval

namespace NumberTheory.Discrepancy

/-! ### 1. Planar Coordinate Helpers and Dihedral Reduction to $(0, \pi / 4)$ -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma mem_centeredCube_two_iff (x : E2) :
    x ∈ centeredCube 2 ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 :=
  mem_centeredCube_iff.trans Fin.forall_fin_two

private def planeProdEquiv : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_planeProdEquiv :
    MeasurePreserving planeProdEquiv volume (volume.prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

@[simp]
private lemma planeProdEquiv_symm_apply (p : ℝ × ℝ) :
    planeProdEquiv.symm p = WithLp.toLp 2 ![p.1, p.2] := rfl

private lemma sum_centeredGrid_two (M : ℕ) {β : Type*} [AddCommMonoid β] (f : E2 → β) :
    ∑ y ∈ centeredGrid 2 M, f y =
      ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
        f (centeredGridPt 2 M ![p.1, p.2]) := by
  rw [sum_centeredGrid 2 M]
  refine Finset.sum_bij (fun j _ ↦ (j 0, j 1)) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun p hp ↦ ?_) (fun j _ ↦ ?_)
  · rw [Fintype.mem_piFinset] at hj
    exact Finset.mem_product.mpr ⟨hj 0, hj 1⟩
  · obtain ⟨h0, h1⟩ := Prod.mk.inj h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · obtain ⟨hp0, hp1⟩ := Finset.mem_product.mp hp
    refine ⟨![p.1, p.2], Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
    fin_cases i
    · exact hp0
    · exact hp1
  · congr 2
    funext i
    fin_cases i <;> rfl

private def isoSphere (e : E2 ≃ₗᵢ[ℝ] E2) (θ : Metric.sphere (0 : E2) 1) :
    Metric.sphere (0 : E2) 1 :=
  ⟨e θ, by simp [norm_eq_of_mem_sphere θ]⟩

private lemma halfSpaceDiscrepancy_two_isoSphere {M : ℕ} (e : E2 ≃ₗᵢ[ℝ] E2)
    (hQ : ∀ x, e x ∈ centeredCube 2 ↔ x ∈ centeredCube 2)
    (hL : ∀ y, e y ∈ centeredGrid 2 M ↔ y ∈ centeredGrid 2 M)
    (θ : Metric.sphere (0 : E2) 1) (t : ℝ) :
    halfSpaceDiscrepancy 2 M (isoSphere e θ) t = halfSpaceDiscrepancy 2 M θ t := by
  classical
  have hpre : e ⁻¹' halfSpaceCube 2 (isoSphere e θ) t = halfSpaceCube 2 θ t := by
    ext x
    simp [isoSphere, mem_halfSpaceCube_iff, hQ x, e.inner_map_map]
  have hvol : volume (halfSpaceCube 2 (isoSphere e θ) t) = volume (halfSpaceCube 2 θ t) := by
    rw [← hpre,
      e.measurePreserving.measure_preimage (measurableSet_halfSpaceCube 2 _ _).nullMeasurableSet]
  have hcard : ((centeredGrid 2 M).filter fun z ↦ ⟪(isoSphere e θ : E2), z⟫_ℝ ≤ t).card =
      ((centeredGrid 2 M).filter fun y ↦ ⟪(θ : E2), y⟫_ℝ ≤ t).card := by
    symm
    refine Finset.card_bij (fun y _ ↦ e y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨(hL y).mpr hy.1, by simpa [isoSphere, e.inner_map_map] using hy.2⟩
    · intro y₁ _ y₂ _ h
      exact e.injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨e.symm z, Finset.mem_filter.mpr ⟨?_, ?_⟩, e.apply_symm_apply z⟩
      · exact (hL (e.symm z)).mp (by simpa using hz.1)
      · have hin : ⟪e θ, e (e.symm z)⟫_ℝ ≤ t := by
          simpa [isoSphere, e.apply_symm_apply] using hz.2
        rwa [e.inner_map_map] at hin
  rw [halfSpaceDiscrepancy_def, halfSpaceDiscrepancy_def, hcard, hvol]

private def swapXY : E2 ≃ₗᵢ[ℝ] E2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

@[simp]
private lemma swapXY_toLp (a b : ℝ) :
    swapXY (WithLp.toLp 2 ![a, b]) = WithLp.toLp 2 ![b, a] := by
  ext i
  fin_cases i <;> rfl

private lemma swapXY_mem_centeredCube (x : E2) :
    swapXY x ∈ centeredCube 2 ↔ x ∈ centeredCube 2 := by
  have hx : x = WithLp.toLp 2 ![x 0, x 1] := by
    ext i; fin_cases i <;> rfl
  conv_lhs => rw [hx, swapXY_toLp]
  rw [mem_centeredCube_two_iff, mem_centeredCube_two_iff]
  simp [and_comm]

private lemma swapXY_mem_centeredGrid (M : ℕ) (y : E2) :
    swapXY y ∈ centeredGrid 2 M ↔ y ∈ centeredGrid 2 M := by
  have haux : ∀ z : E2, z ∈ centeredGrid 2 M → swapXY z ∈ centeredGrid 2 M := by
    intro z hz
    rcases mem_centeredGrid_iff.mp hz with ⟨j, hj, rfl⟩
    rw [mem_centeredGrid_iff]
    refine ⟨![j 1, j 0], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hj 1
      · exact hj 0
    · ext i
      fin_cases i <;> simp [swapXY, centeredGridPt_apply]
  have hinv : swapXY (swapXY y) = y := by
    ext i; fin_cases i <;> rfl
  exact ⟨fun h ↦ hinv ▸ haux (swapXY y) h, haux y⟩

private def reflYLinearEquiv : E2 ≃ₗ[ℝ] E2 where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
  map_smul' c x := by
    ext i; fin_cases i <;> simp
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  left_inv x := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    ext i; fin_cases i <;> simp

private def reflY : E2 ≃ₗᵢ[ℝ] E2 :=
  reflYLinearEquiv.isometryOfInner fun x y ↦ by
    simp [reflYLinearEquiv, PiLp.inner_apply, Fin.sum_univ_two]

@[simp]
private lemma reflY_toLp (a b : ℝ) :
    reflY (WithLp.toLp 2 ![a, b]) = WithLp.toLp 2 ![a, -b] := rfl

private lemma reflY_mem_centeredCube (x : E2) :
    reflY x ∈ centeredCube 2 ↔ x ∈ centeredCube 2 := by
  simp only [reflY, LinearEquiv.coe_isometryOfInner, reflYLinearEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, mem_centeredCube_two_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
  constructor <;> rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ <;>
    exact ⟨⟨h0a, h0b⟩, ⟨by linarith, by linarith⟩⟩

private lemma reflY_mem_centeredGrid (M : ℕ) (y : E2) :
    reflY y ∈ centeredGrid 2 M ↔ y ∈ centeredGrid 2 M := by
  have haux : ∀ z : E2, z ∈ centeredGrid 2 M → reflY z ∈ centeredGrid 2 M := by
    intro z hz
    rcases mem_centeredGrid_iff.mp hz with ⟨j, hj, rfl⟩
    rw [mem_centeredGrid_iff]
    refine ⟨![j 0, -j 1], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hj 0
      · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hj 1)
        exact Finset.mem_Icc.mpr ⟨by simp; omega, by simp; omega⟩
    · ext i
      fin_cases i <;> simp [reflY, reflYLinearEquiv, centeredGridPt_apply]
  have hinv : reflY (reflY y) = y := by
    ext i; fin_cases i <;> simp [reflY, reflYLinearEquiv]
  exact ⟨fun h ↦ hinv ▸ haux (reflY y) h, haux y⟩

/-- Absolute planar half-space discrepancy $|D_{2, M}(\theta(\varphi), t)|$ along the planar unit
direction $\theta(\varphi) = (\cos \varphi, \sin \varphi) \in \mathbb{S}^1$ parameterized via
`TauCeti.circleSphereHomeomorph`. -/
def planarAngleDiscrepancy (M : ℕ) (t φ : ℝ) : ℝ :=
  |halfSpaceDiscrepancy 2 M (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) t|

/-- Definitional equation for `planarAngleDiscrepancy`. -/
theorem planarAngleDiscrepancy_def (M : ℕ) (t φ : ℝ) :
    planarAngleDiscrepancy M t φ =
      |halfSpaceDiscrepancy 2 M (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) t| := by
  rw [planarAngleDiscrepancy]

private lemma measurable_planarAngleDiscrepancy (M : ℕ) (t : ℝ) :
    Measurable (planarAngleDiscrepancy M t) :=
  measurable_norm.comp ((measurable_halfSpaceDiscrepancy_left 2 M t).comp
    (TauCeti.circleSphereHomeomorph.continuous.comp (AddCircle.continuous_mk' _)).measurable)

/-- Interval integrability of $\varphi \mapsto |D_{2, M}(\theta(\varphi), t)|$ on every compact
interval in $\mathbb{R}$. -/
theorem intervalIntegrable_planarAngleDiscrepancy (M : ℕ) (t a b : ℝ) :
    IntervalIntegrable (planarAngleDiscrepancy M t) volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) < ⊤ := by
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hfin
    (measurable_planarAngleDiscrepancy M t).aestronglyMeasurable
    (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)
    (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [planarAngleDiscrepancy_def, Real.norm_eq_abs, abs_abs]
  simpa using abs_halfSpaceDiscrepancy_le 2 M
    (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) t

private lemma planarAngleDiscrepancy_neg (M : ℕ) (t φ : ℝ) :
    planarAngleDiscrepancy M t (-φ) = planarAngleDiscrepancy M t φ := by
  have heq : TauCeti.circleSphereHomeomorph ((-φ : ℝ) : AddCircle (2 * π)) =
      isoSphere reflY (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) := by
    apply Subtype.ext
    rw [TauCeti.circleSphereHomeomorph_coe]
    have hcoe : (isoSphere reflY
        (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) : E2) =
        WithLp.toLp 2 ![Real.cos φ, -Real.sin φ] := by
      change reflY (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π)) : E2) = _
      rw [TauCeti.circleSphereHomeomorph_coe, reflY_toLp]
    rw [hcoe, Real.cos_neg, Real.sin_neg]
  simpa only [planarAngleDiscrepancy, heq] using
    congrArg abs (halfSpaceDiscrepancy_two_isoSphere reflY reflY_mem_centeredCube
      (reflY_mem_centeredGrid M) (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) t)

private lemma planarAngleDiscrepancy_pi_div_two_sub (M : ℕ) (t φ : ℝ) :
    planarAngleDiscrepancy M t (π / 2 - φ) = planarAngleDiscrepancy M t φ := by
  have heq : TauCeti.circleSphereHomeomorph ((π / 2 - φ : ℝ) : AddCircle (2 * π)) =
      isoSphere swapXY (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) := by
    apply Subtype.ext
    rw [TauCeti.circleSphereHomeomorph_coe]
    have hcoe : (isoSphere swapXY
        (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) : E2) =
        WithLp.toLp 2 ![Real.sin φ, Real.cos φ] := by
      change swapXY (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π)) : E2) = _
      rw [TauCeti.circleSphereHomeomorph_coe, swapXY_toLp]
    rw [hcoe, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  simpa only [planarAngleDiscrepancy, heq] using
    congrArg abs (halfSpaceDiscrepancy_two_isoSphere swapXY swapXY_mem_centeredCube
      (swapXY_mem_centeredGrid M) (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) t)

private lemma planarAngleDiscrepancy_pi_sub (M : ℕ) (t φ : ℝ) :
    planarAngleDiscrepancy M t (π - φ) = planarAngleDiscrepancy M t φ := by
  calc planarAngleDiscrepancy M t (π - φ)
      = planarAngleDiscrepancy M t (π / 2 - (φ - π / 2)) := by ring_nf
    _ = planarAngleDiscrepancy M t (φ - π / 2) :=
        planarAngleDiscrepancy_pi_div_two_sub M t (φ - π / 2)
    _ = planarAngleDiscrepancy M t (-(π / 2 - φ)) := by ring_nf
    _ = planarAngleDiscrepancy M t (π / 2 - φ) := planarAngleDiscrepancy_neg M t (π / 2 - φ)
    _ = planarAngleDiscrepancy M t φ := planarAngleDiscrepancy_pi_div_two_sub M t φ

/-- **8-fold dihedral symmetry reduction on $\mathbb{S}^1$.** For every grid parameter
$M \in \mathbb{N}$ and threshold $t \in \mathbb{R}$,
$$\int_{\mathbb{S}^1} |D_{2, M}(\theta, t)|\,d\sigma_2(\theta)
  = \frac{4}{\pi} \int_0^{\pi / 4} |D_{2, M}(\theta(\varphi), t)|\,d\varphi.$$ -/
theorem integral_abs_halfSpaceDiscrepancy_two_eq_four_div_pi_integral (M : ℕ) (t : ℝ) :
    ∫ θ, |halfSpaceDiscrepancy 2 M θ t|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (4 / π) * ∫ φ in (0 : ℝ)..(π / 4), planarAngleDiscrepancy M t φ := by
  let _hTwoPi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let g : AddCircle (2 * π) → ℝ := fun z ↦
    |halfSpaceDiscrepancy 2 M (TauCeti.circleSphereHomeomorph z) t|
  have hg_meas : AEStronglyMeasurable (fun θ : Metric.sphere (0 : E2) 1 ↦
      |halfSpaceDiscrepancy 2 M θ t|) (TauCeti.Probability.uniformSphereMeasure E2) :=
    (integrable_abs_halfSpaceDiscrepancy 2 M t).aestronglyMeasurable
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle] at hg_meas ⊢
  rw [integral_map TauCeti.circleSphereHomeomorph.continuous.aemeasurable hg_meas,
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * π) (-π) g]
  have hchg : (∫ φ in (-π)..(-π + 2 * π), g φ) =
      ∫ φ in (-π)..π, planarAngleDiscrepancy M t φ := by
    rw [show -π + 2 * π = π by ring]
    rfl
  rw [hchg]
  have h1 : ∫ φ in (-π)..π, planarAngleDiscrepancy M t φ =
      2 * ∫ φ in (0 : ℝ)..π, planarAngleDiscrepancy M t φ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_planarAngleDiscrepancy M t (-π) 0)
      (intervalIntegrable_planarAngleDiscrepancy M t 0 π)]
    have hneg : ∫ φ in (-π)..(0 : ℝ), planarAngleDiscrepancy M t φ =
        ∫ φ in (0 : ℝ)..π, planarAngleDiscrepancy M t φ := by
      have hsub := intervalIntegral.integral_comp_neg (a := (-π)) (b := (0 : ℝ))
        (planarAngleDiscrepancy M t)
      simp only [planarAngleDiscrepancy_neg, neg_zero, neg_neg] at hsub
      exact hsub
    rw [hneg, two_mul]
  have h2 : ∫ φ in (0 : ℝ)..π, planarAngleDiscrepancy M t φ =
      2 * ∫ φ in (0 : ℝ)..(π / 2), planarAngleDiscrepancy M t φ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_planarAngleDiscrepancy M t 0 (π / 2))
      (intervalIntegrable_planarAngleDiscrepancy M t (π / 2) π)]
    have hsub : ∫ φ in (π / 2)..π, planarAngleDiscrepancy M t φ =
        ∫ φ in (0 : ℝ)..(π / 2), planarAngleDiscrepancy M t φ := by
      have hs := intervalIntegral.integral_comp_sub_left (a := π / 2) (b := π)
        (planarAngleDiscrepancy M t) π
      simp only [planarAngleDiscrepancy_pi_sub, sub_self] at hs
      rw [show π - π / 2 = π / 2 by ring] at hs
      exact hs
    rw [hsub, two_mul]
  have h3 : ∫ φ in (0 : ℝ)..(π / 2), planarAngleDiscrepancy M t φ =
      2 * ∫ φ in (0 : ℝ)..(π / 4), planarAngleDiscrepancy M t φ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_planarAngleDiscrepancy M t 0 (π / 4))
      (intervalIntegrable_planarAngleDiscrepancy M t (π / 4) (π / 2))]
    have hsub : ∫ φ in (π / 4)..(π / 2), planarAngleDiscrepancy M t φ =
        ∫ φ in (0 : ℝ)..(π / 4), planarAngleDiscrepancy M t φ := by
      have hs := intervalIntegral.integral_comp_sub_left (a := π / 4) (b := π / 2)
        (planarAngleDiscrepancy M t) (π / 2)
      simp only [planarAngleDiscrepancy_pi_div_two_sub, sub_self] at hs
      rw [show π / 2 - π / 4 = π / 4 by ring] at hs
      exact hs
    rw [hsub, two_mul]
  rw [h1, h2, h3, smul_eq_mul]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ### 2. Clamped Ramp, Horizontal Slicing, and Midpoint Quadrature -/

/-- The clamped ramp $\mathrm{clamp}_L(u) = \max(0, \min(L, u))$ projecting $u \in \mathbb{R}$
onto $[0, L]$ when $L \ge 0$. -/
def clampedRamp (L u : ℝ) : ℝ :=
  max 0 (min L u)

/-- Definitional equation for `clampedRamp`. -/
theorem clampedRamp_def (L u : ℝ) : clampedRamp L u = max 0 (min L u) := by
  rw [clampedRamp]

/-- `clampedRamp L u` is nonnegative for all $L, u \in \mathbb{R}$. -/
theorem clampedRamp_nonneg (L u : ℝ) : 0 ≤ clampedRamp L u :=
  le_max_left 0 _

/-- For $L \ge 0$, `clampedRamp L u ≤ L`. -/
theorem clampedRamp_le {L : ℝ} (hL : 0 ≤ L) (u : ℝ) : clampedRamp L u ≤ L :=
  max_le hL (min_le_left L u)

/-- Non-expansiveness ($1$-Lipschitz bound) of `clampedRamp L`. -/
theorem abs_clampedRamp_sub_clampedRamp_le (L u v : ℝ) :
    |clampedRamp L u - clampedRamp L v| ≤ |u - v| := by
  simp only [clampedRamp]
  grind

/-- Continuity of `u ↦ clampedRamp L u`. -/
@[fun_prop]
theorem continuous_clampedRamp (L : ℝ) : Continuous (clampedRamp L) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Horizontal row-count representation of `centeredGrid 2 M` in direction $\varphi$ when
$\cos \varphi > 0$. -/
theorem card_filter_centeredGrid_two_eq_sum_clampedRamp (M : ℕ) {φ : ℝ}
    (hcos : 0 < Real.cos φ) (t : ℝ) :
    (((centeredGrid 2 M).filter fun y ↦
        ⟪(TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π)) :
          EuclideanSpace ℝ (Fin 2)), y⟫_ℝ ≤ t).card : ℝ) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        clampedRamp (2 * (M : ℝ) + 1)
          ((Int.floor (t / ((2 / (2 * (M : ℝ) + 1)) * Real.cos φ) -
            Real.tan φ * (k : ℝ) + (M : ℝ) + 1) : ℤ) : ℝ) := by
  classical
  set L : ℝ := 2 * (M : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  set h : ℝ := 2 / L
  have hh_pos : 0 < h := div_pos zero_lt_two hL_pos
  have hhcos : 0 < h * Real.cos φ := mul_pos hh_pos hcos
  set s : ℝ := t / (h * Real.cos φ)
  have hcard : (((centeredGrid 2 M).filter fun y ↦
      ⟪(TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π)) : E2), y⟫_ℝ ≤ t).card : ℝ) =
      ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
        if ⟪(TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π)) : E2),
            centeredGridPt 2 M ![p.1, p.2]⟫_ℝ ≤ t then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_centeredGrid_two M _
  rw [hcard, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcond (j : ℤ) : ⟪(TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π)) : E2),
      centeredGridPt 2 M ![j, k]⟫_ℝ ≤ t ↔ j ≤ Int.floor (s - Real.tan φ * (k : ℝ)) := by
    rw [TauCeti.circleSphereHomeomorph_coe, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [centeredGridPt_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    have hlin : (2 / L * (j : ℝ)) * Real.cos φ + (2 / L * (k : ℝ)) * Real.sin φ =
        (h * Real.cos φ) * ((j : ℝ) + Real.tan φ * (k : ℝ)) := by
      rw [Real.tan_eq_sin_div_cos]
      dsimp only [h]
      field_simp [hcos.ne']
    rw [hlin, ← le_div_iff₀' hhcos, show t / (h * Real.cos φ) = s from rfl,
      ← le_sub_iff_add_le, Int.le_floor]
  simp_rw [hcond, Finset.sum_boole]
  set r : ℤ := Int.floor (s - Real.tan φ * (k : ℝ))
  have hfilt_eq : (Finset.Icc (-(M : ℤ)) M).filter (fun j ↦ j ≤ r) =
      Finset.Icc (-(M : ℤ)) (min (M : ℤ) r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    tauto
  have hfl : Int.floor (s - Real.tan φ * (k : ℝ) + (M : ℝ) + 1) = r + (M : ℤ) + 1 := by
    have heq : s - Real.tan φ * (k : ℝ) + (M : ℝ) + 1 =
        (s - Real.tan φ * (k : ℝ)) + ((M : ℤ) + 1 : ℤ) := by push_cast; ring
    rw [heq, Int.floor_add_intCast]
    ring
  rw [hfilt_eq, Int.card_Icc, hfl, clampedRamp]
  have hcast_L : L = ((2 * (M : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hcast_L]
  have hmin : ((min (2 * (M : ℤ) + 1) (r + (M : ℤ) + 1) : ℤ) : ℝ) =
      min (((2 * (M : ℤ) + 1 : ℤ) : ℝ)) (((r + (M : ℤ) + 1 : ℤ) : ℝ)) := by
    exact_mod_cast Int.cast_min (a := 2 * (M : ℤ) + 1) (b := r + (M : ℤ) + 1)
  rw [← hmin]
  have hmax : (max (0 : ℤ) (min (2 * (M : ℤ) + 1) (r + (M : ℤ) + 1)) : ℝ) =
      max (0 : ℝ) (((min (2 * (M : ℤ) + 1) (r + (M : ℤ) + 1) : ℤ) : ℝ)) := by
    exact_mod_cast Int.cast_max (a := 0) (b := min (2 * (M : ℤ) + 1) (r + (M : ℤ) + 1))
  rw [← hmax]
  have hnat : (min (M : ℤ) r + 1 - -(M : ℤ)).toNat =
      (max (0 : ℤ) (min (2 * (M : ℤ) + 1) (r + (M : ℤ) + 1))).toNat := by
    simp only [min_def, max_def]
    split_ifs <;> omega
  have hmax_nonneg : (0 : ℤ) ≤ max (0 : ℤ) (min (2 * (M : ℤ) + 1) (r + (M : ℤ) + 1)) :=
    le_max_left 0 _
  rw [hnat]
  exact_mod_cast Int.toNat_of_nonneg hmax_nonneg

/-- Horizontal integral representation of the normalized planar half-space area
$\bigl(\frac{2M + 1}{2}\bigr)^2 \mathrm{vol}(P_{\theta(\varphi), t})$ when $\cos \varphi > 0$. -/
theorem scaled_volume_halfSpaceCube_two_eq_integral_clampedRamp (M : ℕ) {φ : ℝ}
    (hcos : 0 < Real.cos φ) (t : ℝ) :
    ((2 * (M : ℝ) + 1) / 2) ^ 2 *
        (volume (halfSpaceCube 2
          (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) t)).toReal =
      ∫ x in (-(2 * (M : ℝ) + 1) / 2)..((2 * (M : ℝ) + 1) / 2),
        clampedRamp (2 * (M : ℝ) + 1)
          (t / ((2 / (2 * (M : ℝ) + 1)) * Real.cos φ) + (2 * (M : ℝ) + 1) / 2 -
            Real.tan φ * x) := by
  set L : ℝ := 2 * (M : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  set h : ℝ := 2 / L
  have hh_pos : 0 < h := div_pos zero_lt_two hL_pos
  set s : ℝ := t / (h * Real.cos φ)
  let S : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      p.1 * Real.cos φ + p.2 * Real.sin φ ≤ t}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_Icc.preimage measurable_snd).inter
        (isClosed_le ((continuous_fst.mul continuous_const).add
          (continuous_snd.mul continuous_const)) continuous_const).measurableSet)
  have hpre : planeProdEquiv.symm ⁻¹'
      halfSpaceCube 2 (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) t = S := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, planeProdEquiv_symm_apply, mem_halfSpaceCube_iff,
      mem_centeredCube_two_iff, TauCeti.circleSphereHomeomorph_coe, PiLp.inner_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hu, hv⟩, hdot⟩ ↦ ⟨hu, hv, by linarith⟩,
      fun ⟨hu, hv, hdot⟩ ↦ ⟨⟨hu, hv⟩, by linarith⟩⟩
  have hvol_eq : volume (halfSpaceCube 2
      (TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * π))) t) = (volume.prod volume) S := by
    rw [← measurePreserving_planeProdEquiv.symm.measure_preimage
      (measurableSet_halfSpaceCube 2 _ _).nullMeasurableSet, hpre]
  have hslice (v : ℝ) : volume ((fun u ↦ (u, v)) ⁻¹' S) =
      (Set.Icc (-1 : ℝ) 1).indicator
        (fun y ↦ ENNReal.ofReal (clampedRamp 2 (t / Real.cos φ - Real.tan φ * y + 1))) v := by
    by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hv]
      have hset : (fun u ↦ (u, v)) ⁻¹' S =
          Set.Icc (-1 : ℝ) (min 1 (t / Real.cos φ - Real.tan φ * v)) := by
        ext u
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
        constructor
        · rintro ⟨⟨hu1, hu2⟩, _, hdot⟩
          refine ⟨hu1, hu2, ?_⟩
          rw [Real.tan_eq_sin_div_cos]
          have hmul : u * Real.cos φ ≤ t - v * Real.sin φ := by linarith
          rw [← le_div_iff₀ hcos] at hmul
          calc u ≤ (t - v * Real.sin φ) / Real.cos φ := hmul
            _ = t / Real.cos φ - Real.sin φ / Real.cos φ * v := by ring
        · rintro ⟨hu1, hu2, hle⟩
          refine ⟨⟨hu1, hu2⟩, hv, ?_⟩
          rw [Real.tan_eq_sin_div_cos] at hle
          have hmul : u ≤ (t - v * Real.sin φ) / Real.cos φ := by
            calc u ≤ t / Real.cos φ - Real.sin φ / Real.cos φ * v := hle
              _ = (t - v * Real.sin φ) / Real.cos φ := by ring
          rw [le_div_iff₀ hcos] at hmul
          linarith
      rw [hset, Real.volume_Icc]
      have hmin_eq : min 1 (t / Real.cos φ - Real.tan φ * v) - (-1) =
          min 2 (t / Real.cos φ - Real.tan φ * v + 1) := by
        simp only [min_def]
        split_ifs <;> linarith
      rw [hmin_eq, clampedRamp]
      rcases le_total 0 (min 2 (t / Real.cos φ - Real.tan φ * v + 1)) with hle0 | hlt0
      · rw [max_eq_right hle0]
      · rw [max_eq_left hlt0, ENNReal.ofReal_of_nonpos hlt0, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hv]
      have hset : (fun u ↦ (u, v)) ⁻¹' S = ∅ := by
        ext u
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        exact fun _ hv' ↦ absurd hv' hv
      simp [hset]
  have hcont_g : Continuous (fun y : ℝ ↦
      clampedRamp 2 (t / Real.cos φ - Real.tan φ * y + 1)) :=
    (continuous_clampedRamp 2).comp (by fun_prop)
  have hprod : (volume.prod volume) S =
      ENNReal.ofReal (∫ v in (-1 : ℝ)..1,
        clampedRamp 2 (t / Real.cos φ - Real.tan φ * v + 1)) := by
    rw [Measure.prod_apply_symm hS_meas]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hcont_g.integrableOn_Icc
        (Filter.Eventually.of_forall fun y ↦ clampedRamp_nonneg 2 _),
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint_nonneg : 0 ≤ ∫ v in (-1 : ℝ)..1,
      clampedRamp 2 (t / Real.cos φ - Real.tan φ * v + 1) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ clampedRamp_nonneg 2 _
  rw [hvol_eq, hprod, ENNReal.toReal_ofReal hint_nonneg]
  have hsub := intervalIntegral.integral_comp_mul_left
    (a := -L / 2) (b := L / 2)
    (fun v ↦ clampedRamp 2 (t / Real.cos φ - Real.tan φ * v + 1)) hh_pos.ne'
  have hb1 : h * (-L / 2) = -1 := by dsimp only [h]; field_simp [hL_pos.ne']
  have hb2 : h * (L / 2) = 1 := by dsimp only [h]; field_simp [hL_pos.ne']
  rw [hb1, hb2, smul_eq_mul] at hsub
  have hpt (x : ℝ) : clampedRamp 2 (t / Real.cos φ - Real.tan φ * (h * x) + 1) =
      h * clampedRamp L (s + L / 2 - Real.tan φ * x) := by
    have heq : t / Real.cos φ - Real.tan φ * (h * x) + 1 =
        h * (s + L / 2 - Real.tan φ * x) := by
      simp only [s, h]
      field_simp [hcos.ne', hL_pos.ne']
      ring
    have h2 : (2 : ℝ) = h * L := by dsimp only [h]; field_simp [hL_pos.ne']
    rw [heq, clampedRamp, clampedRamp]
    nth_rw 1 [h2]
    rw [← mul_min_of_nonneg _ _ hh_pos.le]
    nth_rw 1 [← mul_zero h]
    rw [← mul_max_of_nonneg _ _ hh_pos.le]
  have hmul : ∫ v in (-1 : ℝ)..1, clampedRamp 2 (t / Real.cos φ - Real.tan φ * v + 1) =
      h ^ 2 * ∫ x in (-L / 2)..(L / 2), clampedRamp L (s + L / 2 - Real.tan φ * x) := by
    have hsub' : h * ∫ x in (-L / 2)..(L / 2),
        clampedRamp 2 (t / Real.cos φ - Real.tan φ * (h * x) + 1) =
        ∫ v in (-1 : ℝ)..1, clampedRamp 2 (t / Real.cos φ - Real.tan φ * v + 1) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
    rw [← hsub']
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    ring
  rw [hmul]
  have hL_sq : (L / 2) ^ 2 * h ^ 2 = 1 := by
    simp only [h]
    field_simp [hL_pos.ne']
  rw [← mul_assoc, hL_sq, one_mul]

private lemma sum_unit_intervalIntegral_eq (M : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), f x =
      ∫ x in (-(2 * (M : ℝ) + 1) / 2)..((2 * (M : ℝ) + 1) / 2), f x := by
  have hrange : ∀ n : ℕ,
      ∑ i ∈ Finset.range n,
          ∫ x in (-(M : ℝ) - 1 / 2 + (i : ℝ))..(-(M : ℝ) - 1 / 2 + (i : ℝ) + 1), f x =
        ∫ x in (-(M : ℝ) - 1 / 2)..(-(M : ℝ) - 1 / 2 + (n : ℝ)), f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc,
        intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
          (hf.intervalIntegrable _ _)]
  have hbij : ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), f x =
      ∑ i ∈ Finset.range (2 * M + 1),
        ∫ x in (-(M : ℝ) - 1 / 2 + (i : ℝ))..(-(M : ℝ) - 1 / 2 + (i : ℝ) + 1), f x := by
    symm
    refine Finset.sum_bij (fun i _ ↦ -(M : ℤ) + (i : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨(k + (M : ℤ)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro i _
      have ha : -(M : ℝ) - 1 / 2 + (i : ℝ) = ((-(M : ℤ) + (i : ℤ) : ℤ) : ℝ) - 1 / 2 := by
        push_cast; ring
      have hb : -(M : ℝ) - 1 / 2 + (i : ℝ) + 1 = ((-(M : ℤ) + (i : ℤ) : ℤ) : ℝ) + 1 / 2 := by
        push_cast; ring
      rw [← ha, ← hb]
  rw [hbij, hrange (2 * M + 1)]
  congr 1 <;> push_cast <;> ring

/-- **Midpoint quadrature bound for the clamped ramp.** For every $M \in \mathbb{N}$, slope
$\alpha \in (0, 1)$, and shift $y_0 \in \mathbb{R}$, with $L = 2M + 1$,
$$\Bigl|\sum_{k = -M}^{M} \mathrm{clamp}_L(y_0 - \alpha k)
  - \int_{-L / 2}^{L / 2} \mathrm{clamp}_L(y_0 - \alpha x)\,dx\Bigr| \le 1.$$ -/
theorem abs_sum_clampedRamp_sub_integral_le_one (M : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (y₀ : ℝ) :
    |(∑ k ∈ Finset.Icc (-(M : ℤ)) M, clampedRamp (2 * (M : ℝ) + 1) (y₀ - α * (k : ℝ))) -
        ∫ x in (-(2 * (M : ℝ) + 1) / 2)..((2 * (M : ℝ) + 1) / 2),
          clampedRamp (2 * (M : ℝ) + 1) (y₀ - α * x)| ≤ 1 := by
  classical
  set L : ℝ := 2 * (M : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  let ell : ℝ → ℝ := fun x ↦ clampedRamp L (y₀ - α * x)
  have hell_cont : Continuous ell := (continuous_clampedRamp L).comp (by fun_prop)
  rw [← sum_unit_intervalIntegral_eq M hell_cont, ← Finset.sum_sub_distrib]
  set x1 : ℝ := (y₀ - L) / α
  set x2 : ℝ := y₀ / α
  set k1 : ℤ := Int.floor (x1 + 1 / 2)
  set k2 : ℤ := Int.floor (x2 + 1 / 2)
  have hexact (k : ℤ) (hk1 : k ≠ k1) (hk2 : k ≠ k2) :
      ell (k : ℝ) - ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ell x = 0 := by
    have hnot1 : ¬ ((k : ℝ) - 1 / 2 < x1 ∧ x1 < (k : ℝ) + 1 / 2) := by
      rintro ⟨h1, h2⟩
      exact hk1 (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
    have hnot2 : ¬ ((k : ℝ) - 1 / 2 < x2 ∧ x2 < (k : ℝ) + 1 / 2) := by
      rintro ⟨h1, h2⟩
      exact hk2 (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
    rcases le_or_gt ((k : ℝ) + 1 / 2) x1 with hcase1 | hgt1
    · have hconst : ∀ x ∈ Set.uIcc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), ell x = L := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hx_le : x ≤ x1 := hx.2.trans hcase1
        have hy_ge : L ≤ y₀ - α * x := by
          have hmul : α * x ≤ y₀ - L := by
            simpa [x1, mul_div_cancel₀ _ hα0.ne'] using mul_le_mul_of_nonneg_left hx_le hα0.le
          linarith
        simp [ell, clampedRamp, min_eq_left hy_ge, max_eq_right hL_pos.le]
      have hk_in : (k : ℝ) ∈ Set.uIcc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
        rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith
      rw [hconst _ hk_in, intervalIntegral.integral_congr hconst,
        intervalIntegral.integral_const]
      simp; ring
    · have hx1_le : x1 ≤ (k : ℝ) - 1 / 2 := by
        by_contra hlt; exact hnot1 ⟨by linarith, hgt1⟩
      rcases le_or_gt x2 ((k : ℝ) - 1 / 2) with hcase3 | hlt2
      · have hconst : ∀ x ∈ Set.uIcc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), ell x = 0 := by
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          have hx_ge : x2 ≤ x := hcase3.trans hx.1
          have hy_le : y₀ - α * x ≤ 0 := by
            have hmul : y₀ ≤ α * x := by
              simpa [x2, mul_div_cancel₀ _ hα0.ne'] using mul_le_mul_of_nonneg_left hx_ge hα0.le
            linarith
          simp [ell, clampedRamp, min_eq_right (hy_le.trans hL_pos.le), max_eq_left hy_le]
        have hk_in : (k : ℝ) ∈ Set.uIcc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
          rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith
        rw [hconst _ hk_in, intervalIntegral.integral_congr hconst]
        simp
      · have hx2_ge : (k : ℝ) + 1 / 2 ≤ x2 := by
          by_contra hgt; exact hnot2 ⟨hlt2, by linarith⟩
        have hlin : ∀ x ∈ Set.uIcc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
            ell x = y₀ - α * x := by
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          have hlo : 0 ≤ y₀ - α * x := by
            have hmul : α * x ≤ y₀ := by
              simpa [x2, mul_div_cancel₀ _ hα0.ne'] using
                mul_le_mul_of_nonneg_left (hx.2.trans hx2_ge) hα0.le
            linarith
          have hhi : y₀ - α * x ≤ L := by
            have hmul : y₀ - L ≤ α * x := by
              simpa [x1, mul_div_cancel₀ _ hα0.ne'] using
                mul_le_mul_of_nonneg_left (hx1_le.trans hx.1) hα0.le
            linarith
          simp [ell, clampedRamp, min_eq_right hhi, max_eq_right hlo]
        have hk_in : (k : ℝ) ∈ Set.uIcc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
          rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith
        have hantideriv : ∀ x ∈ Set.uIcc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2),
            HasDerivAt (fun x : ℝ ↦ y₀ * x - α * (x ^ 2 / 2)) (y₀ - α * x) x := by
          intro x _
          have h1 : HasDerivAt (fun x : ℝ ↦ y₀ * x) (y₀ * 1) x :=
            (hasDerivAt_id x).const_mul y₀
          have h2 : HasDerivAt (fun x : ℝ ↦ α * (x ^ 2 / 2)) (α * ((2 : ℝ) * x / 2)) x := by
            have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x :=
              hasDerivAt_pow 2 x
            simpa using (hp.div_const 2).const_mul α
          convert h1.sub h2 using 1
          ring
        rw [hlin _ hk_in, intervalIntegral.integral_congr hlin,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hantideriv
            ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
        ring
  have herr_le (k : ℤ) :
      |ell (k : ℝ) - ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ell x| ≤ 1 / 2 := by
    have hunit : ell (k : ℝ) = ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ell (k : ℝ) := by
      rw [intervalIntegral.integral_const]; ring
    rw [hunit, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hell_cont.intervalIntegrable _ _)]
    calc |∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), (ell (k : ℝ) - ell x)|
        ≤ ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), |ell (k : ℝ) - ell x| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), (1 / 2 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((continuous_const.sub hell_cont).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun x hx ↦ ?_
          calc |ell (k : ℝ) - ell x|
              ≤ |(y₀ - α * (k : ℝ)) - (y₀ - α * x)| := abs_clampedRamp_sub_clampedRamp_le L _ _
            _ = α * |x - (k : ℝ)| := by
                rw [show (y₀ - α * (k : ℝ)) - (y₀ - α * x) = α * (x - (k : ℝ)) by ring,
                  abs_mul, abs_of_pos hα0]
            _ ≤ 1 * (1 / 2) := by
                refine mul_le_mul hα1.le ?_ (abs_nonneg _) zero_le_one
                rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
            _ = 1 / 2 := one_mul _
      _ = 1 / 2 := by rw [intervalIntegral.integral_const]; ring
  let B : Finset ℤ := {k1, k2}
  calc |∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          (ell (k : ℝ) - ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ell x)|
      = |∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ∈ B),
          (ell (k : ℝ) - ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ell x)| := by
        congr 1
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
        rw [Finset.mem_filter, not_and] at hnot
        have hkB := hnot hk
        simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hkB
        exact hexact k hkB.1 hkB.2
    _ ≤ ∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ∈ B),
          |ell (k : ℝ) - ∫ x in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ell x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ (Finset.Icc (-(M : ℤ)) M).filter (· ∈ B), (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ herr_le k
    _ = (((Finset.Icc (-(M : ℤ)) M).filter (· ∈ B)).card : ℝ) * (1 / 2) := by
        simp [mul_comm]
    _ ≤ 2 * (1 / 2) := by
        have hcard : ((Finset.Icc (-(M : ℤ)) M).filter (· ∈ B)).card ≤ 2 := by
          calc ((Finset.Icc (-(M : ℤ)) M).filter (· ∈ B)).card
              ≤ B.card := Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
            _ ≤ 2 := Finset.card_le_two
        have hcardR : (((Finset.Icc (-(M : ℤ)) M).filter (· ∈ B)).card : ℝ) ≤ 2 := by
          exact_mod_cast hcard
        linarith
    _ = 1 := by norm_num

end NumberTheory.Discrepancy
