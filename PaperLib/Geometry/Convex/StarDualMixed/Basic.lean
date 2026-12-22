module

public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Extended Ray Gauges, Possibly-Unbounded Star Bodies, and Polar Volume Formulas

This module develops extended ray gauges, extended radial functions, possibly-unbounded star bodies,
and bounded star bodies in real normed spaces, providing an exact `ℝ≥0∞`-valued foundation that
handles both bounded and unbounded star-shaped sets without `Real.sSup` truncation at `⊤`:

- **Extended ray gauge and radial function (`Convex.erayGauge`, `Convex.erayRadial`)**:
  for $K \subseteq E$ and $x \in E$,
  $$\|x\|_K = \inf \{r \in \mathbb{R}_{\ge 0} \mid r > 0 \land x \in r K\} \in [0, \infty], \qquad
    \rho_K^{\mathrm{ext}}(x) = \|x\|_K^{-1} =
    \sup \{r \in \mathbb{R}_{\ge 0} \mid r > 0 \land r x \in K\},$$
  with monotonicity, empty-set and origin evaluations, positive homogeneity in vectors and sets,
  reflection and linear-equivalence equivariance, exact evaluation on open and closed balls, and
  agreement with `Convex.radialFun` on compact sets containing `0`.
- **Possibly-unbounded and bounded star bodies (`Convex.IsStarSetBody`,
  `Convex.IsBoundedStarBody`)**: star-shaped sets $K \subseteq E$ with $0 \in \mathrm{int}(K)$ and
  continuous real-valued gauge on the unit sphere; ambient continuity of `(erayGauge K ·).toReal`,
  continuity of `erayRadial K` into `ℝ≥0∞`, interior/closure/frontier level-set characterizations,
  constructions from $1$-homogeneous and $s$-homogeneous ($s > 0$) continuous gauges, linear
  equivalence invariance, bridges with `Convex.IsStarBody`, and open/closed ball instances.
- **Null-measurability, polar volume formula, $\mathrm{SL}(E)$ invariance, and Schwarz
  symmetrization**: every `IsBoundedStarBody` in a finite-dimensional real normed space with an
  additive Haar `volume` is null-measurable with finite positive volume, satisfies
  $$\mathrm{vol}(K) = \frac{1}{\dim E} \int_{\mathbb{S}_E} \rho_K^{\mathrm{ext}}(u)^{\dim E} \,
    d\sigma(u),$$
  is volume-invariant under determinant-$\pm 1$ linear equivalences, and has a bounded-star-body
  Schwarz symmetrization `MeasureTheory.symmetrizedBall volume K`.
- **Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 2)`**: bounded closed unit disk,
  unbounded slab `{x | |x 1| ≤ 1}` (`IsStarSetBody` and `¬ IsBoundedStarBody`), and empty set
  (`¬ IsStarSetBody ∅`).

## Main declarations

- `Convex.erayGauge`, `Convex.erayRadial`, `Convex.erayGauge_def`, `Convex.erayRadial_def`,
  `Convex.erayRadial_eq_iSup`, `Convex.erayGauge_anti`, `Convex.erayRadial_mono`,
  `Convex.erayGauge_empty`, `Convex.erayRadial_empty`, `Convex.erayGauge_zero_of_zero_mem`,
  `Convex.erayRadial_zero_of_zero_mem`, `Convex.erayGauge_le_one_of_mem`,
  `Convex.erayGauge_smul_pos`, `Convex.erayRadial_smul_pos`, `Convex.erayGauge_smul_set_pos`,
  `Convex.erayRadial_smul_set_pos`, `Convex.erayGauge_neg_set`, `Convex.erayRadial_neg_set`,
  `Convex.erayGauge_image_linearEquiv`, `Convex.erayRadial_image_linearEquiv`,
  `Convex.erayGauge_closedBall`, `Convex.erayRadial_closedBall`, `Convex.erayGauge_ball`,
  `Convex.erayRadial_ball`, `Convex.erayRadial_eq_ofReal_radialFun`,
  `Convex.toReal_erayRadial_eq_radialFun`.
- `Convex.IsStarSetBody`, `Convex.IsBoundedStarBody`, `Convex.IsStarSetBody.zero_mem`,
  `Convex.IsStarSetBody.nonempty`, `Convex.IsStarSetBody.exists_closedBall_subset`,
  `Convex.IsStarSetBody.erayGauge_ne_top`, `Convex.IsStarSetBody.erayRadial_pos`,
  `Convex.IsStarSetBody.continuous_erayGauge_ennreal`, `Convex.IsStarSetBody.continuous_erayRadial`,
  `Convex.IsStarSetBody.continuous_erayGauge_ambient`,
  `Convex.IsStarSetBody.mem_of_erayGauge_lt_one`, `Convex.IsStarSetBody.erayGauge_le_one_of_mem`,
  `Convex.IsStarSetBody.interior_eq_setOf_erayGauge_lt_one`,
  `Convex.IsStarSetBody.closure_eq_setOf_erayGauge_le_one`,
  `Convex.IsStarSetBody.frontier_eq_setOf_erayGauge_eq_one`,
  `Convex.IsStarSetBody.erayGauge_closure`, `Convex.IsStarSetBody.erayRadial_closure`,
  `Convex.IsStarSetBody.image_continuousLinearEquiv`, `Convex.IsStarSetBody.image_linearEquiv`,
  `Convex.IsStarSetBody.neg`, `Convex.erayGauge_setOf_le_one`,
  `Convex.toReal_erayGauge_setOf_le_one`, `Convex.IsStarSetBody.of_gauge`,
  `Convex.erayGauge_setOf_le_one_of_rpow`, `Convex.toReal_erayGauge_setOf_le_one_of_rpow`,
  `Convex.IsStarSetBody.of_rpow_gauge`.
- `Convex.IsBoundedStarBody.exists_closedBall_subset`,
  `Convex.IsBoundedStarBody.exists_subset_closedBall`, `Convex.IsBoundedStarBody.erayGauge_pos`,
  `Convex.IsBoundedStarBody.toReal_erayGauge_pos`, `Convex.IsBoundedStarBody.erayRadial_ne_top`,
  `Convex.IsBoundedStarBody.continuous_toReal_erayRadial`, `Convex.IsBoundedStarBody.of_gauge_pos`,
  `Convex.IsBoundedStarBody.of_rpow_gauge`,
  `Convex.IsBoundedStarBody.image_continuousLinearEquiv`,
  `Convex.IsBoundedStarBody.image_linearEquiv`, `Convex.IsBoundedStarBody.neg`,
  `Convex.IsStarBody.toIsBoundedStarBody`, `Convex.IsBoundedStarBody.closure_isStarBody`,
  `Convex.isBoundedStarBody_closedBall`, `Convex.isBoundedStarBody_ball`.
- `Convex.IsBoundedStarBody.nullMeasurableSet`, `Convex.IsBoundedStarBody.volume_pos`,
  `Convex.IsBoundedStarBody.volume_lt_top`, `Convex.IsBoundedStarBody.volume_eq_volume_closure`,
  `Convex.IsBoundedStarBody.volume_real_eq`, `Convex.IsBoundedStarBody.volume_image_linearEquiv`,
  `Convex.IsBoundedStarBody.volume_real_image_linearEquiv`,
  `Convex.IsBoundedStarBody.symmetrizedBall`.
- `Convex.isBoundedStarBody_closedBall_finTwo`, `Convex.isStarSetBody_slab_finTwo`,
  `Convex.not_isBoundedStarBody_slab_finTwo`, `Convex.not_isStarSetBody_empty`,
  `Convex.not_isStarSetBody_empty_finTwo`.

## References

* Trí Minh Lê, *Power-law asymptotics of fractional $L^p$ polar projection bodies*,
  arXiv:2601.05153 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Real Set
open scoped ENNReal NNReal Pointwise Topology

namespace Convex

/-! ### Private analytic helpers -/

private lemma ne_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

private lemma norm_unit_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma norm_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma continuousOn_unitProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousOn (fun x : E ↦ ‖x‖⁻¹ • x) ({0}ᶜ : Set E) :=
  (continuous_norm.continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.mpr hx).smul continuousOn_id

/-! ### Section 1: Extended ray gauge and radial function -/

section AlgebraicEray

variable {E F : Type*}

section SMul

variable [SMul ℝ E]

/-- The extended ray gauge $\|x\|_K = \inf \{r \in \mathbb{R}_{\ge 0} \mid r > 0 \land x \in r K\}$
valued in `ℝ≥0∞`. -/
def erayGauge (K : Set E) (x : E) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : 0 < r ∧ x ∈ (r : ℝ) • K), (r : ℝ≥0∞)

/-- The extended radial function $\rho_K^{\mathrm{ext}}(x) = \|x\|_K^{-1}$ valued in `ℝ≥0∞`. -/
def erayRadial (K : Set E) (x : E) : ℝ≥0∞ :=
  (erayGauge K x)⁻¹

/-- Definitional unfolding of `Convex.erayGauge`. -/
theorem erayGauge_def (K : Set E) (x : E) :
    erayGauge K x = ⨅ (r : ℝ≥0) (_ : 0 < r ∧ x ∈ (r : ℝ) • K), (r : ℝ≥0∞) :=
  rfl

/-- Definitional unfolding of `Convex.erayRadial`. -/
theorem erayRadial_def (K : Set E) (x : E) :
    erayRadial K x = (erayGauge K x)⁻¹ :=
  rfl

/-- `Convex.erayGauge` is antitone with respect to set inclusion. -/
theorem erayGauge_anti {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) (x : E) :
    erayGauge K₂ x ≤ erayGauge K₁ x :=
  iInf₂_mono' fun r hr ↦ ⟨r, ⟨hr.1, smul_set_mono h hr.2⟩, le_rfl⟩

/-- `Convex.erayRadial` is monotone with respect to set inclusion. -/
theorem erayRadial_mono {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) (x : E) :
    erayRadial K₁ x ≤ erayRadial K₂ x :=
  ENNReal.inv_le_inv.mpr (erayGauge_anti h x)

/-- The extended ray gauge of the empty set is identically `⊤`. -/
@[simp, grind =]
theorem erayGauge_empty (x : E) : erayGauge (∅ : Set E) x = ⊤ := by
  simp [erayGauge_def]

/-- The extended radial function of the empty set vanishes identically. -/
@[simp, grind =]
theorem erayRadial_empty (x : E) : erayRadial (∅ : Set E) x = 0 := by
  simp [erayRadial_def]

end SMul

section Module

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Supremum representation of `Convex.erayRadial`:
$\rho_K^{\mathrm{ext}}(x) = \sup \{r \in \mathbb{R}_{\ge 0} \mid r > 0 \land r x \in K\}$. -/
theorem erayRadial_eq_iSup (K : Set E) (x : E) :
    erayRadial K x = ⨆ (r : ℝ≥0) (_ : 0 < r ∧ (r : ℝ) • x ∈ K), (r : ℝ≥0∞) := by
  rw [erayRadial_def, erayGauge_def, ENNReal.inv_iInf]
  have hinner (s : ℝ≥0) :
      (⨅ (_ : 0 < s ∧ x ∈ (s : ℝ) • K), (s : ℝ≥0∞))⁻¹ =
        ⨆ (_ : 0 < s ∧ x ∈ (s : ℝ) • K), ((s : ℝ≥0∞))⁻¹ := by
    by_cases hs : 0 < s ∧ x ∈ (s : ℝ) • K <;> simp [hs]
  simp_rw [hinner]
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (iSup₂_le fun r hr ↦ ?_)
  · obtain ⟨hs_pos, y, hyK, hsy⟩ := hs
    have hmem : ((s⁻¹ : ℝ≥0) : ℝ) • x ∈ K := by
      have hs0 : (s : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hs_pos.ne'
      simpa [NNReal.coe_inv, ← hsy, inv_smul_smul₀ hs0] using hyK
    rw [← ENNReal.coe_inv hs_pos.ne']
    exact le_iSup₂_of_le s⁻¹ ⟨inv_pos.mpr hs_pos, hmem⟩ le_rfl
  · obtain ⟨hr_pos, hrx⟩ := hr
    have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr_pos.ne'
    have hmem : x ∈ ((r⁻¹ : ℝ≥0) : ℝ) • K :=
      ⟨(r : ℝ) • x, hrx, by simp [NNReal.coe_inv, inv_smul_smul₀ hr0]⟩
    have hinv : (r : ℝ≥0∞) = (((r⁻¹ : ℝ≥0) : ℝ≥0∞))⁻¹ := by
      rw [← ENNReal.coe_inv (inv_ne_zero hr_pos.ne'), inv_inv]
    rw [hinv]
    exact le_iSup₂_of_le r⁻¹ ⟨inv_pos.mpr hr_pos, hmem⟩ le_rfl

/-- If `0 ∈ K`, then `erayGauge K 0 = 0`. -/
theorem erayGauge_zero_of_zero_mem {K : Set E} (h0 : (0 : E) ∈ K) :
    erayGauge K 0 = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  exact iInf₂_le_of_le ε ⟨hε, 0, h0, smul_zero _⟩ le_rfl

/-- If `0 ∈ K`, then `erayRadial K 0 = ⊤`. -/
theorem erayRadial_zero_of_zero_mem {K : Set E} (h0 : (0 : E) ∈ K) :
    erayRadial K 0 = ⊤ := by
  rw [erayRadial_def, erayGauge_zero_of_zero_mem h0, ENNReal.inv_zero]

/-- Any point `x ∈ K` satisfies `erayGauge K x ≤ 1`. -/
theorem erayGauge_le_one_of_mem {K : Set E} {x : E} (hx : x ∈ K) :
    erayGauge K x ≤ 1 :=
  iInf₂_le_of_le 1 ⟨zero_lt_one, x, hx, by simp⟩ le_rfl

private lemma erayGauge_smul_pos_le (K : Set E) {c : ℝ≥0} (hc : 0 < c) (x : E) :
    erayGauge K ((c : ℝ) • x) ≤ (c : ℝ≥0∞) * erayGauge K x := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  suffices h : (c : ℝ≥0∞)⁻¹ * erayGauge K ((c : ℝ) • x) ≤ erayGauge K x by
    calc erayGauge K ((c : ℝ) • x)
        = (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * erayGauge K ((c : ℝ) • x)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
      _ ≤ (c : ℝ≥0∞) * erayGauge K x := by gcongr
  refine le_iInf₂ fun r hr ↦ ?_
  obtain ⟨hr_pos, y, hyK, hry⟩ := hr
  have hmem : (c : ℝ) • x ∈ ((c * r : ℝ≥0) : ℝ) • K :=
    ⟨y, hyK, by dsimp only at hry ⊢; rw [NNReal.coe_mul, mul_smul, hry]⟩
  have hle : erayGauge K ((c : ℝ) • x) ≤ ((c * r : ℝ≥0) : ℝ≥0∞) :=
    iInf₂_le (c * r) ⟨mul_pos hc hr_pos, hmem⟩
  calc (c : ℝ≥0∞)⁻¹ * erayGauge K ((c : ℝ) • x)
      ≤ (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * (r : ℝ≥0∞)) := by
        rw [← ENNReal.coe_mul]; gcongr
    _ = (r : ℝ≥0∞) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Positive `1`-homogeneity of `Convex.erayGauge`: for `c : ℝ≥0` with `0 < c`,
`erayGauge K ((c : ℝ) • x) = (c : ℝ≥0∞) * erayGauge K x`. -/
theorem erayGauge_smul_pos (K : Set E) {c : ℝ≥0} (hc : 0 < c) (x : E) :
    erayGauge K ((c : ℝ) • x) = (c : ℝ≥0∞) * erayGauge K x := by
  refine le_antisymm (erayGauge_smul_pos_le K hc x) ?_
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc.ne'
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hinv := erayGauge_smul_pos_le K (inv_pos.mpr hc) ((c : ℝ) • x)
  have hcancel : ((c⁻¹ : ℝ≥0) : ℝ) • ((c : ℝ) • x) = x := by
    rw [NNReal.coe_inv, inv_smul_smul₀ (NNReal.coe_ne_zero.mpr hc.ne')]
  rw [hcancel, ENNReal.coe_inv hc.ne'] at hinv
  calc (c : ℝ≥0∞) * erayGauge K x
      ≤ (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * erayGauge K ((c : ℝ) • x)) := by gcongr
    _ = erayGauge K ((c : ℝ) • x) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]

/-- Positive `(-1)`-homogeneity of `Convex.erayRadial`: for `c : ℝ≥0` with `0 < c`,
`erayRadial K ((c : ℝ) • x) = (c : ℝ≥0∞)⁻¹ * erayRadial K x`. -/
theorem erayRadial_smul_pos (K : Set E) {c : ℝ≥0} (hc : 0 < c) (x : E) :
    erayRadial K ((c : ℝ) • x) = (c : ℝ≥0∞)⁻¹ * erayRadial K x := by
  rw [erayRadial_def, erayGauge_smul_pos K hc x,
    ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.mpr hc.ne')) (Or.inl ENNReal.coe_ne_top),
    erayRadial_def]

/-- Positive set scaling of `Convex.erayGauge`: for `c : ℝ≥0` with `0 < c`,
`erayGauge ((c : ℝ) • K) x = (c : ℝ≥0∞)⁻¹ * erayGauge K x`. -/
theorem erayGauge_smul_set_pos (K : Set E) {c : ℝ≥0} (hc : 0 < c) (x : E) :
    erayGauge ((c : ℝ) • K) x = (c : ℝ≥0∞)⁻¹ * erayGauge K x := by
  have hc_real : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc.ne'
  have heq : erayGauge ((c : ℝ) • K) x = erayGauge K (((c⁻¹ : ℝ≥0) : ℝ) • x) := by
    rw [erayGauge_def, erayGauge_def]
    refine iInf_congr fun r ↦ ?_
    have hiff : x ∈ (r : ℝ) • ((c : ℝ) • K) ↔ ((c⁻¹ : ℝ≥0) : ℝ) • x ∈ (r : ℝ) • K := by
      rw [smul_comm, NNReal.coe_inv]
      exact ⟨fun ⟨y, hy, hcy⟩ ↦ by simpa [← hcy, inv_smul_smul₀ hc_real] using hy,
        fun hy ↦ ⟨(c : ℝ)⁻¹ • x, hy, smul_inv_smul₀ hc_real x⟩⟩
    simp_rw [hiff]
  rw [heq, erayGauge_smul_pos K (inv_pos.mpr hc) x, ENNReal.coe_inv hc.ne']

/-- Positive set scaling of `Convex.erayRadial`: for `c : ℝ≥0` with `0 < c`,
`erayRadial ((c : ℝ) • K) x = (c : ℝ≥0∞) * erayRadial K x`. -/
theorem erayRadial_smul_set_pos (K : Set E) {c : ℝ≥0} (hc : 0 < c) (x : E) :
    erayRadial ((c : ℝ) • K) x = (c : ℝ≥0∞) * erayRadial K x := by
  rw [erayRadial_def, erayGauge_smul_set_pos K hc x,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top))
      (Or.inl (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc.ne'))),
    inv_inv, erayRadial_def]

/-- Reflection equivariance of `Convex.erayGauge`: `erayGauge (-K) x = erayGauge K (-x)`. -/
@[simp, grind =]
theorem erayGauge_neg_set (K : Set E) (x : E) :
    erayGauge (-K) x = erayGauge K (-x) := by
  rw [erayGauge_def, erayGauge_def]
  refine iInf_congr fun r ↦ ?_
  have hiff : x ∈ (r : ℝ) • (-K) ↔ -x ∈ (r : ℝ) • K := by
    simp only [mem_smul_set, mem_neg]
    exact ⟨fun ⟨y, hy, hry⟩ ↦ ⟨-y, hy, by rw [smul_neg, hry]⟩,
      fun ⟨y, hy, hry⟩ ↦ ⟨-y, by simpa using hy, by rw [smul_neg, hry, neg_neg]⟩⟩
  simp_rw [hiff]

/-- Reflection equivariance of `Convex.erayRadial`: `erayRadial (-K) x = erayRadial K (-x)`. -/
@[simp, grind =]
theorem erayRadial_neg_set (K : Set E) (x : E) :
    erayRadial (-K) x = erayRadial K (-x) := by
  rw [erayRadial_def, erayGauge_neg_set, erayRadial_def]

/-- Linear-equivalence equivariance of `Convex.erayGauge`. -/
@[simp, grind =]
theorem erayGauge_image_linearEquiv (K : Set E) (φ : E ≃ₗ[ℝ] F) (y : F) :
    erayGauge (φ '' K) y = erayGauge K (φ.symm y) := by
  rw [erayGauge_def, erayGauge_def]
  refine iInf_congr fun r ↦ ?_
  have hiff : y ∈ (r : ℝ) • (φ '' K) ↔ φ.symm y ∈ (r : ℝ) • K := by
    simp only [mem_smul_set, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨w, hw, rfl⟩, hrz⟩
      exact ⟨w, hw, by rw [← hrz, ← map_smul, φ.symm_apply_apply]⟩
    · rintro ⟨w, hw, hrw⟩
      exact ⟨φ w, ⟨w, hw, rfl⟩, by rw [← map_smul, hrw, φ.apply_symm_apply]⟩
  simp_rw [hiff]

/-- Linear-equivalence equivariance of `Convex.erayRadial`. -/
@[simp, grind =]
theorem erayRadial_image_linearEquiv (K : Set E) (φ : E ≃ₗ[ℝ] F) (y : F) :
    erayRadial (φ '' K) y = erayRadial K (φ.symm y) := by
  rw [erayRadial_def, erayGauge_image_linearEquiv, erayRadial_def]

end Module

end AlgebraicEray

section MetricEray

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact evaluation of `Convex.erayGauge` on a centered closed ball `closedBall 0 r` (`r > 0`). -/
@[simp, grind =]
theorem erayGauge_closedBall {r : ℝ} (hr : 0 < r) (x : E) :
    erayGauge (closedBall (0 : E) r) x = ENNReal.ofReal (‖x‖ / r) := by
  refine le_antisymm ?_ (le_iInf₂ fun s hs ↦ ?_)
  · by_cases hx : x = 0
    · subst hx
      simpa using erayGauge_zero_of_zero_mem (mem_closedBall_self hr.le)
    · set s : ℝ≥0 := ⟨‖x‖ / r, div_nonneg (norm_nonneg x) hr.le⟩
      have hs_pos : 0 < s := div_pos (norm_pos_iff.mpr hx) hr
      have hs0 : (s : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hs_pos.ne'
      have hmem : x ∈ (s : ℝ) • closedBall (0 : E) r := by
        refine ⟨(s : ℝ)⁻¹ • x, ?_, smul_inv_smul₀ hs0 x⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr s.coe_nonneg)]
        have hsr : (s : ℝ)⁻¹ * ‖x‖ = r := by
          change (‖x‖ / r)⁻¹ * ‖x‖ = r
          rw [inv_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
        exact hsr.le
      calc ENNReal.ofReal (‖x‖ / r) = (s : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal s.coe_nonneg
        _ ≥ erayGauge (closedBall (0 : E) r) x := iInf₂_le s ⟨hs_pos, hmem⟩
  · obtain ⟨hs_pos, y, hy, hsy⟩ := hs
    have hnorm : ‖x‖ ≤ (s : ℝ) * r := by
      rw [← hsy, norm_smul, Real.norm_of_nonneg s.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) s.coe_nonneg
    have hdiv : ‖x‖ / r ≤ (s : ℝ) := (div_le_iff₀ hr).mpr hnorm
    exact (ENNReal.ofReal_le_ofReal hdiv).trans_eq (ENNReal.ofReal_coe_nnreal)

/-- Exact evaluation of `Convex.erayRadial` on a centered closed ball `closedBall 0 r` (`r > 0`). -/
@[simp, grind =]
theorem erayRadial_closedBall {r : ℝ} (hr : 0 < r) (x : E) :
    erayRadial (closedBall (0 : E) r) x = (ENNReal.ofReal (‖x‖ / r))⁻¹ := by
  rw [erayRadial_def, erayGauge_closedBall hr x]

/-- Exact evaluation of `Convex.erayGauge` on a centered open ball `ball 0 r` (`r > 0`). -/
@[simp, grind =]
theorem erayGauge_ball {r : ℝ} (hr : 0 < r) (x : E) :
    erayGauge (ball (0 : E) r) x = ENNReal.ofReal (‖x‖ / r) := by
  refine le_antisymm ?_
    ((erayGauge_closedBall hr x).symm.trans_le (erayGauge_anti ball_subset_closedBall x))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set s₀ : ℝ≥0 := ⟨‖x‖ / r, div_nonneg (norm_nonneg x) hr.le⟩
  set s : ℝ≥0 := s₀ + ε
  have hs_pos : 0 < s := add_pos_of_nonneg_of_pos zero_le hε
  have hs0 : (s : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hs_pos.ne'
  have hmem : x ∈ (s : ℝ) • ball (0 : E) r := by
    refine ⟨(s : ℝ)⁻¹ • x, ?_, smul_inv_smul₀ hs0 x⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr s.coe_nonneg)]
    rw [inv_mul_lt_iff₀ (NNReal.coe_pos.mpr hs_pos), ← div_lt_iff₀ hr]
    change (s₀ : ℝ) < (s₀ : ℝ) + (ε : ℝ)
    exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε)
  calc erayGauge (ball (0 : E) r) x
      ≤ (s : ℝ≥0∞) := iInf₂_le s ⟨hs_pos, hmem⟩
    _ = ENNReal.ofReal (‖x‖ / r) + (ε : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.ofReal_eq_coe_nnreal (div_nonneg (norm_nonneg x) hr.le)]
      rfl

/-- Exact evaluation of `Convex.erayRadial` on a centered open ball `ball 0 r` (`r > 0`). -/
@[simp, grind =]
theorem erayRadial_ball {r : ℝ} (hr : 0 < r) (x : E) :
    erayRadial (ball (0 : E) r) x = (ENNReal.ofReal (‖x‖ / r))⁻¹ := by
  rw [erayRadial_def, erayGauge_ball hr x]

/-- For a compact set `K` containing `0` and any `x ≠ 0`, `erayRadial K x` agrees with
`ENNReal.ofReal (radialFun K x)`. -/
theorem erayRadial_eq_ofReal_radialFun {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∈ K)
    {x : E} (hx : x ≠ 0) :
    erayRadial K x = ENNReal.ofReal (radialFun K x) := by
  rw [erayRadial_eq_iSup]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) ?_
  · have hle : (r : ℝ) ≤ radialFun K x :=
      le_csSup (bddAbove_radialSet hK hx) ⟨r.coe_nonneg, hr.2⟩
    exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal hle)
  · rcases eq_or_lt_of_le (radialFun_nonneg K x) with hr0 | hr_pos
    · simp [← hr0]
    · set r : ℝ≥0 := ⟨radialFun K x, hr_pos.le⟩
      have hr_mem : (r : ℝ) • x ∈ K := radialFun_smul_mem hK h0 hx
      calc ENNReal.ofReal (radialFun K x)
          = (r : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hr_pos.le
        _ ≤ ⨆ (s : ℝ≥0) (_ : 0 < s ∧ (s : ℝ) • x ∈ K), (s : ℝ≥0∞) :=
          le_iSup₂_of_le r ⟨hr_pos, hr_mem⟩ le_rfl

/-- For a compact set `K` containing `0` and any `x ≠ 0`, `(erayRadial K x).toReal` equals
`radialFun K x`. -/
theorem toReal_erayRadial_eq_radialFun {K : Set E} (hK : IsCompact K) (h0 : (0 : E) ∈ K)
    {x : E} (hx : x ≠ 0) :
    (erayRadial K x).toReal = radialFun K x := by
  rw [erayRadial_eq_ofReal_radialFun hK h0 hx, ENNReal.toReal_ofReal (radialFun_nonneg K x)]

end MetricEray

/-! ### Section 2: Possibly-unbounded star bodies and bounded star bodies -/

section StarBodies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `K ⊆ E` is a possibly-unbounded star body (`IsStarSetBody`) if it is star-shaped at
`0`, contains `0` in its interior, and has continuous real-valued ray gauge on the unit sphere. -/
@[mk_iff]
structure IsStarSetBody (K : Set E) : Prop where
  /-- `K` is star-shaped at the origin `0`. -/
  starConvex : StarConvex ℝ (0 : E) K
  /-- The origin `0` lies in `interior K`. -/
  zero_mem_interior : (0 : E) ∈ interior K
  /-- The real-valued ray gauge `u ↦ (erayGauge K u.1).toReal` is continuous on the unit sphere. -/
  continuous_erayGauge : Continuous (fun u : sphere (0 : E) 1 ↦ (erayGauge K u.val).toReal)

/-- A subset `K ⊆ E` is a bounded star body (`IsBoundedStarBody`) if it is an `IsStarSetBody`
that is bounded in `E` (not necessarily closed). -/
@[mk_iff]
structure IsBoundedStarBody (K : Set E) : Prop extends IsStarSetBody K where
  /-- `K` is metrically bounded. -/
  isBounded : Bornology.IsBounded K

namespace IsStarSetBody

variable {K : Set E}

/-- Every `IsStarSetBody` contains `0`. -/
theorem zero_mem (hK : IsStarSetBody K) : (0 : E) ∈ K :=
  interior_subset hK.zero_mem_interior

/-- Every `IsStarSetBody` is nonempty. -/
theorem nonempty (hK : IsStarSetBody K) : K.Nonempty :=
  ⟨0, hK.zero_mem⟩

/-- Every `IsStarSetBody` contains a positive-radius closed ball centered at `0`. -/
theorem exists_closedBall_subset (hK : IsStarSetBody K) :
    ∃ r > 0, closedBall (0 : E) r ⊆ K :=
  Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hK.zero_mem_interior)

/-- For any `IsStarSetBody K`, `erayGauge K x` is finite (`≠ ⊤`) everywhere on `E`. -/
theorem erayGauge_ne_top (hK : IsStarSetBody K) (x : E) : erayGauge K x ≠ ⊤ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_closedBall_subset
  refine ((erayGauge_anti hr_sub x).trans_lt ?_).ne
  rw [erayGauge_closedBall hr_pos x]
  exact ENNReal.ofReal_lt_top

/-- For any `IsStarSetBody K`, `erayRadial K x` is strictly positive everywhere on `E`. -/
theorem erayRadial_pos (hK : IsStarSetBody K) (x : E) : 0 < erayRadial K x :=
  ENNReal.inv_pos.mpr (hK.erayGauge_ne_top x)

/-- Continuity of `u ↦ erayGauge K u.1` into `ℝ≥0∞` on the unit sphere. -/
theorem continuous_erayGauge_ennreal (hK : IsStarSetBody K) :
    Continuous (fun u : sphere (0 : E) 1 ↦ erayGauge K u.val) := by
  have heq : (fun u : sphere (0 : E) 1 ↦ erayGauge K u.val) =
      fun u : sphere (0 : E) 1 ↦ ENNReal.ofReal (erayGauge K u.val).toReal :=
    funext fun u ↦ (ENNReal.ofReal_toReal (hK.erayGauge_ne_top u.val)).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp hK.continuous_erayGauge

/-- Continuity of `u ↦ erayRadial K u.1` into `ℝ≥0∞` on the unit sphere (valid for both bounded and
unbounded star bodies). -/
theorem continuous_erayRadial (hK : IsStarSetBody K) :
    Continuous (fun u : sphere (0 : E) 1 ↦ erayRadial K u.val) :=
  continuous_inv.comp hK.continuous_erayGauge_ennreal

/-- Ambient continuity of `x ↦ (erayGauge K x).toReal` on the whole space `E`. -/
theorem continuous_erayGauge_ambient (hK : IsStarSetBody K) :
    Continuous (fun x : E ↦ (erayGauge K x).toReal) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_closedBall_subset
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε * r, mul_pos hε hr_pos, fun y hy ↦ ?_⟩
    rw [dist_zero_right] at hy
    rw [erayGauge_zero_of_zero_mem hK.zero_mem, ENNReal.toReal_zero, Real.dist_0_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : erayGauge K y ≤ ENNReal.ofReal (‖y‖ / r) :=
      (erayGauge_anti hr_sub y).trans_eq (erayGauge_closedBall hr_pos y)
    have hle_real : (erayGauge K y).toReal ≤ ‖y‖ / r :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (norm_nonneg y) hr_pos.le))
    exact hle_real.trans_lt ((div_lt_iff₀ hr_pos).mpr hy)
  · have hsph : ContinuousOn (fun y : E ↦ (erayGauge K y).toReal) (sphere (0 : E) 1) :=
      continuousOn_iff_continuous_domRestrict.mpr hK.continuous_erayGauge
    have hcomp : ContinuousOn (fun y : E ↦ ‖y‖ * (erayGauge K (‖y‖⁻¹ • y)).toReal)
        ({0}ᶜ : Set E) :=
      continuous_norm.continuousOn.mul
        (hsph.comp continuousOn_unitProj fun _ hy ↦
          mem_sphere_zero_iff_norm.mpr (norm_unit_smul_eq_one hy))
    refine (hcomp.continuousAt (isOpen_ne.mem_nhds hx)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    set c : ℝ≥0 := ⟨‖y‖, norm_nonneg y⟩
    have hc : 0 < c := norm_pos_iff.mpr hy
    have hsmul : (c : ℝ) • (‖y‖⁻¹ • y) = y := norm_smul_unit hy
    calc ‖y‖ * (erayGauge K (‖y‖⁻¹ • y)).toReal
        = ((c : ℝ≥0∞) * erayGauge K (‖y‖⁻¹ • y)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl
      _ = (erayGauge K y).toReal := by rw [← erayGauge_smul_pos K hc, hsmul]

/-- Any vector with `erayGauge K x < 1` lies in `K`. -/
theorem mem_of_erayGauge_lt_one (hK : IsStarSetBody K) {x : E} (hlt : erayGauge K x < 1) :
    x ∈ K := by
  rw [erayGauge_def, iInf_lt_iff] at hlt
  obtain ⟨r, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨⟨_, y, hyK, hry⟩, hr1⟩ := hlt
  have hr_le : (r : ℝ) ≤ 1 := by exact_mod_cast hr1.le
  rw [← hry]
  exact hK.starConvex.smul_mem hyK r.coe_nonneg hr_le

/-- Any point `x ∈ K` satisfies `erayGauge K x ≤ 1`. -/
theorem erayGauge_le_one_of_mem (_ : IsStarSetBody K) {x : E} (hx : x ∈ K) :
    erayGauge K x ≤ 1 :=
  Convex.erayGauge_le_one_of_mem hx

/-- Exact gauge level-set description of `interior K`:
`interior K = {x | (erayGauge K x).toReal < 1}`. -/
theorem interior_eq_setOf_erayGauge_lt_one (hK : IsStarSetBody K) :
    interior K = {x : E | (erayGauge K x).toReal < 1} := by
  have hopen : IsOpen {x : E | (erayGauge K x).toReal < 1} :=
    isOpen_lt hK.continuous_erayGauge_ambient continuous_const
  have hsub : {x : E | (erayGauge K x).toReal < 1} ⊆ K := fun x hx ↦ by
    refine hK.mem_of_erayGauge_lt_one ?_
    rw [← ENNReal.ofReal_toReal (hK.erayGauge_ne_top x), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx
  refine Subset.antisymm (fun x hx ↦ ?_) (hopen.subset_interior_iff.mpr hsub)
  by_cases hx0 : x = 0
  · subst hx0
    simp [erayGauge_zero_of_zero_mem hK.zero_mem]
  · obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    set δ : ℝ := ε / (2 * ‖x‖)
    have hδ_pos : 0 < δ := div_pos hε_pos (mul_pos two_pos (norm_pos_iff.mpr hx0))
    have hc_pos : 0 < 1 + δ := by linarith
    have hmem : (1 + δ) • x ∈ K := by
      refine hball (mem_ball_iff_norm.mpr ?_)
      have hsub_smul : (1 + δ) • x - x = δ • x := by rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub_smul, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hhalf : δ * ‖x‖ = ε / 2 := by
        dsimp [δ]
        have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        field_simp
      linarith
    set c : ℝ≥0 := ⟨1 + δ, hc_pos.le⟩
    have hle : (c : ℝ≥0∞) * erayGauge K x ≤ 1 := by
      rw [← erayGauge_smul_pos K (show 0 < c from hc_pos)]
      exact hK.erayGauge_le_one_of_mem hmem
    have hle_real : (1 + δ) * (erayGauge K x).toReal ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hle
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one] at h
      exact h
    change (erayGauge K x).toReal < 1
    nlinarith [ENNReal.toReal_nonneg (a := erayGauge K x)]

/-- Exact gauge level-set description of `closure K`:
`closure K = {x | (erayGauge K x).toReal ≤ 1}`. -/
theorem closure_eq_setOf_erayGauge_le_one (hK : IsStarSetBody K) :
    closure K = {x : E | (erayGauge K x).toReal ≤ 1} := by
  have hclosed : IsClosed {x : E | (erayGauge K x).toReal ≤ 1} :=
    isClosed_le hK.continuous_erayGauge_ambient continuous_const
  have hsub : K ⊆ {x : E | (erayGauge K x).toReal ≤ 1} := fun x hx ↦
    (ENNReal.toReal_mono ENNReal.one_ne_top (hK.erayGauge_le_one_of_mem hx)).trans_eq
      ENNReal.toReal_one
  refine Subset.antisymm (closure_minimal hsub hclosed) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨0, hK.zero_mem, by simpa using hε⟩
  · set δ : ℝ := min (1 / 2) (ε / (2 * ‖x‖))
    have hδ_pos : 0 < δ :=
      lt_min (by norm_num) (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hx0)))
    have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set t : ℝ≥0 := ⟨1 - δ, sub_nonneg.mpr hδ_lt_one.le⟩
    have ht_pos : 0 < t := sub_pos.mpr hδ_lt_one
    have ht_mem : (t : ℝ) • x ∈ K := by
      refine hK.mem_of_erayGauge_lt_one ?_
      rw [erayGauge_smul_pos K ht_pos, ← ENNReal.ofReal_toReal (hK.erayGauge_ne_top x),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul t.coe_nonneg, ← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
      calc (t : ℝ) * (erayGauge K x).toReal
          ≤ (1 - δ) * 1 := mul_le_mul le_rfl hx ENNReal.toReal_nonneg t.coe_nonneg
        _ < 1 := by linarith
    refine ⟨(t : ℝ) • x, ht_mem, ?_⟩
    have hdiff : x - (t : ℝ) • x = δ • x := by
      rw [show (t : ℝ) = 1 - δ from rfl, sub_smul, one_smul, sub_sub_cancel]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hle : δ * ‖x‖ ≤ ε / (2 * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg x)
    have hhalf : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by
      have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      field_simp
    linarith

/-- Exact gauge level-set description of `frontier K`:
`frontier K = {x | (erayGauge K x).toReal = 1}`. -/
theorem frontier_eq_setOf_erayGauge_eq_one (hK : IsStarSetBody K) :
    frontier K = {x : E | (erayGauge K x).toReal = 1} := by
  rw [frontier, hK.closure_eq_setOf_erayGauge_le_one, hK.interior_eq_setOf_erayGauge_lt_one]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Taking the closure of an `IsStarSetBody` preserves `erayGauge` everywhere. -/
@[simp]
theorem erayGauge_closure (hK : IsStarSetBody K) (x : E) :
    erayGauge (closure K) x = erayGauge K x := by
  refine le_antisymm (erayGauge_anti subset_closure x) ?_
  rw [← ENNReal.ofReal_toReal (hK.erayGauge_ne_top x)]
  refine le_iInf₂ fun r hr ↦ ?_
  obtain ⟨hr_pos, y, hy, hry⟩ := hr
  rw [hK.closure_eq_setOf_erayGauge_le_one, mem_ofPred_eq] at hy
  have heq : (erayGauge K x).toReal = (r : ℝ) * (erayGauge K y).toReal := by
    rw [← hry, erayGauge_smul_pos K hr_pos y, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hle : (erayGauge K x).toReal ≤ (r : ℝ) := by
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hy r.coe_nonneg).trans_eq (mul_one _)
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal

/-- Taking the closure of an `IsStarSetBody` preserves `erayRadial` everywhere. -/
@[simp]
theorem erayRadial_closure (hK : IsStarSetBody K) (x : E) :
    erayRadial (closure K) x = erayRadial K x := by
  rw [erayRadial_def, hK.erayGauge_closure x, erayRadial_def]

/-- Invariance of `IsStarSetBody` under continuous linear equivalences `φ : E ≃L[ℝ] E`. -/
theorem image_continuousLinearEquiv (hK : IsStarSetBody K) (φ : E ≃L[ℝ] E) :
    IsStarSetBody (φ '' K) where
  starConvex := by simpa using hK.starConvex.linear_image φ.toLinearMap
  zero_mem_interior := by
    have h0 : (0 : E) ∈ φ '' interior K := ⟨0, hK.zero_mem_interior, map_zero φ⟩
    exact (φ.toHomeomorph.image_interior K ▸ h0)
  continuous_erayGauge := by
    have heq : (fun u : sphere (0 : E) 1 ↦ (erayGauge (φ '' K) u.val).toReal) =
        fun u : sphere (0 : E) 1 ↦ (erayGauge K (φ.symm u.val)).toReal := funext fun u ↦ by
      have himg : φ '' K = φ.toLinearEquiv '' K := rfl
      rw [himg, erayGauge_image_linearEquiv]
      rfl
    rw [heq]
    exact hK.continuous_erayGauge_ambient.comp (φ.symm.continuous.comp continuous_subtypeVal)

/-- Invariance of `IsStarSetBody` under linear equivalences `φ : E ≃ₗ[ℝ] E` in finite dimensions. -/
theorem image_linearEquiv [FiniteDimensional ℝ E] (hK : IsStarSetBody K) (φ : E ≃ₗ[ℝ] E) :
    IsStarSetBody (φ '' K) :=
  hK.image_continuousLinearEquiv φ.toContinuousLinearEquiv

/-- Central reflection `-K` of an `IsStarSetBody` is an `IsStarSetBody`. -/
theorem neg (hK : IsStarSetBody K) : IsStarSetBody (-K) := by
  have hneg : -K = (ContinuousLinearEquiv.neg ℝ : E ≃L[ℝ] E) '' K := by
    ext x
    simp only [mem_neg, mem_image, ContinuousLinearEquiv.neg_apply]
    exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, neg_neg]⟩
  rw [hneg]
  exact hK.image_continuousLinearEquiv (ContinuousLinearEquiv.neg ℝ)

end IsStarSetBody

end StarBodies

/-! ### Constructing star bodies from homogeneous and fractional-power gauges -/

section OfGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g : E → ℝ` is nonnegative and positively `1`-homogeneous, then the extended ray gauge of
its unit sublevel set `{x | g x ≤ 1}` equals `ENNReal.ofReal (g x)`. -/
theorem erayGauge_setOf_le_one {g : E → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x : E, g (c • x) = c * g x) (x : E) :
    erayGauge {y : E | g y ≤ 1} x = ENNReal.ofReal (g x) := by
  have hg0 : g 0 = 0 := by
    have h := hg_hom 2 two_pos 0
    rw [smul_zero] at h
    linarith
  refine le_antisymm ?_ (le_iInf₂ fun r hr ↦ ?_)
  · rcases eq_or_lt_of_le (hg_nonneg x) with hgx0 | hgx_pos
    · rw [← hgx0, ENNReal.ofReal_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have hε_real : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hmem : x ∈ (ε : ℝ) • {y : E | g y ≤ 1} := by
        refine ⟨(ε : ℝ)⁻¹ • x, ?_, smul_inv_smul₀ hε_real.ne' x⟩
        rw [mem_ofPred_eq, hg_hom (ε : ℝ)⁻¹ (inv_pos.mpr hε_real) x, ← hgx0, mul_zero]
        exact zero_le_one
      exact iInf₂_le ε ⟨hε, hmem⟩
    · set r : ℝ≥0 := ⟨g x, hgx_pos.le⟩
      have hmem : x ∈ (r : ℝ) • {y : E | g y ≤ 1} := by
        refine ⟨(g x)⁻¹ • x, ?_, smul_inv_smul₀ hgx_pos.ne' x⟩
        rw [mem_ofPred_eq, hg_hom (g x)⁻¹ (inv_pos.mpr hgx_pos) x, inv_mul_cancel₀ hgx_pos.ne']
      calc ENNReal.ofReal (g x) = (r : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hgx_pos.le
        _ ≥ erayGauge {y : E | g y ≤ 1} x := iInf₂_le r ⟨hgx_pos, hmem⟩
  · obtain ⟨hr_pos, y, hy, hry⟩ := hr
    have hle : g x ≤ (r : ℝ) := by
      rw [← hry, hg_hom (r : ℝ) (NNReal.coe_pos.mpr hr_pos) y]
      exact (mul_le_mul_of_nonneg_left hy r.coe_nonneg).trans_eq (mul_one _)
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal

/-- Real-valued ray gauge of `{x | g x ≤ 1}` for a nonnegative positively `1`-homogeneous `g`. -/
theorem toReal_erayGauge_setOf_le_one {g : E → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x : E, g (c • x) = c * g x) (x : E) :
    (erayGauge {y : E | g y ≤ 1} x).toReal = g x := by
  rw [erayGauge_setOf_le_one hg_nonneg hg_hom x, ENNReal.toReal_ofReal (hg_nonneg x)]

/-- A continuous, nonnegative, positively `1`-homogeneous function `g : E → ℝ` defines a
possibly-unbounded star body `{x | g x ≤ 1}`. -/
theorem IsStarSetBody.of_gauge {g : E → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x : E, g (c • x) = c * g x) :
    IsStarSetBody {x : E | g x ≤ 1} where
  starConvex := by
    have hg0 : g 0 = 0 := by
      have h := hg_hom 2 two_pos 0; rw [smul_zero] at h; linarith
    intro x hx a b _ hb hab
    rw [smul_zero, zero_add, mem_ofPred_eq]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [hg0]
    · rw [hg_hom b hb_pos x]
      have hb1 : b ≤ 1 := by linarith
      exact (mul_le_mul hb1 hx (hg_nonneg x) zero_le_one).trans_eq (mul_one _)
  zero_mem_interior := by
    have hg0 : g 0 = 0 := by
      have h := hg_hom 2 two_pos 0; rw [smul_zero] at h; linarith
    have hopen : IsOpen {x : E | g x < 1} := isOpen_lt hg_cont continuous_const
    have hsub : {x : E | g x < 1} ⊆ {x : E | g x ≤ 1} := fun _ hx ↦ le_of_lt (mem_ofPred_eq.mp hx)
    refine interior_mono hsub ?_
    rw [hopen.interior_eq]
    change g 0 < 1
    linarith
  continuous_erayGauge := by
    have heq : (fun u : sphere (0 : E) 1 ↦ (erayGauge {x : E | g x ≤ 1} u.val).toReal) =
        fun u : sphere (0 : E) 1 ↦ g u.val :=
      funext fun u ↦ toReal_erayGauge_setOf_le_one hg_nonneg hg_hom u.val
    rw [heq]
    exact hg_cont.comp continuous_subtypeVal

/-- If `g : E → ℝ` is nonnegative and positively `s`-homogeneous (`0 < s`), then the extended ray
gauge of `{x | g x ≤ 1}` equals `ENNReal.ofReal (g x ^ s⁻¹)`. -/
theorem erayGauge_setOf_le_one_of_rpow {g : E → ℝ} {s : ℝ} (hs : 0 < s)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x : E, g (c • x) = c ^ s * g x) (x : E) :
    erayGauge {y : E | g y ≤ 1} x = ENNReal.ofReal (g x ^ s⁻¹) := by
  have hset : {y : E | g y ≤ 1} = {y : E | g y ^ s⁻¹ ≤ 1} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [← Real.rpow_le_rpow_iff (hg_nonneg y) zero_le_one (inv_pos.mpr hs), Real.one_rpow]
  have h_nonneg (y : E) : 0 ≤ g y ^ s⁻¹ := Real.rpow_nonneg (hg_nonneg y) s⁻¹
  have h_hom (c : ℝ) (hc : 0 < c) (y : E) : g (c • y) ^ s⁻¹ = c * g y ^ s⁻¹ := by
    rw [hg_hom c hc y, Real.mul_rpow (Real.rpow_nonneg hc.le s) (hg_nonneg y),
      ← Real.rpow_mul hc.le, mul_inv_cancel₀ hs.ne', Real.rpow_one]
  rw [hset, erayGauge_setOf_le_one h_nonneg h_hom x]

/-- Real-valued ray gauge of `{x | g x ≤ 1}` for a nonnegative positively `s`-homogeneous `g`
(`0 < s`). -/
theorem toReal_erayGauge_setOf_le_one_of_rpow {g : E → ℝ} {s : ℝ} (hs : 0 < s)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x : E, g (c • x) = c ^ s * g x) (x : E) :
    (erayGauge {y : E | g y ≤ 1} x).toReal = g x ^ s⁻¹ := by
  rw [erayGauge_setOf_le_one_of_rpow hs hg_nonneg hg_hom x,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (hg_nonneg x) s⁻¹)]

/-- A continuous, nonnegative, positively `s`-homogeneous function `g : E → ℝ` (`0 < s`) defines a
possibly-unbounded star body `{x | g x ≤ 1}`. -/
theorem IsStarSetBody.of_rpow_gauge {g : E → ℝ} {s : ℝ} (hs : 0 < s) (hg_cont : Continuous g)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x : E, g (c • x) = c ^ s * g x) :
    IsStarSetBody {x : E | g x ≤ 1} := by
  have hset : {y : E | g y ≤ 1} = {y : E | g y ^ s⁻¹ ≤ 1} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [← Real.rpow_le_rpow_iff (hg_nonneg y) zero_le_one (inv_pos.mpr hs), Real.one_rpow]
  have h_cont : Continuous (fun y : E ↦ g y ^ s⁻¹) :=
    hg_cont.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hs.le)
  have h_nonneg (y : E) : 0 ≤ g y ^ s⁻¹ := Real.rpow_nonneg (hg_nonneg y) s⁻¹
  have h_hom (c : ℝ) (hc : 0 < c) (y : E) : g (c • y) ^ s⁻¹ = c * g y ^ s⁻¹ := by
    rw [hg_hom c hc y, Real.mul_rpow (Real.rpow_nonneg hc.le s) (hg_nonneg y),
      ← Real.rpow_mul hc.le, mul_inv_cancel₀ hs.ne', Real.rpow_one]
  rw [hset]
  exact IsStarSetBody.of_gauge h_cont h_nonneg h_hom

end OfGauge

/-! ### Bounded star bodies (`IsBoundedStarBody`) -/

section BoundedStarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsBoundedStarBody

variable {K : Set E}

/-- Every `IsBoundedStarBody` contains a positive-radius closed ball centered at `0`. -/
theorem exists_closedBall_subset (hK : IsBoundedStarBody K) :
    ∃ r > 0, closedBall (0 : E) r ⊆ K :=
  hK.toIsStarSetBody.exists_closedBall_subset

/-- Every `IsBoundedStarBody` is contained in a positive-radius closed ball centered at `0`. -/
theorem exists_subset_closedBall (hK : IsBoundedStarBody K) :
    ∃ R > 0, K ⊆ closedBall (0 : E) R := by
  obtain ⟨R, hR_pos, hR⟩ := hK.isBounded.exists_pos_norm_le
  exact ⟨R, hR_pos, fun x hx ↦ mem_closedBall_zero_iff.mpr (hR x hx)⟩

/-- For any `IsBoundedStarBody K` and `x ≠ 0`, `0 < erayGauge K x`. -/
theorem erayGauge_pos (hK : IsBoundedStarBody K) {x : E} (hx : x ≠ 0) :
    0 < erayGauge K x := by
  obtain ⟨R, hR_pos, hR_sub⟩ := hK.exists_subset_closedBall
  have hpos : 0 < ENNReal.ofReal (‖x‖ / R) :=
    ENNReal.ofReal_pos.mpr (div_pos (norm_pos_iff.mpr hx) hR_pos)
  exact hpos.trans_le ((erayGauge_closedBall hR_pos x).symm.trans_le (erayGauge_anti hR_sub x))

/-- For any `IsBoundedStarBody K` and `x ≠ 0`, `0 < (erayGauge K x).toReal`. -/
theorem toReal_erayGauge_pos (hK : IsBoundedStarBody K) {x : E} (hx : x ≠ 0) :
    0 < (erayGauge K x).toReal :=
  ENNReal.toReal_pos (hK.erayGauge_pos hx).ne' (hK.erayGauge_ne_top x)

/-- For any `IsBoundedStarBody K` and `x ≠ 0`, `erayRadial K x ≠ ⊤`. -/
theorem erayRadial_ne_top (hK : IsBoundedStarBody K) {x : E} (hx : x ≠ 0) :
    erayRadial K x ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (hK.erayGauge_pos hx).ne'

/-- Continuity of `u ↦ (erayRadial K u.1).toReal` on the unit sphere for any `IsBoundedStarBody`. -/
theorem continuous_toReal_erayRadial (hK : IsBoundedStarBody K) :
    Continuous (fun u : sphere (0 : E) 1 ↦ (erayRadial K u.val).toReal) := by
  have heq : (fun u : sphere (0 : E) 1 ↦ (erayRadial K u.val).toReal) =
      fun u : sphere (0 : E) 1 ↦ ((erayGauge K u.val).toReal)⁻¹ :=
    funext fun u ↦ by rw [erayRadial_def, ENNReal.toReal_inv]
  rw [heq]
  exact hK.continuous_erayGauge.inv₀ fun u ↦
    (hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)).ne'

/-- In a proper normed space, a continuous, nonnegative, positively `1`-homogeneous function `g`
that is strictly positive on the unit sphere defines an `IsBoundedStarBody {x | g x ≤ 1}`. -/
theorem of_gauge_pos [ProperSpace E] {g : E → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_hom : ∀ c : ℝ, 0 < c → ∀ x : E, g (c • x) = c * g x)
    (hg_pos : ∀ u : sphere (0 : E) 1, 0 < g u.val) :
    IsBoundedStarBody {x : E | g x ≤ 1} where
  toIsStarSetBody := IsStarSetBody.of_gauge hg_cont hg_nonneg hg_hom
  isBounded := by
    by_cases hne : (sphere (0 : E) 1).Nonempty
    · have : CompactSpace (sphere (0 : E) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
      have hne_univ : (univ : Set (sphere (0 : E) 1)).Nonempty :=
        let ⟨u, hu⟩ := hne; ⟨⟨u, hu⟩, trivial⟩
      obtain ⟨u₀, -, hu₀_min⟩ :=
        isCompact_univ.exists_isMinOn hne_univ (hg_cont.comp continuous_subtypeVal).continuousOn
      have hm_pos : 0 < g u₀.val := hg_pos u₀
      refine (isBounded_closedBall (x := (0 : E)) (r := (g u₀.val)⁻¹)).subset fun x hx ↦
        mem_closedBall_zero_iff.mpr ?_
      by_cases hx0 : x = 0
      · subst hx0; rw [norm_zero]; exact inv_nonneg.mpr hm_pos.le
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hu_mem : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 :=
          mem_sphere_zero_iff_norm.mpr (norm_unit_smul_eq_one hx0)
        have hmin : g u₀.val ≤ g (‖x‖⁻¹ • x) := hu₀_min (mem_univ ⟨‖x‖⁻¹ • x, hu_mem⟩)
        have hgx : ‖x‖ * g u₀.val ≤ 1 := by
          calc ‖x‖ * g u₀.val
              ≤ ‖x‖ * g (‖x‖⁻¹ • x) := mul_le_mul_of_nonneg_left hmin hnorm_pos.le
            _ = g (‖x‖ • (‖x‖⁻¹ • x)) := (hg_hom ‖x‖ hnorm_pos _).symm
            _ = g x := by rw [norm_smul_unit hx0]
            _ ≤ 1 := hx
        rw [← one_div, le_div_iff₀ hm_pos]
        exact hgx
    · refine (isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun x _ ↦ ?_
      by_cases hx0 : x = 0
      · subst hx0; exact mem_closedBall_self zero_le_one
      · exact (hne ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_unit_smul_eq_one hx0)⟩).elim

/-- In a proper normed space, a continuous, nonnegative, positively `s`-homogeneous function `g`
(`0 < s`) that is strictly positive on the unit sphere defines an
`IsBoundedStarBody {x | g x ≤ 1}`. -/
theorem of_rpow_gauge [ProperSpace E] {g : E → ℝ} {s : ℝ} (hs : 0 < s) (hg_cont : Continuous g)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_hom : ∀ c : ℝ, 0 < c → ∀ x : E, g (c • x) = c ^ s * g x)
    (hg_pos : ∀ u : sphere (0 : E) 1, 0 < g u.val) :
    IsBoundedStarBody {x : E | g x ≤ 1} := by
  have hset : {y : E | g y ≤ 1} = {y : E | g y ^ s⁻¹ ≤ 1} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [← Real.rpow_le_rpow_iff (hg_nonneg y) zero_le_one (inv_pos.mpr hs), Real.one_rpow]
  have h_cont : Continuous (fun y : E ↦ g y ^ s⁻¹) :=
    hg_cont.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hs.le)
  have h_nonneg (y : E) : 0 ≤ g y ^ s⁻¹ := Real.rpow_nonneg (hg_nonneg y) s⁻¹
  have h_hom (c : ℝ) (hc : 0 < c) (y : E) : g (c • y) ^ s⁻¹ = c * g y ^ s⁻¹ := by
    rw [hg_hom c hc y, Real.mul_rpow (Real.rpow_nonneg hc.le s) (hg_nonneg y),
      ← Real.rpow_mul hc.le, mul_inv_cancel₀ hs.ne', Real.rpow_one]
  rw [hset]
  exact of_gauge_pos h_cont h_nonneg h_hom fun u ↦ Real.rpow_pos_of_pos (hg_pos u) s⁻¹

/-- Invariance of `IsBoundedStarBody` under continuous linear equivalences `φ : E ≃L[ℝ] E`. -/
theorem image_continuousLinearEquiv (hK : IsBoundedStarBody K) (φ : E ≃L[ℝ] E) :
    IsBoundedStarBody (φ '' K) where
  toIsStarSetBody := hK.toIsStarSetBody.image_continuousLinearEquiv φ
  isBounded := φ.toContinuousLinearMap.lipschitzWith.isBounded_image hK.isBounded

/-- Invariance of `IsBoundedStarBody` under linear equivalences `φ : E ≃ₗ[ℝ] E` in finite
dimensions. -/
theorem image_linearEquiv [FiniteDimensional ℝ E] (hK : IsBoundedStarBody K) (φ : E ≃ₗ[ℝ] E) :
    IsBoundedStarBody (φ '' K) :=
  hK.image_continuousLinearEquiv φ.toContinuousLinearEquiv

/-- Central reflection `-K` of an `IsBoundedStarBody` is an `IsBoundedStarBody`. -/
theorem neg (hK : IsBoundedStarBody K) : IsBoundedStarBody (-K) where
  toIsStarSetBody := hK.toIsStarSetBody.neg
  isBounded := hK.isBounded.neg

/-- In a proper normed space, the closure of any `IsBoundedStarBody` is a compact `IsStarBody`. -/
theorem closure_isStarBody [ProperSpace E] (hK : IsBoundedStarBody K) :
    IsStarBody (closure K) where
  isCompact := hK.isBounded.isCompact_closure
  starConvex := by
    rw [hK.closure_eq_setOf_erayGauge_le_one]
    intro x hx a b _ hb hab
    rw [smul_zero, zero_add, mem_ofPred_eq]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [erayGauge_zero_of_zero_mem hK.zero_mem]
    · set c : ℝ≥0 := ⟨b, hb_pos.le⟩
      have hsmul : (erayGauge K (b • x)).toReal = b * (erayGauge K x).toReal := by
        change (erayGauge K ((c : ℝ) • x)).toReal = (c : ℝ) * (erayGauge K x).toReal
        rw [erayGauge_smul_pos K (show 0 < c from hb_pos), ENNReal.toReal_mul, ENNReal.coe_toReal]
      rw [hsmul]
      have hb1 : b ≤ 1 := by linarith
      exact (mul_le_mul hb1 hx ENNReal.toReal_nonneg zero_le_one).trans_eq (mul_one _)
  zero_mem_interior := interior_mono subset_closure hK.zero_mem_interior
  continuous_radialFun := by
    have heq : (fun u : sphere (0 : E) 1 ↦ radialFun (closure K) u.val) =
        fun u : sphere (0 : E) 1 ↦ (erayRadial K u.val).toReal := funext fun u ↦ by
      rw [← toReal_erayRadial_eq_radialFun hK.isBounded.isCompact_closure
        (subset_closure hK.zero_mem) (ne_zero_of_mem_sphere u.property), hK.erayRadial_closure]
    rw [heq]
    exact hK.continuous_toReal_erayRadial

end IsBoundedStarBody

/-- Every compact `IsStarBody` is an `IsBoundedStarBody`. -/
theorem IsStarBody.toIsBoundedStarBody {K : Set E} (hK : IsStarBody K) :
    IsBoundedStarBody K where
  starConvex := hK.starConvex
  zero_mem_interior := hK.zero_mem_interior
  isBounded := hK.isBounded
  continuous_erayGauge := by
    have heq : (fun u : sphere (0 : E) 1 ↦ (erayGauge K u.val).toReal) =
        fun u : sphere (0 : E) 1 ↦ (radialFun K u.val)⁻¹ := funext fun u ↦ by
      have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
      have hrad : erayRadial K u.val = ENNReal.ofReal (radialFun K u.val) :=
        erayRadial_eq_ofReal_radialFun hK.isCompact hK.zero_mem hu
      have hinv : erayGauge K u.val = (erayRadial K u.val)⁻¹ := by rw [erayRadial_def, inv_inv]
      rw [hinv, hrad, ENNReal.toReal_inv, ENNReal.toReal_ofReal (radialFun_nonneg K u.val)]
    rw [heq]
    exact hK.continuous_radialFun.inv₀ fun u ↦ (hK.radialFun_pos
        (ne_zero_of_mem_sphere u.property)).ne'

/-- Every centered closed ball of positive radius is an `IsBoundedStarBody`. -/
theorem isBoundedStarBody_closedBall {r : ℝ} (hr : 0 < r) :
    IsBoundedStarBody (closedBall (0 : E) r) where
  starConvex := (convex_closedBall (0 : E) r).starConvex (mem_closedBall_self hr.le)
  zero_mem_interior := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr)
  isBounded := isBounded_closedBall
  continuous_erayGauge := by
    have heq : (fun u : sphere (0 : E) 1 ↦ (erayGauge (closedBall (0 : E) r) u.val).toReal) =
        fun _ ↦ 1 / r := funext fun u ↦ by
      rw [erayGauge_closedBall hr u.val, mem_sphere_zero_iff_norm.mp u.property,
        ENNReal.toReal_ofReal (div_nonneg zero_le_one hr.le)]
    rw [heq]
    exact continuous_const

/-- Every centered open ball of positive radius is an `IsBoundedStarBody`. -/
theorem isBoundedStarBody_ball {r : ℝ} (hr : 0 < r) :
    IsBoundedStarBody (ball (0 : E) r) where
  starConvex := (convex_ball (0 : E) r).starConvex (mem_ball_self hr)
  zero_mem_interior := by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr
  isBounded := isBounded_ball
  continuous_erayGauge := by
    have heq : (fun u : sphere (0 : E) 1 ↦ (erayGauge (ball (0 : E) r) u.val).toReal) =
        fun _ ↦ 1 / r := funext fun u ↦ by
      rw [erayGauge_ball hr u.val, mem_sphere_zero_iff_norm.mp u.property,
        ENNReal.toReal_ofReal (div_nonneg zero_le_one hr.le)]
    rw [heq]
    exact continuous_const

end BoundedStarBody

/-! ### Section 3: Null-measurability, polar volume formula, `SL(E)` invariance, symmetrization -/

section MeasureAndVolumeBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

/-- Every `IsBoundedStarBody` has strictly positive volume. -/
theorem IsBoundedStarBody.volume_pos {K : Set E} (hK : IsBoundedStarBody K) :
    0 < (volume : Measure E) K :=
  (isOpen_interior.measure_pos (volume : Measure E) ⟨0, hK.zero_mem_interior⟩).trans_le
    (measure_mono interior_subset)

/-- Every `IsBoundedStarBody` in a proper normed space has finite volume (`volume K < ⊤`). -/
theorem IsBoundedStarBody.volume_lt_top [ProperSpace E] {K : Set E} (hK : IsBoundedStarBody K) :
    (volume : Measure E) K < ⊤ :=
  (measure_mono subset_closure).trans_lt hK.isBounded.isCompact_closure.measure_lt_top

end MeasureAndVolumeBasic

section MeasureAndVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma volume_frontier_eq_zero_of_isBoundedStarBody {K : Set E} (hK : IsBoundedStarBody K) :
    (volume : Measure E) (frontier K) = 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hopen : IsOpen K := isOpen_discrete K
    have hclosed : IsClosed K := isClosed_discrete K
    rw [frontier, hclosed.closure_eq, hopen.interior_eq, sdiff_self, measure_empty]
  · have hcomp : IsCompact (frontier K) :=
      hK.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hint : Integrable ((frontier K).indicator (fun _ ↦ (1 : ℝ))) (volume : Measure E) :=
      (integrableOn_const hcomp.measure_lt_top.ne).integrable_indicator
        isClosed_frontier.measurableSet
    have hreal : (volume : Measure E).real (frontier K) = 0 := by
      rw [← integral_indicator_one isClosed_frontier.measurableSet]
      change ∫ x, (frontier K).indicator (fun _ ↦ (1 : ℝ)) x ∂(volume : Measure E) = 0
      rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
      refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
      have hgu_pos : 0 < (erayGauge K u.val).toReal :=
        hK.toReal_erayGauge_pos (ne_zero_of_mem_sphere u.property)
      set r₀ : ℝ := ((erayGauge K u.val).toReal)⁻¹
      have hae : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
          r ^ (Module.finrank ℝ E - 1) • (frontier K).indicator (fun _ ↦ (1 : ℝ)) (r • u.val) =
            0 := by
        have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ r₀ := by
          simp only [ae_iff, not_not]
          exact measure_singleton r₀
        filter_upwards [ae_restrict_of_ae hne, self_mem_ae_restrict measurableSet_Ioi] with r hr_ne
          hr_pos
        have hr_gt : 0 < r := hr_pos
        set r' : ℝ≥0 := ⟨r, hr_gt.le⟩
        have hr_nn : 0 < r' := hr_gt
        have hr_eq : (r' : ℝ) = r := rfl
        have hnotmem : r • u.val ∉ frontier K := by
          rw [hK.frontier_eq_setOf_erayGauge_eq_one, mem_ofPred_eq]
          have hsmul : (erayGauge K (r • u.val)).toReal = r * (erayGauge K u.val).toReal := by
            rw [← hr_eq, erayGauge_smul_pos K hr_nn u.val, ENNReal.toReal_mul, ENNReal.coe_toReal]
          rw [hsmul]
          intro heq
          exact hr_ne (eq_inv_of_mul_eq_one_left heq)
        simp [indicator_of_notMem hnotmem]
      exact integral_eq_zero_of_ae hae
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right hcomp.measure_lt_top.ne

namespace IsBoundedStarBody

variable {K : Set E}

/-- Every `IsBoundedStarBody` is null-measurable with respect to `volume`. -/
theorem nullMeasurableSet (hK : IsBoundedStarBody K) :
    NullMeasurableSet K (volume : Measure E) := by
  have hsub : K \ interior K ⊆ frontier K :=
    sdiff_subset_sdiff_left subset_closure
  have hnull : (volume : Measure E) (K \ interior K) = 0 :=
    measure_mono_null hsub (volume_frontier_eq_zero_of_isBoundedStarBody hK)
  have hunion : interior K ∪ (K \ interior K) = K := union_sdiff_cancel interior_subset
  rw [← hunion]
  exact isOpen_interior.measurableSet.nullMeasurableSet.union (NullMeasurableSet.of_null hnull)

/-- A bounded star body and its closure have equal `volume`. -/
theorem volume_eq_volume_closure (hK : IsBoundedStarBody K) :
    (volume : Measure E) K = (volume : Measure E) (closure K) := by
  refine le_antisymm (measure_mono subset_closure) ?_
  have hcov : closure K ⊆ K ∪ frontier K := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr ⟨hx, fun hint ↦ hxK (interior_subset hint)⟩
  calc (volume : Measure E) (closure K)
      ≤ (volume : Measure E) (K ∪ frontier K) := measure_mono hcov
    _ ≤ (volume : Measure E) K + (volume : Measure E) (frontier K) := measure_union_le K _
    _ = (volume : Measure E) K := by rw [volume_frontier_eq_zero_of_isBoundedStarBody hK, add_zero]

/-- Polar volume formula for any `IsBoundedStarBody K` in a nontrivial finite-dimensional normed
space:
`volume.real K = (finrank ℝ E)⁻¹ * ∫ u : sphere 0 1, (erayRadial K u.1).toReal ^ finrank ℝ E`. -/
theorem volume_real_eq [Nontrivial E] (hK : IsBoundedStarBody K) :
    (volume : Measure E).real K = (Module.finrank ℝ E : ℝ)⁻¹ *
      ∫ u : sphere (0 : E) 1, (erayRadial K u.val).toReal ^ Module.finrank ℝ E
        ∂(volume : Measure E).toSphere := by
  set Q := closure K
  have hQ : IsStarBody Q := hK.closure_isStarBody
  have hvol_eq : (volume : Measure E).real K = (volume : Measure E).real Q := by
    simp [Measure.real, hK.volume_eq_volume_closure, Q]
  rw [hvol_eq]
  have hint : Integrable (Q.indicator (fun _ ↦ (1 : ℝ))) (volume : Measure E) :=
    (integrableOn_const hQ.isCompact.measure_lt_top.ne).integrable_indicator
      hQ.isClosed.measurableSet
  rw [← integral_indicator_one hQ.isClosed.measurableSet]
  change ∫ x, Q.indicator (fun _ ↦ (1 : ℝ)) x ∂(volume : Measure E) = _
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  set d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hray (u : sphere (0 : E) 1) :
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • Q.indicator (fun _ ↦ (1 : ℝ)) (r • u.val) =
        (d : ℝ)⁻¹ * (erayRadial K u.val).toReal ^ d := by
    have hu : u.val ≠ 0 := ne_zero_of_mem_sphere u.property
    have hrad_eq : radialFun Q u.val = (erayRadial K u.val).toReal := by
      rw [← toReal_erayRadial_eq_radialFun hQ.isCompact hQ.zero_mem hu, hK.erayRadial_closure]
    have hfun (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
        r ^ (d - 1) • Q.indicator (fun _ ↦ (1 : ℝ)) (r • u.val) =
          (Iic (radialFun Q u.val)).indicator (fun t : ℝ ↦ t ^ (d - 1)) r := by
      have hiff := smul_mem_iff_le_radialFun hQ.isCompact hQ.starConvex hQ.zero_mem hu hr.out.le
      rw [smul_eq_mul]
      by_cases hm : r • u.val ∈ Q
      · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm : r ∈ Iic _), mul_one]
      · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (hiff.mpr h)), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, ← intervalIntegral.integral_of_le (radialFun_nonneg Q u.val),
      integral_pow, hd_sub,
      show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by exact_mod_cast hd_sub,
      zero_pow hd.ne', sub_zero, div_eq_inv_mul, hrad_eq]
  rw [integral_congr_ae (ae_of_all _ hray), integral_const_mul]

/-- Volume invariance of a bounded star body under a linear equivalence `φ : E ≃ₗ[ℝ] E` with
`|LinearMap.det φ.toLinearMap| = 1`. -/
theorem volume_image_linearEquiv (_ : IsBoundedStarBody K) {φ : E ≃ₗ[ℝ] E}
    (hdet : |LinearMap.det φ.toLinearMap| = 1) :
    (volume : Measure E) (φ '' K) = (volume : Measure E) K := by
  change (volume : Measure E) (φ.toLinearMap '' K) = (volume : Measure E) K
  rw [Measure.addHaar_image_linearMap, hdet, ENNReal.ofReal_one, one_mul]

/-- Real-valued volume invariance of a bounded star body under a linear equivalence `φ : E ≃ₗ[ℝ] E`
with `|LinearMap.det φ.toLinearMap| = 1`. -/
theorem volume_real_image_linearEquiv (hK : IsBoundedStarBody K) {φ : E ≃ₗ[ℝ] E}
    (hdet : |LinearMap.det φ.toLinearMap| = 1) :
    (volume : Measure E).real (φ '' K) = (volume : Measure E).real K := by
  simp [Measure.real, hK.volume_image_linearEquiv hdet]

/-- The Schwarz symmetrization `MeasureTheory.symmetrizedBall volume K` of any `IsBoundedStarBody`
is an `IsBoundedStarBody`. -/
theorem symmetrizedBall (hK : IsBoundedStarBody K) :
    IsBoundedStarBody (MeasureTheory.symmetrizedBall (volume : Measure E) K) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have heq : MeasureTheory.symmetrizedBall (volume : Measure E) K = ball (0 : E) 1 := by
      ext x
      simp [MeasureTheory.mem_symmetrizedBall_iff, norm_of_subsingleton, hK.volume_pos]
    rw [heq]
    exact isBoundedStarBody_ball zero_lt_one
  · obtain ⟨R, hR_nn, hR_eq⟩ :=
      (volume : Measure E).exists_nonneg_addHaar_ball_eq hK.volume_lt_top.ne
    have hR_pos : 0 < R := by
      rcases eq_or_lt_of_le hR_nn with rfl | hpos
      · exfalso
        have h0 := hK.volume_pos
        rw [← hR_eq, ball_zero, measure_empty] at h0
        exact lt_irrefl 0 h0
      · exact hpos
    rw [MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq (volume : Measure E) hR_eq]
    exact isBoundedStarBody_ball hR_pos

end IsBoundedStarBody

end MeasureAndVolume

/-! ### Section 4: Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive bounded witness: the closed unit disk in `EuclideanSpace ℝ (Fin 2)` is an
`IsBoundedStarBody`. -/
theorem isBoundedStarBody_closedBall_finTwo :
    IsBoundedStarBody (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  isBoundedStarBody_closedBall zero_lt_one

/-- Positive unbounded witness: the infinite horizontal slab `{x | |x 1| ≤ 1}` in
`EuclideanSpace ℝ (Fin 2)` is an `IsStarSetBody`. -/
theorem isStarSetBody_slab_finTwo :
    IsStarSetBody {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1} := by
  refine IsStarSetBody.of_gauge ?_ (fun x ↦ abs_nonneg (x 1)) fun c hc x ↦ ?_
  · exact continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  · change |c * x 1| = c * |x 1|
    rw [abs_mul, abs_of_pos hc]

/-- Separation witness: the infinite slab `{x | |x 1| ≤ 1}` in `EuclideanSpace ℝ (Fin 2)` is NOT
an `IsBoundedStarBody`. -/
theorem not_isBoundedStarBody_slab_finTwo :
    ¬ IsBoundedStarBody {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1} := by
  intro h
  obtain ⟨R, hR_pos, hR_sub⟩ := h.exists_subset_closedBall
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (R + 1)
  have hv_mem : v ∈ {x : EuclideanSpace ℝ (Fin 2) | |x 1| ≤ 1} := by
    simp [v]
  have hv_norm : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp (hR_sub hv_mem)
  have hv_eq : ‖v‖ = R + 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Real.sqrt_sq (by linarith : 0 ≤ R + 1)]
  linarith

/-- Negative witness: the empty set is never an `IsStarSetBody` in any real normed space. -/
theorem not_isStarSetBody_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ¬ IsStarSetBody (∅ : Set E) :=
  fun h ↦ h.zero_mem

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the empty set is not an `IsStarSetBody`. -/
theorem not_isStarSetBody_empty_finTwo :
    ¬ IsStarSetBody (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_isStarSetBody_empty

end Witnesses

end Convex
