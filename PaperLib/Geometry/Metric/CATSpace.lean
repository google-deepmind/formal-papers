module

public import PaperLib.Geometry.Metric.BusemannSpace
public import PaperLib.Geometry.Metric.CATNegOne
public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Topology.MetricSpace.GromovHyperbolic

import PaperLib.Geometry.Metric.Alexandrov.Basic

/-!
# General $\mathrm{CAT}(\kappa)$ Spaces and Asymptotic Centers

Positive metric rescaling (`Metric.Rescaled`), Bridson–Haefliger $\mathrm{CAT}(\kappa)$ spaces for
nonpositive curvature bounds $\kappa \le 0$ (`Metric.IsCATSpace`), curvature monotonicity, Gromov
hyperbolicity for $\kappa < 0$, geodesically convex subspace inheritance, sequence asymptotic
limsup/radius/sublevel/center theory (`Metric.asymptoticLimsup`, `Metric.asymptoticRadiusOn`,
`Metric.asymptoticSublevelOn`, `Metric.asymptoticCenterOn`), the Dhompongsa–Kirk–Sims unique
asymptotic center and nonexpansive fixed-point theorem in complete $\mathrm{CAT}(0)$ spaces, and
canonical positive/negative separation witnesses ($\mathbb{R}$, `HyperboloidSpace E`,
`EuclideanSpace ℝ (Fin 2)`, and $u_n = (-1)^n$ in $\mathbb{R}$).

## Main declarations

- `Metric.Rescaled`, `Metric.Rescaled.toRescaled`, `Metric.Rescaled.ofRescaled`,
  `Metric.Rescaled.instPseudoMetricSpace`, `Metric.Rescaled.instMetricSpace`,
  `Metric.Rescaled.uniformEquiv`, `Metric.Rescaled.homeomorph`,
  `Metric.Rescaled.instCompleteSpace`, `Metric.Rescaled.instProperSpace`,
  `Metric.Rescaled.instIsGeodesicSpace`, `Metric.Rescaled.instIsBusemannSpace`,
  `Metric.Rescaled.instIsCATZeroSpace`, `Metric.Rescaled.isGromovHyperbolicWith_iff`,
  `Metric.Rescaled.isGromovHyperbolicWith_mul_iff`, `Metric.Rescaled.instIsGromovHyperbolic`.
- `Metric.IsCATSpace`, `Metric.isCATSpace_zero_iff_isCATZeroSpace`,
  `Metric.isCATSpace_neg_one_iff_isCATNegOneSpace`,
  `Metric.isCATSpace_neg_iff_isCATNegOneSpace_rescaled`,
  `Metric.isCATSpace_neg_iff_cosh_mul_dist_le`, `Metric.IsCATSpace.nonpos`,
  `Metric.IsCATSpace.toIsGeodesicSpace`, `Metric.IsCATSpace.toIsCATZeroSpace`,
  `Metric.IsCATSpace.toIsBusemannSpace`, `Metric.IsCATSpace.mono`,
  `Metric.IsCATSpace.cosh_mul_dist_le_of_dist_eq_half`, `Metric.IsCATSpace.sinh_mul_cosh_dist_le`,
  `Metric.IsCATSpace.isGromovHyperbolicWith`, `Metric.IsCATSpace.isGromovHyperbolic`.
- `Metric.IsGeodesicallyConvex.isGeodesicSpace_subtype`,
  `Metric.IsGeodesicallyConvex.isCATZeroSpace_subtype`,
  `Metric.IsGeodesicallyConvex.isCATNegOneSpace_subtype`,
  `Metric.IsGeodesicallyConvex.isBusemannSpace_subtype`, `Metric.IsCATSpace.subtype`.
- `Metric.asymptoticLimsup`, `Metric.asymptoticRadiusOn`, `Metric.asymptoticSublevelOn`,
  `Metric.asymptoticCenterOn`, `Metric.asymptoticLimsup_nonneg`,
  `Metric.asymptoticLimsup_sub_le_dist`, `Metric.lipschitzWith_one_asymptoticLimsup`,
  `Metric.continuous_asymptoticLimsup`, `Metric.asymptoticRadiusOn_nonneg`,
  `Metric.asymptoticRadiusOn_le_asymptoticLimsup`, `Metric.isClosed_asymptoticSublevelOn`,
  `Metric.isBounded_asymptoticSublevelOn`, `Metric.isClosed_asymptoticCenterOn`,
  `Metric.isBounded_asymptoticCenterOn`, `Metric.nonempty_asymptoticSublevelOn_of_gt`,
  `Metric.isCompact_asymptoticCenterOn`, `Metric.nonempty_asymptoticCenterOn`,
  `Metric.asymptoticLimsup_apply_orbit_le`, `Metric.mapsTo_asymptoticSublevelOn_orbit`,
  `Metric.mapsTo_asymptoticCenterOn_orbit`.
- `TauCeti.IsCATZeroSpace.asymptoticLimsup_sq_le_along_segment`,
  `TauCeti.IsCATZeroSpace.asymptoticLimsup_sq_add_dist_sq_le`,
  `TauCeti.IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn`,
  `TauCeti.IsCATZeroSpace.exists_isFixedPt_of_isBounded_orbit`.
- `Metric.isCATSpace_real_of_nonpos`, `HyperboloidSpace.isCATSpace_neg_one`,
  `HyperboloidSpace.isCATSpace_of_neg_one_le`,
  `Metric.isCATSpace_zero_euclideanSpace_fin_two`,
  `Metric.not_isCATSpace_euclideanSpace_fin_two_of_neg`,
  `Metric.asymptoticLimsup_neg_one_pow`, `Metric.asymptoticRadiusOn_univ_neg_one_pow`,
  `Metric.asymptoticCenterOn_univ_neg_one_pow`.

## References

* Aleksandra Huczek, Andrzej Wiśnicki, *Wolff-Denjoy theorems in geodesic spaces*,
  arXiv:2105.05509 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

open PaperLib.Geometry.Hyperbolic
namespace Metric

/-! ### Positive Metric Rescaling -/

/-- The pseudometric/metric space obtained by rescaling distances on `X` by a positive factor
`c > 0`, so that `dist a b = c * dist (ofRescaled a) (ofRescaled b)`. -/
@[ext]
structure Rescaled (c : ℝ) (hc : 0 < c) (X : Type*) where
  /-- Unwrap a point of `Metric.Rescaled c hc X` back to `X`. -/
  ofRescaled : X

namespace Rescaled

/-- Wrap a point of `X` into the rescaled space `Metric.Rescaled c hc X`. -/
def toRescaled (c : ℝ) (hc : 0 < c) {X : Type*} (x : X) : Rescaled c hc X := ⟨x⟩

lemma toRescaled_def (c : ℝ) (hc : 0 < c) {X : Type*} (x : X) :
    toRescaled c hc x = ⟨x⟩ := rfl

@[simp, grind =]
lemma ofRescaled_toRescaled (c : ℝ) (hc : 0 < c) {X : Type*} (x : X) :
    ofRescaled (toRescaled c hc x) = x := rfl

@[simp, grind =]
lemma toRescaled_ofRescaled {c : ℝ} {hc : 0 < c} {X : Type*} (a : Rescaled c hc X) :
    toRescaled c hc (ofRescaled a) = a := rfl

lemma toRescaled_injective (c : ℝ) (hc : 0 < c) (X : Type*) :
    Function.Injective (toRescaled c hc (X := X)) :=
  fun _ _ h ↦ congrArg ofRescaled h

lemma ofRescaled_injective (c : ℝ) (hc : 0 < c) (X : Type*) :
    Function.Injective (ofRescaled (c := c) (hc := hc) (X := X)) :=
  fun _ _ h ↦ Rescaled.ext h

section PseudoMetricSpace

variable {c : ℝ} {hc : 0 < c} {X : Type*} [PseudoMetricSpace X]

/-- Rescaled pseudometric structure on `Metric.Rescaled c hc X` with
`dist a b = c * dist (ofRescaled a) (ofRescaled b)`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (Rescaled c hc X) where
  dist a b := c * dist (ofRescaled a) (ofRescaled b)
  dist_self _ := by simp
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle _ _ _ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) hc.le

@[simp, grind =]
lemma dist_eq (a b : Rescaled c hc X) :
    dist a b = c * dist (ofRescaled a) (ofRescaled b) := rfl

lemma dist_toRescaled (x y : X) :
    dist (toRescaled c hc x) (toRescaled c hc y) = c * dist x y := rfl

lemma dist_ofRescaled (a b : Rescaled c hc X) :
    dist (ofRescaled a) (ofRescaled b) = c⁻¹ * dist a b := by
  rw [dist_eq, inv_mul_cancel_left₀ hc.ne']

variable (c hc X) in
/-- Uniform equivalence between `Metric.Rescaled c hc X` and `X`. -/
def uniformEquiv : Rescaled c hc X ≃ᵤ X where
  toFun := ofRescaled
  invFun := toRescaled c hc
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := c⁻¹.toNNReal) fun a b ↦ by
      rw [dist_ofRescaled, Real.coe_toNNReal c⁻¹ (inv_nonneg.2 hc.le)]).uniformContinuous
  uniformContinuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun x y ↦ by
      rw [dist_toRescaled, Real.coe_toNNReal c hc.le]).uniformContinuous

variable (c hc X) in
/-- Homeomorphism between `Metric.Rescaled c hc X` and `X`. -/
def homeomorph : Rescaled c hc X ≃ₜ X :=
  (uniformEquiv c hc X).toHomeomorph

lemma homeomorph_def : homeomorph c hc X = (uniformEquiv c hc X).toHomeomorph := rfl

@[simp, grind =]
lemma uniformEquiv_apply (a : Rescaled c hc X) : uniformEquiv c hc X a = ofRescaled a := rfl

@[simp, grind =]
lemma uniformEquiv_symm_apply (x : X) :
    (uniformEquiv c hc X).symm x = toRescaled c hc x := rfl

@[simp, grind =]
lemma homeomorph_apply (a : Rescaled c hc X) : homeomorph c hc X a = ofRescaled a := rfl

@[simp, grind =]
lemma homeomorph_symm_apply (x : X) :
    (homeomorph c hc X).symm x = toRescaled c hc x := rfl

variable (X) in
/-- Rescaling by `1` is isometrically equivalent to `X`. -/
def oneEquiv : Rescaled 1 zero_lt_one X ≃ᵢ X where
  toFun := ofRescaled
  invFun := toRescaled 1 zero_lt_one
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp

@[simp, grind =]
lemma oneEquiv_apply (a : Rescaled 1 zero_lt_one X) : oneEquiv X a = ofRescaled a := rfl

@[simp, grind =]
lemma oneEquiv_symm_apply (x : X) : (oneEquiv X).symm x = toRescaled 1 zero_lt_one x := rfl

/-- Completeness is preserved under positive metric rescaling. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (Rescaled c hc X) :=
  (uniformEquiv c hc X).completeSpace_iff.2 ‹CompleteSpace X›

lemma completeSpace_iff : CompleteSpace (Rescaled c hc X) ↔ CompleteSpace X :=
  (uniformEquiv c hc X).completeSpace_iff

/-- Properness (compactness of closed balls) is preserved under positive metric rescaling. -/
instance instProperSpace [ProperSpace X] : ProperSpace (Rescaled c hc X) where
  isCompact_closedBall a r := by
    have hpre : closedBall a r = (homeomorph c hc X) ⁻¹' closedBall (ofRescaled a) (r / c) := by
      ext b
      simp [mem_closedBall, le_div_iff₀' hc]
    rw [hpre]
    exact (homeomorph c hc X).isCompact_preimage.2 (isCompact_closedBall (ofRescaled a) (r / c))

lemma properSpace_iff : ProperSpace (Rescaled c hc X) ↔ ProperSpace X := by
  refine ⟨fun h ↦ ⟨fun x r ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hpre : closedBall x r =
      (homeomorph c hc X).symm ⁻¹' closedBall (toRescaled c hc x) (c * r) := by
    ext y
    simp only [mem_preimage, homeomorph_symm_apply, mem_closedBall, dist_eq, ofRescaled_toRescaled]
    exact (mul_le_mul_iff_right₀ hc).symm
  rw [hpre]
  exact (homeomorph c hc X).symm.isCompact_preimage.2
    (isCompact_closedBall (toRescaled c hc x) (c * r))

/-- Geodesic segments in `Metric.Rescaled c hc X` are precisely lifts of geodesic segments in
`X`. -/
theorem isGeodesicSegment_iff {γ : ℝ → Rescaled c hc X} {a b : Rescaled c hc X} :
    TauCeti.IsGeodesicSegment γ a b ↔
      TauCeti.IsGeodesicSegment (ofRescaled ∘ γ) (ofRescaled a) (ofRescaled b) := by
  refine ⟨fun h ↦ ⟨congrArg ofRescaled h.source, congrArg ofRescaled h.target,
      fun s hs t ht ↦ ?_⟩,
    fun h ↦ ⟨Rescaled.ext h.source, Rescaled.ext h.target, fun s hs t ht ↦ ?_⟩⟩
  · have hd := h.dist_eq s hs t ht
    simp only [dist_eq] at hd
    exact mul_left_cancel₀ hc.ne' (by simpa [mul_left_comm] using hd)
  · simp only [dist_eq]
    have hd := h.dist_eq s hs t ht
    simp only [Function.comp_apply] at hd
    rw [hd]; ring

/-- Geodesic spaces are preserved under positive metric rescaling. -/
instance instIsGeodesicSpace [TauCeti.IsGeodesicSpace X] :
    TauCeti.IsGeodesicSpace (Rescaled c hc X) where
  exists_isGeodesicSegment a b := by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (ofRescaled a) (ofRescaled b)
    exact ⟨toRescaled c hc ∘ γ, isGeodesicSegment_iff.2 hγ⟩

lemma isGeodesicSpace_iff :
    TauCeti.IsGeodesicSpace (Rescaled c hc X) ↔ TauCeti.IsGeodesicSpace X :=
  ⟨fun h ↦ ⟨fun x y ↦ by
      obtain ⟨γ, hγ⟩ := h.exists_isGeodesicSegment (toRescaled c hc x) (toRescaled c hc y)
      exact ⟨ofRescaled ∘ γ, isGeodesicSegment_iff.1 hγ⟩⟩,
    fun _ ↦ inferInstance⟩

/-- Metric midpoints are preserved under positive metric rescaling. -/
lemma isMetricMidpoint_iff {a m b : Rescaled c hc X} :
    IsMetricMidpoint a m b ↔ IsMetricMidpoint (ofRescaled a) (ofRescaled m) (ofRescaled b) := by
  simp only [Metric.isMetricMidpoint_iff, dist_eq, mul_div_assoc]
  exact and_congr (mul_right_inj' hc.ne') (mul_right_inj' hc.ne')

/-- $\mathrm{CAT}(0)$ spaces are preserved under positive metric rescaling. -/
instance instIsCATZeroSpace [TauCeti.IsCATZeroSpace X] :
    TauCeti.IsCATZeroSpace (Rescaled c hc X) where
  toIsGeodesicSpace := inferInstance
  dist_sq_le_of_dist_eq_half {a b m} ha hb z := by
    have hm := isMetricMidpoint_iff.1 (Metric.isMetricMidpoint_iff.2 ⟨ha, hb⟩)
    have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half
      hm.dist_left hm.dist_right (ofRescaled z)
    have hmul := mul_le_mul_of_nonneg_left hcn (sq_nonneg c)
    simp only [dist_eq, mul_pow]
    linarith

lemma isCATZeroSpace_iff :
    TauCeti.IsCATZeroSpace (Rescaled c hc X) ↔ TauCeti.IsCATZeroSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hgeo : TauCeti.IsGeodesicSpace X := isGeodesicSpace_iff.1 h.toIsGeodesicSpace
  refine ⟨fun {x y m} hx hy z ↦ ?_⟩
  have hm := isMetricMidpoint_iff (c := c) (hc := hc)
    (a := toRescaled c hc x) (m := toRescaled c hc m) (b := toRescaled c hc y)
    |>.2 (Metric.isMetricMidpoint_iff.2 ⟨hx, hy⟩)
  have hcn := h.dist_sq_le_of_dist_eq_half hm.dist_left hm.dist_right (toRescaled c hc z)
  simp only [dist_eq, ofRescaled_toRescaled, mul_pow] at hcn
  have hmul : c ^ 2 * dist z m ^ 2 ≤
      c ^ 2 * ((dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) := by linarith
  exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hc)

/-- Gromov products scale linearly by `c` under positive metric rescaling. -/
@[simp, grind =]
lemma gromovProduct_eq (w a b : Rescaled c hc X) :
    gromovProduct w a b = c * gromovProduct (ofRescaled w) (ofRescaled a) (ofRescaled b) := by
  simp only [Metric.gromovProduct_eq, dist_eq]; ring

/-- Gromov $\delta$-hyperbolicity scales to $c \delta$ under rescaling by $c > 0$. -/
theorem isGromovHyperbolicWith_mul_iff {δ : ℝ} :
    IsGromovHyperbolicWith (c * δ) (Rescaled c hc X) ↔ IsGromovHyperbolicWith δ X := by
  simp only [isGromovHyperbolicWith_iff, gromovProduct_eq]
  refine ⟨fun ⟨hδ, hgp⟩ ↦ ⟨nonneg_of_mul_nonneg_right hδ hc, fun w x y z ↦ ?_⟩,
    fun ⟨hδ, hgp⟩ ↦ ⟨mul_nonneg hc.le hδ, fun w a b d ↦ ?_⟩⟩
  · have h := hgp (toRescaled c hc w) (toRescaled c hc x) (toRescaled c hc y) (toRescaled c hc z)
    simp only [ofRescaled_toRescaled, ← mul_min_of_nonneg _ _ hc.le, ← mul_sub] at h
    exact le_of_mul_le_mul_left h hc
  · rw [← mul_min_of_nonneg _ _ hc.le, ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (hgp (ofRescaled w) (ofRescaled a) (ofRescaled b) (ofRescaled d)) hc.le

/-- Gromov $\delta$-hyperbolicity of `Metric.Rescaled c hc X` is equivalent to
$(\delta / c)$-hyperbolicity of `X`. -/
theorem isGromovHyperbolicWith_iff {δ : ℝ} :
    IsGromovHyperbolicWith δ (Rescaled c hc X) ↔ IsGromovHyperbolicWith (δ / c) X := by
  simpa [mul_div_cancel₀ _ hc.ne'] using
    isGromovHyperbolicWith_mul_iff (c := c) (hc := hc) (X := X) (δ := δ / c)

/-- Qualitative Gromov hyperbolicity is preserved under positive metric rescaling. -/
instance instIsGromovHyperbolic [IsGromovHyperbolic X] : IsGromovHyperbolic (Rescaled c hc X) := by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  exact ((isGromovHyperbolicWith_mul_iff (c := c) (hc := hc)).2 hδ).isGromovHyperbolic

lemma isGromovHyperbolic_iff :
    IsGromovHyperbolic (Rescaled c hc X) ↔ IsGromovHyperbolic X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨δ, hδ⟩ := h.exists_isGromovHyperbolicWith
  exact ((isGromovHyperbolicWith_iff (c := c) (hc := hc)).1 hδ).isGromovHyperbolic

end PseudoMetricSpace

section MetricSpace

variable {c : ℝ} {hc : 0 < c} {X : Type*} [MetricSpace X]

/-- Rescaled metric space structure on `Metric.Rescaled c hc X`. -/
instance instMetricSpace : MetricSpace (Rescaled c hc X) :=
  { instPseudoMetricSpace (c := c) (hc := hc) with
    eq_of_dist_eq_zero := fun {a b} hab ↦ by
      ext
      exact dist_eq_zero.1 ((mul_eq_zero.1 hab).resolve_left hc.ne') }

/-- Busemann spaces are preserved under positive metric rescaling. -/
instance instIsBusemannSpace [IsBusemannSpace X] : IsBusemannSpace (Rescaled c hc X) where
  toIsGeodesicSpace := inferInstance
  dist_midpoint_le {a b d m₁ m₂} hm₁ hm₂ := by
    simp only [dist_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (IsBusemannSpace.dist_midpoint_le (isMetricMidpoint_iff.1 hm₁) (isMetricMidpoint_iff.1 hm₂))
      hc.le

lemma isBusemannSpace_iff :
    IsBusemannSpace (Rescaled c hc X) ↔ IsBusemannSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hgeo : TauCeti.IsGeodesicSpace X := isGeodesicSpace_iff.1 h.toIsGeodesicSpace
  refine ⟨fun {x y z m₁ m₂} hm₁ hm₂ ↦ ?_⟩
  have hmid := h.dist_midpoint_le
    (isMetricMidpoint_iff (c := c) (hc := hc)
      (a := toRescaled c hc z) (m := toRescaled c hc m₁) (b := toRescaled c hc x) |>.2 hm₁)
    (isMetricMidpoint_iff (c := c) (hc := hc)
      (a := toRescaled c hc z) (m := toRescaled c hc m₂) (b := toRescaled c hc y) |>.2 hm₂)
  simp only [dist_eq, ofRescaled_toRescaled, mul_div_assoc] at hmid
  exact le_of_mul_le_mul_left hmid hc

end MetricSpace

end Rescaled

/-! ### General $\mathrm{CAT}(\kappa)$ Spaces ($\kappa \le 0$) -/

/-- A pseudometric space `X` is a $\mathrm{CAT}(\kappa)$ space ($\kappa \le 0$) in the sense of
Bridson–Haefliger if $\kappa \le 0$, $X$ is $\mathrm{CAT}(0)$ when $\kappa = 0$, and the rescaled
space $\sqrt{-\kappa} \cdot X$ is $\mathrm{CAT}(-1)$ when $\kappa < 0$. -/
def IsCATSpace (κ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  κ ≤ 0 ∧ (κ = 0 → TauCeti.IsCATZeroSpace X) ∧
    ∀ hκ : κ < 0, IsCATNegOneSpace (Rescaled (Real.sqrt (-κ)) (Real.sqrt_pos.2 (neg_pos.2 hκ)) X)

lemma isCATSpace_def (κ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsCATSpace κ X = (κ ≤ 0 ∧ (κ = 0 → TauCeti.IsCATZeroSpace X) ∧
      ∀ hκ : κ < 0,
        IsCATNegOneSpace (Rescaled (Real.sqrt (-κ)) (Real.sqrt_pos.2 (neg_pos.2 hκ)) X)) := rfl

section CATSpacePseudoMetric

variable {κ : ℝ} {X : Type*} [PseudoMetricSpace X]

@[grind =]
lemma isCATSpace_iff :
    IsCATSpace κ X ↔ κ ≤ 0 ∧ (κ = 0 → TauCeti.IsCATZeroSpace X) ∧
      ∀ hκ : κ < 0,
        IsCATNegOneSpace (Rescaled (Real.sqrt (-κ)) (Real.sqrt_pos.2 (neg_pos.2 hκ)) X) := Iff.rfl

/-- Every $\mathrm{CAT}(\kappa)$ space in this family satisfies $\kappa \le 0$. -/
theorem IsCATSpace.nonpos (h : IsCATSpace κ X) : κ ≤ 0 := h.1

/-- No space satisfies `Metric.IsCATSpace κ X` when $\kappa > 0$. -/
theorem not_isCATSpace_of_pos (hκ : 0 < κ) : ¬ IsCATSpace κ X :=
  fun h ↦ hκ.not_ge h.nonpos

/-- $\mathrm{CAT}(0)$ in the general family `Metric.IsCATSpace` coincides with
`TauCeti.IsCATZeroSpace`. -/
@[simp, grind =]
theorem isCATSpace_zero_iff_isCATZeroSpace : IsCATSpace 0 X ↔ TauCeti.IsCATZeroSpace X :=
  ⟨fun h ↦ h.2.1 rfl, fun h ↦ ⟨le_rfl, fun _ ↦ h, fun hlt ↦ (lt_irrefl 0 hlt).elim⟩⟩

/-- For $\kappa < 0$, `Metric.IsCATSpace κ X` is equivalent to `Metric.IsCATNegOneSpace` on the
$\sqrt{-\kappa}$-rescaled space. -/
theorem isCATSpace_neg_iff_isCATNegOneSpace_rescaled (hκ : κ < 0) :
    IsCATSpace κ X ↔
      IsCATNegOneSpace (Rescaled (Real.sqrt (-κ)) (Real.sqrt_pos.2 (neg_pos.2 hκ)) X) :=
  ⟨fun h ↦ h.2.2 hκ, fun h ↦ ⟨hκ.le, fun h0 ↦ (hκ.ne h0).elim, fun _ ↦ h⟩⟩

/-- $\mathrm{CAT}(-1)$ in the general family `Metric.IsCATSpace` coincides with
`Metric.IsCATNegOneSpace`. -/
@[simp, grind =]
theorem isCATSpace_neg_one_iff_isCATNegOneSpace : IsCATSpace (-1) X ↔ IsCATNegOneSpace X := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  rw [isCATSpace_neg_iff_isCATNegOneSpace_rescaled hneg]
  let e : Rescaled (Real.sqrt (-(-1 : ℝ))) (Real.sqrt_pos.2 (neg_pos.2 hneg)) X ≃ᵢ X :=
    { toFun := Rescaled.ofRescaled
      invFun := Rescaled.toRescaled _ _
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp }
  exact ⟨fun _ ↦ IsCATNegOneSpace.of_isometryEquiv e,
    fun _ ↦ IsCATNegOneSpace.of_isometryEquiv e.symm⟩

/-- Every $\mathrm{CAT}(\kappa)$ space ($\kappa \le 0$) is a $\mathrm{CAT}(0)$ space. -/
theorem IsCATSpace.toIsCATZeroSpace (h : IsCATSpace κ X) : TauCeti.IsCATZeroSpace X := by
  rcases h.nonpos.eq_or_lt with rfl | hκ
  · exact h.2.1 rfl
  · have _ : IsCATNegOneSpace (Rescaled (Real.sqrt (-κ)) (Real.sqrt_pos.2 (neg_pos.2 hκ)) X) :=
      h.2.2 hκ
    exact (Rescaled.isCATZeroSpace_iff (c := Real.sqrt (-κ))
      (hc := Real.sqrt_pos.2 (neg_pos.2 hκ))).1 inferInstance

/-- Every $\mathrm{CAT}(\kappa)$ space ($\kappa \le 0$) is a geodesic space. -/
theorem IsCATSpace.toIsGeodesicSpace (h : IsCATSpace κ X) : TauCeti.IsGeodesicSpace X :=
  h.toIsCATZeroSpace.toIsGeodesicSpace

/-- For $\kappa < 0$, `Metric.IsCATSpace κ X` is equivalent to `X` being geodesic and satisfying
the scaled hyperbolic midpoint inequality. -/
theorem isCATSpace_neg_iff_cosh_mul_dist_le (hκ : κ < 0) :
    IsCATSpace κ X ↔ TauCeti.IsGeodesicSpace X ∧
      ∀ ⦃x y m : X⦄, dist x m = dist x y / 2 → dist m y = dist x y / 2 → ∀ z : X,
        2 * Real.cosh (Real.sqrt (-κ) * (dist x y / 2)) * Real.cosh (Real.sqrt (-κ) * dist z m) ≤
          Real.cosh (Real.sqrt (-κ) * dist z x) + Real.cosh (Real.sqrt (-κ) * dist z y) := by
  rw [isCATSpace_neg_iff_isCATNegOneSpace_rescaled hκ]
  set r := Real.sqrt (-κ)
  have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hκ)
  refine ⟨fun h ↦ ⟨(Rescaled.isGeodesicSpace_iff (c := r) (hc := hr)).1 h.toIsGeodesicSpace,
      fun x y m hx hy z ↦ ?_⟩,
    fun ⟨hgeo, hcmp⟩ ↦ ?_⟩
  · have hm := (Rescaled.isMetricMidpoint_iff (c := r) (hc := hr)
      (a := Rescaled.toRescaled r hr x) (m := Rescaled.toRescaled r hr m)
      (b := Rescaled.toRescaled r hr y)).2 (Metric.isMetricMidpoint_iff.2 ⟨hx, hy⟩)
    simpa [Rescaled.dist_eq, mul_div_assoc] using
      h.cosh_dist_le_of_dist_eq_half hm.dist_left hm.dist_right (Rescaled.toRescaled r hr z)
  · exact
      { toIsGeodesicSpace := Rescaled.instIsGeodesicSpace (c := r) (hc := hr)
        cosh_dist_le_of_dist_eq_half := fun {a b m} ha hb z ↦ by
          have hm := (Rescaled.isMetricMidpoint_iff (c := r) (hc := hr)).1
            (Metric.isMetricMidpoint_iff.2 ⟨ha, hb⟩)
          simpa [Rescaled.dist_eq, mul_div_assoc] using
            hcmp hm.dist_left hm.dist_right (Rescaled.ofRescaled z) }

/-- Scaled hyperbolic midpoint comparison inequality in a $\mathrm{CAT}(\kappa)$ space
($\kappa < 0$). -/
theorem IsCATSpace.cosh_mul_dist_le_of_dist_eq_half (h : IsCATSpace κ X) (hκ : κ < 0)
    {x y m : X} (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2) (z : X) :
    2 * Real.cosh (Real.sqrt (-κ) * (dist x y / 2)) * Real.cosh (Real.sqrt (-κ) * dist z m) ≤
      Real.cosh (Real.sqrt (-κ) * dist z x) + Real.cosh (Real.sqrt (-κ) * dist z y) :=
  ((isCATSpace_neg_iff_cosh_mul_dist_le hκ).1 h).2 hx hy z

/-- Scaled hyperbolic geodesic-segment comparison inequality in a $\mathrm{CAT}(\kappa)$ space
($\kappa < 0$). -/
theorem IsCATSpace.sinh_mul_cosh_dist_le (h : IsCATSpace κ X) (hκ : κ < 0) {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sinh (Real.sqrt (-κ) * dist x y) * Real.cosh (Real.sqrt (-κ) * dist z (γ t)) ≤
      Real.sinh ((1 - t) * (Real.sqrt (-κ) * dist x y)) *
          Real.cosh (Real.sqrt (-κ) * dist z x) +
        Real.sinh (t * (Real.sqrt (-κ) * dist x y)) *
          Real.cosh (Real.sqrt (-κ) * dist z y) := by
  set r := Real.sqrt (-κ)
  have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hκ)
  have _ : IsCATNegOneSpace (Rescaled r hr X) := h.2.2 hκ
  have hγ' : TauCeti.IsGeodesicSegment (Rescaled.toRescaled r hr ∘ γ)
      (Rescaled.toRescaled r hr x) (Rescaled.toRescaled r hr y) :=
    Rescaled.isGeodesicSegment_iff.2 hγ
  simpa [Rescaled.dist_eq] using
    IsCATNegOneSpace.sinh_mul_cosh_dist_le hγ' (Rescaled.toRescaled r hr z) ht

/-- Curvature monotonicity: if $\kappa_1 \le \kappa_2 \le 0$, then every $\mathrm{CAT}(\kappa_1)$
space is $\mathrm{CAT}(\kappa_2)$. -/
theorem IsCATSpace.mono {κ₁ κ₂ : ℝ} (h : IsCATSpace κ₁ X) (h12 : κ₁ ≤ κ₂) (hκ₂ : κ₂ ≤ 0) :
    IsCATSpace κ₂ X := by
  rcases hκ₂.eq_or_lt with rfl | hκ₂_lt
  · exact isCATSpace_zero_iff_isCATZeroSpace.2 h.toIsCATZeroSpace
  · have hκ₁_lt : κ₁ < 0 := h12.trans_lt hκ₂_lt
    refine (isCATSpace_neg_iff_cosh_mul_dist_le hκ₂_lt).2 ⟨h.toIsGeodesicSpace, ?_⟩
    intro x y m hx hy z
    set r₁ := Real.sqrt (-κ₁)
    set r₂ := Real.sqrt (-κ₂)
    have hr₁ : 0 < r₁ := Real.sqrt_pos.2 (neg_pos.2 hκ₁_lt)
    have hr₂ : 0 < r₂ := Real.sqrt_pos.2 (neg_pos.2 hκ₂_lt)
    rcases (dist_nonneg (x := z) (y := m)).eq_or_lt with hzm | hzm
    · rw [← hzm, mul_zero, Real.cosh_zero, mul_one]
      have h0 (u : X) : dist z u = dist m u := le_antisymm
        (by simpa [← hzm] using dist_triangle z m u)
        (by simpa [← hzm, dist_comm m z] using dist_triangle m z u)
      rw [h0 x, h0 y, dist_comm m x, hx, hy]; linarith
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hxy | hxy
    · rw [← hxy, zero_div, mul_zero, Real.cosh_zero, mul_one]
      have h0 (u : X) (hu : dist u m = 0) : dist z m = dist z u := le_antisymm
        (by simpa [hu] using dist_triangle z u m)
        (by simpa [hu, dist_comm m u] using dist_triangle z m u)
      rw [h0 x (by rw [hx, ← hxy, zero_div]), ← h0 y (by rw [dist_comm, hy, ← hxy, zero_div]),
        h0 x (by rw [hx, ← hxy, zero_div])]; linarith
    set ℓ := dist x y / 2
    have hℓ : 0 < ℓ := half_pos hxy
    have hmz : 0 < dist m z := by rwa [dist_comm]
    have hmx : dist m x = ℓ := by rw [dist_comm, hx]
    have hcat₁ := h.cosh_mul_dist_le_of_dist_eq_half hκ₁_lt hx hy z
    have hden₁ : 0 < Real.sinh (r₁ * dist m z) * Real.sinh (r₁ * ℓ) :=
      mul_pos (Real.sinh_pos_iff.2 (mul_pos hr₁ hmz)) (Real.sinh_pos_iff.2 (mul_pos hr₁ hℓ))
    have hcos₁ : comparisonCosK κ₁ m z x + comparisonCosK κ₁ m z y ≤ 0 := by
      rw [comparisonCosK_of_neg hκ₁_lt, comparisonCosK_of_neg hκ₁_lt, hmx, hy, ← add_div,
        div_nonpos_iff]
      right
      exact ⟨by rw [dist_comm m z]; linarith, hden₁.le⟩
    have hcos₂ : comparisonCosK κ₂ m z x + comparisonCosK κ₂ m z y ≤ 0 := by
      have ha := comparisonCosK_anti_k h12 m z x fun hlt ↦ (hκ₂_lt.asymm hlt).elim
      have hb := comparisonCosK_anti_k h12 m z y fun hlt ↦ (hκ₂_lt.asymm hlt).elim
      linarith
    have hden₂ : 0 < Real.sinh (r₂ * dist m z) * Real.sinh (r₂ * ℓ) :=
      mul_pos (Real.sinh_pos_iff.2 (mul_pos hr₂ hmz)) (Real.sinh_pos_iff.2 (mul_pos hr₂ hℓ))
    rw [comparisonCosK_of_neg hκ₂_lt, comparisonCosK_of_neg hκ₂_lt, hmx, hy, ← add_div,
      div_nonpos_iff] at hcos₂
    rcases hcos₂ with ⟨_, hle0⟩ | ⟨hnum, _⟩
    · exact absurd hle0 (not_le_of_gt hden₂)
    · rw [dist_comm m z] at hnum; linarith

/-- Pullback of `Metric.IsCATSpace` along an isometry from a geodesic space. -/
theorem IsCATSpace.of_isometry {Y : Type*} [PseudoMetricSpace Y] [TauCeti.IsGeodesicSpace Y]
    {f : Y → X} (hf : Isometry f) (hX : IsCATSpace κ X) : IsCATSpace κ Y := by
  rcases hX.nonpos.eq_or_lt with rfl | hκ
  · have _ := hX.toIsCATZeroSpace
    exact isCATSpace_zero_iff_isCATZeroSpace.2 (TauCeti.IsCATZeroSpace.of_isometry hf)
  · refine (isCATSpace_neg_iff_cosh_mul_dist_le hκ).2 ⟨inferInstance, fun x y m hx hy z ↦ ?_⟩
    simpa only [hf.dist_eq] using hX.cosh_mul_dist_le_of_dist_eq_half hκ (x := f x) (y := f y)
      (m := f m) (by simpa only [hf.dist_eq] using hx)
      (by simpa only [hf.dist_eq] using hy) (f z)

/-- Transport of `Metric.IsCATSpace` along an isometric equivalence. -/
theorem IsCATSpace.of_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y)
    (hX : IsCATSpace κ X) : IsCATSpace κ Y :=
  have _ : TauCeti.IsGeodesicSpace X := hX.toIsGeodesicSpace
  have _ : TauCeti.IsGeodesicSpace Y := TauCeti.IsGeodesicSpace.of_isometryEquiv e
  hX.of_isometry e.symm.isometry

/-- Rescaling behavior of `Metric.IsCATSpace`: `Metric.Rescaled c hc X` is
$\mathrm{CAT}(\kappa / c^2)$ if and only if `X` is $\mathrm{CAT}(\kappa)$. -/
theorem Rescaled.isCATSpace_div_sq_iff {c : ℝ} {hc : 0 < c} :
    IsCATSpace (κ / c ^ 2) (Rescaled c hc X) ↔ IsCATSpace κ X := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · have hκ' : κ / c ^ 2 < 0 := div_neg_of_neg_of_pos hκ hc2
    rw [isCATSpace_neg_iff_cosh_mul_dist_le hκ', isCATSpace_neg_iff_cosh_mul_dist_le hκ]
    have hsq : Real.sqrt (-(κ / c ^ 2)) * c = Real.sqrt (-κ) := by
      rw [← neg_div, Real.sqrt_div (neg_pos.2 hκ).le, Real.sqrt_sq hc.le, div_mul_cancel₀ _ hc.ne']
    refine ⟨fun ⟨hgeo, hcmp⟩ ↦ ⟨(Rescaled.isGeodesicSpace_iff (c := c) (hc := hc)).1 hgeo,
        fun x y m hx hy z ↦ ?_⟩,
      fun ⟨hgeo, hcmp⟩ ↦ ⟨Rescaled.instIsGeodesicSpace (c := c) (hc := hc),
        fun a b m ha hb z ↦ ?_⟩⟩
    · have hm := (Rescaled.isMetricMidpoint_iff (c := c) (hc := hc)
        (a := Rescaled.toRescaled c hc x) (m := Rescaled.toRescaled c hc m)
        (b := Rescaled.toRescaled c hc y)).2 (Metric.isMetricMidpoint_iff.2 ⟨hx, hy⟩)
      have h1 := hcmp hm.dist_left hm.dist_right (Rescaled.toRescaled c hc z)
      simpa only [Rescaled.dist_eq, Rescaled.ofRescaled_toRescaled, mul_div_assoc, ← mul_assoc,
        hsq] using h1
    · have hm := (Rescaled.isMetricMidpoint_iff (c := c) (hc := hc)).1
        (Metric.isMetricMidpoint_iff.2 ⟨ha, hb⟩)
      simpa only [Rescaled.dist_eq, mul_div_assoc, ← mul_assoc, hsq] using
        hcmp hm.dist_left hm.dist_right (Rescaled.ofRescaled z)
  · simp [Rescaled.isCATZeroSpace_iff]
  · exact ⟨fun h ↦ (not_isCATSpace_of_pos (div_pos hκ hc2) h).elim,
      fun h ↦ (not_isCATSpace_of_pos hκ h).elim⟩

end CATSpacePseudoMetric

section CATSpaceMetric

variable {κ : ℝ} {X : Type*} [MetricSpace X]

/-- Every $\mathrm{CAT}(\kappa)$ metric space ($\kappa \le 0$) is a Busemann space. -/
theorem IsCATSpace.toIsBusemannSpace (h : IsCATSpace κ X) : IsBusemannSpace X :=
  let _ : TauCeti.IsCATZeroSpace X := h.toIsCATZeroSpace
  TauCeti.IsCATZeroSpace.toIsBusemannSpace

/-- Every $\mathrm{CAT}(\kappa)$ metric space with $\kappa < 0$ is Gromov
$(\mathrm{arcosh}(3 / 2) / \sqrt{-\kappa})$-hyperbolic. -/
theorem IsCATSpace.isGromovHyperbolicWith (h : IsCATSpace κ X) (hκ : κ < 0) :
    IsGromovHyperbolicWith (Real.arcosh (3 / 2) / Real.sqrt (-κ)) X := by
  have hr : 0 < Real.sqrt (-κ) := Real.sqrt_pos.2 (neg_pos.2 hκ)
  have _ : IsCATNegOneSpace (Rescaled (Real.sqrt (-κ)) hr X) := h.2.2 hκ
  exact (Rescaled.isGromovHyperbolicWith_iff (c := Real.sqrt (-κ)) (hc := hr)).1
    IsCATNegOneSpace.isGromovHyperbolicWith

/-- Every $\mathrm{CAT}(\kappa)$ metric space with $\kappa < 0$ is Gromov hyperbolic. -/
theorem IsCATSpace.isGromovHyperbolic (h : IsCATSpace κ X) (hκ : κ < 0) :
    IsGromovHyperbolic X :=
  (h.isGromovHyperbolicWith hκ).isGromovHyperbolic

end CATSpaceMetric

/-! ### Geodesically Convex Subspace Inheritance -/

section ConvexSubspace

/-- Every geodesically convex subset of a geodesic pseudometric space is a geodesic space in the
induced metric. -/
theorem IsGeodesicallyConvex.isGeodesicSpace_subtype {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {K : Set X} (hK : IsGeodesicallyConvex K) :
    TauCeti.IsGeodesicSpace K where
  exists_isGeodesicSegment x y := by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.val y.val
    refine ⟨fun t ↦ ⟨γ (projIcc (0 : ℝ) 1 zero_le_one t),
        isGeodesicallyConvex_iff.1 hK hγ x.property y.property _ (projIcc
            (0 : ℝ) 1 zero_le_one t).property⟩,
      ?_, ?_, fun s hs t ht ↦ ?_⟩
    · ext; simp [hγ.source]
    · ext; simp [hγ.target]
    · simp only [Subtype.dist_eq, projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
      exact hγ.dist_eq s hs t ht

/-- Every geodesically convex subset of a $\mathrm{CAT}(0)$ pseudometric space is $\mathrm{CAT}(0)$.
-/
theorem IsGeodesicallyConvex.isCATZeroSpace_subtype {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] {K : Set X} (hK : IsGeodesicallyConvex K) :
    TauCeti.IsCATZeroSpace K :=
  have _ : TauCeti.IsGeodesicSpace K := hK.isGeodesicSpace_subtype
  TauCeti.IsCATZeroSpace.of_isometry isometry_subtypeVal

/-- Every geodesically convex subset of a $\mathrm{CAT}(-1)$ pseudometric space is
$\mathrm{CAT}(-1)$. -/
theorem IsGeodesicallyConvex.isCATNegOneSpace_subtype {X : Type*} [PseudoMetricSpace X]
    [IsCATNegOneSpace X] {K : Set X} (hK : IsGeodesicallyConvex K) :
    IsCATNegOneSpace K :=
  have _ : TauCeti.IsGeodesicSpace K := hK.isGeodesicSpace_subtype
  IsCATNegOneSpace.of_isometry isometry_subtypeVal

/-- Every geodesically convex subset of a Busemann metric space is a Busemann space. -/
theorem IsGeodesicallyConvex.isBusemannSpace_subtype {X : Type*} [MetricSpace X]
    [IsBusemannSpace X] {K : Set X} (hK : IsGeodesicallyConvex K) :
    IsBusemannSpace K where
  toIsGeodesicSpace := hK.isGeodesicSpace_subtype
  dist_midpoint_le {x y z m₁ m₂} hm₁ hm₂ :=
    IsBusemannSpace.dist_midpoint_le (x := x.val) (y := y.val) (z := z.val) (m₁ :=
        m₁.val) (m₂ := m₂.val)
      (isometry_subtypeVal.isMetricMidpoint_iff.2 hm₁)
      (isometry_subtypeVal.isMetricMidpoint_iff.2 hm₂)

/-- Every geodesically convex subset of a $\mathrm{CAT}(\kappa)$ pseudometric space ($\kappa \le 0$)
is $\mathrm{CAT}(\kappa)$. -/
theorem IsCATSpace.subtype {κ : ℝ} {X : Type*} [PseudoMetricSpace X] (hX : IsCATSpace κ X)
    {K : Set X} (hK : IsGeodesicallyConvex K) : IsCATSpace κ K :=
  have _ : TauCeti.IsGeodesicSpace X := hX.toIsGeodesicSpace
  have _ : TauCeti.IsGeodesicSpace K := hK.isGeodesicSpace_subtype
  hX.of_isometry isometry_subtypeVal

end ConvexSubspace

/-! ### Sequence Asymptotic Radius, Sublevel Sets, and Asymptotic Centers -/

section AsymptoticCenter

variable {X : Type*} [PseudoMetricSpace X]

/-- The asymptotic distance functional $r(x, u) = \limsup_{n \to \infty} d(x, u_n)$ of a sequence
$u : \mathbb{N} \to X$ about $x \in X$. -/
noncomputable def asymptoticLimsup (x : X) (u : ℕ → X) : ℝ :=
  Filter.limsup (fun n ↦ dist x (u n)) atTop

lemma asymptoticLimsup_def (x : X) (u : ℕ → X) :
    asymptoticLimsup x u = Filter.limsup (fun n ↦ dist x (u n)) atTop := rfl

/-- The asymptotic radius $r(C, u) = \inf_{x \in C} \limsup_{n \to \infty} d(x, u_n)$ of a sequence
$u : \mathbb{N} \to X$ relative to a subset $C \subseteq X$. -/
noncomputable def asymptoticRadiusOn (C : Set X) (u : ℕ → X) : ℝ :=
  sInf ((fun x ↦ asymptoticLimsup x u) '' C)

lemma asymptoticRadiusOn_def (C : Set X) (u : ℕ → X) :
    asymptoticRadiusOn C u = sInf ((fun x ↦ asymptoticLimsup x u) '' C) := rfl

/-- The asymptotic sublevel set $\{x \in C \mid \limsup_{n \to \infty} d(x, u_n) \le r\}$. -/
def asymptoticSublevelOn (C : Set X) (u : ℕ → X) (r : ℝ) : Set X :=
  {x ∈ C | asymptoticLimsup x u ≤ r}

lemma asymptoticSublevelOn_def (C : Set X) (u : ℕ → X) (r : ℝ) :
    asymptoticSublevelOn C u r = {x ∈ C | asymptoticLimsup x u ≤ r} := rfl

@[simp, grind =]
lemma mem_asymptoticSublevelOn_iff {C : Set X} {u : ℕ → X} {r : ℝ} {x : X} :
    x ∈ asymptoticSublevelOn C u r ↔ x ∈ C ∧ asymptoticLimsup x u ≤ r := Iff.rfl

/-- The asymptotic center set $\{x \in C \mid \limsup_{n \to \infty} d(x, u_n) = r(C, u)\}$ of a
sequence $u : \mathbb{N} \to X$ relative to $C \subseteq X$. -/
def asymptoticCenterOn (C : Set X) (u : ℕ → X) : Set X :=
  {x ∈ C | asymptoticLimsup x u = asymptoticRadiusOn C u}

lemma asymptoticCenterOn_def (C : Set X) (u : ℕ → X) :
    asymptoticCenterOn C u = {x ∈ C | asymptoticLimsup x u = asymptoticRadiusOn C u} := rfl

@[simp, grind =]
lemma mem_asymptoticCenterOn_iff {C : Set X} {u : ℕ → X} {x : X} :
    x ∈ asymptoticCenterOn C u ↔ x ∈ C ∧ asymptoticLimsup x u = asymptoticRadiusOn C u := Iff.rfl

private lemma isBoundedUnder_dist_of_isBounded {u : ℕ → X} (hbdd : Bornology.IsBounded (range u))
    (x : X) : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist x (u n)) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall x
  refine isBoundedUnder_of ⟨R, fun n ↦ ?_⟩
  exact mem_closedBall'.1 (hR (mem_range_self n))

private lemma isCoboundedUnder_dist (u : ℕ → X) (x : X) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ dist x (u n)) :=
  isCoboundedUnder_le_of_le atTop (fun _ ↦ dist_nonneg)

private lemma eventually_dist_lt_of_asymptoticLimsup_lt {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) {x : X} {r : ℝ} (hr : asymptoticLimsup x u < r) :
    ∀ᶠ n in atTop, dist x (u n) < r :=
  eventually_lt_of_limsup_lt hr (isBoundedUnder_dist_of_isBounded hbdd x)

private lemma asymptoticLimsup_le_of_eventually_le {u : ℕ → X}
    {x : X} {r : ℝ} (h : ∀ᶠ n in atTop, dist x (u n) ≤ r) :
    asymptoticLimsup x u ≤ r :=
  limsup_le_of_le (isCoboundedUnder_dist u x) h

/-- For a bounded sequence $u : \mathbb{N} \to X$, `Metric.asymptoticLimsup x u` is nonnegative. -/
theorem asymptoticLimsup_nonneg {u : ℕ → X} (hbdd : Bornology.IsBounded (range u)) (x : X) :
    0 ≤ asymptoticLimsup x u :=
  le_limsup_of_le (isBoundedUnder_dist_of_isBounded hbdd x) fun _ h ↦ by
    obtain ⟨n, hn⟩ := h.exists
    exact dist_nonneg.trans hn

/-- One-sided $1$-Lipschitz bound for `Metric.asymptoticLimsup`. -/
theorem asymptoticLimsup_le_add_dist {u : ℕ → X} (hbdd : Bornology.IsBounded (range u))
    (x y : X) : asymptoticLimsup x u ≤ asymptoticLimsup y u + dist x y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ asymptoticLimsup_le_of_eventually_le ?_
  filter_upwards [eventually_dist_lt_of_asymptoticLimsup_lt hbdd
    (lt_add_of_pos_right (asymptoticLimsup y u) hε)] with n hn
  linarith [dist_triangle x y (u n)]

/-- For a bounded sequence $u : \mathbb{N} \to X$, the asymptotic distance functional satisfies
$|r(x, u) - r(y, u)| \le d(x, y)$. -/
theorem asymptoticLimsup_sub_le_dist {u : ℕ → X} (hbdd : Bornology.IsBounded (range u))
    (x y : X) : |asymptoticLimsup x u - asymptoticLimsup y u| ≤ dist x y :=
  abs_sub_le_iff.2 ⟨by linarith [asymptoticLimsup_le_add_dist hbdd x y],
    by rw [dist_comm]; linarith [asymptoticLimsup_le_add_dist hbdd y x]⟩

/-- For a bounded sequence $u : \mathbb{N} \to X$, $x \mapsto \mathrm{asymptoticLimsup}\, x\, u$ is
$1$-Lipschitz. -/
theorem lipschitzWith_one_asymptoticLimsup {u : ℕ → X} (hbdd : Bornology.IsBounded (range u)) :
    LipschitzWith 1 (fun x : X ↦ asymptoticLimsup x u) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      asymptoticLimsup_sub_le_dist hbdd x y

/-- For a bounded sequence $u : \mathbb{N} \to X$, $x \mapsto \mathrm{asymptoticLimsup}\, x\, u$ is
continuous. -/
theorem continuous_asymptoticLimsup {u : ℕ → X} (hbdd : Bornology.IsBounded (range u)) :
    Continuous (fun x : X ↦ asymptoticLimsup x u) :=
  (lipschitzWith_one_asymptoticLimsup hbdd).continuous

private lemma bddBelow_image_asymptoticLimsup (C : Set X) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) : BddBelow ((fun x ↦ asymptoticLimsup x u) '' C) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact asymptoticLimsup_nonneg hbdd x⟩

/-- For a nonempty subset $C$ and a bounded sequence $u$, `Metric.asymptoticRadiusOn C u` is
nonnegative. -/
theorem asymptoticRadiusOn_nonneg {C : Set X} (hC : C.Nonempty) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) : 0 ≤ asymptoticRadiusOn C u :=
  le_csInf (hC.image _) <| by rintro _ ⟨x, _, rfl⟩; exact asymptoticLimsup_nonneg hbdd x

/-- Every $x \in C$ satisfies `asymptoticRadiusOn C u ≤ asymptoticLimsup x u` when $u$ is bounded.
-/
theorem asymptoticRadiusOn_le_asymptoticLimsup {C : Set X} {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) {x : X} (hx : x ∈ C) :
    asymptoticRadiusOn C u ≤ asymptoticLimsup x u :=
  csInf_le (bddBelow_image_asymptoticLimsup C hbdd) ⟨x, hx, rfl⟩

/-- When $u$ is bounded, the asymptotic center set coincides with the sublevel set at the asymptotic
radius. -/
theorem asymptoticCenterOn_eq_asymptoticSublevelOn {C : Set X} {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) :
    asymptoticCenterOn C u = asymptoticSublevelOn C u (asymptoticRadiusOn C u) := by
  ext x
  simp only [mem_asymptoticCenterOn_iff, mem_asymptoticSublevelOn_iff]
  exact and_congr_right fun hx ↦
    ⟨le_of_eq, fun hle ↦ le_antisymm hle (asymptoticRadiusOn_le_asymptoticLimsup hbdd hx)⟩

/-- For a closed subset $C$ and a bounded sequence $u$, every asymptotic sublevel set
`Metric.asymptoticSublevelOn C u r` is closed. -/
theorem isClosed_asymptoticSublevelOn {C : Set X} (hC : IsClosed C) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) (r : ℝ) : IsClosed (asymptoticSublevelOn C u r) :=
  hC.inter (isClosed_le (continuous_asymptoticLimsup hbdd) continuous_const)

/-- For a bounded sequence $u$, every asymptotic sublevel set `Metric.asymptoticSublevelOn C u r` is
bounded. -/
theorem isBounded_asymptoticSublevelOn {C : Set X} {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) (r : ℝ) :
    Bornology.IsBounded (asymptoticSublevelOn C u r) := by
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall (u 0)
  refine (isBounded_closedBall (x := u 0) (r := r + 1 + M)).subset fun x hx ↦ ?_
  have hev := eventually_dist_lt_of_asymptoticLimsup_lt hbdd
    (lt_of_le_of_lt hx.2 (lt_add_one r))
  obtain ⟨n, hn⟩ := hev.exists
  have hnu : dist (u n) (u 0) ≤ M := mem_closedBall.1 (hM (mem_range_self n))
  rw [mem_closedBall]
  linarith [dist_triangle x (u n) (u 0)]

/-- For a closed subset $C$ and a bounded sequence $u$, `Metric.asymptoticCenterOn C u` is closed.
-/
theorem isClosed_asymptoticCenterOn {C : Set X} (hC : IsClosed C) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) : IsClosed (asymptoticCenterOn C u) := by
  rw [asymptoticCenterOn_eq_asymptoticSublevelOn hbdd]
  exact isClosed_asymptoticSublevelOn hC hbdd _

/-- For a bounded sequence $u$, `Metric.asymptoticCenterOn C u` is bounded. -/
theorem isBounded_asymptoticCenterOn {C : Set X} {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) : Bornology.IsBounded (asymptoticCenterOn C u) := by
  rw [asymptoticCenterOn_eq_asymptoticSublevelOn hbdd]
  exact isBounded_asymptoticSublevelOn hbdd _

/-- For nonempty $C$, bounded $u$, and $r > r(C, u)$, the asymptotic sublevel set
`Metric.asymptoticSublevelOn C u r` is nonempty. -/
theorem nonempty_asymptoticSublevelOn_of_gt {C : Set X} (hC : C.Nonempty) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) {r : ℝ} (hr : asymptoticRadiusOn C u < r) :
    (asymptoticSublevelOn C u r).Nonempty := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hxr⟩ :=
    (csInf_lt_iff (bddBelow_image_asymptoticLimsup C hbdd) (hC.image _)).1 hr
  exact ⟨x, hx, hxr.le⟩

/-- In a proper pseudometric space, the asymptotic center set of a bounded sequence in a closed
subset $C$ is compact. -/
theorem isCompact_asymptoticCenterOn [ProperSpace X] {C : Set X} (hC : IsClosed C) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) : IsCompact (asymptoticCenterOn C u) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_asymptoticCenterOn hC hbdd)
    (isBounded_asymptoticCenterOn hbdd)

/-- In a proper pseudometric space, every bounded sequence admits an asymptotic center in any
nonempty closed subset $C$. -/
theorem nonempty_asymptoticCenterOn [ProperSpace X] {C : Set X} (hC_ne : C.Nonempty)
    (hC_cl : IsClosed C) {u : ℕ → X} (hbdd : Bornology.IsBounded (range u)) :
    (asymptoticCenterOn C u).Nonempty := by
  set R := asymptoticRadiusOn C u
  let A : ℕ → Set X := fun k ↦ asymptoticSublevelOn C u (R + 1 / (k + 1 : ℝ))
  have hne : ∀ k, (A k).Nonempty := fun k ↦
    nonempty_asymptoticSublevelOn_of_gt hC_ne hbdd
      (lt_add_of_pos_right R (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)))
  have hcl : ∀ k, IsClosed (A k) := fun k ↦ isClosed_asymptoticSublevelOn hC_cl hbdd _
  have hcomp : IsCompact (A 0) :=
    Metric.isCompact_of_isClosed_isBounded (hcl 0) (isBounded_asymptoticSublevelOn hbdd _)
  have hanti : ∀ i : ℕ, A (i + 1) ⊆ A i := fun i x hx ↦ ⟨hx.1, hx.2.trans <| by gcongr; omega⟩
  obtain ⟨c, hc⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hanti hne hcomp hcl
  have hc0 : c ∈ C := (mem_iInter.1 hc 0).1
  have hle : asymptoticLimsup c u ≤ R := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (mem_iInter.1 hc k).2.trans (by linarith)
  exact ⟨c, hc0, le_antisymm hle (asymptoticRadiusOn_le_asymptoticLimsup hbdd hc0)⟩

/-- Along a bounded orbit of a nonexpansive self-map $f$ of $C$, applying $f$ does not increase
the asymptotic distance functional. -/
theorem asymptoticLimsup_apply_orbit_le {C : Set X} {f : X → X} (hMaps : MapsTo f C C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) ≤ dist x y) {y : X} (hy : y ∈ C)
    (hbdd : Bornology.IsBounded (range (fun n ↦ f^[n] y))) {x : X} (hx : x ∈ C) :
    asymptoticLimsup (f x) (fun n ↦ f^[n] y) ≤ asymptoticLimsup x (fun n ↦ f^[n] y) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ asymptoticLimsup_le_of_eventually_le ?_
  have hev := eventually_dist_lt_of_asymptoticLimsup_lt hbdd
    (lt_add_of_pos_right (asymptoticLimsup x (fun n ↦ f^[n] y)) hε)
  rw [eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact (hf x hx (f^[m] y) (hMaps.iterate m hy)).trans (hN m (by omega)).le

/-- Every asymptotic sublevel set of a bounded nonexpansive orbit is $f$-invariant. -/
theorem mapsTo_asymptoticSublevelOn_orbit {C : Set X} {f : X → X} (hMaps : MapsTo f C C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) ≤ dist x y) {y : X} (hy : y ∈ C)
    (hbdd : Bornology.IsBounded (range (fun n ↦ f^[n] y))) (r : ℝ) :
    MapsTo f (asymptoticSublevelOn C (fun n ↦ f^[n] y) r)
      (asymptoticSublevelOn C (fun n ↦ f^[n] y) r) :=
  fun _ hx ↦ ⟨hMaps hx.1, (asymptoticLimsup_apply_orbit_le hMaps hf hy hbdd hx.1).trans hx.2⟩

/-- The asymptotic center set of a bounded nonexpansive orbit is $f$-invariant. -/
theorem mapsTo_asymptoticCenterOn_orbit {C : Set X} {f : X → X} (hMaps : MapsTo f C C)
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) ≤ dist x y) {y : X} (hy : y ∈ C)
    (hbdd : Bornology.IsBounded (range (fun n ↦ f^[n] y))) :
    MapsTo f (asymptoticCenterOn C (fun n ↦ f^[n] y))
      (asymptoticCenterOn C (fun n ↦ f^[n] y)) := by
  rw [asymptoticCenterOn_eq_asymptoticSublevelOn hbdd]
  exact mapsTo_asymptoticSublevelOn_orbit hMaps hf hy hbdd _

end AsymptoticCenter

end Metric

/-! ### Dhompongsa–Kirk–Sims Theorem in Complete $\mathrm{CAT}(0)$ Spaces -/

namespace TauCeti

section DhompongsaKirkSims

private lemma add_le_of_forall_Ioo_one_sub {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, a + (1 - t) * b ≤ c) : a + b ≤ c := by
  by_contra! hlt
  rcases hb.eq_or_lt with rfl | hbpos
  · linarith [h (1 / 2) ⟨by norm_num, by norm_num⟩]
  set δ := a + b - c
  have hδ : 0 < δ := sub_pos.2 hlt
  set t := min (1 / 2) (δ / (2 * b))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_mul : t * b ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hb).trans_eq (by field_simp)
  linarith [h t ⟨ht0, ht1⟩]

/-- Strong convexity of the squared asymptotic distance functional along geodesic segments in a
$\mathrm{CAT}(0)$ pseudometric space. -/
theorem IsCATZeroSpace.asymptoticLimsup_sq_le_along_segment {X : Type*} [PseudoMetricSpace X]
    [IsCATZeroSpace X] {u : ℕ → X} (hbdd : Bornology.IsBounded (range u))
    {γ : ℝ → X} {x y : X} (hγ : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Metric.asymptoticLimsup (γ t) u ^ 2 ≤
      (1 - t) * Metric.asymptoticLimsup x u ^ 2 + t * Metric.asymptoticLimsup y u ^ 2 -
        t * (1 - t) * dist x y ^ 2 := by
  set rx := Metric.asymptoticLimsup x u
  set ry := Metric.asymptoticLimsup y u
  have hrx : 0 ≤ rx := Metric.asymptoticLimsup_nonneg hbdd x
  have hry : 0 ≤ ry := Metric.asymptoticLimsup_nonneg hbdd y
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hstep (ε : ℝ) (hε : 0 < ε) : Metric.asymptoticLimsup (γ t) u ^ 2 ≤
      (1 - t) * (rx + ε) ^ 2 + t * (ry + ε) ^ 2 - t * (1 - t) * dist x y ^ 2 := by
    set M := (1 - t) * (rx + ε) ^ 2 + t * (ry + ε) ^ 2 - t * (1 - t) * dist x y ^ 2
    have hxev : ∀ᶠ n in atTop, dist x (u n) < rx + ε :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right rx hε) <| by
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall x
        exact isBoundedUnder_of ⟨R, fun n ↦ Metric.mem_closedBall'.1 (hR (mem_range_self n))⟩
    have hyev : ∀ᶠ n in atTop, dist y (u n) < ry + ε :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right ry hε) <| by
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall y
        exact isBoundedUnder_of ⟨R, fun n ↦ Metric.mem_closedBall'.1 (hR (mem_range_self n))⟩
    have hsqev : ∀ᶠ n in atTop, dist (γ t) (u n) ^ 2 ≤ M := by
      filter_upwards [hxev, hyev] with n hxn hyn
      have hcmp := hγ.dist_sq_le (u n) ht
      rw [dist_comm (u n) (γ t), dist_comm (u n) x, dist_comm (u n) y] at hcmp
      have h1 : dist x (u n) ^ 2 ≤ (rx + ε) ^ 2 := by nlinarith [dist_nonneg (x := x) (y := u n)]
      have h2 : dist y (u n) ^ 2 ≤ (ry + ε) ^ 2 := by nlinarith [dist_nonneg (x := y) (y := u n)]
      nlinarith [ht.1]
    have hM0 : 0 ≤ M := by
      obtain ⟨n, hn⟩ := hsqev.exists
      exact (sq_nonneg _).trans hn
    have hle : Metric.asymptoticLimsup (γ t) u ≤ Real.sqrt M :=
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun _ ↦ dist_nonneg)) <| by
        filter_upwards [hsqev] with n hn
        exact Real.le_sqrt_of_sq_le hn
    calc Metric.asymptoticLimsup (γ t) u ^ 2
        ≤ Real.sqrt M ^ 2 := by
          nlinarith [Metric.asymptoticLimsup_nonneg hbdd (γ t), Real.sqrt_nonneg M]
      _ = M := Real.sq_sqrt hM0
  have hlim : Tendsto (fun ε : ℝ ↦
      (1 - t) * (rx + ε) ^ 2 + t * (ry + ε) ^ 2 - t * (1 - t) * dist x y ^ 2)
      (𝓝[>] 0) (𝓝 ((1 - t) * rx ^ 2 + t * ry ^ 2 - t * (1 - t) * dist x y ^ 2)) := by
    have hc : Continuous (fun ε : ℝ ↦
        (1 - t) * (rx + ε) ^ 2 + t * (ry + ε) ^ 2 - t * (1 - t) * dist x y ^ 2) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have _ : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ hstep ε hε)

/-- Every asymptotic sublevel set of a bounded sequence in a $\mathrm{CAT}(0)$ space relative to a
geodesically convex set $K$ is geodesically convex. -/
theorem IsCATZeroSpace.isGeodesicallyConvex_asymptoticSublevelOn {X : Type*} [PseudoMetricSpace X]
    [IsCATZeroSpace X] {K : Set X} (hK : Metric.IsGeodesicallyConvex K) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) (r : ℝ) :
    Metric.IsGeodesicallyConvex (Metric.asymptoticSublevelOn K u r) := by
  rw [Metric.isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  refine ⟨Metric.isGeodesicallyConvex_iff.1 hK hγ hx.1 hy.1 t ht, ?_⟩
  have hseg := IsCATZeroSpace.asymptoticLimsup_sq_le_along_segment hbdd hγ ht
  have hr : 0 ≤ r := (Metric.asymptoticLimsup_nonneg hbdd x).trans hx.2
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hx2 : Metric.asymptoticLimsup x u ^ 2 ≤ r ^ 2 := by
    nlinarith [Metric.asymptoticLimsup_nonneg hbdd x, hx.2]
  have hy2 : Metric.asymptoticLimsup y u ^ 2 ≤ r ^ 2 := by
    nlinarith [Metric.asymptoticLimsup_nonneg hbdd y, hy.2]
  have hterm : 0 ≤ t * (1 - t) * dist x y ^ 2 := mul_nonneg (mul_nonneg ht.1 h1t) (sq_nonneg _)
  have hcomb : (1 - t) * Metric.asymptoticLimsup x u ^ 2 + t * Metric.asymptoticLimsup y u ^ 2 ≤
      (1 - t) * r ^ 2 + t * r ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hx2 h1t) (mul_le_mul_of_nonneg_left hy2 ht.1)
  have hsq : Metric.asymptoticLimsup (γ t) u ^ 2 ≤ r ^ 2 := by linarith
  nlinarith [Metric.asymptoticLimsup_nonneg hbdd (γ t)]

/-- Strong quadratic inequality at any asymptotic center in a geodesically convex subset of a
$\mathrm{CAT}(0)$ pseudometric space: $r(c, u)^2 + d(c, x)^2 \le r(x, u)^2$ for all $x \in K$. -/
theorem IsCATZeroSpace.asymptoticLimsup_sq_add_dist_sq_le {X : Type*} [PseudoMetricSpace X]
    [IsCATZeroSpace X] {K : Set X} (hK : Metric.IsGeodesicallyConvex K) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) {c : X} (hc : c ∈ Metric.asymptoticCenterOn K u)
    {x : X} (hx : x ∈ K) :
    Metric.asymptoticLimsup c u ^ 2 + dist c x ^ 2 ≤ Metric.asymptoticLimsup x u ^ 2 := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment c x
  refine add_le_of_forall_Ioo_one_sub (sq_nonneg _) fun t ht ↦ ?_
  have hγt : γ t ∈ K := Metric.isGeodesicallyConvex_iff.1 hK hγ hc.1 hx t ⟨ht.1.le, ht.2.le⟩
  have hle : Metric.asymptoticLimsup c u ≤ Metric.asymptoticLimsup (γ t) u :=
    hc.2.symm ▸ Metric.asymptoticRadiusOn_le_asymptoticLimsup hbdd hγt
  have hle2 : Metric.asymptoticLimsup c u ^ 2 ≤ Metric.asymptoticLimsup (γ t) u ^ 2 := by
    nlinarith [Metric.asymptoticLimsup_nonneg hbdd c]
  have hseg := IsCATZeroSpace.asymptoticLimsup_sq_le_along_segment hbdd hγ ⟨ht.1.le, ht.2.le⟩
  have htmul : t * (Metric.asymptoticLimsup c u ^ 2 + (1 - t) * dist c x ^ 2) ≤
      t * Metric.asymptoticLimsup x u ^ 2 := by linarith
  exact le_of_mul_le_mul_left htmul ht.1

/-- **Dhompongsa–Kirk–Sims Asymptotic Center Theorem**: in a complete $\mathrm{CAT}(0)$ metric
space, every bounded sequence admits a unique asymptotic center in any nonempty closed geodesically
convex subset $K$. -/
theorem IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] {K : Set X} (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hK_conv : Metric.IsGeodesicallyConvex K) {u : ℕ → X}
    (hbdd : Bornology.IsBounded (range u)) :
    ∃! c : X, c ∈ Metric.asymptoticCenterOn K u := by
  set R := Metric.asymptoticRadiusOn K u
  have hR : 0 ≤ R := Metric.asymptoticRadiusOn_nonneg hK_ne hbdd
  have hchoose (n : ℕ) : ∃ x ∈ K, Metric.asymptoticLimsup x u < R + 1 / (n + 1 : ℝ) := by
    have hlt : R < R + 1 / (n + 1 : ℝ) := lt_add_of_pos_right R (by positivity)
    obtain ⟨_, ⟨x, hxK, rfl⟩, hxr⟩ :=
      (csInf_lt_iff ⟨0, by rintro _ ⟨y, _, rfl⟩; exact Metric.asymptoticLimsup_nonneg hbdd y⟩
        (hK_ne.image _)).1 hlt
    exact ⟨x, hxK, hxr⟩
  choose v hvK hv_lt using hchoose
  have hv_ge (n : ℕ) : R ≤ Metric.asymptoticLimsup (v n) u :=
    Metric.asymptoticRadiusOn_le_asymptoticLimsup hbdd (hvK n)
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (2 * R + 1) / ε ^ 2)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hbd (n : ℕ) (hn : N ≤ n) : Metric.asymptoticLimsup (v n) u ^ 2 - R ^ 2 < ε ^ 2 / 4 := by
      set δ : ℝ := 1 / (n + 1 : ℝ)
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) hn1.le
      have hinv : δ ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le hN1 (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hfn : 0 ≤ Metric.asymptoticLimsup (v n) u := hR.trans (hv_ge n)
      have hsq : Metric.asymptoticLimsup (v n) u ^ 2 - R ^ 2 < δ * (2 * R + 1) := by
        have h1 : Metric.asymptoticLimsup (v n) u < R + δ := hv_lt n
        have h2 : δ * (2 * R + δ) ≤ δ * (2 * R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      have hN' : (1 / (N + 1 : ℝ)) * (2 * R + 1) < ε ^ 2 / 4 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN
        rw [one_div_mul_eq_div, div_lt_div_iff₀ hN1 (by norm_num)]
        nlinarith [sq_pos_of_pos hε]
      exact hsq.trans_le ((mul_le_mul_of_nonneg_right hinv (by positivity)).trans hN'.le)
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (v j) (v k)
    have hmK : γ (1 / 2) ∈ K :=
      Metric.isGeodesicallyConvex_iff.1 hK_conv hγ (hvK j) (hvK k) (1 / 2)
        ⟨by norm_num, by norm_num⟩
    have hRm : R ^ 2 ≤ Metric.asymptoticLimsup (γ (1 / 2)) u ^ 2 := by
      have := Metric.asymptoticRadiusOn_le_asymptoticLimsup hbdd hmK
      nlinarith
    have hseg := IsCATZeroSpace.asymptoticLimsup_sq_le_along_segment hbdd hγ
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hd2 : dist (v j) (v k) ^ 2 < ε ^ 2 := by linarith [hbd j hj, hbd k hk]
    nlinarith [dist_nonneg (x := v j) (y := v k)]
  obtain ⟨c, hcK, hvc⟩ := cauchySeq_tendsto_of_isComplete hK_cl.isComplete hvK hv_cauchy
  have hlim1 : Tendsto (fun n ↦ Metric.asymptoticLimsup (v n) u) atTop
      (𝓝 (Metric.asymptoticLimsup c u)) :=
    ((Metric.continuous_asymptoticLimsup hbdd).tendsto c).comp hvc
  have hlim2 : Tendsto (fun n ↦ Metric.asymptoticLimsup (v n) u) atTop (𝓝 R) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := R)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      hv_ge fun n ↦ (hv_lt n).le
  have hc : c ∈ Metric.asymptoticCenterOn K u := ⟨hcK, tendsto_nhds_unique hlim1 hlim2⟩
  refine ⟨c, hc, fun c' hc' ↦ ?_⟩
  have hq := IsCATZeroSpace.asymptoticLimsup_sq_add_dist_sq_le hK_conv hbdd hc hc'.1
  rw [hc.2, hc'.2] at hq
  exact (dist_eq_zero.1 (by nlinarith [sq_nonneg (dist c c'), dist_nonneg (x := c) (y := c')])).symm

/-- **Dhompongsa–Kirk–Sims Fixed-Point Theorem**: in a complete $\mathrm{CAT}(0)$ metric space,
every nonexpansive self-map of a closed geodesically convex subset $K$ admitting a bounded orbit
fixes a point of $K$. -/
theorem IsCATZeroSpace.exists_isFixedPt_of_isBounded_orbit {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsCATZeroSpace X] {K : Set X} (hK_cl : IsClosed K)
    (hK_conv : Metric.IsGeodesicallyConvex K) {f : X → X} (hMaps : MapsTo f K K)
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ dist x y) {y : X} (hy : y ∈ K)
    (hbdd : Bornology.IsBounded (range (fun n ↦ f^[n] y))) :
    ∃ c ∈ K, Function.IsFixedPt f c := by
  obtain ⟨c, hc, huniq⟩ :=
    IsCATZeroSpace.existsUnique_mem_asymptoticCenterOn ⟨y, hy⟩ hK_cl hK_conv hbdd
  have hfc : f c ∈ Metric.asymptoticCenterOn K (fun n ↦ f^[n] y) :=
    Metric.mapsTo_asymptoticCenterOn_orbit hMaps hf hy hbdd hc
  exact ⟨c, hc.1, huniq (f c) hfc⟩

end DhompongsaKirkSims

end TauCeti

/-! ### Concrete Positive and Negative Witnesses -/

namespace Metric

/-- The real line $\mathbb{R}$ is a $\mathrm{CAT}(\kappa)$ space for every $\kappa \le 0$. -/
theorem isCATSpace_real_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : IsCATSpace κ ℝ := by
  rcases hκ.eq_or_lt with rfl | hκ_lt
  · exact isCATSpace_zero_iff_isCATZeroSpace.2 inferInstance
  · refine (isCATSpace_neg_iff_isCATNegOneSpace_rescaled hκ_lt).2 ?_
    set r := Real.sqrt (-κ)
    have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hκ_lt)
    let e : ℝ ≃ᵢ Rescaled r hr ℝ :=
      { toFun := fun t ↦ Rescaled.toRescaled r hr (t / r)
        invFun := fun a ↦ r * Rescaled.ofRescaled a
        left_inv := fun t ↦ mul_div_cancel₀ t hr.ne'
        right_inv := fun a ↦ by ext; simp [mul_div_cancel_left₀ _ hr.ne']
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
          simp only [Rescaled.dist_eq, Rescaled.ofRescaled_toRescaled, Real.dist_eq, ← sub_div,
            abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne'] }
    exact IsCATNegOneSpace.of_isometryEquiv e

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` is a $\mathrm{CAT}(0)$ space. -/
theorem isCATSpace_zero_euclideanSpace_fin_two : IsCATSpace 0 (EuclideanSpace ℝ (Fin 2)) :=
  isCATSpace_zero_iff_isCATZeroSpace.2 inferInstance

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` is not $\mathrm{CAT}(\kappa)$ for any
$\kappa < 0$. -/
theorem not_isCATSpace_euclideanSpace_fin_two_of_neg {κ : ℝ} (hκ : κ < 0) :
    ¬ IsCATSpace κ (EuclideanSpace ℝ (Fin 2)) :=
  fun h ↦ not_isGromovHyperbolic_euclideanSpace_fin_two (h.isGromovHyperbolic hκ)

/-- For the alternating sequence $u_n = (-1)^n$ in $\mathbb{R}$, the asymptotic distance functional
equals $|x| + 1$. -/
theorem asymptoticLimsup_neg_one_pow (x : ℝ) :
    asymptoticLimsup x (fun n : ℕ ↦ (-1 : ℝ) ^ n) = |x| + 1 := by
  have hbdd : Bornology.IsBounded (range (fun n : ℕ ↦ (-1 : ℝ) ^ n)) := by
    refine (isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    simp [mem_closedBall]
  refine le_antisymm ?_ ?_
  · refine asymptoticLimsup_le_of_eventually_le (Eventually.of_forall fun n ↦ ?_)
    rw [Real.dist_eq]
    calc |x - (-1 : ℝ) ^ n| ≤ |x| + |(-1 : ℝ) ^ n| := abs_sub x ((-1 : ℝ) ^ n)
      _ = |x| + 1 := by simp
  · refine le_limsup_of_le (isBoundedUnder_dist_of_isBounded hbdd x) fun b hb ↦ ?_
    rw [eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    rcases le_total 0 x with hx | hx
    · have h := hN (2 * N + 1) (by omega)
      dsimp only at h
      rw [Real.dist_eq, pow_add, pow_mul, pow_one] at h
      norm_num at h
      rw [abs_of_nonneg (by linarith : 0 ≤ x + 1)] at h
      rwa [abs_of_nonneg hx]
    · have h := hN (2 * N) (by omega)
      dsimp only at h
      rw [Real.dist_eq, pow_mul] at h
      norm_num at h
      rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)] at h
      rw [abs_of_nonpos hx]
      linarith

/-- The alternating sequence $u_n = (-1)^n$ in $\mathbb{R}$ has asymptotic radius $1$ on
`Set.univ`. -/
theorem asymptoticRadiusOn_univ_neg_one_pow :
    asymptoticRadiusOn (univ : Set ℝ) (fun n : ℕ ↦ (-1 : ℝ) ^ n) = 1 := by
  rw [asymptoticRadiusOn_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, by
        rintro _ ⟨x, _, rfl⟩; dsimp only; rw [asymptoticLimsup_neg_one_pow]; positivity⟩ ?_
    exact ⟨0, mem_univ 0, by simp [asymptoticLimsup_neg_one_pow]⟩
  · refine le_csInf ⟨1, 0, mem_univ 0, by simp [asymptoticLimsup_neg_one_pow]⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    dsimp only
    rw [asymptoticLimsup_neg_one_pow]
    linarith [abs_nonneg x]

/-- The alternating sequence $u_n = (-1)^n$ in $\mathbb{R}$ has unique asymptotic center $\{0\}$ on
`Set.univ`. -/
theorem asymptoticCenterOn_univ_neg_one_pow :
    asymptoticCenterOn (univ : Set ℝ) (fun n : ℕ ↦ (-1 : ℝ) ^ n) = {0} := by
  ext x
  simp only [mem_asymptoticCenterOn_iff, mem_univ, true_and, asymptoticLimsup_neg_one_pow,
    asymptoticRadiusOn_univ_neg_one_pow, mem_singleton_iff]
  constructor <;> intro h
  · exact abs_eq_zero.1 (by linarith)
  · simp [h]

end Metric

namespace HyperboloidSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hyperboloid model `HyperboloidSpace E` is a $\mathrm{CAT}(-1)$ space in the general
`Metric.IsCATSpace` hierarchy. -/
theorem isCATSpace_neg_one : Metric.IsCATSpace (-1) (HyperboloidSpace E) :=
  Metric.isCATSpace_neg_one_iff_isCATNegOneSpace.2 inferInstance

/-- The hyperboloid model `HyperboloidSpace E` is a $\mathrm{CAT}(\kappa)$ space for every
$\kappa \in [-1, 0]$. -/
theorem isCATSpace_of_neg_one_le {κ : ℝ} (h1 : -1 ≤ κ) (h0 : κ ≤ 0) :
    Metric.IsCATSpace κ (HyperboloidSpace E) :=
  (isCATSpace_neg_one (E := E)).mono h1 h0

end HyperboloidSpace
