module

public import PaperLib.Geometry.Metric.ComparisonAngle.CATZero
public import PaperLib.Geometry.SpaceForm.ModelMetric

/-!
# Spaces of Directions in $\mathrm{CAT}(0)$ Spaces

This module constructs the metric space of directions $\Sigma_p X$ at a basepoint $p$ of a
$\mathrm{CAT}(0)$ metric space $X$, establishes isometry functoriality, proves the canonical
isometric identification $\Sigma_p \mathbb{R}^{n+1} \simeq_i \mathbb{S}^n(1)$ for Euclidean
spaces, and exhibits explicit nontriviality and quotient witnesses on $\mathbb{R}$ and
$\mathbb{R}^2$.

## Main declarations

- `Metric.UnitGeodesicGerm`: unit-speed minimizing geodesic germ $\gamma : [0, L] \to X$ based at
  $p$, with normalized geodesic segment `Metric.UnitGeodesicGerm.toIsGeodesicSegment` and
  nondegenerate endpoint `Metric.UnitGeodesicGerm.endpoint_ne`.
- `Metric.hasAlexandrovAngle_comp_mul_iff`, `Metric.alexandrovAngle_comp_mul`: invariance of
  Alexandrov hinge angles under positive linear time-rescaling.
- `Metric.UnitGeodesicGerm.hasAlexandrovAngle`, `Metric.UnitGeodesicGerm.alexandrovAngle_self`,
  `Metric.UnitGeodesicGerm.alexandrovAngle_comm`,
  `Metric.UnitGeodesicGerm.alexandrovAngle_triangle`: existence, reflexivity, symmetry, $[0, \pi]$
  bounds, and triangle inequality for Alexandrov angles on unit-speed geodesic germs in
  $\mathrm{CAT}(0)$ spaces.
- `Metric.germSetoid`, `Metric.SpaceOfDirections`, `Metric.SpaceOfDirections.mk`,
  `Metric.SpaceOfDirections.instMetricSpace`, `Metric.SpaceOfDirections.dist_mk`,
  `Metric.SpaceOfDirections.dist_le_pi`, `Metric.SpaceOfDirections.mk_eq_mk_iff`: equivalence
  relation of zero Alexandrov angle and the induced metric space of directions $\Sigma_p X$.
- `Isometry.spaceOfDirectionsMap`, `Isometry.isometry_spaceOfDirectionsMap`,
  `IsometryEquiv.spaceOfDirectionsMap`: functoriality of $\Sigma_p X$ under isometries and
  isometric equivalences.
- `Metric.euclideanSpaceOfDirectionsEquiv`: canonical isometric equivalence
  `SpaceOfDirections (EuclideanSpace ℝ (Fin (n + 1))) p ≃ᵢ SpaceForm.SphereSpace n 1`.
- `Metric.SpaceOfDirections.instNontrivialReal`,
  `Metric.SpaceOfDirections.instNontrivialEuclidean`,
  `Metric.real_spaceOfDirections_zero_witness`,
  `Metric.euclidean_fin2_spaceOfDirections_witness`,
  `Metric.real_spaceOfDirections_quotient_noninjective_witness`: nontriviality instances and
  concrete direction witnesses.

## References

* Christine Breiner, Ben K. Dees, *On the Possible Orders of Harmonic Maps into Euclidean
  Buildings*, arXiv:2604.16608 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Metric

/-! ### Unit-Speed Geodesic Germs -/

/-- A unit-speed minimizing geodesic germ $\gamma : [0, L] \to X$ based at $p \in X$ with
positive length $L > 0$. -/
@[ext]
structure UnitGeodesicGerm (X : Type*) [PseudoMetricSpace X] (p : X) where
  /-- The underlying curve $\mathbb{R} \to X$. -/
  toFun : ℝ → X
  /-- The positive parameter length on which the curve is unit-speed. -/
  len : ℝ
  /-- Positivity of the parameter length. -/
  len_pos : 0 < len
  /-- Initial point condition $\gamma(0) = p$. -/
  map_zero : toFun 0 = p
  /-- Unit-speed minimizing geodesic property on $[0, \mathrm{len}]$. -/
  isUnitSpeedOn : ∀ s ∈ Icc 0 len, ∀ t ∈ Icc 0 len, dist (toFun s) (toFun t) = |s - t|

namespace UnitGeodesicGerm

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {p : X}

/-- Function coercion for `Metric.UnitGeodesicGerm`. -/
instance instCoeFun : CoeFun (UnitGeodesicGerm X p) (fun _ ↦ ℝ → X) where
  coe := UnitGeodesicGerm.toFun

@[simp]
lemma coe_mk (f : ℝ → X) (L : ℝ) (hL : 0 < L) (h0 : f 0 = p)
    (hsp : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (f s) (f t) = |s - t|) :
    ⇑(UnitGeodesicGerm.mk f L hL h0 hsp) = f :=
  rfl

@[simp, grind =]
lemma apply_zero (γ : UnitGeodesicGerm X p) : γ 0 = p :=
  γ.map_zero

/-- Distance along a unit-speed geodesic germ on $[0, \gamma.\mathrm{len}]$. -/
lemma dist_apply (γ : UnitGeodesicGerm X p) {s t : ℝ}
    (hs : s ∈ Icc 0 γ.len) (ht : t ∈ Icc 0 γ.len) :
    dist (γ s) (γ t) = |s - t| :=
  γ.isUnitSpeedOn s hs t ht

/-- Distance from the basepoint $p$ to $\gamma(s)$ for $s \in [0, \gamma.\mathrm{len}]$. -/
lemma dist_zero_apply (γ : UnitGeodesicGerm X p) {s : ℝ} (hs : s ∈ Icc 0 γ.len) :
    dist p (γ s) = s := by
  have h := γ.dist_apply (left_mem_Icc.2 γ.len_pos.le) hs
  rwa [γ.apply_zero, zero_sub, abs_neg, abs_of_nonneg hs.1] at h

/-- Distance from the basepoint $p$ to the endpoint $\gamma(\gamma.\mathrm{len})$. -/
@[simp, grind =]
lemma dist_zero_endpoint (γ : UnitGeodesicGerm X p) : dist p (γ γ.len) = γ.len :=
  γ.dist_zero_apply (right_mem_Icc.2 γ.len_pos.le)

/-- The endpoint $\gamma(\gamma.\mathrm{len})$ of a unit-speed geodesic germ is distinct from
its basepoint $p$. -/
theorem endpoint_ne (γ : UnitGeodesicGerm X p) : γ γ.len ≠ p := by
  intro h
  have hd : dist p (γ γ.len) = 0 := by rw [h, dist_self]
  rw [γ.dist_zero_endpoint] at hd
  exact γ.len_pos.ne' hd

/-- Reparametrizing a unit-speed geodesic germ on $[0, 1]$ yields a constant-speed minimizing
geodesic segment from $p$ to $\gamma(\gamma.\mathrm{len})$. -/
theorem toIsGeodesicSegment (γ : UnitGeodesicGerm X p) :
    TauCeti.IsGeodesicSegment (fun t ↦ γ (t * γ.len)) p (γ γ.len) where
  source := by rw [zero_mul, γ.apply_zero]
  target := by rw [one_mul]
  dist_eq s hs t ht := by
    have hsL : s * γ.len ∈ Icc 0 γ.len :=
      ⟨mul_nonneg hs.1 γ.len_pos.le, mul_le_of_le_one_left γ.len_pos.le hs.2⟩
    have htL : t * γ.len ∈ Icc 0 γ.len :=
      ⟨mul_nonneg ht.1 γ.len_pos.le, mul_le_of_le_one_left γ.len_pos.le ht.2⟩
    rw [γ.dist_apply hsL htL, γ.dist_zero_endpoint, ← sub_mul, abs_mul,
      abs_of_pos γ.len_pos]

/-- Pushforward of a unit-speed geodesic germ along an isometry. -/
def compIsometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (γ : UnitGeodesicGerm X p) : UnitGeodesicGerm Y (f p) where
  toFun := f ∘ γ
  len := γ.len
  len_pos := γ.len_pos
  map_zero := by rw [Function.comp_apply, γ.apply_zero]
  isUnitSpeedOn s hs t ht := by
    rw [Function.comp_apply, Function.comp_apply, hf.dist_eq, γ.dist_apply hs ht]

@[simp, grind =]
lemma compIsometry_apply {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (γ : UnitGeodesicGerm X p) (t : ℝ) :
    γ.compIsometry hf t = f (γ t) :=
  rfl

@[simp, grind =]
lemma compIsometry_len {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (γ : UnitGeodesicGerm X p) :
    (γ.compIsometry hf).len = γ.len :=
  rfl

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- Construct a unit-speed geodesic germ from a nondegenerate constant-speed minimizing geodesic
segment $\gamma$ from $p$ to $x \ne p$. -/
noncomputable def ofIsGeodesicSegment {p x : X} {γ : ℝ → X} (hx : x ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) : UnitGeodesicGerm X p where
  toFun := fun t ↦ γ (t / dist p x)
  len := dist p x
  len_pos := dist_pos.2 hx.symm
  map_zero := by rw [zero_div, hγ.source]
  isUnitSpeedOn s hs t ht := by
    have hL : 0 < dist p x := dist_pos.2 hx.symm
    have hs1 : s / dist p x ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hL.le, (div_le_one hL).2 hs.2⟩
    have ht1 : t / dist p x ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 ht.2⟩
    rw [hγ.dist_eq _ hs1 _ ht1, ← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']

@[simp, grind =]
lemma ofIsGeodesicSegment_apply {p x : X} {γ : ℝ → X} (hx : x ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) (t : ℝ) :
    ofIsGeodesicSegment hx hγ t = γ (t / dist p x) :=
  rfl

@[simp, grind =]
lemma ofIsGeodesicSegment_len {p x : X} {γ : ℝ → X} (hx : x ≠ p)
    (hγ : TauCeti.IsGeodesicSegment γ p x) :
    (ofIsGeodesicSegment hx hγ).len = dist p x :=
  rfl

end MetricSpace

end UnitGeodesicGerm

/-! ### Positive Time-Rescaling Invariance of Alexandrov Angles -/

section Rescaling

private lemma tendsto_nhdsGT_zero_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa only [mul_zero] using
      (Continuous.tendsto (f := fun t : ℝ ↦ c * t) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hc ht

private lemma map_nhdsGT_zero_mul {c : ℝ} (hc : 0 < c) :
    Filter.map (fun t : ℝ ↦ c * t) (𝓝[>] 0) = 𝓝[>] 0 := by
  refine le_antisymm (tendsto_nhdsGT_zero_mul hc) ?_
  have hinv : Tendsto (fun t : ℝ ↦ c⁻¹ * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsGT_zero_mul (inv_pos.2 hc)
  have hcomp : (fun t : ℝ ↦ c * (c⁻¹ * t)) = id := by
    ext t
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, id_eq]
  calc
    𝓝[>] (0 : ℝ) = Filter.map id (𝓝[>] 0) := Filter.map_id.symm
    _ = Filter.map (fun t : ℝ ↦ c * t) (Filter.map (fun t : ℝ ↦ c⁻¹ * t) (𝓝[>] 0)) := by
      rw [Filter.map_map, Function.comp_def, hcomp]
    _ ≤ Filter.map (fun t : ℝ ↦ c * t) (𝓝[>] 0) := Filter.map_mono hinv

private lemma map_nhdsGT_zero_prod_mul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Filter.map (fun q : ℝ × ℝ ↦ (c₁ * q.1, c₂ * q.2)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) =
      𝓝[>] 0 ×ˢ 𝓝[>] 0 := by
  calc
    Filter.map (fun q : ℝ × ℝ ↦ (c₁ * q.1, c₂ * q.2)) (𝓝[>] 0 ×ˢ 𝓝[>] 0)
        = Filter.map (fun t : ℝ ↦ c₁ * t) (𝓝[>] 0) ×ˢ
            Filter.map (fun t : ℝ ↦ c₂ * t) (𝓝[>] 0) := Filter.prod_map_map_eq.symm
    _ = 𝓝[>] 0 ×ˢ 𝓝[>] 0 := by
      rw [map_nhdsGT_zero_mul hc₁, map_nhdsGT_zero_mul hc₂]

variable {X : Type*} [PseudoMetricSpace X]

/-- Existence of the Alexandrov angle is invariant under positive linear time-rescaling of both
curves. -/
theorem hasAlexandrovAngle_comp_mul_iff {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (γ σ : ℝ → X) :
    HasAlexandrovAngle (fun t ↦ γ (c₁ * t)) (fun t ↦ σ (c₂ * t)) ↔ HasAlexandrovAngle γ σ := by
  rw [hasAlexandrovAngle_iff, hasAlexandrovAngle_iff]
  refine exists_congr fun θ ↦ ?_
  have h12 : Tendsto (fun q : ℝ × ℝ ↦ (c₁ * q.1, c₂ * q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
    (tendsto_nhdsGT_zero_mul hc₁).prodMap (tendsto_nhdsGT_zero_mul hc₂)
  have h12' : Tendsto (fun q : ℝ × ℝ ↦ (c₁⁻¹ * q.1, c₂⁻¹ * q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
    (tendsto_nhdsGT_zero_mul (inv_pos.2 hc₁)).prodMap (tendsto_nhdsGT_zero_mul (inv_pos.2 hc₂))
  constructor
  · intro h
    refine (h.comp h12').congr fun q ↦ ?_
    simp only [Function.comp_apply, mul_zero, ← mul_assoc, mul_inv_cancel₀ hc₁.ne',
      mul_inv_cancel₀ hc₂.ne', one_mul]
  · intro h
    refine (h.comp h12).congr fun q ↦ ?_
    simp only [Function.comp_apply, mul_zero]

/-- Positive linear time-rescaling of either curve leaves `Metric.alexandrovAngle` unchanged. -/
theorem alexandrovAngle_comp_mul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (γ σ : ℝ → X) :
    alexandrovAngle (fun t ↦ γ (c₁ * t)) (fun t ↦ σ (c₂ * t)) = alexandrovAngle γ σ := by
  rw [alexandrovAngle_def, alexandrovAngle_def]
  simp only [mul_zero]
  change lim ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)).map
    (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ (c₁ * q.1)) (σ (c₂ * q.2)))) =
    lim ((𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)).map
      (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (σ q.2)))
  congr 1
  nth_rw 2 [← map_nhdsGT_zero_prod_mul hc₁ hc₂]
  rw [Filter.map_map]
  rfl

end Rescaling

/-! ### Alexandrov Angles of Unit-Speed Geodesic Germs -/

namespace UnitGeodesicGerm

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] {p : X}

/-- Symmetry of `Metric.alexandrovAngle` on unit-speed geodesic germs based at $p$. -/
theorem alexandrovAngle_comm (γ₁ γ₂ : UnitGeodesicGerm X p) :
    alexandrovAngle γ₁ γ₂ = alexandrovAngle γ₂ γ₁ :=
  Metric.alexandrovAngle_comm (γ₁.apply_zero.trans γ₂.apply_zero.symm)

private lemma tendsto_comparisonAngle_self (γ : UnitGeodesicGerm X p) :
    Tendsto (fun q : ℝ × ℝ ↦ comparisonAngle (γ 0) (γ q.1) (γ q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  have hIoc : Ioc (0 : ℝ) γ.len ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT γ.len_pos) Ioo_subset_Ioc_self
  filter_upwards [Filter.prod_mem_prod hIoc hIoc] with ⟨s, t⟩ ⟨hs, ht⟩
  have hsI : s ∈ Icc 0 γ.len := Ioc_subset_Icc_self hs
  have htI : t ∈ Icc 0 γ.len := Ioc_subset_Icc_self ht
  have hcos : comparisonCos (γ 0) (γ s) (γ t) = 1 := by
    rw [γ.apply_zero, comparisonCos_def, γ.dist_zero_apply hsI, γ.dist_zero_apply htI,
      γ.dist_apply hsI htI, sq_abs]
    have hsne : s ≠ 0 := hs.1.ne'
    have htne : t ≠ 0 := ht.1.ne'
    field_simp
    ring
  rw [comparisonAngle_def, hcos, Real.arccos_one]

/-- Every unit-speed geodesic germ admits an Alexandrov self-angle. -/
theorem hasAlexandrovAngle_self (γ : UnitGeodesicGerm X p) : HasAlexandrovAngle γ γ :=
  hasAlexandrovAngle_iff.2 ⟨0, γ.tendsto_comparisonAngle_self⟩

/-- The Alexandrov self-angle of any unit-speed geodesic germ equals $0$. -/
@[simp, grind =]
theorem alexandrovAngle_self (γ : UnitGeodesicGerm X p) : alexandrovAngle γ γ = 0 :=
  alexandrovAngle_eq_of_tendsto γ.tendsto_comparisonAngle_self

/-- Isometries preserve the Alexandrov angle between unit-speed geodesic germs. -/
@[simp, grind =]
theorem alexandrovAngle_compIsometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (γ₁ γ₂ : UnitGeodesicGerm X p) :
    alexandrovAngle (γ₁.compIsometry hf) (γ₂.compIsometry hf) = alexandrovAngle γ₁ γ₂ :=
  hf.alexandrovAngle_comp_eq γ₁ γ₂

private lemma alexandrovAngle_rescaled_eq (γ₁ γ₂ : UnitGeodesicGerm X p) :
    alexandrovAngle (fun t ↦ γ₁ (t * γ₁.len)) (fun t ↦ γ₂ (t * γ₂.len)) =
      alexandrovAngle γ₁ γ₂ := by
  simpa only [mul_comm _ γ₁.len, mul_comm _ γ₂.len] using
    alexandrovAngle_comp_mul γ₁.len_pos γ₂.len_pos (γ₁ : ℝ → X) (γ₂ : ℝ → X)

end PseudoMetricSpace

section CATZero

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X] {p : X}

/-- In a $\mathrm{CAT}(0)$ metric space, every pair of unit-speed geodesic germs based at $p$
admits an Alexandrov angle. -/
theorem hasAlexandrovAngle (γ₁ γ₂ : UnitGeodesicGerm X p) :
    HasAlexandrovAngle γ₁ γ₂ := by
  have h := hasAlexandrovAngle_of_isCATZeroSpace γ₁.endpoint_ne γ₂.endpoint_ne
    γ₁.toIsGeodesicSegment γ₂.toIsGeodesicSegment
  have h' : HasAlexandrovAngle (fun t ↦ γ₁ (γ₁.len * t)) (fun t ↦ γ₂ (γ₂.len * t)) := by
    simpa only [mul_comm] using h
  exact (hasAlexandrovAngle_comp_mul_iff γ₁.len_pos γ₂.len_pos (γ₁ : ℝ → X) γ₂).1 h'

/-- In a $\mathrm{CAT}(0)$ metric space, the Alexandrov angle between unit-speed geodesic germs
based at $p$ lies in $[0, \pi]$. -/
theorem alexandrovAngle_mem_Icc (γ₁ γ₂ : UnitGeodesicGerm X p) :
    alexandrovAngle γ₁ γ₂ ∈ Icc 0 Real.pi :=
  (γ₁.hasAlexandrovAngle γ₂).alexandrovAngle_mem_Icc

/-- Nonnegativity of the Alexandrov angle between unit-speed geodesic germs in a $\mathrm{CAT}(0)$
space. -/
theorem alexandrovAngle_nonneg (γ₁ γ₂ : UnitGeodesicGerm X p) :
    0 ≤ alexandrovAngle γ₁ γ₂ :=
  (γ₁.alexandrovAngle_mem_Icc γ₂).1

/-- Upper bound $\pi$ for the Alexandrov angle between unit-speed geodesic germs in a
$\mathrm{CAT}(0)$ space. -/
theorem alexandrovAngle_le_pi (γ₁ γ₂ : UnitGeodesicGerm X p) :
    alexandrovAngle γ₁ γ₂ ≤ Real.pi :=
  (γ₁.alexandrovAngle_mem_Icc γ₂).2

/-- In a $\mathrm{CAT}(0)$ metric space, the Alexandrov angle between unit-speed geodesic germs
at $p$ is bounded above by the endpoint comparison angle. -/
theorem alexandrovAngle_le_comparisonAngle_endpoints (γ₁ γ₂ : UnitGeodesicGerm X p) :
    alexandrovAngle γ₁ γ₂ ≤ comparisonAngle p (γ₁ γ₁.len) (γ₂ γ₂.len) := by
  rw [← alexandrovAngle_rescaled_eq γ₁ γ₂]
  exact alexandrovAngle_le_comparisonAngle_endpoints_of_isCATZeroSpace
    γ₁.endpoint_ne γ₂.endpoint_ne γ₁.toIsGeodesicSegment γ₂.toIsGeodesicSegment

/-- Triangle inequality for Alexandrov angles of unit-speed geodesic germs in a $\mathrm{CAT}(0)$
metric space. -/
theorem alexandrovAngle_triangle (γ₁ γ₂ γ₃ : UnitGeodesicGerm X p) :
    alexandrovAngle γ₁ γ₃ ≤ alexandrovAngle γ₁ γ₂ + alexandrovAngle γ₂ γ₃ := by
  have h := alexandrovAngle_triangle_of_isCATZeroSpace γ₁.endpoint_ne γ₂.endpoint_ne γ₃.endpoint_ne
    γ₁.toIsGeodesicSegment γ₂.toIsGeodesicSegment γ₃.toIsGeodesicSegment
  rwa [alexandrovAngle_rescaled_eq, alexandrovAngle_rescaled_eq,
    alexandrovAngle_rescaled_eq] at h

end CATZero

end UnitGeodesicGerm

/-! ### Equivalence Relation and Space of Directions -/

section SpaceOfDirections

/-- The zero-Alexandrov-angle equivalence relation on unit-speed geodesic germs based at $p$ in a
$\mathrm{CAT}(0)$ metric space. -/
def germSetoid (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] (p : X) :
    Setoid (UnitGeodesicGerm X p) where
  r γ₁ γ₂ := alexandrovAngle γ₁ γ₂ = 0
  iseqv :=
    { refl := fun γ ↦ γ.alexandrovAngle_self
      symm := fun {γ₁ γ₂} h ↦ by rw [UnitGeodesicGerm.alexandrovAngle_comm, h]
      trans := fun {γ₁ γ₂ γ₃} h₁₂ h₂₃ ↦ le_antisymm
        (by linarith [γ₁.alexandrovAngle_triangle γ₂ γ₃])
        (γ₁.alexandrovAngle_nonneg γ₃) }

/-- The space of directions $\Sigma_p X$ at a point $p$ of a $\mathrm{CAT}(0)$ metric space,
defined as the quotient of unit-speed geodesic germs based at $p$ by zero Alexandrov angle. -/
def SpaceOfDirections (X : Type*) [MetricSpace X] [TauCeti.IsCATZeroSpace X] (p : X) : Type _ :=
  Quotient (germSetoid X p)

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

@[simp]
lemma germSetoid_iff {p : X} {γ₁ γ₂ : UnitGeodesicGerm X p} :
    (germSetoid X p).r γ₁ γ₂ ↔ alexandrovAngle γ₁ γ₂ = 0 :=
  Iff.rfl

namespace SpaceOfDirections

/-- Canonical quotient map from unit-speed geodesic germs at $p$ to `Metric.SpaceOfDirections`. -/
def mk {p : X} (γ : UnitGeodesicGerm X p) : SpaceOfDirections X p :=
  Quotient.mk (germSetoid X p) γ

lemma mk_def {p : X} (γ : UnitGeodesicGerm X p) :
    mk γ = Quotient.mk (germSetoid X p) γ :=
  rfl

/-- Surjectivity of `Metric.SpaceOfDirections.mk`. -/
lemma mk_surjective {p : X} : Function.Surjective (mk (X := X) (p := p)) :=
  Quotient.mk_surjective

/-- Induction principle for `Metric.SpaceOfDirections`. -/
@[elab_as_elim]
lemma inductionOn {p : X} {motive : SpaceOfDirections X p → Prop}
    (u : SpaceOfDirections X p) (h : ∀ γ : UnitGeodesicGerm X p, motive (mk γ)) :
    motive u :=
  Quotient.inductionOn u h

/-- Binary induction principle for `Metric.SpaceOfDirections`. -/
@[elab_as_elim]
lemma inductionOn₂ {p : X} {motive : SpaceOfDirections X p → SpaceOfDirections X p → Prop}
    (u v : SpaceOfDirections X p)
    (h : ∀ γ₁ γ₂ : UnitGeodesicGerm X p, motive (mk γ₁) (mk γ₂)) :
    motive u v :=
  Quotient.inductionOn₂ u v h

/-- Two unit-speed geodesic germs at $p$ represent the same direction in
`Metric.SpaceOfDirections` if and only if their Alexandrov angle is $0$. -/
@[simp, grind =]
theorem mk_eq_mk_iff {p : X} {γ₁ γ₂ : UnitGeodesicGerm X p} :
    mk γ₁ = mk γ₂ ↔ alexandrovAngle γ₁ γ₂ = 0 :=
  Quotient.eq (r := germSetoid X p)

lemma alexandrovAngle_eq_of_rel {p : X}
    {γ₁ γ₁' γ₂ γ₂' : UnitGeodesicGerm X p}
    (h₁ : (germSetoid X p).r γ₁ γ₁') (h₂ : (germSetoid X p).r γ₂ γ₂') :
    alexandrovAngle γ₁ γ₂ = alexandrovAngle γ₁' γ₂' := by
  have h10 : alexandrovAngle γ₁ γ₁' = 0 := h₁
  have h20 : alexandrovAngle γ₂ γ₂' = 0 := h₂
  have h10' : alexandrovAngle γ₁' γ₁ = 0 := by rw [UnitGeodesicGerm.alexandrovAngle_comm, h10]
  have h20' : alexandrovAngle γ₂' γ₂ = 0 := by rw [UnitGeodesicGerm.alexandrovAngle_comm, h20]
  refine le_antisymm ?_ ?_
  · calc
      alexandrovAngle γ₁ γ₂ ≤ alexandrovAngle γ₁ γ₁' + alexandrovAngle γ₁' γ₂ :=
        γ₁.alexandrovAngle_triangle γ₁' γ₂
      _ ≤ alexandrovAngle γ₁ γ₁' + (alexandrovAngle γ₁' γ₂' + alexandrovAngle γ₂' γ₂) := by
        linarith [γ₁'.alexandrovAngle_triangle γ₂' γ₂]
      _ = alexandrovAngle γ₁' γ₂' := by rw [h10, h20', zero_add, add_zero]
  · calc
      alexandrovAngle γ₁' γ₂' ≤ alexandrovAngle γ₁' γ₁ + alexandrovAngle γ₁ γ₂' :=
        γ₁'.alexandrovAngle_triangle γ₁ γ₂'
      _ ≤ alexandrovAngle γ₁' γ₁ + (alexandrovAngle γ₁ γ₂ + alexandrovAngle γ₂ γ₂') := by
        linarith [γ₁.alexandrovAngle_triangle γ₂ γ₂']
      _ = alexandrovAngle γ₁ γ₂ := by rw [h10', h20, zero_add, add_zero]

/-- The Alexandrov angle metric on `Metric.SpaceOfDirections X p`. -/
noncomputable instance instMetricSpace (p : X) : MetricSpace (SpaceOfDirections X p) where
  dist := Quotient.lift₂ (fun γ₁ γ₂ : UnitGeodesicGerm X p ↦ alexandrovAngle γ₁ γ₂)
    (fun _ _ _ _ h₁ h₂ ↦ alexandrovAngle_eq_of_rel h₁ h₂)
  dist_self u := Quotient.inductionOn u fun γ ↦ γ.alexandrovAngle_self
  dist_comm u v := Quotient.inductionOn₂ u v fun γ₁ γ₂ ↦ γ₁.alexandrovAngle_comm γ₂
  dist_triangle u v w := Quotient.inductionOn₃ u v w fun γ₁ γ₂ γ₃ ↦
    γ₁.alexandrovAngle_triangle γ₂ γ₃
  eq_of_dist_eq_zero {u v} h := Quotient.inductionOn₂ u v (fun _ _ h ↦ Quotient.sound h) h

/-- Distance between two directions represented by unit-speed geodesic germs equals their
Alexandrov angle. -/
@[simp, grind =]
theorem dist_mk {p : X} (γ₁ γ₂ : UnitGeodesicGerm X p) :
    dist (mk γ₁) (mk γ₂) = alexandrovAngle γ₁ γ₂ :=
  rfl

/-- Diameter bound: any two directions in `Metric.SpaceOfDirections X p` have distance at most
$\pi$. -/
@[simp]
theorem dist_le_pi {p : X} (u v : SpaceOfDirections X p) :
    dist u v ≤ Real.pi :=
  inductionOn₂ u v fun γ₁ γ₂ ↦ by rw [dist_mk]; exact γ₁.alexandrovAngle_le_pi γ₂

end SpaceOfDirections

end SpaceOfDirections

end Metric

/-! ### Functoriality Under Isometries and Isometric Equivalences -/

section Functoriality

open Metric

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pullback of a unit-speed geodesic germ along the inverse of an isometric equivalence. -/
def _root_.IsometryEquiv.symmGerm (e : X ≃ᵢ Y) {p : X} (γ : UnitGeodesicGerm Y (e p)) :
    UnitGeodesicGerm X p where
  toFun := e.symm ∘ γ
  len := γ.len
  len_pos := γ.len_pos
  map_zero := by rw [Function.comp_apply, γ.apply_zero, e.symm_apply_apply]
  isUnitSpeedOn s hs t ht := by
    rw [Function.comp_apply, Function.comp_apply, e.symm.dist_eq, γ.dist_apply hs ht]

@[simp, grind =]
lemma _root_.IsometryEquiv.symmGerm_apply (e : X ≃ᵢ Y) {p : X}
    (γ : UnitGeodesicGerm Y (e p)) (t : ℝ) :
    e.symmGerm γ t = e.symm (γ t) :=
  rfl

@[simp, grind =]
lemma _root_.IsometryEquiv.symmGerm_len (e : X ≃ᵢ Y) {p : X}
    (γ : UnitGeodesicGerm Y (e p)) :
    (e.symmGerm γ).len = γ.len :=
  rfl

end PseudoMetricSpace

variable {X Y Z : Type*}
  [MetricSpace X] [TauCeti.IsCATZeroSpace X]
  [MetricSpace Y] [TauCeti.IsCATZeroSpace Y]
  [MetricSpace Z] [TauCeti.IsCATZeroSpace Z]

/-- An isometry $f : X \to Y$ between $\mathrm{CAT}(0)$ spaces induces a map
`SpaceOfDirections X p → SpaceOfDirections Y (f p)` sending $[\gamma]$ to $[f \circ \gamma]$. -/
def _root_.Isometry.spaceOfDirectionsMap {f : X → Y} (hf : Isometry f) (p : X) :
    SpaceOfDirections X p → SpaceOfDirections Y (f p) :=
  Quotient.lift (fun γ : UnitGeodesicGerm X p ↦ SpaceOfDirections.mk (γ.compIsometry hf))
    fun γ₁ γ₂ h ↦ by
      rw [SpaceOfDirections.mk_eq_mk_iff, UnitGeodesicGerm.alexandrovAngle_compIsometry]
      exact h

@[simp, grind =]
theorem _root_.Isometry.spaceOfDirectionsMap_mk {f : X → Y} (hf : Isometry f) (p : X)
    (γ : UnitGeodesicGerm X p) :
    hf.spaceOfDirectionsMap p (SpaceOfDirections.mk γ) =
      SpaceOfDirections.mk (γ.compIsometry hf) :=
  rfl

/-- The map induced on spaces of directions by an isometry is itself an isometry. -/
theorem _root_.Isometry.isometry_spaceOfDirectionsMap {f : X → Y} (hf : Isometry f) (p : X) :
    Isometry (hf.spaceOfDirectionsMap p) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  refine SpaceOfDirections.inductionOn₂ u v fun γ₁ γ₂ ↦ ?_
  rw [hf.spaceOfDirectionsMap_mk, hf.spaceOfDirectionsMap_mk,
    SpaceOfDirections.dist_mk, SpaceOfDirections.dist_mk,
    UnitGeodesicGerm.alexandrovAngle_compIsometry]

/-- Functoriality on identity: the identity isometry induces the identity map on spaces of
directions. -/
@[simp]
theorem _root_.Isometry.spaceOfDirectionsMap_id (p : X) :
    (isometry_id : Isometry (id : X → X)).spaceOfDirectionsMap p = id := by
  refine funext fun u ↦ u.inductionOn fun γ ↦ ?_
  change (isometry_id : Isometry (id : X → X)).spaceOfDirectionsMap p (SpaceOfDirections.mk γ) =
    SpaceOfDirections.mk γ
  rw [isometry_id.spaceOfDirectionsMap_mk]
  congr 1

/-- Functoriality on composition: composing isometries composes their induced maps on spaces of
directions. -/
theorem _root_.Isometry.spaceOfDirectionsMap_comp {g : Y → Z} {f : X → Y}
    (hg : Isometry g) (hf : Isometry f) (p : X) :
    (hg.comp hf).spaceOfDirectionsMap p =
      (hg.spaceOfDirectionsMap (f p)) ∘ (hf.spaceOfDirectionsMap p) := by
  refine funext fun u ↦ u.inductionOn fun γ ↦ ?_
  change SpaceOfDirections.mk (γ.compIsometry (hg.comp hf)) =
    SpaceOfDirections.mk ((γ.compIsometry hf).compIsometry hg)
  congr 1

/-- An isometric equivalence $e : X \simeq_i Y$ between $\mathrm{CAT}(0)$ spaces induces an
isometric equivalence between `SpaceOfDirections X p` and `SpaceOfDirections Y (e p)`. -/
def _root_.IsometryEquiv.spaceOfDirectionsMap (e : X ≃ᵢ Y) (p : X) :
    SpaceOfDirections X p ≃ᵢ SpaceOfDirections Y (e p) where
  toFun := e.isometry.spaceOfDirectionsMap p
  invFun := Quotient.lift (fun γ : UnitGeodesicGerm Y (e p) ↦
      SpaceOfDirections.mk (e.symmGerm γ)) fun γ₁ γ₂ h ↦ by
    rw [SpaceOfDirections.mk_eq_mk_iff]
    have hinv : alexandrovAngle (e.symmGerm γ₁) (e.symmGerm γ₂) = alexandrovAngle γ₁ γ₂ :=
      e.symm.isometry.alexandrovAngle_comp_eq γ₁ γ₂
    rw [hinv]
    exact h
  left_inv u := u.inductionOn fun γ ↦ by
    change SpaceOfDirections.mk (e.symmGerm (γ.compIsometry e.isometry)) = SpaceOfDirections.mk γ
    congr 1
    ext t
    · exact e.symm_apply_apply (γ t)
    · rfl
  right_inv v := v.inductionOn fun γ ↦ by
    change e.isometry.spaceOfDirectionsMap p (SpaceOfDirections.mk (e.symmGerm γ)) =
      SpaceOfDirections.mk γ
    rw [e.isometry.spaceOfDirectionsMap_mk]
    congr 1
    ext t
    · exact e.apply_symm_apply (γ t)
    · rfl
  isometry_toFun := e.isometry.isometry_spaceOfDirectionsMap p

@[simp, grind =]
theorem _root_.IsometryEquiv.spaceOfDirectionsMap_mk (e : X ≃ᵢ Y) (p : X)
    (γ : UnitGeodesicGerm X p) :
    e.spaceOfDirectionsMap p (SpaceOfDirections.mk γ) =
      SpaceOfDirections.mk (γ.compIsometry e.isometry) :=
  rfl

@[simp, grind =]
theorem _root_.IsometryEquiv.spaceOfDirectionsMap_symm_mk (e : X ≃ᵢ Y) (p : X)
    (γ : UnitGeodesicGerm Y (e p)) :
    ((e.spaceOfDirectionsMap p).symm (SpaceOfDirections.mk γ) : SpaceOfDirections X p) =
      SpaceOfDirections.mk (e.symmGerm γ) :=
  rfl

@[simp]
theorem _root_.IsometryEquiv.spaceOfDirectionsMap_refl (p : X) :
    (IsometryEquiv.refl X).spaceOfDirectionsMap p = IsometryEquiv.refl (SpaceOfDirections X p) := by
  ext u
  refine u.inductionOn fun γ ↦ ?_
  change (IsometryEquiv.refl X).spaceOfDirectionsMap p (SpaceOfDirections.mk γ) =
    SpaceOfDirections.mk γ
  rw [IsometryEquiv.spaceOfDirectionsMap_mk]
  congr 1

theorem _root_.IsometryEquiv.spaceOfDirectionsMap_trans (e₁ : X ≃ᵢ Y) (e₂ : Y ≃ᵢ Z) (p : X) :
    (e₁.trans e₂).spaceOfDirectionsMap p =
      (e₁.spaceOfDirectionsMap p).trans (e₂.spaceOfDirectionsMap (e₁ p)) := by
  ext u
  refine u.inductionOn fun γ ↦ ?_
  change SpaceOfDirections.mk (γ.compIsometry (e₁.trans e₂).isometry) =
    SpaceOfDirections.mk ((γ.compIsometry e₁.isometry).compIsometry e₂.isometry)
  congr 1

end Functoriality

namespace Metric

/-! ### Canonical Isometric Identification for Euclidean Spaces -/

section Euclidean

lemma unitVec_mem_sphere {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (γ : UnitGeodesicGerm (EuclideanSpace ℝ (Fin (n + 1))) p) :
    (γ.len)⁻¹ • (γ γ.len - p) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 γ.len_pos.le),
    ← dist_eq_norm, dist_comm, γ.dist_zero_endpoint, inv_mul_cancel₀ γ.len_pos.ne']

/-- The unit velocity vector in `SpaceForm.SphereSpace n 1` associated to a unit-speed geodesic
germ in `EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def UnitGeodesicGerm.toSphereSpace {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (γ : UnitGeodesicGerm (EuclideanSpace ℝ (Fin (n + 1))) p) : SpaceForm.SphereSpace n 1 :=
  ⟨⟨(γ.len)⁻¹ • (γ γ.len - p), unitVec_mem_sphere γ⟩⟩

private lemma euclidean_germ_eq_smul {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (γ : UnitGeodesicGerm (EuclideanSpace ℝ (Fin (n + 1))) p) {s : ℝ} (hs : s ∈ Icc 0 γ.len) :
    γ s = p + s • (γ.toSphereSpace.val : EuclideanSpace ℝ (Fin (n + 1))) := by
  have hs1 : s / γ.len ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 γ.len_pos.le, (div_le_one γ.len_pos).2 hs.2⟩
  have hline := γ.toIsGeodesicSegment.eq_lineMap hs1
  rw [div_mul_cancel₀ _ γ.len_pos.ne', AffineMap.lineMap_apply_module'] at hline
  rw [hline, UnitGeodesicGerm.toSphereSpace, smul_smul, div_eq_mul_inv]
  abel

/-- The unit-speed straight-line geodesic germ in `EuclideanSpace ℝ (Fin (n + 1))` issuing from
$p$ in direction $u \in \mathbb{S}^n(1)$. -/
def euclideanRayGerm (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)))
    (u : SpaceForm.SphereSpace n 1) :
    UnitGeodesicGerm (EuclideanSpace ℝ (Fin (n + 1))) p where
  toFun := fun t ↦ p + t • (u.val : EuclideanSpace ℝ (Fin (n + 1)))
  len := 1
  len_pos := zero_lt_one
  map_zero := by rw [zero_smul, add_zero]
  isUnitSpeedOn s _ t _ := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, u.norm_val, mul_one,
      Real.norm_eq_abs]

@[simp, grind =]
lemma euclideanRayGerm_apply {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (u : SpaceForm.SphereSpace n 1) (t : ℝ) :
    euclideanRayGerm n p u t = p + t • (u.val : EuclideanSpace ℝ (Fin (n + 1))) :=
  rfl

@[simp, grind =]
lemma euclideanRayGerm_len {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (u : SpaceForm.SphereSpace n 1) :
    (euclideanRayGerm n p u).len = 1 :=
  rfl

@[simp, grind =]
lemma toSphereSpace_euclideanRayGerm {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (u : SpaceForm.SphereSpace n 1) :
    (euclideanRayGerm n p u).toSphereSpace = u := by
  ext i
  simp [UnitGeodesicGerm.toSphereSpace]

private lemma alexandrovAngle_euclidean_eq_dist {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (γ₁ γ₂ : UnitGeodesicGerm (EuclideanSpace ℝ (Fin (n + 1))) p) :
    alexandrovAngle γ₁ γ₂ = dist γ₁.toSphereSpace γ₂.toSphereSpace := by
  refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  have hIoc₁ : Ioc (0 : ℝ) γ₁.len ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT γ₁.len_pos) Ioo_subset_Ioc_self
  have hIoc₂ : Ioc (0 : ℝ) γ₂.len ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT γ₂.len_pos) Ioo_subset_Ioc_self
  filter_upwards [Filter.prod_mem_prod hIoc₁ hIoc₂] with ⟨s, t⟩ ⟨hs, ht⟩
  have hsI : s ∈ Icc 0 γ₁.len := Ioc_subset_Icc_self hs
  have htI : t ∈ Icc 0 γ₂.len := Ioc_subset_Icc_self ht
  symm
  rw [γ₁.apply_zero, comparisonAngle_eq_innerProduct_angle,
    euclidean_germ_eq_smul γ₁ hsI, euclidean_germ_eq_smul γ₂ htI,
    add_sub_cancel_left, add_sub_cancel_left,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hs.1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht.1,
    InnerProductGeometry.angle, γ₁.toSphereSpace.norm_val, γ₂.toSphereSpace.norm_val,
    mul_one, div_one, SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one]

/-- Canonical isometric equivalence between the space of directions at any point
$p \in \mathbb{R}^{n+1}$ and the unit $n$-sphere `SpaceForm.SphereSpace n 1`. -/
noncomputable def euclideanSpaceOfDirectionsEquiv (n : ℕ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    SpaceOfDirections (EuclideanSpace ℝ (Fin (n + 1))) p ≃ᵢ SpaceForm.SphereSpace n 1 where
  toFun := Quotient.lift (fun γ ↦ γ.toSphereSpace) fun γ₁ γ₂ h ↦ by
    change alexandrovAngle γ₁ γ₂ = 0 at h
    rw [alexandrovAngle_euclidean_eq_dist, dist_eq_zero] at h
    exact h
  invFun u := SpaceOfDirections.mk (euclideanRayGerm n p u)
  left_inv u := u.inductionOn fun γ ↦ by
    change SpaceOfDirections.mk (euclideanRayGerm n p γ.toSphereSpace) = SpaceOfDirections.mk γ
    rw [SpaceOfDirections.mk_eq_mk_iff, alexandrovAngle_euclidean_eq_dist,
      toSphereSpace_euclideanRayGerm, dist_self]
  right_inv u := by
    change (euclideanRayGerm n p u).toSphereSpace = u
    exact toSphereSpace_euclideanRayGerm u
  isometry_toFun := by
    refine Isometry.of_dist_eq fun u v ↦ ?_
    refine SpaceOfDirections.inductionOn₂ u v fun γ₁ γ₂ ↦ ?_
    change dist γ₁.toSphereSpace γ₂.toSphereSpace = dist (SpaceOfDirections.mk γ₁)
      (SpaceOfDirections.mk γ₂)
    rw [SpaceOfDirections.dist_mk, alexandrovAngle_euclidean_eq_dist]

@[simp, grind =]
theorem euclideanSpaceOfDirectionsEquiv_mk (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)))
    (γ : UnitGeodesicGerm (EuclideanSpace ℝ (Fin (n + 1))) p) :
    euclideanSpaceOfDirectionsEquiv n p (SpaceOfDirections.mk γ) = γ.toSphereSpace :=
  rfl

@[simp, grind =]
theorem euclideanSpaceOfDirectionsEquiv_symm_apply (n : ℕ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) (u : SpaceForm.SphereSpace n 1) :
    (euclideanSpaceOfDirectionsEquiv n p).symm u =
      SpaceOfDirections.mk (euclideanRayGerm n p u) :=
  rfl

end Euclidean

/-! ### Nontriviality and Direction Witnesses -/

section Witnesses

private def realRayGerm (p dir : ℝ) (hdir : |dir| = 1) : UnitGeodesicGerm ℝ p where
  toFun := fun t ↦ p + t * dir
  len := 1
  len_pos := zero_lt_one
  map_zero := by rw [zero_mul, add_zero]
  isUnitSpeedOn s _ t _ := by
    rw [Real.dist_eq, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, hdir, mul_one]

private lemma dist_realRayGerm_pos_neg (p : ℝ) :
    dist (SpaceOfDirections.mk (realRayGerm p 1 (by norm_num)))
      (SpaceOfDirections.mk (realRayGerm p (-1) (by norm_num))) = Real.pi := by
  rw [SpaceOfDirections.dist_mk]
  refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with
    ⟨s, t⟩ ⟨(hs : 0 < s), (ht : 0 < t)⟩
  have h1ne : p + s * 1 ≠ p := by linarith
  have h2ne : p + t * (-1) ≠ p := by linarith
  symm
  simp only [realRayGerm, zero_mul, add_zero]
  rw [comparisonAngle_eq_pi_iff h1ne h2ne, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [abs_of_pos (by linarith : p + s * 1 - (p + t * (-1)) > 0),
    abs_of_pos (by linarith : p + s * 1 - p > 0),
    abs_of_pos (by linarith : p - (p + t * (-1)) > 0)]
  ring

/-- The space of directions at any point of $\mathbb{R}$ is nontrivial. -/
instance SpaceOfDirections.instNontrivialReal (p : ℝ) : Nontrivial (SpaceOfDirections ℝ p) := by
  refine ⟨SpaceOfDirections.mk (realRayGerm p 1 (by norm_num)),
    SpaceOfDirections.mk (realRayGerm p (-1) (by norm_num)), ?_⟩
  intro h
  have hd : dist (SpaceOfDirections.mk (realRayGerm p 1 (by norm_num)))
      (SpaceOfDirections.mk (realRayGerm p (-1) (by norm_num))) = 0 := by
    rw [h, dist_self]
  rw [dist_realRayGerm_pos_neg] at hd
  exact Real.pi_pos.ne' hd

/-- The space of directions at any point of `EuclideanSpace ℝ (Fin (n + 1))` is nontrivial. -/
instance SpaceOfDirections.instNontrivialEuclidean (n : ℕ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    Nontrivial (SpaceOfDirections (EuclideanSpace ℝ (Fin (n + 1))) p) :=
  (euclideanSpaceOfDirectionsEquiv n p).symm.injective.nontrivial

/-- Concrete witness on `SpaceOfDirections ℝ 0`: the unit-speed rays $t \mapsto t$ and
$t \mapsto -t$ define distinct directions at distance $\pi$. -/
theorem real_spaceOfDirections_zero_witness :
    ∃ γ₁ γ₂ : UnitGeodesicGerm ℝ 0,
      dist (SpaceOfDirections.mk γ₁) (SpaceOfDirections.mk γ₂) = Real.pi ∧
        SpaceOfDirections.mk γ₁ ≠ SpaceOfDirections.mk γ₂ := by
  refine ⟨realRayGerm 0 1 (by norm_num), realRayGerm 0 (-1) (by norm_num),
    dist_realRayGerm_pos_neg 0, fun h ↦ ?_⟩
  have hd : dist (SpaceOfDirections.mk (realRayGerm 0 1 (by norm_num)))
      (SpaceOfDirections.mk (realRayGerm 0 (-1) (by norm_num))) = 0 := by
    rw [h, dist_self]
  rw [dist_realRayGerm_pos_neg] at hd
  exact Real.pi_pos.ne' hd

/-- Concrete witness on `SpaceOfDirections (EuclideanSpace ℝ (Fin 2)) 0`: the coordinate rays
along $e_0$ and $e_1$ lie at distance $\pi / 2$, while $e_0$ and $-e_0$ lie at distance $\pi$. -/
theorem euclidean_fin2_spaceOfDirections_witness :
    ∃ u₀ u₁ u₀' : SpaceOfDirections (EuclideanSpace ℝ (Fin 2)) 0,
      dist u₀ u₁ = Real.pi / 2 ∧ dist u₀ u₀' = Real.pi ∧ u₀ ≠ u₁ ∧ u₀ ≠ u₀' := by
  let e₀ : SpaceForm.SphereSpace 1 1 :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let e₁ : SpaceForm.SphereSpace 1 1 :=
    ⟨⟨EuclideanSpace.single 1 1, by simp⟩⟩
  let φ := (euclideanSpaceOfDirectionsEquiv 1 (0 : EuclideanSpace ℝ (Fin 2))).symm
  refine ⟨φ e₀, φ e₁, φ (-e₀), ?_, ?_, ?_, ?_⟩
  · rw [φ.dist_eq, SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one]
    have hinner : ⟪(e₀.val : EuclideanSpace ℝ (Fin 2)),
        (e₁.val : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
      simp [e₀, e₁, PiLp.inner_apply]
    rw [hinner, Real.arccos_zero]
  · rw [φ.dist_eq, SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one]
    have hinner : ⟪(e₀.val : EuclideanSpace ℝ (Fin 2)),
        ((-e₀).val : EuclideanSpace ℝ (Fin 2))⟫ = -1 := by
      simp only [SpaceForm.SphereSpace.coe_val_neg, inner_neg_right,
        real_inner_self_eq_norm_sq, e₀.norm_val, one_pow]
    rw [hinner, Real.arccos_neg_one]
  · intro h
    have heq := φ.injective h
    have h0 := congrArg (fun x : SpaceForm.SphereSpace 1 1 ↦
      (x.val : EuclideanSpace ℝ (Fin 2)) 0) heq
    simp [e₀, e₁] at h0
  · intro h
    have heq := φ.injective h
    have h0 := congrArg (fun x : SpaceForm.SphereSpace 1 1 ↦
      (x.val : EuclideanSpace ℝ (Fin 2)) 0) heq
    simp [e₀] at h0
    norm_num at h0

/-- Separation witness on $\mathbb{R}$: two unit-speed geodesic germs at $0$ in the same positive
direction with lengths $1$ and $2$ are distinct germs representing the same point of
`SpaceOfDirections ℝ 0`. -/
theorem real_spaceOfDirections_quotient_noninjective_witness :
    ∃ γ₁ γ₂ : UnitGeodesicGerm ℝ 0,
      γ₁ ≠ γ₂ ∧ SpaceOfDirections.mk γ₁ = SpaceOfDirections.mk γ₂ := by
  let γ₁ : UnitGeodesicGerm ℝ 0 :=
    ⟨id, 1, zero_lt_one, rfl, fun s _ t _ ↦ by rw [id_eq, id_eq, Real.dist_eq]⟩
  let γ₂ : UnitGeodesicGerm ℝ 0 :=
    ⟨id, 2, zero_lt_two, rfl, fun s _ t _ ↦ by rw [id_eq, id_eq, Real.dist_eq]⟩
  refine ⟨γ₁, γ₂, fun h ↦ by have := congrArg UnitGeodesicGerm.len h; norm_num [γ₁, γ₂] at this, ?_⟩
  rw [SpaceOfDirections.mk_eq_mk_iff]
  refine alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  have hIoc₁ : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Ioc_self
  have hIoc₂ : Ioc (0 : ℝ) 2 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT two_pos) Ioo_subset_Ioc_self
  filter_upwards [Filter.prod_mem_prod hIoc₁ hIoc₂] with ⟨s, t⟩ ⟨hs, ht⟩
  symm
  change comparisonAngle (0 : ℝ) s t = 0
  rw [comparisonAngle_eq_zero_iff hs.1.ne' ht.1.ne', Real.dist_eq, Real.dist_eq, Real.dist_eq,
    zero_sub, zero_sub, abs_neg, abs_neg, abs_of_pos hs.1, abs_of_pos ht.1]

end Witnesses

end Metric

end
