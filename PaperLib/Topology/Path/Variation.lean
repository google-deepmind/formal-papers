module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Topology.MetricSpace.Arclength.Basic
public import TauCeti.Topology.MetricSpace.GeodesicPath
public import TauCeti.Topology.Path.Variation

/-!
# Total Variation, Constant-Speed Arclength Paths, and Geodesic Optimality

This module develops lower bounds, zero-variation rigidity, real-truncation monotonicity, and
Lipschitz/isometric functoriality for the total variation `eVariationOn γ Set.univ` of bundled
paths `γ : Path x y`, constructs the canonical bundled constant-speed arclength path
`Path.constantSpeed` and normalized arclength reparametrization `Path.normalizedArclength` of a
rectifiable path in a metric space together with the canonical endpoint-fixing homotopy
`Path.constantSpeedHomotopy`, characterizes when `Path.constantSpeed` lies in
`TauCeti.geodesicPaths X` via variational optimality `eVariationOn γ Set.univ = edist x y`, and
exhibits concrete rectifiable geodesic, folded non-geodesic, and unrectifiable loop witnesses on
`ℝ`.

## Main declarations

- `Path.edist_le_eVariationOn`, `Path.edist_apply_le_eVariationOn_subpath`,
  `Path.dist_le_toReal_eVariationOn`, `Path.eVariationOn_eq_zero_iff`,
  `Path.eVariationOn_loop_eq_zero_iff`: endpoint lower bounds and zero-variation rigidity.
- `Path.eVariationOn_truncateOfLE`, `Path.eVariationOn_truncate_of_le`,
  `Path.eVariationOn_truncate_le`, `Path.eVariationOn_map'_le_of_lipschitzOnWith`,
  `Path.eVariationOn_map_isometry`, `LipschitzWith.eVariationOn_path_le`: truncation monotonicity
  and Lipschitz/isometric functoriality.
- `Path.arclengthProgress`, `Path.constantSpeed`, `Path.normalizedArclength`,
  `Path.constantSpeedHomotopy`: cumulative arclength, bundled constant-speed arclength path,
  normalized arclength reparametrization, and canonical endpoint-fixing homotopy.
- `Path.lipschitzWith_constantSpeed`, `Path.dist_constantSpeed_le`,
  `Path.eVariationOn_constantSpeed_Icc`, `Path.constantSpeed_reparam_normalizedArclength`,
  `Path.range_constantSpeed`, `Path.constantSpeed_homotopic`: constant-speed reparametrization API.
- `Path.constantSpeed_mem_geodesicPaths_iff`, `Path.constantSpeed_mem_geodesicPaths_iff_toReal`:
  variational optimality characterization of geodesic paths in `TauCeti.geodesicPaths X`.
- `Path.quadraticPath`, `Path.foldedSegmentLoop`, `Path.dampedOscillationLoop`: concrete
  rectifiable minimal, rectifiable non-minimal, and unrectifiable continuous paths on `ℝ`.

## References

* Mart Hagedoorn, Irina Kostitsyna, *The Shortest Path with Increasing Chords in a Simple
  Polygon*, arXiv:2202.12131 (2022) (source licensed under CC BY 4.0).
-/

public section

open Function Set Filter
open scoped unitInterval NNReal ENNReal Topology

namespace Path

/-! ### Lower bounds, truncation, zero-variation rigidity, and functoriality -/

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X] {x y : X}

/-- On an extended pseudometric space, the extended distance between the endpoints of a path `γ`
is bounded above by its total variation on the unit interval. -/
theorem edist_le_eVariationOn (γ : Path x y) : edist x y ≤ eVariationOn γ univ := by
  simpa only [γ.source, γ.target] using eVariationOn.edist_le γ (mem_univ (0 : I)) (mem_univ 1)

/-- On an extended pseudometric space, the extended distance between `γ s` and `γ t` is bounded
above by the total variation of the affine subpath `γ.subpath s t`. -/
theorem edist_apply_le_eVariationOn_subpath (γ : Path x y) (s t : I) :
    edist (γ s) (γ t) ≤ eVariationOn (γ.subpath s t) univ :=
  (γ.subpath s t).edist_le_eVariationOn

private lemma coe_extend_eq_comp_projIcc (γ : Path x y) :
    ⇑γ.extend = γ ∘ projIcc 0 1 zero_le_one := by
  funext u
  rcases le_total u 0 with hu0 | h0u
  · rw [γ.extend_of_le_zero hu0, Function.comp_apply, projIcc_of_le_left zero_le_one hu0]
    exact γ.source.symm
  · rcases le_total 1 u with h1u | hu1
    · rw [γ.extend_of_one_le h1u, Function.comp_apply, projIcc_of_right_le zero_le_one h1u]
      exact γ.target.symm
    · rw [γ.extend_apply ⟨h0u, hu1⟩, Function.comp_apply, projIcc_of_mem zero_le_one ⟨h0u, hu1⟩]

private lemma image_truncate_projIcc_eq {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    (fun s : I ↦ projIcc 0 1 zero_le_one (min (max (s : ℝ) t₀) t₁)) '' univ =
      projIcc 0 1 zero_le_one '' Icc t₀ t₁ := by
  apply Subset.antisymm
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨min (max (s : ℝ) t₀) t₁, ⟨le_min (le_max_right _ _) h, min_le_right _ _⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨projIcc 0 1 zero_le_one u, mem_univ _, ?_⟩
    rcases le_total u 0 with hu0 | h0u
    · have hmin : min (max (0 : ℝ) t₀) t₁ ≤ 0 := by
        rw [max_eq_left (hu.1.trans hu0)]
        exact min_le_left 0 t₁
      simp only [projIcc_of_le_left zero_le_one hu0, projIcc_of_le_left zero_le_one hmin]
    · rcases le_total 1 u with h1u | hu1
      · have hmin : 1 ≤ min (max (1 : ℝ) t₀) t₁ := le_min (le_max_left 1 t₀) (h1u.trans hu.2)
        simp only [projIcc_of_right_le zero_le_one h1u, projIcc_of_right_le zero_le_one hmin]
      · simp only [projIcc_of_mem zero_le_one ⟨h0u, hu1⟩, max_eq_left hu.1, min_eq_left hu.2]

/-- On an extended pseudometric space, the total variation of the ordered truncation
`γ.truncateOfLE h` (`t₀ ≤ t₁`) equals the variation of `γ.extend` on `Set.Icc t₀ t₁`. -/
theorem eVariationOn_truncateOfLE (γ : Path x y) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    eVariationOn (γ.truncateOfLE h) univ = eVariationOn γ.extend (Icc t₀ t₁) := by
  let ψ : I → I := fun s ↦ projIcc 0 1 zero_le_one (min (max (s : ℝ) t₀) t₁)
  have hψ : Monotone ψ := fun a b hab ↦
    monotone_projIcc zero_le_one (min_le_min_right t₁ (max_le_max_right t₀ hab))
  have hcoe : ⇑(γ.truncateOfLE h) = γ ∘ ψ := by
    funext s
    dsimp [Path.truncateOfLE, Path.truncate, ψ]
    rw [coe_extend_eq_comp_projIcc]
    rfl
  rw [hcoe, eVariationOn.comp_eq_of_monotoneOn γ ψ (hψ.monotoneOn univ),
    image_truncate_projIcc_eq h, coe_extend_eq_comp_projIcc,
    eVariationOn.comp_eq_of_monotoneOn γ (projIcc 0 1 zero_le_one)
      ((monotone_projIcc zero_le_one).monotoneOn (Icc t₀ t₁))]

/-- On an extended pseudometric space, for `t₀ ≤ t₁` in `ℝ`, the total variation of
`γ.truncate t₀ t₁` equals the variation of `γ.extend` on `Set.Icc t₀ t₁`. -/
theorem eVariationOn_truncate_of_le (γ : Path x y) {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) :
    eVariationOn (γ.truncate t₀ t₁) univ = eVariationOn γ.extend (Icc t₀ t₁) :=
  γ.eVariationOn_truncateOfLE h

/-- On an extended pseudometric space, clamping a path via `γ.truncate t₀ t₁` never increases
total variation. -/
theorem eVariationOn_truncate_le (γ : Path x y) (t₀ t₁ : ℝ) :
    eVariationOn (γ.truncate t₀ t₁) univ ≤ eVariationOn γ univ := by
  rcases le_or_gt t₀ t₁ with h | h
  · rw [γ.eVariationOn_truncate_of_le h, coe_extend_eq_comp_projIcc,
      eVariationOn.comp_eq_of_monotoneOn γ (projIcc 0 1 zero_le_one)
        ((monotone_projIcc zero_le_one).monotoneOn (Icc t₀ t₁))]
    exact eVariationOn.mono γ (subset_univ _)
  · have hconst : (γ.truncate t₀ t₁ '' univ).Subsingleton := by
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
      dsimp [Path.truncate]
      rw [min_eq_right (h.le.trans (le_max_right _ _)),
        min_eq_right (h.le.trans (le_max_right _ _))]
    rw [eVariationOn.constant_on hconst]
    exact zero_le

/-- Truncating a rectifiable path preserves bounded variation. -/
theorem boundedVariationOn_truncate {γ : Path x y} (hγ : BoundedVariationOn γ univ)
    (t₀ t₁ : ℝ) : BoundedVariationOn (γ.truncate t₀ t₁) univ :=
  ne_top_of_le_ne_top hγ (γ.eVariationOn_truncate_le t₀ t₁)

end PseudoEMetric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {x y : X}

/-- On a pseudometric space, if `γ : Path x y` is rectifiable, the distance between `x` and `y`
is bounded above by the finite real length `(eVariationOn γ Set.univ).toReal`. -/
theorem dist_le_toReal_eVariationOn {γ : Path x y} (hγ : BoundedVariationOn γ univ) :
    dist x y ≤ (eVariationOn γ univ).toReal := by
  simpa only [γ.source, γ.target] using hγ.dist_le (mem_univ (0 : I)) (mem_univ 1)

end PseudoMetric

section EMetric

variable {X : Type*} [EMetricSpace X] {x y : X}

/-- On an extended metric space, a path `γ : Path x y` has zero total variation on `Set.univ` if
and only if it is identically equal to its starting point `x`. -/
theorem eVariationOn_eq_zero_iff (γ : Path x y) :
    eVariationOn γ univ = 0 ↔ ∀ t : I, γ t = x := by
  constructor
  · intro h t
    have hed : edist (γ t) (γ 0) ≤ 0 := h ▸ eVariationOn.edist_le γ (mem_univ t) (mem_univ 0)
    rw [γ.source] at hed
    exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp hed)
  · intro h
    rw [eVariationOn.eq_zero_iff]
    intro s _ t _
    rw [h s, h t, edist_self]

/-- On an extended metric space, any path of zero total variation has equal endpoints. -/
theorem source_eq_target_of_eVariationOn_eq_zero {γ : Path x y}
    (h : eVariationOn γ univ = 0) : x = y :=
  ((γ.eVariationOn_eq_zero_iff.mp h) 1).symm.trans γ.target

/-- On an extended metric space, a closed loop `γ : Path x x` has zero total variation if and
only if it is the constant path `Path.refl x`. -/
@[simp]
theorem eVariationOn_loop_eq_zero_iff (γ : Path x x) :
    eVariationOn γ univ = 0 ↔ γ = Path.refl x := by
  rw [γ.eVariationOn_eq_zero_iff, Path.ext_iff, funext_iff]
  simp only [Path.refl_apply]

end EMetric

section Functoriality

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {x y : X}

/-- Mapping a path `γ` by a map `f` that is `K`-Lipschitz on `Set.range γ` scales total variation
by at most `K`. -/
theorem eVariationOn_map'_le_of_lipschitzOnWith (γ : Path x y) {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (range γ)) :
    eVariationOn (γ.map' hf.continuousOn) univ ≤ K * eVariationOn γ univ :=
  hf.comp_eVariationOn_le fun t _ ↦ mem_range_self t

/-- Mapping a rectifiable path `γ` by a map `f` that is `K`-Lipschitz on `Set.range γ` preserves
rectifiability. -/
theorem boundedVariationOn_map'_of_lipschitzOnWith {γ : Path x y} {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (range γ)) (hγ : BoundedVariationOn γ univ) :
    BoundedVariationOn (γ.map' hf.continuousOn) univ :=
  hf.comp_boundedVariationOn (fun t _ ↦ mem_range_self t) hγ

/-- Mapping a path `γ` by a globally `K`-Lipschitz map `f` scales total variation by at most
`K`. -/
theorem eVariationOn_map_le_of_lipschitzWith (γ : Path x y) {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    eVariationOn (γ.map hf.continuous) univ ≤ K * eVariationOn γ univ :=
  γ.eVariationOn_map'_le_of_lipschitzOnWith hf.lipschitzOnWith

/-- Mapping a rectifiable path `γ` by a globally `K`-Lipschitz map `f` preserves
rectifiability. -/
theorem boundedVariationOn_map_of_lipschitzWith {γ : Path x y} {f : X → Y} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hγ : BoundedVariationOn γ univ) :
    BoundedVariationOn (γ.map hf.continuous) univ :=
  γ.boundedVariationOn_map'_of_lipschitzOnWith hf.lipschitzOnWith hγ

/-- Mapping a path along an isometry preserves its total variation. -/
@[simp↓]
theorem eVariationOn_map_isometry (γ : Path x y) {f : X → Y} (hf : Isometry f) :
    eVariationOn (γ.map hf.continuous) univ = eVariationOn γ univ := by
  rw [map_coe]
  exact eVariationOn.comp_eq_of_edist_eq fun _ _ _ _ ↦ hf.edist_eq _ _

/-- Mapping a path along an isometry preserves rectifiability cleanly as an equivalence. -/
@[simp↓]
theorem boundedVariationOn_map_isometry_iff (γ : Path x y) {f : X → Y} (hf : Isometry f) :
    BoundedVariationOn (γ.map hf.continuous) univ ↔ BoundedVariationOn γ univ := by
  simp only [BoundedVariationOn, γ.eVariationOn_map_isometry hf]

end Functoriality

end Path

section LipschitzPath

variable {X : Type*} [PseudoEMetricSpace X] {x y : X}

/-- A `K`-Lipschitz bundled path `γ : Path x y` on the unit interval has total variation at most
`K`. -/
theorem LipschitzWith.eVariationOn_path_le {γ : Path x y} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) : eVariationOn γ univ ≤ K :=
  hγ.lipschitzOnWith.eVariationOn_unitInterval_le

/-- Every `K`-Lipschitz bundled path `γ : Path x y` is rectifiable. -/
theorem LipschitzWith.boundedVariationOn_path {γ : Path x y} {K : ℝ≥0}
    (hγ : LipschitzWith K γ) : BoundedVariationOn γ univ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top hγ.eVariationOn_path_le

end LipschitzPath

namespace Path

/-! ### Constant-speed arclength reparametrization, homotopy, and geodesic optimality -/

section ConstantSpeed

variable {X : Type*} [MetricSpace X] {x y : X}

/-- The real extension of a path has bounded variation on `[0, 1]` if and only if the path has
bounded variation on `Set.univ`. -/
@[simp]
theorem boundedVariationOn_extend_Icc (γ : Path x y) :
    BoundedVariationOn γ.extend (Icc 0 1) ↔ BoundedVariationOn γ univ := by
  simp only [BoundedVariationOn, γ.eVariationOn_extend]

/-- Cumulative arclength progress `t ↦ variationOnFromTo γ.extend (Set.Icc 0 1) 0 t` of a path
`γ : Path x y` along `t ∈ I`. -/
noncomputable def arclengthProgress (γ : Path x y) (t : I) : ℝ :=
  variationOnFromTo γ.extend (Icc 0 1) 0 t

/-- Explicit unfolding of `Path.arclengthProgress`. -/
theorem arclengthProgress_def (γ : Path x y) :
    γ.arclengthProgress = fun t : I ↦ variationOnFromTo γ.extend (Icc 0 1) 0 t := by
  rfl

/-- Evaluation of `Path.arclengthProgress` at `t : I`. -/
@[grind =]
theorem arclengthProgress_apply (γ : Path x y) (t : I) :
    γ.arclengthProgress t = variationOnFromTo γ.extend (Icc 0 1) 0 t := by
  rfl

/-- At every parameter `t : I`, `γ.arclengthProgress t` equals the real variation
`(eVariationOn γ.extend (Set.Icc 0 t)).toReal` of `γ.extend` on `[0, t]`. -/
theorem arclengthProgress_eq_toReal_eVariationOn_Icc (γ : Path x y) (t : I) :
    γ.arclengthProgress t = (eVariationOn γ.extend (Icc 0 t)).toReal := by
  rw [arclengthProgress_apply, variationOnFromTo.eq_of_le γ.extend (Icc 0 1) t.property.1,
    inter_eq_right.mpr (Icc_subset_Icc_right t.property.2)]

/-- At `t = 0`, cumulative arclength progress vanishes. -/
@[simp, grind =]
theorem arclengthProgress_zero (γ : Path x y) : γ.arclengthProgress 0 = 0 := by
  simp only [arclengthProgress_apply, Icc.coe_zero, variationOnFromTo.self]

/-- Cumulative arclength progress is nonnegative at every parameter `t : I`. -/
theorem arclengthProgress_nonneg (γ : Path x y) (t : I) : 0 ≤ γ.arclengthProgress t :=
  variationOnFromTo.nonneg_of_le γ.extend (Icc 0 1) t.property.1

/-- At `t = 1`, cumulative arclength progress equals `(eVariationOn γ Set.univ).toReal`. -/
theorem arclengthProgress_one (γ : Path x y) :
    γ.arclengthProgress 1 = (eVariationOn γ univ).toReal := by
  rw [arclengthProgress_apply, Icc.coe_one,
    variationOnFromTo.eq_of_le γ.extend (Icc 0 1) zero_le_one, inter_self, γ.eVariationOn_extend]

/-- For a rectifiable path `γ`, `ENNReal.ofReal (γ.arclengthProgress 1)` recovers the exact
extended total variation `eVariationOn γ Set.univ`. -/
theorem ofReal_arclengthProgress_one {γ : Path x y} (hγ : BoundedVariationOn γ univ) :
    ENNReal.ofReal (γ.arclengthProgress 1) = eVariationOn γ univ := by
  rw [γ.arclengthProgress_one, ENNReal.ofReal_toReal hγ]

/-- For a rectifiable path `γ`, `γ.arclengthProgress` is monotone on `I`. -/
theorem monotone_arclengthProgress {γ : Path x y} (hγ : BoundedVariationOn γ univ) :
    Monotone γ.arclengthProgress := by
  have hγe : BoundedVariationOn γ.extend (Icc 0 1) := γ.boundedVariationOn_extend_Icc.mpr hγ
  exact fun a b hab ↦ variationOnFromTo.monotoneOn hγe.locallyBoundedVariationOn
    (left_mem_Icc.mpr zero_le_one) a.property b.property hab

/-- For a rectifiable path `γ`, `γ.arclengthProgress` is bounded above by
`(eVariationOn γ Set.univ).toReal`. -/
theorem arclengthProgress_le_toReal_eVariationOn {γ : Path x y}
    (hγ : BoundedVariationOn γ univ) (t : I) :
    γ.arclengthProgress t ≤ (eVariationOn γ univ).toReal :=
  (γ.monotone_arclengthProgress hγ t.property.2).trans_eq γ.arclengthProgress_one

/-- For a rectifiable path `γ`, `γ.arclengthProgress` is continuous on `I`. -/
theorem continuous_arclengthProgress {γ : Path x y} (hγ : BoundedVariationOn γ univ) :
    Continuous γ.arclengthProgress := by
  have hγe : BoundedVariationOn γ.extend (Icc 0 1) := γ.boundedVariationOn_extend_Icc.mpr hγ
  have hcont : ContinuousOn (variationOnFromTo γ.extend (Icc 0 1) 0) (Icc 0 1) := fun t ht ↦
    (hγe.continuousWithinAt_variationOnFromTo_iff (left_mem_Icc.mpr zero_le_one) ht).mpr
      (γ.continuous_extend.continuousOn t ht)
  exact hcont.comp_continuous continuous_subtypeVal fun t ↦ t.property

private lemma lipschitzOnWith_naturalParameterization_extend {γ : Path x y}
    (hγ : BoundedVariationOn γ univ) :
    LipschitzOnWith 1 (naturalParameterization γ.extend (Icc 0 1) 0)
      (Icc 0 (eVariationOn γ univ).toReal) := by
  have hγe : BoundedVariationOn γ.extend (Icc 0 1) := γ.boundedVariationOn_extend_Icc.mpr hγ
  have hunit := hγe.hasUnitSpeedOn_naturalParameterization γ.continuous_extend.continuousOn
    zero_le_one
  rw [γ.eVariationOn_extend] at hunit
  intro a ha b hb
  wlog hab : a ≤ b generalizing a b
  · rw [edist_comm, edist_comm a b]
    exact this hb ha (le_of_not_ge hab)
  calc
    edist (naturalParameterization γ.extend (Icc 0 1) 0 a)
        (naturalParameterization γ.extend (Icc 0 1) 0 b)
      ≤ eVariationOn (naturalParameterization γ.extend (Icc 0 1) 0)
          (Icc 0 (eVariationOn γ univ).toReal ∩ Icc a b) :=
      eVariationOn.edist_le _ ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩
    _ = ENNReal.ofReal ((1 : ℝ≥0) * (b - a)) := hunit ha hb
    _ = (1 : ℝ≥0) * edist a b := by
      rw [NNReal.coe_one, one_mul, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]

private lemma lipschitzWith_constantSpeed_aux {γ : Path x y} (hγ : BoundedVariationOn γ univ) :
    LipschitzWith (Real.toNNReal (eVariationOn γ univ).toReal)
      (fun u : I ↦ naturalParameterization γ.extend (Icc 0 1) 0
        ((eVariationOn γ univ).toReal * u)) := by
  let L := (eVariationOn γ univ).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hη := lipschitzOnWith_naturalParameterization_extend hγ
  refine LipschitzWith.of_dist_le' fun u v ↦ ?_
  have hu : L * (u : ℝ) ∈ Icc 0 L :=
    ⟨mul_nonneg hL u.property.1, mul_le_of_le_one_right hL u.property.2⟩
  have hv : L * (v : ℝ) ∈ Icc 0 L :=
    ⟨mul_nonneg hL v.property.1, mul_le_of_le_one_right hL v.property.2⟩
  calc
    dist (naturalParameterization γ.extend (Icc 0 1) 0 (L * u))
        (naturalParameterization γ.extend (Icc 0 1) 0 (L * v))
      ≤ (1 : ℝ≥0) * dist (L * (u : ℝ)) (L * (v : ℝ)) := hη.dist_le_mul _ hu _ hv
    _ = L * dist u v := by
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub,
        abs_mul, abs_of_nonneg hL]

/-- The canonical bundled constant-speed arclength path `γ.constantSpeed hγ : Path x y` of a
rectifiable path `γ` in a metric space, sending `u ∈ I` to
`naturalParameterization γ.extend (Set.Icc 0 1) 0 ((eVariationOn γ Set.univ).toReal * u)`. -/
noncomputable def constantSpeed (γ : Path x y) (hγ : BoundedVariationOn γ univ) : Path x y where
  toFun u := naturalParameterization γ.extend (Icc 0 1) 0 ((eVariationOn γ univ).toReal * u)
  continuous_toFun := (lipschitzWith_constantSpeed_aux hγ).continuous
  source' := by
    have hγe : BoundedVariationOn γ.extend (Icc 0 1) := γ.boundedVariationOn_extend_Icc.mpr hγ
    simp only [Icc.coe_zero, mul_zero]
    exact (hγe.locallyBoundedVariationOn.naturalParameterization_zero
      (left_mem_Icc.mpr zero_le_one)).trans γ.extend_zero
  target' := by
    have hγe : BoundedVariationOn γ.extend (Icc 0 1) := γ.boundedVariationOn_extend_Icc.mpr hγ
    simp only [Icc.coe_one, mul_one, ← γ.eVariationOn_extend]
    exact (hγe.naturalParameterization_toReal_eVariationOn zero_le_one).trans γ.extend_one

/-- Explicit unfolding of `Path.constantSpeed`. -/
theorem constantSpeed_def (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    ⇑(γ.constantSpeed hγ) = fun u : I ↦
      naturalParameterization γ.extend (Icc 0 1) 0 ((eVariationOn γ univ).toReal * u) := by
  rfl

/-- Evaluation of `Path.constantSpeed` at `u : I`. -/
@[grind =]
theorem constantSpeed_apply (γ : Path x y) (hγ : BoundedVariationOn γ univ) (u : I) :
    γ.constantSpeed hγ u =
      naturalParameterization γ.extend (Icc 0 1) 0 ((eVariationOn γ univ).toReal * u) := by
  rfl

/-- `γ.constantSpeed hγ` is Lipschitz on `I` with Lipschitz constant
`Real.toNNReal (eVariationOn γ Set.univ).toReal`. -/
theorem lipschitzWith_constantSpeed (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    LipschitzWith (Real.toNNReal (eVariationOn γ univ).toReal) (γ.constantSpeed hγ) :=
  lipschitzWith_constantSpeed_aux hγ

/-- Explicit Lipschitz distance bound for `γ.constantSpeed hγ`: for all `u, v : I`, the distance
between `γ.constantSpeed hγ u` and `γ.constantSpeed hγ v` is at most
`(eVariationOn γ Set.univ).toReal * |(u : ℝ) - v|`. -/
theorem dist_constantSpeed_le (γ : Path x y) (hγ : BoundedVariationOn γ univ) (u v : I) :
    dist (γ.constantSpeed hγ u) (γ.constantSpeed hγ v) ≤
      (eVariationOn γ univ).toReal * |(u : ℝ) - v| := by
  simpa only [Real.coe_toNNReal _ ENNReal.toReal_nonneg, Subtype.dist_eq, Real.dist_eq] using
    (γ.lipschitzWith_constantSpeed hγ).dist_le_mul u v

/-- On every ordered subinterval `Set.Icc u v` (`u ≤ v`) of `I`, the variation of
`γ.constantSpeed hγ` equals `ENNReal.ofReal (((v : ℝ) - u) * (eVariationOn γ Set.univ).toReal)`. -/
theorem eVariationOn_constantSpeed_Icc (γ : Path x y) (hγ : BoundedVariationOn γ univ)
    {u v : I} (huv : u ≤ v) :
    eVariationOn (γ.constantSpeed hγ) (Icc u v) =
      ENNReal.ofReal (((v : ℝ) - u) * (eVariationOn γ univ).toReal) := by
  let L := (eVariationOn γ univ).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let φ : I → ℝ := fun s ↦ L * s
  have hφ_mono : Monotone φ := fun a b hab ↦ mul_le_mul_of_nonneg_left hab hL
  have hcoe : ⇑(γ.constantSpeed hγ) = naturalParameterization γ.extend (Icc 0 1) 0 ∘ φ :=
    funext (γ.constantSpeed_apply hγ)
  have himg_coe : (Subtype.val : I → ℝ) '' Icc u v = Icc (u : ℝ) v := by
    refine Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hs.1, hs.2⟩) fun r hr ↦
      ⟨⟨r, ⟨u.property.1.trans hr.1, hr.2.trans v.property.2⟩⟩, ⟨hr.1, hr.2⟩, rfl⟩
  have himg : φ '' Icc u v = Icc (L * u) (L * v) := by
    have hcomp : φ = (fun r : ℝ ↦ L * r) ∘ Subtype.val := rfl
    rw [hcomp, image_comp, himg_coe]
    exact (continuous_const.mul continuous_id).continuousOn.image_Icc_of_monotoneOn huv
      fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hL
  have hγe : BoundedVariationOn γ.extend (Icc 0 1) := γ.boundedVariationOn_extend_Icc.mpr hγ
  have hunit := hγe.hasUnitSpeedOn_naturalParameterization γ.continuous_extend.continuousOn
    zero_le_one
  rw [γ.eVariationOn_extend] at hunit
  have huL : L * (u : ℝ) ∈ Icc 0 L :=
    ⟨mul_nonneg hL u.property.1, mul_le_of_le_one_right hL u.property.2⟩
  have hvL : L * (v : ℝ) ∈ Icc 0 L :=
    ⟨mul_nonneg hL v.property.1, mul_le_of_le_one_right hL v.property.2⟩
  have hinter : Icc 0 L ∩ Icc (L * u) (L * v) = Icc (L * u) (L * v) :=
    inter_eq_right.mpr (Icc_subset_Icc huL.1 hvL.2)
  rw [hcoe, eVariationOn.comp_eq_of_monotoneOn _ φ (hφ_mono.monotoneOn (Icc u v)), himg,
    ← hinter, hunit huL hvL, NNReal.coe_one, one_mul]
  exact congrArg ENNReal.ofReal (by ring)

/-- `γ.constantSpeed hγ` has the exact same total variation on `I` as `γ`. -/
@[simp]
theorem eVariationOn_constantSpeed (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    eVariationOn (γ.constantSpeed hγ) univ = eVariationOn γ univ := by
  conv_lhs => rw [unitInterval.univ_eq_Icc, γ.eVariationOn_constantSpeed_Icc hγ zero_le_one]
  simp only [Icc.coe_one, Icc.coe_zero, sub_zero, one_mul, ENNReal.ofReal_toReal hγ]

/-- `γ.constantSpeed hγ` is rectifiable on `I`. -/
theorem boundedVariationOn_constantSpeed (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    BoundedVariationOn (γ.constantSpeed hγ) univ := by
  simpa only [BoundedVariationOn, γ.eVariationOn_constantSpeed hγ] using hγ

/-- The normalized arclength map `I → I` of a rectifiable path `γ`, equal to
`t ↦ γ.arclengthProgress t / (eVariationOn γ Set.univ).toReal` when total length is strictly
positive and to the identity `t ↦ t` when total length is zero. -/
noncomputable def normalizedArclength (γ : Path x y) (hγ : BoundedVariationOn γ univ)
    (t : I) : I :=
  if hL : 0 < (eVariationOn γ univ).toReal then
    ⟨γ.arclengthProgress t / (eVariationOn γ univ).toReal,
      ⟨div_nonneg (γ.arclengthProgress_nonneg t) hL.le,
        (div_le_one hL).mpr (γ.arclengthProgress_le_toReal_eVariationOn hγ t)⟩⟩
  else
    t

/-- Explicit unfolding of `Path.normalizedArclength`. -/
theorem normalizedArclength_def (γ : Path x y) (hγ : BoundedVariationOn γ univ) (t : I) :
    γ.normalizedArclength hγ t =
      if hL : 0 < (eVariationOn γ univ).toReal then
        ⟨γ.arclengthProgress t / (eVariationOn γ univ).toReal,
          ⟨div_nonneg (γ.arclengthProgress_nonneg t) hL.le,
            (div_le_one hL).mpr (γ.arclengthProgress_le_toReal_eVariationOn hγ t)⟩⟩
      else
        t := by
  rfl

/-- When `0 < (eVariationOn γ Set.univ).toReal`, `γ.normalizedArclength hγ t` has real value
`γ.arclengthProgress t / (eVariationOn γ Set.univ).toReal`. -/
theorem normalizedArclength_of_pos (γ : Path x y) (hγ : BoundedVariationOn γ univ)
    (hL : 0 < (eVariationOn γ univ).toReal) (t : I) :
    (γ.normalizedArclength hγ t : ℝ) = γ.arclengthProgress t / (eVariationOn γ univ).toReal := by
  simp only [normalizedArclength_def, hL, ↓reduceDIte]

/-- When `(eVariationOn γ Set.univ).toReal = 0`, `γ.normalizedArclength hγ` is the identity on
`I`. -/
theorem normalizedArclength_of_eq_zero (γ : Path x y) (hγ : BoundedVariationOn γ univ)
    (hL : (eVariationOn γ univ).toReal = 0) :
    γ.normalizedArclength hγ = id := by
  funext t
  simp only [normalizedArclength_def, hL, lt_irrefl, ↓reduceDIte, id_eq]

/-- `γ.normalizedArclength hγ` is continuous on `I`. -/
theorem continuous_normalizedArclength (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    Continuous (γ.normalizedArclength hγ) := by
  by_cases hL : 0 < (eVariationOn γ univ).toReal
  · have heq : γ.normalizedArclength hγ = fun t : I ↦
        ⟨γ.arclengthProgress t / (eVariationOn γ univ).toReal,
          ⟨div_nonneg (γ.arclengthProgress_nonneg t) hL.le,
            (div_le_one hL).mpr (γ.arclengthProgress_le_toReal_eVariationOn hγ t)⟩⟩ := by
      funext t
      simp only [normalizedArclength_def, hL, ↓reduceDIte]
    rw [heq]
    exact Continuous.subtype_mk ((γ.continuous_arclengthProgress hγ).div_const _) _
  · rw [γ.normalizedArclength_of_eq_zero hγ (le_antisymm (not_lt.mp hL) ENNReal.toReal_nonneg)]
    exact continuous_id

/-- `γ.normalizedArclength hγ` is monotone on `I`. -/
theorem monotone_normalizedArclength (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    Monotone (γ.normalizedArclength hγ) := by
  by_cases hL : 0 < (eVariationOn γ univ).toReal
  · intro a b hab
    rw [← Subtype.coe_le_coe, γ.normalizedArclength_of_pos hγ hL,
      γ.normalizedArclength_of_pos hγ hL]
    exact div_le_div_of_nonneg_right (γ.monotone_arclengthProgress hγ hab) hL.le
  · rw [γ.normalizedArclength_of_eq_zero hγ (le_antisymm (not_lt.mp hL) ENNReal.toReal_nonneg)]
    exact monotone_id

/-- At `t = 0`, `γ.normalizedArclength hγ` evaluates to `0`. -/
@[simp]
theorem normalizedArclength_zero (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    γ.normalizedArclength hγ 0 = 0 := by
  by_cases hL : 0 < (eVariationOn γ univ).toReal
  · apply Subtype.ext
    rw [γ.normalizedArclength_of_pos hγ hL, γ.arclengthProgress_zero, zero_div, Icc.coe_zero]
  · simp only [γ.normalizedArclength_of_eq_zero hγ
      (le_antisymm (not_lt.mp hL) ENNReal.toReal_nonneg), id_eq]

/-- At `t = 1`, `γ.normalizedArclength hγ` evaluates to `1`. -/
@[simp]
theorem normalizedArclength_one (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    γ.normalizedArclength hγ 1 = 1 := by
  by_cases hL : 0 < (eVariationOn γ univ).toReal
  · apply Subtype.ext
    rw [γ.normalizedArclength_of_pos hγ hL, γ.arclengthProgress_one, div_self hL.ne', Icc.coe_one]
  · simp only [γ.normalizedArclength_of_eq_zero hγ
      (le_antisymm (not_lt.mp hL) ENNReal.toReal_nonneg), id_eq]

/-- Every rectifiable path `γ` in a metric space is recovered identically by reparametrizing its
constant-speed arclength path `γ.constantSpeed hγ` along `γ.normalizedArclength hγ`. -/
theorem constantSpeed_reparam_normalizedArclength (γ : Path x y)
    (hγ : BoundedVariationOn γ univ) :
    (γ.constantSpeed hγ).reparam (γ.normalizedArclength hγ)
      (γ.continuous_normalizedArclength hγ)
      (γ.normalizedArclength_zero hγ)
      (γ.normalizedArclength_one hγ) = γ := by
  have hγe : BoundedVariationOn γ.extend (Icc 0 1) := γ.boundedVariationOn_extend_Icc.mpr hγ
  ext t
  rw [coe_reparam, Function.comp_apply, constantSpeed_apply]
  by_cases hL : 0 < (eVariationOn γ univ).toReal
  · rw [γ.normalizedArclength_of_pos hγ hL, mul_div_cancel₀ _ hL.ne', arclengthProgress_apply,
      hγe.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
        (left_mem_Icc.mpr zero_le_one) t.property,
      γ.extend_extends' t]
  · have h0 : (eVariationOn γ univ).toReal = 0 :=
      le_antisymm (not_lt.mp hL) ENNReal.toReal_nonneg
    have hvar0 : eVariationOn γ univ = 0 := by
      rw [← ENNReal.ofReal_toReal hγ, h0, ENNReal.ofReal_zero]
    rw [h0, zero_mul,
      hγe.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.mpr zero_le_one),
      γ.extend_zero, (γ.eVariationOn_eq_zero_iff.mp hvar0) t]

/-- Evaluating `γ.constantSpeed hγ` at `γ.normalizedArclength hγ t` recovers `γ t`. -/
@[simp]
theorem constantSpeed_normalizedArclength (γ : Path x y) (hγ : BoundedVariationOn γ univ)
    (t : I) : γ.constantSpeed hγ (γ.normalizedArclength hγ t) = γ t :=
  DFunLike.congr_fun (γ.constantSpeed_reparam_normalizedArclength hγ) t

/-- `γ.constantSpeed hγ` has the exact same trace (range) as `γ`. -/
@[simp]
theorem range_constantSpeed (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    range (γ.constantSpeed hγ) = range γ := by
  conv_rhs => rw [← γ.constantSpeed_reparam_normalizedArclength hγ]
  exact ((γ.constantSpeed hγ).range_reparam (γ.continuous_normalizedArclength hγ)
    (γ.normalizedArclength_zero hγ) (γ.normalizedArclength_one hγ)).symm

/-- Canonical endpoint-fixing path homotopy from `γ.constantSpeed hγ` to `γ` induced by linear
interpolation between the identity parameter and `γ.normalizedArclength hγ`. -/
noncomputable def constantSpeedHomotopy (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    (γ.constantSpeed hγ).Homotopy γ :=
  (Path.Homotopy.reparam (γ.constantSpeed hγ) (γ.normalizedArclength hγ)
    (γ.continuous_normalizedArclength hγ)
    (γ.normalizedArclength_zero hγ)
    (γ.normalizedArclength_one hγ)).cast rfl
    (γ.constantSpeed_reparam_normalizedArclength hγ)

/-- Explicit unfolding of `Path.constantSpeedHomotopy`. -/
theorem constantSpeedHomotopy_def (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    γ.constantSpeedHomotopy hγ =
      (Path.Homotopy.reparam (γ.constantSpeed hγ) (γ.normalizedArclength hγ)
        (γ.continuous_normalizedArclength hγ)
        (γ.normalizedArclength_zero hγ)
        (γ.normalizedArclength_one hγ)).cast rfl
        (γ.constantSpeed_reparam_normalizedArclength hγ) := by
  rfl

/-- Every rectifiable path `γ` in a metric space is path-homotopic relative to `{0, 1}` to its
constant-speed arclength path `γ.constantSpeed hγ`. -/
theorem constantSpeed_homotopic (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    (γ.constantSpeed hγ).Homotopic γ :=
  ⟨γ.constantSpeedHomotopy hγ⟩

/-- For a rectifiable path `γ : Path x y` in a metric space, its constant-speed path lies in
`TauCeti.geodesicPaths X` if and only if its finite real length `(eVariationOn γ Set.univ).toReal`
equals `dist x y`. -/
theorem constantSpeed_mem_geodesicPaths_iff_toReal (γ : Path x y)
    (hγ : BoundedVariationOn γ univ) :
    (γ.constantSpeed hγ).toContinuousMap ∈ TauCeti.geodesicPaths X ↔
      (eVariationOn γ univ).toReal = dist x y := by
  let c := γ.constantSpeed hγ
  rw [TauCeti.mem_geodesicPaths_iff]
  change (∀ s t : I, dist (c s) (c t) = |(s : ℝ) - t| * dist (c 0) (c 1)) ↔
    (eVariationOn γ univ).toReal = dist x y
  rw [c.source, c.target]
  constructor
  · intro hc
    have hlip : LipschitzWith (Real.toNNReal (dist x y)) c :=
      LipschitzWith.of_dist_le' fun u v ↦ by
        rw [hc u v, mul_comm, Subtype.dist_eq, Real.dist_eq]
    have hle : eVariationOn γ univ ≤ ENNReal.ofReal (dist x y) := by
      calc
        eVariationOn γ univ = eVariationOn c univ := (γ.eVariationOn_constantSpeed hγ).symm
        _ ≤ Real.toNNReal (dist x y) := hlip.eVariationOn_path_le
        _ = ENNReal.ofReal (dist x y) := rfl
    have hge : ENNReal.ofReal (dist x y) ≤ eVariationOn γ univ := by
      rw [← edist_dist]
      exact γ.edist_le_eVariationOn
    rw [le_antisymm hle hge, ENNReal.toReal_ofReal dist_nonneg]
  · intro hL u v
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, abs_sub_comm]
      exact this v u (le_of_not_ge huv)
    have hbound : ∀ a b : I, a ≤ b → dist (c a) (c b) ≤ ((b : ℝ) - a) * dist x y := by
      intro a b hab
      calc
        dist (c a) (c b) ≤ (eVariationOn γ univ).toReal * |(a : ℝ) - b| :=
          γ.dist_constantSpeed_le hγ a b
        _ = ((b : ℝ) - a) * dist x y := by
          rw [hL, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab)),
            mul_comm]
    have h0u : dist (c 0) (c u) ≤ (u : ℝ) * dist x y := by
      simpa only [Icc.coe_zero, sub_zero] using hbound 0 u u.property.1
    have huv' : dist (c u) (c v) ≤ ((v : ℝ) - u) * dist x y := hbound u v huv
    have hv1 : dist (c v) (c 1) ≤ (1 - (v : ℝ)) * dist x y := hbound v 1 v.property.2
    have htri : dist x y ≤ dist (c 0) (c u) + dist (c u) (c v) + dist (c v) (c 1) := by
      rw [c.source, c.target]
      exact dist_triangle4 x (c u) (c v) y
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr huv))]
    linarith

/-- For a rectifiable path `γ : Path x y` in a metric space, its constant-speed path lies in
`TauCeti.geodesicPaths X` if and only if `eVariationOn γ Set.univ = edist x y`. -/
theorem constantSpeed_mem_geodesicPaths_iff (γ : Path x y) (hγ : BoundedVariationOn γ univ) :
    (γ.constantSpeed hγ).toContinuousMap ∈ TauCeti.geodesicPaths X ↔
      eVariationOn γ univ = edist x y := by
  rw [γ.constantSpeed_mem_geodesicPaths_iff_toReal hγ, edist_dist,
    ← ENNReal.toReal_eq_toReal_iff' hγ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal dist_nonneg]

end ConstantSpeed

/-! ### Concrete rectifiable geodesic, folded non-geodesic, and unrectifiable witnesses on `ℝ` -/

section Witnesses

/-- The quadratic path `t ↦ (t : ℝ) ^ 2` from `0` to `1` in `ℝ`: a non-constant-speed rectifiable
path of minimal variation `1 = edist 0 1`. -/
def quadraticPath : Path (0 : ℝ) 1 where
  toFun t := (t : ℝ) ^ 2
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- Explicit unfolding of `Path.quadraticPath`. -/
theorem quadraticPath_def : ⇑quadraticPath = fun t : I ↦ (t : ℝ) ^ 2 := by
  rfl

/-- Evaluation of `Path.quadraticPath` at `t : I`. -/
@[simp, grind =]
theorem quadraticPath_apply (t : I) : quadraticPath t = (t : ℝ) ^ 2 := by
  rfl

/-- `Path.quadraticPath` has total variation `1` on `I`. -/
@[simp]
theorem eVariationOn_quadraticPath : eVariationOn quadraticPath univ = 1 := by
  have hmono : MonotoneOn quadraticPath univ := fun a _ b _ hab ↦ by
    simp only [quadraticPath_apply]
    exact pow_le_pow_left₀ a.property.1 hab 2
  have huniv : (univ : Set I) = univ ∩ Icc 0 1 := by rw [univ_inter, unitInterval.univ_eq_Icc]
  rw [huniv, hmono.eVariationOn_eq (mem_univ 0) (mem_univ 1)]
  norm_num

/-- `Path.quadraticPath` is rectifiable on `I`. -/
theorem boundedVariationOn_quadraticPath : BoundedVariationOn quadraticPath univ := by
  simp [BoundedVariationOn]

/-- `Path.quadraticPath` attains the minimal extended endpoint distance `edist (0 : ℝ) 1`. -/
theorem eVariationOn_quadraticPath_eq_edist :
    eVariationOn quadraticPath univ = edist (0 : ℝ) 1 := by
  simp [edist_dist]

/-- The constant-speed reparametrization of `Path.quadraticPath` is a geodesic path in `ℝ`. -/
theorem constantSpeed_quadraticPath_mem_geodesicPaths :
    (quadraticPath.constantSpeed boundedVariationOn_quadraticPath).toContinuousMap ∈
      TauCeti.geodesicPaths ℝ :=
  (quadraticPath.constantSpeed_mem_geodesicPaths_iff boundedVariationOn_quadraticPath).mpr
    eVariationOn_quadraticPath_eq_edist

/-- The constant-speed arclength path of `Path.quadraticPath` equals the affine geodesic
`Path.segment (0 : ℝ) 1`. -/
theorem constantSpeed_quadraticPath :
    quadraticPath.constantSpeed boundedVariationOn_quadraticPath = Path.segment (0 : ℝ) 1 := by
  let c := quadraticPath.constantSpeed boundedVariationOn_quadraticPath
  have hc : ∀ s t : I, dist (c s) (c t) = |(s : ℝ) - t| * dist (c 0) (c 1) :=
    TauCeti.mem_geodesicPaths_iff.mp constantSpeed_quadraticPath_mem_geodesicPaths
  ext u
  change c u = Path.segment (0 : ℝ) 1 u
  simp only [Path.segment_apply, AffineMap.lineMap_apply_ring, mul_zero, zero_add, mul_one]
  have h0 : |c u| = (u : ℝ) := by
    have h := hc u 0
    rw [c.source, c.target, Icc.coe_zero, sub_zero, abs_of_nonneg u.property.1, Real.dist_eq,
      Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_one, mul_one] at h
    exact h
  have h1 : |c u - 1| = 1 - (u : ℝ) := by
    have h := hc u 1
    rw [c.source, c.target, Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr u.property.2),
      Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_one, mul_one] at h
    exact h
  rcases le_or_gt 0 (c u) with hnonneg | hneg
  · rwa [abs_of_nonneg hnonneg] at h0
  · rw [abs_of_neg (by linarith : c u - 1 < 0)] at h1
    linarith [u.property.1]

/-- The folded closed path concatenating `Path.segment (0 : ℝ) 1` with `Path.segment (1 : ℝ) 0`. -/
noncomputable def foldedSegmentLoop : Path (0 : ℝ) 0 :=
  (Path.segment (0 : ℝ) 1).trans (Path.segment (1 : ℝ) 0)

/-- Explicit unfolding of `Path.foldedSegmentLoop`. -/
theorem foldedSegmentLoop_def :
    foldedSegmentLoop = (Path.segment (0 : ℝ) 1).trans (Path.segment (1 : ℝ) 0) := by
  rfl

/-- `Path.foldedSegmentLoop` has total variation `2` on `I`. -/
@[simp]
theorem eVariationOn_foldedSegmentLoop : eVariationOn foldedSegmentLoop univ = 2 := by
  have hseg : ⇑(Path.segment (0 : ℝ) 1) = (Subtype.val : I → ℝ) := by
    funext t
    simp [AffineMap.lineMap_apply_ring]
  rw [foldedSegmentLoop_def, ← Path.segment_symm (0 : ℝ) 1, eVariationOn_trans, eVariationOn_symm,
    hseg, TauCeti.eVariationOn_subtypeVal_unitInterval]
  norm_num

/-- `Path.foldedSegmentLoop` is rectifiable on `I`. -/
theorem boundedVariationOn_foldedSegmentLoop : BoundedVariationOn foldedSegmentLoop univ := by
  simp [BoundedVariationOn, eVariationOn_foldedSegmentLoop]

/-- The total variation `2` of `Path.foldedSegmentLoop` strictly exceeds `edist (0 : ℝ) 0 = 0`. -/
theorem eVariationOn_foldedSegmentLoop_ne_edist :
    eVariationOn foldedSegmentLoop univ ≠ edist (0 : ℝ) 0 := by
  simp [eVariationOn_foldedSegmentLoop]

/-- Because `Path.foldedSegmentLoop` has non-minimal variation `2 ≠ 0`, its constant-speed
arclength path does not lie in `TauCeti.geodesicPaths ℝ`. -/
theorem constantSpeed_foldedSegmentLoop_not_mem_geodesicPaths :
    (foldedSegmentLoop.constantSpeed boundedVariationOn_foldedSegmentLoop).toContinuousMap ∉
      TauCeti.geodesicPaths ℝ :=
  mt (foldedSegmentLoop.constantSpeed_mem_geodesicPaths_iff
    boundedVariationOn_foldedSegmentLoop).mp eVariationOn_foldedSegmentLoop_ne_edist

private lemma continuous_dampedOscillationReal :
    Continuous (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else x * Real.sin (Real.pi / x)) := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x * Real.sin (Real.pi / x)
  change Continuous f
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    change Tendsto f (𝓝 0) (𝓝 (f 0))
    rw [show f 0 = 0 from ite_eq_left rfl]
    have habs : ∀ x : ℝ, |f x| ≤ |x| := fun x ↦ by
      dsimp only [f]
      by_cases hx : x = 0
      · simp [hx]
      · rw [ite_eq_right hx, abs_mul]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (abs_le.mpr (Real.sin_mem_Icc _)) (abs_nonneg x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (continuous_abs.neg.tendsto' (0 : ℝ) 0 (by simp))
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero)
      (fun x ↦ (abs_le.mp (habs x)).1) (fun x ↦ (abs_le.mp (habs x)).2)
  · have hcontOn : ContinuousOn (fun x : ℝ ↦ x * Real.sin (Real.pi / x)) {x : ℝ | x ≠ 0} :=
      continuousOn_id.mul (Real.continuous_sin.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun _ hx ↦ hx))
    exact (hcontOn.congr fun x hx ↦ ite_eq_right hx).continuousAt (isOpen_ne.mem_nhds ht)

/-- The damped-oscillation continuous loop on `[0, 1]` sending `0` to `0` and `t > 0` to
`t * Real.sin (Real.pi / t)`: a continuous closed loop in `Path (0 : ℝ) 0` of infinite total
variation. -/
noncomputable def dampedOscillationLoop : Path (0 : ℝ) 0 where
  toFun t := if (t : ℝ) = 0 then 0 else (t : ℝ) * Real.sin (Real.pi / t)
  continuous_toFun := continuous_dampedOscillationReal.comp continuous_subtypeVal
  source' := by simp
  target' := by simp

/-- Explicit unfolding of `Path.dampedOscillationLoop`. -/
theorem dampedOscillationLoop_def :
    ⇑dampedOscillationLoop =
      fun t : I ↦ if (t : ℝ) = 0 then 0 else (t : ℝ) * Real.sin (Real.pi / t) := by
  rfl

/-- Evaluation of `Path.dampedOscillationLoop` at `t : I`. -/
@[simp, grind =]
theorem dampedOscillationLoop_apply (t : I) :
    dampedOscillationLoop t = if (t : ℝ) = 0 then 0 else (t : ℝ) * Real.sin (Real.pi / t) := by
  rfl

private lemma harmonic_dyadic_lower_bound (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ m), (1 / ((j : ℝ) + 1)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_div, pow_zero]
    positivity
  | succ m ih =>
    rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ', two_mul], Finset.sum_range_add]
    have htail : (1 : ℝ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ m), (1 / (((2 ^ m + j : ℕ) : ℝ) + 1)) := by
      have hterm : ∀ j ∈ Finset.range (2 ^ m),
          (1 : ℝ) / (2 * (2 ^ m : ℝ)) ≤ 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
        intro j hj
        have hj' : (j : ℝ) + 1 ≤ (2 ^ m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast
        linarith
      calc
        (1 : ℝ) / 2 = (2 ^ m : ℝ) * (1 / (2 * (2 ^ m : ℝ))) := by
          have hp : (2 ^ m : ℝ) ≠ 0 := pow_ne_zero m two_ne_zero
          field_simp
        _ = ∑ _j ∈ Finset.range (2 ^ m), (1 / (2 * (2 ^ m : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ j ∈ Finset.range (2 ^ m), (1 / (((2 ^ m + j : ℕ) : ℝ) + 1)) :=
          Finset.sum_le_sum hterm
    rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- `Path.dampedOscillationLoop` is unrectifiable: its total variation on `I` is `⊤`. -/
@[simp]
theorem eVariationOn_dampedOscillationLoop : eVariationOn dampedOscillationLoop univ = ⊤ := by
  let xSeq : ℕ → ℝ := fun j ↦ 2 / (2 * (j : ℝ) + 3)
  have hx_mem : ∀ j : ℕ, xSeq j ∈ Icc (0 : ℝ) 1 := fun j ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  let φ : ℕ → I := fun j ↦ ⟨xSeq j, hx_mem j⟩
  have hφ_anti : Antitone φ := fun i j hij ↦ Subtype.coe_le_coe.mp <|
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith [(Nat.cast_le (α := ℝ)).mpr hij])
  have hval : ∀ j : ℕ, dampedOscillationLoop (φ j) = xSeq j * (-1 : ℝ) ^ (j + 1) := fun j ↦ by
    have hne : xSeq j ≠ 0 := by positivity
    rw [dampedOscillationLoop_apply]
    simp only [φ, hne, ↓reduceIte]
    have harg : Real.pi / xSeq j = Real.pi / 2 + ((j + 1 : ℕ) : ℝ) * Real.pi := by
      have hd : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
      dsimp [xSeq]
      field_simp
      push_cast
      ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  have hstep : ∀ j : ℕ,
      ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) ≤
        edist (dampedOscillationLoop (φ (j + 1))) (dampedOscillationLoop (φ j)) := fun j ↦ by
    rw [edist_dist, Real.dist_eq, hval (j + 1), hval j]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : xSeq (j + 1) * (-1 : ℝ) ^ (j + 2) - xSeq j * (-1 : ℝ) ^ (j + 1) =
        (-1 : ℝ) ^ (j + 1) * (-(xSeq (j + 1) + xSeq j)) := by
      rw [pow_succ (-1 : ℝ) (j + 1)]
      ring
    have hxpos : 0 ≤ xSeq (j + 1) + xSeq j := by dsimp [xSeq]; positivity
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg,
      abs_of_nonneg hxpos]
    have h1 : 1 / (2 * ((j : ℝ) + 1)) ≤ 2 * xSeq (j + 1) := by
      dsimp [xSeq]
      rw [div_le_iff₀ (by positivity)]
      rw [show 2 * (2 / (2 * ((j + 1 : ℕ) : ℝ) + 3)) * (2 * ((j : ℝ) + 1)) =
          (8 * (j : ℝ) + 8) / (2 * (j : ℝ) + 5) by push_cast; ring]
      exact (one_le_div (by positivity)).mpr (by linarith)
    linarith [ (show xSeq (j + 1) ≤ xSeq j from hφ_anti (Nat.le_succ j)) ]
  by_contra hne_top
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (eVariationOn dampedOscillationLoop univ).toReal + 1)
  have hsum_le : ENNReal.ofReal ((m : ℝ) / 4) ≤ eVariationOn dampedOscillationLoop univ := by
    calc
      ENNReal.ofReal ((m : ℝ) / 4)
        ≤ ENNReal.ofReal (∑ j ∈ Finset.range (2 ^ m), (1 / (2 * ((j : ℝ) + 1)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hhalf :
            ∑ j ∈ Finset.range (2 ^ m), (1 / (2 * ((j : ℝ) + 1))) =
              (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 ^ m), (1 / ((j : ℝ) + 1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [div_mul_div_comm, one_mul]
        linarith [hhalf, harmonic_dyadic_lower_bound m]
      _ = ∑ j ∈ Finset.range (2 ^ m), ENNReal.ofReal (1 / (2 * ((j : ℝ) + 1))) :=
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity
      _ ≤ ∑ j ∈ Finset.range (2 ^ m),
          edist (dampedOscillationLoop (φ (j + 1))) (dampedOscillationLoop (φ j)) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
      _ ≤ eVariationOn (dampedOscillationLoop ∘ φ) univ :=
        eVariationOn.sum_le (f := dampedOscillationLoop ∘ φ) (u := fun k ↦ k)
          (fun _ _ h ↦ h) (fun _ ↦ mem_univ _)
      _ ≤ eVariationOn dampedOscillationLoop univ :=
        eVariationOn.comp_le_of_antitoneOn dampedOscillationLoop φ
          (hφ_anti.antitoneOn univ) (mapsTo_univ _ _)
  have hreal : (m : ℝ) / 4 ≤ (eVariationOn dampedOscillationLoop univ).toReal := by
    rwa [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne_top]
  linarith

/-- `Path.dampedOscillationLoop` does not have bounded variation on `I`. -/
theorem not_boundedVariationOn_dampedOscillationLoop :
    ¬ BoundedVariationOn dampedOscillationLoop univ := by
  simp [BoundedVariationOn, eVariationOn_dampedOscillationLoop]

end Witnesses

end Path
