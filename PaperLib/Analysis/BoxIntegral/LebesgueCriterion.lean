module

public import PaperLib.Analysis.BoxIntegral.Hierarchy

import Mathlib.Analysis.Oscillation

/-!
# Lebesgue's Criterion for Multidimensional Riemann Integrability

This module establishes Lebesgue's criterion characterizing multidimensional Riemann integrability
for real-valued functions on compact rectangular boxes `Box.Icc I` in `ι → ℝ` with respect to
Lebesgue measure `volume`, together with vector sublattice closure of Riemann integrable functions:

1. **Box boundary measure zero and Lebesgue's necessity criterion**: for any rectangular box
   `I : Box ι`, the boundary `Box.Icc I \ Box.Ioo I` has Lebesgue measure zero. Every
   real-valued function `f : (ι → ℝ) → ℝ` that is Riemann integrable on `I` with respect to
   Lebesgue volume is almost everywhere continuous within `Box.Icc I`, proved via a quantitative
   oscillation decomposition and two-tag switching on sufficiently fine Henstock partitions.
2. **Full Lebesgue criterion (`iff`)**: combining Darboux–Riemann boundedness
   (`BoxIntegral.Integrable.bddAbove_norm_Icc_of_riemann`), necessity, and Mathlib's sufficiency
   theorem (`BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt`), a real-valued function
   `f : (ι → ℝ) → ℝ` is Riemann integrable on `I` with respect to Lebesgue volume if and only if
   `f` is bounded on `Box.Icc I` and `volume.restrict (Box.Icc I)`-almost everywhere continuous
   within `Box.Icc I`.
3. **Vector sublattice closure and concrete witnesses**: as immediate consequences of Lebesgue's
   criterion, the space of real-valued Riemann integrable functions on `I` is closed under
   pointwise `sup` (`max`), `inf` (`min`), and absolute value `|·|`, and contains all functions
   continuous on `Box.Icc I`. Conversely, `dirichletBoxFun` is bounded on `[0, 1]` yet fails
   almost everywhere continuity within `Box.Icc (intervalBox 0 1 zero_lt_one)`.

## Main declarations

- `BoxIntegral.volume_Icc_diff_Ioo_eq_zero`: the boundary `Box.Icc I \ Box.Ioo I` of any
  rectangular box has Lebesgue measure zero.
- `BoxIntegral.Integrable.ae_continuousWithinAt_of_riemann`: Lebesgue's necessity criterion —
  every real-valued Riemann integrable function on `I` is almost everywhere continuous within
  `Box.Icc I`.
- `BoxIntegral.integrable_riemann_iff_bounded_and_ae_continuousWithinAt`: full Lebesgue
  characterization of real-valued Riemann integrability on `I` with respect to Lebesgue volume.
- `BoxIntegral.Integrable.sup_riemann`, `BoxIntegral.Integrable.inf_riemann`,
  `BoxIntegral.Integrable.abs_riemann`, `BoxIntegral.integrable_riemann_const`,
  `BoxIntegral.integrable_riemann_of_continuousOn`: vector sublattice closure, constant, and
  continuous-function membership for Riemann integrability.
- `BoxIntegral.not_ae_continuousWithinAt_dirichletBoxFun`: concrete bounded non-a.e.-continuous
  witness on `[0, 1]` via `dirichletBoxFun`.

## References

* Sorin G. Gal, Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and
  monotone operators*, arXiv:2206.14102 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace BoxIntegral

section BoxTopology

variable {ι : Type*}

/-- The topological closure of any rectangular box `J` in `ι → ℝ` is its closed box `Box.Icc J`. -/
private lemma closure_box_coe (J : Box ι) :
    closure (J : Set (ι → ℝ)) = Box.Icc J := by
  rw [J.coe_eq_pi, J.Icc_eq_pi, closure_pi_set]
  exact Set.pi_congr rfl fun i _ ↦ closure_Ioc (J.lower_ne_upper i)

/-- The union of the closed subboxes of a finite partition `π` of `I` equals `Box.Icc I`. -/
private lemma biUnion_Icc_of_isPartition {I : Box ι} {π : TaggedPrepartition I}
    (hπ : π.IsPartition) :
    (⋃ J ∈ π.boxes, Box.Icc J) = Box.Icc I := by
  calc
    (⋃ J ∈ π.boxes, Box.Icc J)
      = ⋃ J ∈ π.boxes, closure (J : Set (ι → ℝ)) :=
          Set.iUnion₂_congr fun J _ ↦ (closure_box_coe J).symm
    _ = closure (⋃ J ∈ π.boxes, (J : Set (ι → ℝ))) := (π.boxes.closure_biUnion _).symm
    _ = closure π.toPrepartition.iUnion := rfl
    _ = closure (I : Set (ι → ℝ)) := by rw [hπ.iUnion_eq]
    _ = Box.Icc I := closure_box_coe I

/-- If a point `x₀ ∈ Box.Ioo J` of a box `J` has `oscillationWithin f (Box.Icc I) x₀ ≥ ε`
with `ε > 0`, then there exist points `t₁, t₂ ∈ Box.Ioo J` with `ε / 2 ≤ f t₁ - f t₂`. -/
private lemma exists_mem_Ioo_sub_ge_of_oscillationWithin [Finite ι] {I J : Box ι}
    {f : (ι → ℝ) → ℝ} {ε : ℝ} (hε : 0 < ε) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ Box.Ioo J)
    (hosc : ENNReal.ofReal ε ≤ oscillationWithin f (Box.Icc I) x₀) :
    ∃ t₁ ∈ Box.Ioo J, ∃ t₂ ∈ Box.Ioo J, ε / 2 ≤ f t₁ - f t₂ := by
  have hIoo_open : IsOpen (Box.Ioo J) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hIoo_nhds : Box.Ioo J ∈ 𝓝[Box.Icc I] x₀ :=
    nhdsWithin_le_nhds (hIoo_open.mem_nhds hx₀)
  have hmap : f '' Box.Ioo J ∈ (𝓝[Box.Icc I] x₀).map f :=
    Filter.mem_map.mpr (Filter.mem_of_superset hIoo_nhds (Set.subset_preimage_image f _))
  have hediam_ge : ENNReal.ofReal ε ≤ ediam (f '' Box.Ioo J) :=
    hosc.trans (biInf_le ediam hmap)
  have hlt : ENNReal.ofReal (ε / 2) < ediam (f '' Box.Ioo J) :=
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)).trans_le hediam_ge
  by_contra hnot
  push Not at hnot
  have hle : ediam (f '' Box.Ioo J) ≤ ENNReal.ofReal (ε / 2) := by
    refine ediam_image_le_iff.mpr fun a ha b hb ↦ ?_
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le]
    exact abs_le.mpr ⟨by linarith [hnot b hb a ha], (hnot a ha b hb).le⟩
  exact hlt.not_ge hle

end BoxTopology

section LebesgueCriterion

variable {ι : Type*} [Fintype ι]

/-- The boundary `Box.Icc I \ Box.Ioo I` of any rectangular box `I` in `ι → ℝ` has Lebesgue
measure zero. -/
theorem volume_Icc_diff_Ioo_eq_zero (I : Box ι) :
    (volume : Measure (ι → ℝ)) (Box.Icc I \ Box.Ioo I) = 0 :=
  (ae_eq_set.mp I.Ioo_ae_eq_Icc).2

/-- Re-tagging any `(δ / 2)`-subordinate prepartition `π₀` of `I` with Henstock tags inside
`Box.Icc J` yields a Henstock prepartition subordinate to any constant gauge of radius `δ`. -/
private lemma riemann_memBaseSet_of_isHenstock {I : Box ι} {δ : ℝ} (hδ : 0 < δ)
    {r₀ : (ι → ℝ) → Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    {π₀ : TaggedPrepartition I}
    (hπ₀ : π₀.IsSubordinate (fun _ ↦ ⟨δ / 2, half_pos hδ⟩))
    {t' : Box ι → (ι → ℝ)} (ht'Mem : ∀ J, t' J ∈ Box.Icc I)
    (ht'Hen : ∀ J ∈ π₀, t' J ∈ Box.Icc J) :
    IntegrationParams.Riemann.MemBaseSet I 0 r₀ ⟨π₀.toPrepartition, t', ht'Mem⟩ where
  isSubordinate J hJ z hz := by
    dsimp only
    rw [Metric.mem_closedBall, hr₀]
    have hz0 : dist z (π₀.tag J) ≤ δ / 2 := Metric.mem_closedBall.mp (hπ₀ J hJ hz)
    have ht0 : dist (t' J) (π₀.tag J) ≤ δ / 2 :=
      Metric.mem_closedBall.mp (hπ₀ J hJ (ht'Hen J hJ))
    linarith [dist_triangle_right z (t' J) (π₀.tag J)]
  isHenstock _ J hJ := ht'Hen J hJ
  distortion_le h := Bool.noConfusion h
  exists_compl h := Bool.noConfusion h

/-- For any real-valued Riemann integrable function `f` on `I` and any `ε > 0`, the set of points
in `Box.Icc I` where the oscillation of `f` within `Box.Icc I` is at least `ε` has Lebesgue
measure zero. -/
private lemma volume_oscillationWithin_ge_eq_zero {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.Riemann f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul)
    {ε : ℝ} (hε : 0 < ε) :
    (volume : Measure (ι → ℝ))
      {x ∈ Box.Icc I | ENNReal.ofReal ε ≤ oscillationWithin f (Box.Icc I) x} = 0 := by
  classical
  set D : Set (ι → ℝ) := {x ∈ Box.Icc I | ENNReal.ofReal ε ≤ oscillationWithin f (Box.Icc I) x}
  suffices hle : ∀ η : ℝ, 0 < η → (volume : Measure (ι → ℝ)) D ≤ ENNReal.ofReal η by
    refine le_antisymm ?_ bot_le
    refine le_of_forall_pos_le_add fun c hc ↦ ?_
    rw [zero_add]
    by_cases hctop : c = ∞
    · simp [hctop]
    · have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hctop
      simpa only [ENNReal.ofReal_toReal hctop] using hle c.toReal hcpos
  intro η hη
  have hεη : 0 < ε * η / 4 := by positivity
  obtain ⟨r, hr_cond, hr⟩ := integrable_iff_cauchy_basis.mp hf (ε * η / 4) hεη
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).property
  have hr₀_eq (x : ι → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  let Bbad : Finset (Box ι) :=
    π₀.boxes.filter fun J ↦ (D ∩ Box.Ioo J).Nonempty
  have hpair : ∀ J ∈ Bbad, ∃ t₁ ∈ Box.Ioo J, ∃ t₂ ∈ Box.Ioo J, ε / 2 ≤ f t₁ - f t₂ := by
    intro J hJ
    rw [Finset.mem_filter] at hJ
    obtain ⟨x₀, hx₀D, hx₀J⟩ := hJ.2
    exact exists_mem_Ioo_sub_ge_of_oscillationWithin hε hx₀J hx₀D.2
  let t₁ : Box ι → (ι → ℝ) := fun J ↦
    if hJ : J ∈ Bbad then (hpair J hJ).choose else
      if J ∈ π₀ then J.upper else I.upper
  let t₂ : Box ι → (ι → ℝ) := fun J ↦
    if hJ : J ∈ Bbad then (hpair J hJ).choose_spec.2.choose else
      if J ∈ π₀ then J.upper else I.upper
  have ht₁_hen : ∀ J ∈ π₀, t₁ J ∈ Box.Icc J := by
    intro J hJ
    dsimp only [t₁]
    split_ifs with hJb
    · exact J.Ioo_subset_Icc (hpair J hJb).choose_spec.1
    · exact J.upper_mem_Icc
  have ht₂_hen : ∀ J ∈ π₀, t₂ J ∈ Box.Icc J := by
    intro J hJ
    dsimp only [t₂]
    split_ifs with hJb
    · exact J.Ioo_subset_Icc (hpair J hJb).choose_spec.2.choose_spec.1
    · exact J.upper_mem_Icc
  have ht₁_mem (J : Box ι) : t₁ J ∈ Box.Icc I := by
    by_cases hJ : J ∈ π₀
    · exact Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (ht₁_hen J hJ)
    · have hnotBad : J ∉ Bbad := fun h ↦ hJ (Finset.mem_filter.mp h).1
      simp only [t₁, dite_eq_right hnotBad, ite_eq_right hJ]
      exact I.upper_mem_Icc
  have ht₂_mem (J : Box ι) : t₂ J ∈ Box.Icc I := by
    by_cases hJ : J ∈ π₀
    · exact Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (ht₂_hen J hJ)
    · have hnotBad : J ∉ Bbad := fun h ↦ hJ (Finset.mem_filter.mp h).1
      simp only [t₂, dite_eq_right hnotBad, ite_eq_right hJ]
      exact I.upper_mem_Icc
  let π₁ : TaggedPrepartition I := ⟨π₀.toPrepartition, t₁, ht₁_mem⟩
  let π₂ : TaggedPrepartition I := ⟨π₀.toPrepartition, t₂, ht₂_mem⟩
  have hπ₁_base : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) π₁ :=
    riemann_memBaseSet_of_isHenstock hδ hr₀_eq hπ₀_base.isSubordinate ht₁_mem ht₁_hen
  have hπ₂_base : IntegrationParams.Riemann.MemBaseSet I 0 (r 0) π₂ :=
    riemann_memBaseSet_of_isHenstock hδ hr₀_eq hπ₀_base.isSubordinate ht₂_mem ht₂_hen
  have hdist :
      integralSum f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul π₁ -
        integralSum f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul π₂ ≤ ε * η / 4 := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.dist_eq] using hr 0 0 π₁ π₂ hπ₁_base hπ₀p hπ₂_base hπ₀p
  have hsum_ge :
      (ε / 2) * ∑ J ∈ Bbad, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) ≤
        integralSum f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul π₁ -
          integralSum f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul π₂ := by
    rw [integralSum, integralSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsplit :
        ∑ J ∈ π₀.boxes,
            ((volume : Measure (ι → ℝ)).toBoxAdditive.toSMul J (f (π₁.tag J)) -
              (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul J (f (π₂.tag J))) =
          ∑ J ∈ Bbad,
            (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) * (f (t₁ J) - f (t₂ J)) := by
      have hBbad_sub : Bbad ⊆ π₀.boxes := Finset.filter_subset _ π₀.boxes
      rw [← Finset.sum_subset hBbad_sub]
      · refine Finset.sum_congr rfl fun J _ ↦ ?_
        simp only [π₁, π₂, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
          smul_eq_mul, mul_sub]
      · intro J _ hnotBad
        have hnotBad' : J ∉ Bbad := hnotBad
        simp only [π₁, π₂, t₁, t₂, dite_eq_right hnotBad', sub_self]
    rw [hsplit]
    refine Finset.sum_le_sum fun J hJ ↦ ?_
    have hdiff : ε / 2 ≤ f (t₁ J) - f (t₂ J) := by
      simp only [t₁, t₂, dite_eq_left hJ]
      exact (hpair J hJ).choose_spec.2.choose_spec.2
    calc
      (ε / 2) * (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ))
        = (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) * (ε / 2) := mul_comm _ _
      _ ≤ (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) * (f (t₁ J) - f (t₂ J)) :=
          mul_le_mul_of_nonneg_left hdiff measureReal_nonneg
  have hreal_le :
      ∑ J ∈ Bbad, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) ≤ η := by
    have h1 : (ε / 2) * ∑ J ∈ Bbad, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) ≤
        ε * η / 4 := hsum_ge.trans hdist
    have h2 : (ε / 2) * ∑ J ∈ Bbad, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ)) ≤
        (ε / 2) * η := by nlinarith
    exact le_of_mul_le_mul_left h2 (half_pos hε)
  have hD_cov :
      D ⊆ (⋃ J ∈ Bbad, (J : Set (ι → ℝ))) ∪ ⋃ J ∈ π₀.boxes, (Box.Icc J \ Box.Ioo J) := by
    intro x hx
    have hxIcc : x ∈ ⋃ J ∈ π₀.boxes, Box.Icc J := by
      rw [biUnion_Icc_of_isPartition hπ₀p]
      exact hx.1
    rw [Set.mem_iUnion₂] at hxIcc
    obtain ⟨J, hJ, hxJ⟩ := hxIcc
    by_cases hxIoo : x ∈ Box.Ioo J
    · refine Or.inl (Set.mem_iUnion₂.mpr ⟨J, ?_, J.Ioo_subset_coe hxIoo⟩)
      exact Finset.mem_filter.mpr ⟨hJ, ⟨x, hx, hxIoo⟩⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨J, hJ, hxJ, hxIoo⟩)
  have hbdry_zero :
      (volume : Measure (ι → ℝ)) (⋃ J ∈ π₀.boxes, (Box.Icc J \ Box.Ioo J)) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet π₀.boxes)).mpr
      fun J _ ↦ volume_Icc_diff_Ioo_eq_zero J
  calc
    (volume : Measure (ι → ℝ)) D
      ≤ (volume : Measure (ι → ℝ))
          ((⋃ J ∈ Bbad, (J : Set (ι → ℝ))) ∪ ⋃ J ∈ π₀.boxes, (Box.Icc J \ Box.Ioo J)) :=
        measure_mono hD_cov
    _ ≤ (volume : Measure (ι → ℝ)) (⋃ J ∈ Bbad, (J : Set (ι → ℝ))) +
          (volume : Measure (ι → ℝ)) (⋃ J ∈ π₀.boxes, (Box.Icc J \ Box.Ioo J)) :=
        measure_union_le _ _
    _ = (volume : Measure (ι → ℝ)) (⋃ J ∈ Bbad, (J : Set (ι → ℝ))) := by
        rw [hbdry_zero, add_zero]
    _ ≤ ∑ J ∈ Bbad, (volume : Measure (ι → ℝ)) (J : Set (ι → ℝ)) :=
        measure_biUnion_finset_le Bbad fun J ↦ (J : Set (ι → ℝ))
    _ = ∑ J ∈ Bbad, ENNReal.ofReal ((volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ))) := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (J.measure_coe_lt_top volume).ne]
    _ = ENNReal.ofReal (∑ J ∈ Bbad, (volume : Measure (ι → ℝ)).real (J : Set (ι → ℝ))) :=
        (ENNReal.ofReal_sum_of_nonneg fun J _ ↦ measureReal_nonneg).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hreal_le

/-- **Lebesgue's necessity criterion for multidimensional Riemann integrability**: if
`f : (ι → ℝ) → ℝ` is Riemann integrable on a box `I` with respect to Lebesgue volume, then `f` is
continuous within `Box.Icc I` at `volume.restrict (Box.Icc I)`-almost every point. -/
theorem Integrable.ae_continuousWithinAt_of_riemann {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.Riemann f
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul) :
    ∀ᵐ x ∂((volume : Measure (ι → ℝ)).restrict (Box.Icc I)),
      ContinuousWithinAt f (Box.Icc I) x := by
  rw [ae_iff, Measure.restrict_apply' I.measurableSet_Icc]
  have hsub :
      {x | ¬ ContinuousWithinAt f (Box.Icc I) x} ∩ Box.Icc I ⊆
        ⋃ k : ℕ, {x ∈ Box.Icc I |
          ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ oscillationWithin f (Box.Icc I) x} := by
    intro x ⟨hnc, hxI⟩
    have hpos : 0 < oscillationWithin f (Box.Icc I) x := by
      rw [pos_iff_ne_zero]
      exact fun h0 ↦ hnc ((OscillationWithin.eq_zero_iff_continuousWithinAt f hxI).mp h0)
    rw [Set.mem_iUnion]
    by_cases htop : oscillationWithin f (Box.Icc I) x = ∞
    · exact ⟨0, hxI, by simp [htop]⟩
    · have hreal : 0 < (oscillationWithin f (Box.Icc I) x).toReal :=
        ENNReal.toReal_pos hpos.ne' htop
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hreal
      refine ⟨k, hxI, ?_⟩
      calc
        ENNReal.ofReal (1 / ((k : ℝ) + 1))
          ≤ ENNReal.ofReal (oscillationWithin f (Box.Icc I) x).toReal :=
            ENNReal.ofReal_le_ofReal hk.le
        _ = oscillationWithin f (Box.Icc I) x := ENNReal.ofReal_toReal htop
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  exact volume_oscillationWithin_ge_eq_zero hf (by positivity)

/-- **Lebesgue's criterion for multidimensional Riemann integrability**: a real-valued function
`f : (ι → ℝ) → ℝ` is Riemann integrable on a rectangular box `I` with respect to Lebesgue volume
if and only if `f` is bounded on `Box.Icc I` and `volume.restrict (Box.Icc I)`-almost everywhere
continuous within `Box.Icc I`. -/
theorem integrable_riemann_iff_bounded_and_ae_continuousWithinAt {I : Box ι}
    {f : (ι → ℝ) → ℝ} :
    Integrable I IntegrationParams.Riemann f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul ↔
      (∃ C : ℝ, ∀ x ∈ Box.Icc I, |f x| ≤ C) ∧
        ∀ᵐ x ∂((volume : Measure (ι → ℝ)).restrict (Box.Icc I)),
          ContinuousWithinAt f (Box.Icc I) x := by
  constructor
  · intro hf
    have hfvol : Integrable I IntegrationParams.Riemann f (BoxAdditiveMap.volume (E := ℝ)) := hf
    obtain ⟨C, _, hC⟩ := hfvol.bddAbove_norm_Icc_of_riemann
    refine ⟨⟨C, fun x hx ↦ ?_⟩, hf.ae_continuousWithinAt_of_riemann⟩
    simpa only [Real.norm_eq_abs] using hC x hx
  · rintro ⟨⟨C, hC⟩, hcont⟩
    have hb : ∃ C : ℝ, ∀ x ∈ Box.Icc I, ‖f x‖ ≤ C :=
      ⟨C, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hC x hx⟩
    exact integrable_of_bounded_and_ae_continuousWithinAt IntegrationParams.Riemann hb volume hcont

end LebesgueCriterion

/-! ### Vector sublattice closure and concrete witnesses -/

section VectorSublattice

variable {ι : Type*} [Fintype ι]

/-- Pointwise supremum `f ⊔ g` preserves Riemann integrability for real-valued functions on a box
`I` with respect to Lebesgue volume. -/
theorem Integrable.sup_riemann {I : Box ι} {f g : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.Riemann f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul)
    (hg : Integrable I IntegrationParams.Riemann g
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul) :
    Integrable I IntegrationParams.Riemann (f ⊔ g)
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul := by
  obtain ⟨⟨Cf, hCf⟩, hcontf⟩ :=
    integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mp hf
  obtain ⟨⟨Cg, hCg⟩, hcontg⟩ :=
    integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mp hg
  refine integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mpr ⟨⟨max Cf Cg, ?_⟩, ?_⟩
  · intro x hx
    simp only [Pi.sup_apply]
    rcases le_total (f x) (g x) with hle | hge
    · rw [sup_eq_right.mpr hle]
      exact (hCg x hx).trans (le_max_right Cf Cg)
    · rw [sup_eq_left.mpr hge]
      exact (hCf x hx).trans (le_max_left Cf Cg)
  · filter_upwards [hcontf, hcontg] with x hfx hgx
    exact hfx.sup hgx

/-- Pointwise infimum `f ⊓ g` preserves Riemann integrability for real-valued functions on a box
`I` with respect to Lebesgue volume. -/
theorem Integrable.inf_riemann {I : Box ι} {f g : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.Riemann f (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul)
    (hg : Integrable I IntegrationParams.Riemann g
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul) :
    Integrable I IntegrationParams.Riemann (f ⊓ g)
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul := by
  obtain ⟨⟨Cf, hCf⟩, hcontf⟩ :=
    integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mp hf
  obtain ⟨⟨Cg, hCg⟩, hcontg⟩ :=
    integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mp hg
  refine integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mpr ⟨⟨max Cf Cg, ?_⟩, ?_⟩
  · intro x hx
    simp only [Pi.inf_apply]
    rcases le_total (f x) (g x) with hle | hge
    · rw [inf_eq_left.mpr hle]
      exact (hCf x hx).trans (le_max_left Cf Cg)
    · rw [inf_eq_right.mpr hge]
      exact (hCg x hx).trans (le_max_right Cf Cg)
  · filter_upwards [hcontf, hcontg] with x hfx hgx
    exact hfx.inf hgx

/-- Pointwise absolute value `fun x ↦ |f x|` preserves Riemann integrability for real-valued
functions on a box `I` with respect to Lebesgue volume. -/
theorem Integrable.abs_riemann {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hf : Integrable I IntegrationParams.Riemann f
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul) :
    Integrable I IntegrationParams.Riemann (fun x ↦ |f x|)
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul := by
  obtain ⟨⟨C, hC⟩, hcont⟩ :=
    integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mp hf
  refine integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mpr ⟨⟨C, ?_⟩, ?_⟩
  · intro x hx
    rw [abs_abs]
    exact hC x hx
  · filter_upwards [hcont] with x hfx
    exact hfx.abs

/-- Every constant real-valued function is Riemann integrable on `I` with respect to Lebesgue
volume. -/
theorem integrable_riemann_const (I : Box ι) (c : ℝ) :
    Integrable I IntegrationParams.Riemann (fun _ : ι → ℝ ↦ c)
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul :=
  integrable_const c

/-- Every real-valued function continuous on `Box.Icc I` is Riemann integrable on `I` with respect
to Lebesgue volume. -/
theorem integrable_riemann_of_continuousOn {I : Box ι} {f : (ι → ℝ) → ℝ}
    (hc : ContinuousOn f (Box.Icc I)) :
    Integrable I IntegrationParams.Riemann f
      (volume : Measure (ι → ℝ)).toBoxAdditive.toSMul :=
  integrable_of_continuousOn IntegrationParams.Riemann hc volume

/-- Dirichlet's rational indicator `dirichletBoxFun` is bounded on
`Box.Icc (intervalBox 0 1 zero_lt_one)` yet fails almost everywhere continuity within that closed
unit interval box, demonstrating necessity of the almost-everywhere continuity condition in
Lebesgue's criterion. -/
theorem not_ae_continuousWithinAt_dirichletBoxFun :
    (∀ x ∈ Box.Icc (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one),
        |dirichletBoxFun x| ≤ 1) ∧
      ¬ ∀ᵐ x ∂((volume : Measure (Fin 1 → ℝ)).restrict
          (Box.Icc (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one))),
        ContinuousWithinAt dirichletBoxFun
          (Box.Icc (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one)) x := by
  have hbdd : ∀ x ∈ Box.Icc (TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one),
      |dirichletBoxFun x| ≤ 1 := fun x _ ↦ by
    rw [abs_of_nonneg (dirichletBoxFun_nonneg x)]
    exact dirichletBoxFun_le_one x
  refine ⟨hbdd, fun hcont ↦ not_integrable_riemann_dirichletBoxFun ?_⟩
  exact integrable_riemann_iff_bounded_and_ae_continuousWithinAt.mpr ⟨⟨1, hbdd⟩, hcont⟩

end VectorSublattice

end BoxIntegral

end
