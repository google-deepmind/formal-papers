module

public import PaperLib.MeasureTheory.OptimalTransport.BoxDistance

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# Lipschitz Partial Order, Metric Space Structure, and Associated Pyramids on `MMClass`

This module completes the metric-measure order foundations built on top of `BoxDistance`:
antisymmetry of Gromov's Lipschitz order (`LipschitzLe`), the zero-distance characterizations
$\Box_\succ(X, Y) = 0 \iff Y \prec X$ and $\Box(X, Y) = 0 \iff \mathrm{MMIso}(X, Y)$,
the `MetricSpace` and `PartialOrder` instances on `MetricMeasure.MMClass`, $1$-Lipschitz
continuity of `orientedBoxDist`, and closedness of every associated pyramid
$\mathcal{P}_X = \{Y \in \mathcal{X} \mid Y \le X\}$.

## Main declarations

- `MetricMeasure.FullProbMMSpace.isometry_of_self_lipschitzWith_measurePreserving`,
  `MetricMeasure.FullProbMMSpace.surjective_of_isometry_measurePreserving`: rigidity of self
  $1$-Lipschitz measure-preserving maps and measure-preserving isometries on full-support spaces.
- `MetricMeasure.lipschitzLe_refl`, `MetricMeasure.lipschitzLe_trans`,
  `MetricMeasure.lipschitzLe_antisymm`, `MetricMeasure.lipschitzLe_point`: preorder and
  antisymmetry of Gromov's Lipschitz order, with the canonical one-point minimum.
- `MetricMeasure.orientedBoxEDist_eq_zero_iff`, `MetricMeasure.orientedBoxDist_eq_zero_iff`,
  `MetricMeasure.boxEDist_eq_zero_iff`, `MetricMeasure.boxDist_eq_zero_iff`,
  `MetricMeasure.boxEDist_eq_of_mmIso`, `MetricMeasure.boxDist_eq_of_mmIso`,
  `MetricMeasure.orientedBoxEDist_eq_of_mmIso`, `MetricMeasure.orientedBoxDist_eq_of_mmIso`:
  vanishing characterizations and isomorphism invariance of symmetric and oriented Box distances.
- `MetricMeasure.MMClass.boxEDist`, `MetricMeasure.MMClass.boxDist`,
  `MetricMeasure.MMClass.instMetricSpace`, `MetricMeasure.MMClass.orientedBoxEDist`,
  `MetricMeasure.MMClass.orientedBoxDist`, `MetricMeasure.MMClass.instPartialOrder`,
  `MetricMeasure.MMClass.point_le`, `MetricMeasure.MMClass.orientedBoxDist_le_boxDist`,
  `MetricMeasure.MMClass.orientedBoxDist_triangle`,
  `MetricMeasure.MMClass.orientedBoxDist_eq_zero_iff`,
  `MetricMeasure.MMClass.orientedBoxDist_sub_abs_le_boxDist`,
  `MetricMeasure.MMClass.associatedPyramid`, `MetricMeasure.MMClass.mem_associatedPyramid_self`,
  `MetricMeasure.MMClass.isClosed_associatedPyramid`: metric and order structures on $\mathcal{X}$
  and closedness of associated pyramids.

## References

* Shigeaki Yokota, *Metrization of the Fell Topology and the Wijsman Topology for the Box Metric
  on Closed Downward Families*, arXiv:2610.27795 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace MetricMeasure

/-! ### Part 1: Rigidity, Antisymmetry, and Vanishing Characterizations -/

namespace FullProbMMSpace

/-- Every measure-preserving isometry between full-support probability mm-spaces is surjective. -/
theorem surjective_of_isometry_measurePreserving {X Y : FullProbMMSpace}
    {f : X.carrier → Y.carrier} (hf_iso : Isometry f)
    (hf_mp : MeasurePreserving f X.space.reference Y.space.reference) :
    Function.Surjective f := by
  have hf_closed : IsClosed (Set.range f) := hf_iso.isClosedEmbedding.isClosed_range
  have hcompl_zero : Y.space.reference (Set.range f)ᶜ = 0 := by
    rw [← hf_mp.measure_preimage hf_closed.measurableSet.compl.nullMeasurableSet]
    have hpre : f ⁻¹' (Set.range f)ᶜ = ∅ := by ext x; simp
    rw [hpre, measure_empty]
  intro y
  by_contra hy
  have hpos : 0 < Y.space.reference (Set.range f)ᶜ :=
    Y.measure_pos_of_isOpen hf_closed.isOpen_compl ⟨y, hy⟩
  exact hpos.ne' hcompl_zero

/-- Every `1`-Lipschitz measure-preserving self-map on a full-support probability mm-space is a
measure-preserving isometry (hence bijective). -/
theorem isometry_of_self_lipschitzWith_measurePreserving {X : FullProbMMSpace}
    {h : X.carrier → X.carrier} (hh_lip : LipschitzWith 1 h)
    (hh_mp : MeasurePreserving h X.space.reference X.space.reference) : Isometry h := by
  let μ : Measure (X.carrier × X.carrier) := X.space.reference.prod X.space.reference
  have hh_prod_mp : MeasurePreserving (Prod.map h h) μ μ := hh_mp.prod hh_mp
  let F : X.carrier × X.carrier → ℝ := fun p ↦ dist p.1 p.2 / (1 + dist p.1 p.2)
  have hF_cont : Continuous F :=
    continuous_dist.div (continuous_const.add continuous_dist) fun p ↦ by positivity
  have hF_int : Integrable F μ :=
    Integrable.of_bound hF_cont.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (div_nonneg dist_nonneg (by positivity))]
      exact div_le_one_of_le₀ (by linarith [dist_nonneg (x := p.1) (y := p.2)]) (by positivity))
  have hF_le : ∀ p : X.carrier × X.carrier, F (Prod.map h h p) ≤ F p := by
    intro p
    have hd : dist (h p.1) (h p.2) ≤ dist p.1 p.2 := by simpa using hh_lip.dist_le_mul p.1 p.2
    dsimp only [F, Prod.map]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [dist_nonneg (x := p.1) (y := p.2), dist_nonneg (x := h p.1) (y := h p.2)]
  have hF_int_map : Integrable F (μ.map (Prod.map h h)) := by
    rwa [hh_prod_mp.map_eq]
  have hF_int_comp : Integrable (fun p ↦ F (Prod.map h h p)) μ :=
    hF_int_map.comp_measurable (hh_lip.continuous.prodMap hh_lip.continuous).measurable
  have h_eq_int : ∫ p, (F p - F (Prod.map h h p)) ∂μ = 0 := by
    rw [integral_sub hF_int hF_int_comp]
    have hmap : ∫ p, F (Prod.map h h p) ∂μ = ∫ p, F p ∂μ := by
      rw [← integral_map (hh_lip.continuous.prodMap hh_lip.continuous).measurable.aemeasurable
        (by rw [hh_prod_mp.map_eq]; exact hF_cont.aestronglyMeasurable), hh_prod_mp.map_eq]
    linarith
  have hae : ∀ᵐ p ∂μ, F p - F (Prod.map h h p) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun p ↦ sub_nonneg.mpr (hF_le p))
      (hF_int.sub hF_int_comp)).mp h_eq_int
  have hae_dist : ∀ᵐ p ∂μ, dist (h p.1) (h p.2) = dist p.1 p.2 := by
    filter_upwards [hae] with p hp
    have hEq : F (Prod.map h h p) = F p := (sub_eq_zero.mp hp).symm
    dsimp [F, Prod.map] at hEq
    rw [div_eq_div_iff (by positivity) (by positivity)] at hEq
    nlinarith [dist_nonneg (x := p.1) (y := p.2), dist_nonneg (x := h p.1) (y := h p.2)]
  let U : Set (X.carrier × X.carrier) := {p | dist (h p.1) (h p.2) ≠ dist p.1 p.2}
  have hU_open : IsOpen U :=
    (isClosed_eq ((hh_lip.continuous.comp continuous_fst).dist
      (hh_lip.continuous.comp continuous_snd)) continuous_dist).isOpen_compl
  rw [isometry_iff_dist_eq]
  intro x₁ x₂
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hx₁, hx₂, hsub⟩ := isOpen_prod_iff.mp hU_open x₁ x₂ hne
  have hpos : 0 < μ (V₁ ×ˢ V₂) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (X.measure_pos_of_isOpen hV₁ ⟨x₁, hx₁⟩).ne'
      (X.measure_pos_of_isOpen hV₂ ⟨x₂, hx₂⟩).ne'
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hae_dist))

end FullProbMMSpace

private theorem mmIso_of_isometry_measurePreserving {X Y : FullProbMMSpace}
    {f : X.carrier → Y.carrier} (hf_iso : Isometry f)
    (hf_mp : MeasurePreserving f X.space.reference Y.space.reference) : MMIso X Y := by
  have hf_surj : Function.Surjective f :=
    FullProbMMSpace.surjective_of_isometry_measurePreserving hf_iso hf_mp
  let e : X.carrier ≃ Y.carrier := Equiv.ofBijective f ⟨hf_iso.injective, hf_surj⟩
  have hg_iso : Isometry e.symm := hf_iso.right_inv e.right_inv
  have hg_mp : MeasurePreserving e.symm Y.space.reference X.space.reference := by
    refine ⟨hg_iso.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hg_iso.continuous.measurable hs]
    have hf_pre : f ⁻¹' (e.symm ⁻¹' s) = s := by
      ext x
      change e.symm (e x) ∈ s ↔ x ∈ s
      simp
    rw [← hf_mp.measure_preimage (hg_iso.continuous.measurable hs).nullMeasurableSet, hf_pre]
  exact ⟨{
    toHom := ⟨f, hf_iso, hf_mp⟩
    invHom := ⟨e.symm, hg_iso, hg_mp⟩
    left_inv := fun x ↦ e.symm_apply_apply x
    right_inv := fun y ↦ e.apply_symm_apply y }⟩

theorem lipschitzLe_refl (X : FullProbMMSpace) : LipschitzLe X X :=
  ⟨id, LipschitzWith.id, MeasurePreserving.id X.space.reference⟩

theorem lipschitzLe_trans {X Y Z : FullProbMMSpace} (h₁ : LipschitzLe Z Y)
    (h₂ : LipschitzLe Y X) : LipschitzLe Z X := by
  obtain ⟨f, hf_lip, hf_mp⟩ := h₂
  obtain ⟨g, hg_lip, hg_mp⟩ := h₁
  refine ⟨g ∘ f, ?_, hg_mp.comp hf_mp⟩
  simpa using hg_lip.comp hf_lip

/-- Antisymmetry of Gromov's Lipschitz order on full-support mm-spaces:
$Y \prec X$ and $X \prec Y$ imply `MMIso X Y`. -/
theorem lipschitzLe_antisymm {X Y : FullProbMMSpace} (h₁ : LipschitzLe Y X)
    (h₂ : LipschitzLe X Y) : MMIso X Y := by
  obtain ⟨f, hf_lip, hf_mp⟩ := h₁
  obtain ⟨g, hg_lip, hg_mp⟩ := h₂
  have hh_iso : Isometry (g ∘ f) :=
    FullProbMMSpace.isometry_of_self_lipschitzWith_measurePreserving
      (by simpa using hg_lip.comp hf_lip) (hg_mp.comp hf_mp)
  have hf_iso : Isometry f := by
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    have h1 : dist (f x₁) (f x₂) ≤ dist x₁ x₂ := by simpa using hf_lip.dist_le_mul x₁ x₂
    have h2 : dist (g (f x₁)) (g (f x₂)) ≤ dist (f x₁) (f x₂) := by
      simpa using hg_lip.dist_le_mul (f x₁) (f x₂)
    rw [show dist (g (f x₁)) (g (f x₂)) = dist x₁ x₂ from hh_iso.dist_eq x₁ x₂] at h2
    exact le_antisymm h1 h2
  exact mmIso_of_isometry_measurePreserving hf_iso hf_mp

/-- The canonical one-point space lies below every `X` in Gromov's Lipschitz order. -/
theorem lipschitzLe_point (X : FullProbMMSpace) :
    LipschitzLe (FullProbMMSpace.ofProbMeasure
      (⟨Measure.dirac (0 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ)) X := by
  have hu : LipschitzWith 1 (fun _ : X.carrier ↦ (0 : ℝ)) := LipschitzWith.const' 0
  let ν : ProbabilityMeasure ℝ := ⟨Measure.dirac (0 : ℝ), inferInstance⟩
  have hν : (ν : Measure ℝ) = X.space.reference.map (fun _ : X.carrier ↦ (0 : ℝ)) := by
    rw [Measure.map_const, measure_univ, one_smul]
    rfl
  exact FullProbMMSpace.exists_map_ofProbMeasure_of_eq X hu ν hν

/-- Characterization of vanishing oriented Box distance:
$\Box_\succ(X, Y) = 0 \iff Y \prec X$. -/
theorem orientedBoxEDist_eq_zero_iff (X Y : FullProbMMSpace) :
    orientedBoxEDist X Y = 0 ↔ LipschitzLe Y X := by
  constructor
  · intro hzero
    have hchoose : ∀ n : ℕ, ∃ (π : TauCeti.Coupling X.probMeasure Y.probMeasure)
        (S : Set (X.carrier × Y.carrier)), IsClosed S ∧
        max (orientedSetDistortion S) (1 - (π : Measure (X.carrier × Y.carrier)) S) <
          ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro n
      have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
        ENNReal.inv_pos.mpr
          (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
      have hlt : orientedBoxEDist X Y < ((n : ℝ≥0∞) + 1)⁻¹ := hzero ▸ hpos
      rw [orientedBoxEDist_def] at hlt
      simpa only [iInf_lt_iff, exists_prop] using hlt
    choose πs Ss hSs_closed hSs_lt using hchoose
    let K : Set (ProbabilityMeasure (X.carrier × Y.carrier)) :=
      {π | TauCeti.IsCoupling π.toMeasure X.space.reference Y.space.reference}
    have hK_comp : IsCompact K :=
      TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace X.probMeasure Y.probMeasure
    obtain ⟨π₀, hπ₀_mem, hπ₀_cl⟩ := hK_comp.exists_mapClusterPt_of_frequently
      (f := fun n ↦ (πs n).val)
      (Filter.Frequently.of_forall (f := (atTop : Filter ℕ)) fun n ↦ (πs n).property)
    obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hπ₀_cl
    have : U.NeBot := U.neBot
    let P : Set (X.carrier × Y.carrier) := π₀.toMeasure.support
    have hP_lip : ∀ p ∈ P, ∀ q ∈ P, dist p.2 q.2 ≤ dist p.1 q.1 := by
      rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let G₁ : Set (X.carrier × Y.carrier) := Metric.ball x₁ (ε / 8) ×ˢ Metric.ball y₁ (ε / 8)
      let G₂ : Set (X.carrier × Y.carrier) := Metric.ball x₂ (ε / 8) ×ˢ Metric.ball y₂ (ε / 8)
      have hG₁_open : IsOpen G₁ := Metric.isOpen_ball.prod Metric.isOpen_ball
      have hG₂_open : IsOpen G₂ := Metric.isOpen_ball.prod Metric.isOpen_ball
      have hx₁_G₁ : (x₁, y₁) ∈ G₁ :=
        ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
      have hx₂_G₂ : (x₂, y₂) ∈ G₂ :=
        ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
      have hpos₁ : 0 < π₀.toMeasure G₁ :=
        (Measure.mem_support_iff_forall _).mp hp₁ G₁ (hG₁_open.mem_nhds hx₁_G₁)
      have hpos₂ : 0 < π₀.toMeasure G₂ :=
        (Measure.mem_support_iff_forall _).mp hp₂ G₂ (hG₂_open.mem_nhds hx₂_G₂)
      let δ : ℝ≥0∞ := min (π₀.toMeasure G₁ / 2) (π₀.toMeasure G₂ / 2)
      have hδ_pos : 0 < δ := lt_min (ENNReal.half_pos hpos₁.ne') (ENNReal.half_pos hpos₂.ne')
      have hlim₁ : δ < liminf (fun n ↦ (πs n : Measure (X.carrier × Y.carrier)) G₁) U := by
        refine lt_of_lt_of_le
          ((min_le_left _ _).trans_lt (ENNReal.half_lt_self hpos₁.ne' (measure_ne_top _ _))) ?_
        exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hU_tend hG₁_open
      have hlim₂ : δ < liminf (fun n ↦ (πs n : Measure (X.carrier × Y.carrier)) G₂) U := by
        refine lt_of_lt_of_le
          ((min_le_right _ _).trans_lt (ENNReal.half_lt_self hpos₂.ne' (measure_ne_top _ _))) ?_
        exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hU_tend hG₂_open
      have hev₁ : ∀ᶠ n in U, δ < (πs n : Measure (X.carrier × Y.carrier)) G₁ :=
        eventually_lt_of_lt_liminf hlim₁
      have hev₂ : ∀ᶠ n in U, δ < (πs n : Measure (X.carrier × Y.carrier)) G₂ :=
        eventually_lt_of_lt_liminf hlim₂
      have hev_inv : ∀ᶠ n : ℕ in U, ((n : ℝ≥0∞) + 1)⁻¹ < min δ (ENNReal.ofReal (ε / 4)) := by
        have h_atTop : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
            ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        exact (h_atTop.mono_left hU_le).eventually
          (gt_mem_nhds (lt_min hδ_pos (ENNReal.ofReal_pos.mpr (by positivity))))
      obtain ⟨n, hn₁, hn₂, hn_inv⟩ := (hev₁.and (hev₂.and hev_inv)).exists
      have hSc_lt : (πs n : Measure (X.carrier × Y.carrier)) (Ss n)ᶜ < δ := by
        rw [prob_compl_eq_one_sub (hSs_closed n).measurableSet]
        exact ((le_max_right _ _).trans_lt (hSs_lt n)).trans (hn_inv.trans_le (min_le_left _ _))
      have hG₁_ne : (G₁ ∩ Ss n).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hsub : G₁ ⊆ (Ss n)ᶜ := fun z hz hmem ↦ by
          have : z ∈ (∅ : Set _) := hne ▸ ⟨hz, hmem⟩
          exact this
        exact absurd (hn₁.trans_le (measure_mono hsub)) hSc_lt.not_gt
      have hG₂_ne : (G₂ ∩ Ss n).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have hsub : G₂ ⊆ (Ss n)ᶜ := fun z hz hmem ↦ by
          have : z ∈ (∅ : Set _) := hne ▸ ⟨hz, hmem⟩
          exact this
        exact absurd (hn₂.trans_le (measure_mono hsub)) hSc_lt.not_gt
      obtain ⟨⟨x₁', y₁'⟩, ⟨hx₁', hy₁'⟩, hS₁'⟩ := hG₁_ne
      obtain ⟨⟨x₂', y₂'⟩, ⟨hx₂', hy₂'⟩, hS₂'⟩ := hG₂_ne
      have hdist_lt : ENNReal.ofReal (dist y₁' y₂' - dist x₁' x₂') < ENNReal.ofReal (ε / 4) := by
        have hd : ENNReal.ofReal (dist y₁' y₂' - dist x₁' x₂') ≤ orientedSetDistortion (Ss n) := by
          rw [orientedSetDistortion_def]
          exact le_iSup₂ (f := fun (p : Ss n) (q : Ss n) ↦
            ENNReal.ofReal (dist p.val.2 q.val.2 - dist p.val.1 q.val.1))
            ⟨(x₁', y₁'), hS₁'⟩ ⟨(x₂', y₂'), hS₂'⟩
        exact hd.trans_lt (((le_max_left _ _).trans_lt (hSs_lt n)).trans
          (hn_inv.trans_le (min_le_right _ _)))
      have hdiff : dist y₁' y₂' - dist x₁' x₂' < ε / 4 :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hdist_lt
      rw [Metric.mem_ball, dist_comm] at hx₁' hy₁' hx₂' hy₂'
      have h1 : dist y₁ y₂ ≤ dist y₁ y₁' + dist y₁' y₂' + dist y₂' y₂ := dist_triangle4 _ _ _ _
      have h2 : dist x₁' x₂' ≤ dist x₁' x₁ + dist x₁ x₂ + dist x₂ x₂' := dist_triangle4 _ _ _ _
      linarith [dist_comm y₁ y₁', dist_comm y₂' y₂, dist_comm x₁' x₁, dist_comm x₂ x₂']
    let D : Set X.carrier := Prod.fst '' P
    have hP_compl : π₀.toMeasure Pᶜ = 0 := Measure.measure_compl_support
    have hD_dense : Dense D := by
      rw [dense_iff_inter_open]
      intro U' hU'_open hU'_ne
      have hpos : 0 < π₀.toMeasure (U' ×ˢ Set.univ) := by
        rw [hπ₀_mem.measure_prod_univ hU'_open.measurableSet]
        exact X.measure_pos_of_isOpen hU'_open hU'_ne
      by_contra hdisj
      have hsub : U' ×ˢ Set.univ ⊆ Pᶜ := by
        rintro ⟨x, y⟩ ⟨hxU, _⟩ hPxy
        exact hdisj ⟨x, hxU, ⟨(x, y), hPxy, rfl⟩⟩
      exact hpos.ne' (measure_mono_null hsub hP_compl)
    let f₀ : D → Y.carrier := fun x ↦ (Classical.choose x.property).2
    have hf₀_mem : ∀ x : D, (x.val, f₀ x) ∈ P := fun x ↦ by
      have hspec := Classical.choose_spec x.property
      rw [show (x.val, f₀ x) = Classical.choose x.property from Prod.ext hspec.2.symm rfl]
      exact hspec.1
    have hf₀_lip : LipschitzWith 1 f₀ := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x₁ x₂
      simpa [Subtype.dist_eq] using hP_lip _ (hf₀_mem x₁) _ (hf₀_mem x₂)
    let f : X.carrier → Y.carrier := hD_dense.extend f₀
    have hf_cont : Continuous f :=
      (hD_dense.uniformContinuous_extend hf₀_lip.uniformContinuous).continuous
    have hf_lip : LipschitzWith 1 f := by
      rw [lipschitzWith_iff_dist_le_mul]
      let C : Set (X.carrier × X.carrier) := {p | dist (f p.1) (f p.2) ≤ dist p.1 p.2}
      have hC_closed : IsClosed C :=
        isClosed_le ((hf_cont.comp continuous_fst).dist (hf_cont.comp continuous_snd))
          continuous_dist
      have hsub : D ×ˢ D ⊆ C := by
        rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
        change dist (f x₁) (f x₂) ≤ dist x₁ x₂
        have hf₁ : f x₁ = f₀ ⟨x₁, hx₁⟩ :=
          hD_dense.extend_of_ind hf₀_lip.uniformContinuous ⟨x₁, hx₁⟩
        have hf₂ : f x₂ = f₀ ⟨x₂, hx₂⟩ :=
          hD_dense.extend_of_ind hf₀_lip.uniformContinuous ⟨x₂, hx₂⟩
        rw [hf₁, hf₂]
        simpa [Subtype.dist_eq] using hf₀_lip.dist_le_mul ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      have hC_univ : C = Set.univ := by
        rw [← Set.univ_subset_iff, ← (hD_dense.prod hD_dense).closure_eq]
        exact hC_closed.closure_subset_iff.mpr hsub
      intro x₁ x₂
      have hmem : (x₁, x₂) ∈ C := hC_univ ▸ Set.mem_univ _
      simpa [C] using hmem
    have hP_graph : ∀ p ∈ P, p.2 = f p.1 := by
      rintro ⟨x, y⟩ hxy
      have hx : x ∈ D := ⟨(x, y), hxy, rfl⟩
      have hfx : f x = f₀ ⟨x, hx⟩ := hD_dense.extend_of_ind hf₀_lip.uniformContinuous ⟨x, hx⟩
      have hd : dist y (f x) ≤ dist x x := hfx ▸ hP_lip _ hxy _ (hf₀_mem ⟨x, hx⟩)
      exact dist_le_zero.mp (by simpa using hd)
    refine ⟨f, hf_lip, hf_cont.measurable, ?_⟩
    ext B hB
    rw [Measure.map_apply hf_cont.measurable hB,
      ← hπ₀_mem.measure_prod_univ (hf_cont.measurable hB),
      ← measure_inter_conull hP_compl (s := (f ⁻¹' B) ×ˢ Set.univ),
      show ((f ⁻¹' B) ×ˢ Set.univ) ∩ P = (Set.univ ×ˢ B) ∩ P by
        ext ⟨x, y⟩; constructor
        · rintro ⟨⟨hxB, _⟩, hPxy⟩; exact ⟨⟨trivial, (hP_graph _ hPxy) ▸ hxB⟩, hPxy⟩
        · rintro ⟨⟨_, hyB⟩, hPxy⟩
          have hy : y = f x := hP_graph (x, y) hPxy
          exact ⟨⟨by simpa [Set.mem_preimage, ← hy] using hyB, trivial⟩, hPxy⟩,
      measure_inter_conull hP_compl, hπ₀_mem.measure_univ_prod hB]
  · rintro ⟨f, hf_lip, hf_mp⟩
    rw [← nonpos_iff_eq_zero]
    let π_meas : Measure (X.carrier × Y.carrier) := X.space.reference.map fun x ↦ (x, f x)
    have hcp : TauCeti.IsCoupling π_meas X.space.reference Y.space.reference :=
      TauCeti.isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id _) hf_mp
    have : IsProbabilityMeasure π_meas := hcp.isProbabilityMeasure
    let π : TauCeti.Coupling X.probMeasure Y.probMeasure := ⟨⟨π_meas, inferInstance⟩, hcp⟩
    let S : Set (X.carrier × Y.carrier) := {p | p.2 = f p.1}
    have hS : IsClosed S := isClosed_eq continuous_snd (hf_lip.continuous.comp continuous_fst)
    refine (orientedBoxEDist_le_of_isClosed π hS).trans ?_
    have hdist : orientedSetDistortion S = 0 := by
      simp only [orientedSetDistortion_def, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero]
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
      change y₁ = f x₁ at h₁; change y₂ = f x₂ at h₂; subst h₁ h₂
      simpa [sub_nonpos] using hf_lip.dist_le_mul x₁ x₂
    have hmass : (π : Measure (X.carrier × Y.carrier)) S = 1 := by
      change (X.space.reference.map fun x ↦ (x, f x)) S = 1
      have hm : Measurable fun x ↦ (x, f x) := measurable_id'.prodMk hf_lip.continuous.measurable
      rw [Measure.map_apply hm hS.measurableSet]
      have hpre : (fun x ↦ (x, f x)) ⁻¹' S = Set.univ := by ext x; simp [S]
      rw [hpre, measure_univ]
    simp [hdist, hmass]

theorem orientedBoxDist_eq_zero_iff (X Y : FullProbMMSpace) :
    orientedBoxDist X Y = 0 ↔ LipschitzLe Y X := by
  rw [orientedBoxDist_def, ENNReal.toReal_eq_zero_iff]
  simp [orientedBoxEDist_ne_top X Y, orientedBoxEDist_eq_zero_iff]

/-- Characterization of vanishing Box distance:
$\Box(X, Y) = 0 \iff \mathrm{MMIso}(X, Y)$. -/
theorem boxEDist_eq_zero_iff (X Y : FullProbMMSpace) : boxEDist X Y = 0 ↔ MMIso X Y := by
  constructor
  · intro hzero
    have h1 : orientedBoxEDist X Y = 0 :=
      nonpos_iff_eq_zero.mp ((orientedBoxEDist_le_boxEDist X Y).trans_eq hzero)
    have h2 : orientedBoxEDist Y X = 0 :=
      nonpos_iff_eq_zero.mp ((orientedBoxEDist_le_boxEDist Y X).trans_eq
        ((boxEDist_comm Y X).trans hzero))
    exact lipschitzLe_antisymm
      ((orientedBoxEDist_eq_zero_iff X Y).mp h1) ((orientedBoxEDist_eq_zero_iff Y X).mp h2)
  · rintro ⟨e⟩
    rw [← nonpos_iff_eq_zero]
    let π_meas : Measure (X.carrier × Y.carrier) := X.space.reference.map fun x ↦ (x, e x)
    have hcp : TauCeti.IsCoupling π_meas X.space.reference Y.space.reference :=
      TauCeti.isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id _)
        e.measurePreserving
    have : IsProbabilityMeasure π_meas := hcp.isProbabilityMeasure
    let π : TauCeti.Coupling X.probMeasure Y.probMeasure := ⟨⟨π_meas, inferInstance⟩, hcp⟩
    let S : Set (X.carrier × Y.carrier) := {p | p.2 = e p.1}
    have hS : IsClosed S := isClosed_eq continuous_snd (e.isometry.continuous.comp continuous_fst)
    refine (boxEDist_le_of_isClosed π hS).trans ?_
    have hSne : S ≠ ∅ :=
      Set.Nonempty.ne_empty
        ⟨(Classical.arbitrary X.carrier, e (Classical.arbitrary X.carrier)), rfl⟩
    have hdist : setDistortion S = 0 := by
      simp only [setDistortion_def, hSne, ↓reduceIte, ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero]
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩
      change y₁ = e x₁ at h₁; change y₂ = e x₂ at h₂; subst h₁ h₂
      simp [e.isometry.dist_eq]
    have hmass : (π : Measure (X.carrier × Y.carrier)) S = 1 := by
      change (X.space.reference.map fun x ↦ (x, e x)) S = 1
      have hm : Measurable fun x ↦ (x, e x) :=
        measurable_id'.prodMk e.isometry.continuous.measurable
      rw [Measure.map_apply hm hS.measurableSet]
      have hpre : (fun x ↦ (x, e x)) ⁻¹' S = Set.univ := by ext x; simp [S]
      rw [hpre, measure_univ]
    simp [hdist, hmass]

theorem boxDist_eq_zero_iff (X Y : FullProbMMSpace) : boxDist X Y = 0 ↔ MMIso X Y := by
  rw [boxDist_def, ENNReal.toReal_eq_zero_iff]
  simp [boxEDist_ne_top X Y, boxEDist_eq_zero_iff]

/-- Invariance of `boxEDist` under metric measure isomorphism. -/
theorem boxEDist_eq_of_mmIso {X X' Y Y' : FullProbMMSpace} (hX : MMIso X X')
    (hY : MMIso Y Y') : boxEDist X Y = boxEDist X' Y' := by
  have h1 : boxEDist X Y ≤ boxEDist X' Y' := by
    calc boxEDist X Y ≤ boxEDist X X' + boxEDist X' Y' + boxEDist Y' Y := by
          rw [add_assoc]
          exact (boxEDist_triangle X X' Y).trans
            (add_le_add le_rfl (boxEDist_triangle X' Y' Y))
      _ = boxEDist X' Y' := by
          rw [(boxEDist_eq_zero_iff X X').mpr hX,
            (boxEDist_eq_zero_iff Y' Y).mpr (mmIso_symm hY)]
          simp
  have h2 : boxEDist X' Y' ≤ boxEDist X Y := by
    calc boxEDist X' Y' ≤ boxEDist X' X + boxEDist X Y + boxEDist Y Y' := by
          rw [add_assoc]
          exact (boxEDist_triangle X' X Y').trans
            (add_le_add le_rfl (boxEDist_triangle X Y Y'))
      _ = boxEDist X Y := by
          rw [(boxEDist_eq_zero_iff X' X).mpr (mmIso_symm hX),
            (boxEDist_eq_zero_iff Y Y').mpr hY]
          simp
  exact le_antisymm h1 h2

theorem boxDist_eq_of_mmIso {X X' Y Y' : FullProbMMSpace} (hX : MMIso X X')
    (hY : MMIso Y Y') : boxDist X Y = boxDist X' Y' := by
  simp [boxDist_def, boxEDist_eq_of_mmIso hX hY]

/-- Invariance of `orientedBoxEDist` under metric measure isomorphism. -/
theorem orientedBoxEDist_eq_of_mmIso {X X' Y Y' : FullProbMMSpace} (hX : MMIso X X')
    (hY : MMIso Y Y') : orientedBoxEDist X Y = orientedBoxEDist X' Y' := by
  have hle : ∀ {A A' B B' : FullProbMMSpace}, MMIso A A' → MMIso B B' →
      orientedBoxEDist A B ≤ orientedBoxEDist A' B' := by
    intro A A' B B' hA hB
    calc orientedBoxEDist A B
        ≤ orientedBoxEDist A A' + orientedBoxEDist A' B' + orientedBoxEDist B' B := by
          rw [add_assoc]
          exact (orientedBoxEDist_triangle A A' B).trans
            (add_le_add le_rfl (orientedBoxEDist_triangle A' B' B))
      _ ≤ boxEDist A A' + orientedBoxEDist A' B' + boxEDist B' B :=
          add_le_add (add_le_add (orientedBoxEDist_le_boxEDist A A') le_rfl)
            (orientedBoxEDist_le_boxEDist B' B)
      _ = orientedBoxEDist A' B' := by
          rw [(boxEDist_eq_zero_iff A A').mpr hA,
            (boxEDist_eq_zero_iff B' B).mpr (mmIso_symm hB)]
          simp
  exact le_antisymm (hle hX hY) (hle (mmIso_symm hX) (mmIso_symm hY))

theorem orientedBoxDist_eq_of_mmIso {X X' Y Y' : FullProbMMSpace} (hX : MMIso X X')
    (hY : MMIso Y Y') : orientedBoxDist X Y = orientedBoxDist X' Y' := by
  simp [orientedBoxDist_def, orientedBoxEDist_eq_of_mmIso hX hY]

/-- Invariance of `LipschitzLe` under metric measure isomorphism. -/
theorem lipschitzLe_eq_of_mmIso {Y Y' X X' : FullProbMMSpace}
    (hY : MMIso Y Y') (hX : MMIso X X') : LipschitzLe Y X = LipschitzLe Y' X' := by
  rw [← orientedBoxEDist_eq_zero_iff X Y, ← orientedBoxEDist_eq_zero_iff X' Y',
    orientedBoxEDist_eq_of_mmIso hX hY]

/-! ### Part 2: Metric Space, Lipschitz Partial Order, and Associated Pyramids on `MMClass` -/

namespace MMClass

/-- Extended Box distance lifted to $\mathcal{X}$. -/
@[expose] def boxEDist : MMClass → MMClass → ℝ≥0∞ :=
  Quotient.lift₂ MetricMeasure.boxEDist fun _ _ _ _ h₁ h₂ ↦ boxEDist_eq_of_mmIso h₁ h₂

theorem boxEDist_def (X Y : MMClass) :
    X.boxEDist Y = Quotient.lift₂ MetricMeasure.boxEDist
      (fun _ _ _ _ h₁ h₂ ↦ boxEDist_eq_of_mmIso h₁ h₂) X Y := rfl

@[simp]
theorem boxEDist_mk (X Y : FullProbMMSpace) : (mk X).boxEDist (mk Y) = MetricMeasure.boxEDist X Y :=
  rfl

/-- Real-valued Box distance lifted to $\mathcal{X}$. -/
@[expose] def boxDist : MMClass → MMClass → ℝ :=
  Quotient.lift₂ MetricMeasure.boxDist fun _ _ _ _ h₁ h₂ ↦ boxDist_eq_of_mmIso h₁ h₂

theorem boxDist_def (X Y : MMClass) :
    X.boxDist Y = Quotient.lift₂ MetricMeasure.boxDist
      (fun _ _ _ _ h₁ h₂ ↦ boxDist_eq_of_mmIso h₁ h₂) X Y := rfl

@[simp]
theorem boxDist_mk (X Y : FullProbMMSpace) : (mk X).boxDist (mk Y) = MetricMeasure.boxDist X Y :=
  rfl

theorem boxEDist_ne_top (X Y : MMClass) : X.boxEDist Y ≠ ∞ := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  exact MetricMeasure.boxEDist_ne_top A B

theorem boxDist_nonneg (X Y : MMClass) : 0 ≤ X.boxDist Y := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  exact MetricMeasure.boxDist_nonneg A B

theorem boxDist_le_one (X Y : MMClass) : X.boxDist Y ≤ 1 := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  exact MetricMeasure.boxDist_le_one A B

/-- The Box metric space structure on $\mathcal{X}$. -/
instance instMetricSpace : MetricSpace MMClass where
  dist := boxDist
  dist_self X := by
    induction X using MMClass.ind with | _ A =>
    exact MetricMeasure.boxDist_self A
  dist_comm X Y := by
    induction X using MMClass.ind with | _ A =>
    induction Y using MMClass.ind with | _ B =>
    exact MetricMeasure.boxDist_comm A B
  dist_triangle X Y Z := by
    induction X using MMClass.ind with | _ A =>
    induction Y using MMClass.ind with | _ B =>
    induction Z using MMClass.ind with | _ C =>
    exact MetricMeasure.boxDist_triangle A B C
  eq_of_dist_eq_zero {X Y} h := by
    induction X using MMClass.ind with | _ A =>
    induction Y using MMClass.ind with | _ B =>
    exact mk_eq_iff.mpr ((boxDist_eq_zero_iff A B).mp h)
  edist := boxEDist
  edist_dist X Y := by
    induction X using MMClass.ind with | _ A =>
    induction Y using MMClass.ind with | _ B =>
    simp [boxEDist_mk, boxDist_mk, MetricMeasure.boxDist_def,
      ENNReal.ofReal_toReal (MetricMeasure.boxEDist_ne_top A B)]

theorem dist_def (X Y : MMClass) : dist X Y = X.boxDist Y := rfl

@[simp]
theorem dist_mk (X Y : FullProbMMSpace) : dist (mk X) (mk Y) = MetricMeasure.boxDist X Y := rfl

theorem edist_def (X Y : MMClass) : edist X Y = X.boxEDist Y := rfl

/-- Extended oriented Box distance lifted to $\mathcal{X}$. -/
@[expose] def orientedBoxEDist : MMClass → MMClass → ℝ≥0∞ :=
  Quotient.lift₂ MetricMeasure.orientedBoxEDist
    fun _ _ _ _ h₁ h₂ ↦ orientedBoxEDist_eq_of_mmIso h₁ h₂

theorem orientedBoxEDist_def (X Y : MMClass) :
    X.orientedBoxEDist Y = Quotient.lift₂ MetricMeasure.orientedBoxEDist
      (fun _ _ _ _ h₁ h₂ ↦ orientedBoxEDist_eq_of_mmIso h₁ h₂) X Y := rfl

@[simp]
theorem orientedBoxEDist_mk (X Y : FullProbMMSpace) :
    (mk X).orientedBoxEDist (mk Y) = MetricMeasure.orientedBoxEDist X Y := rfl

/-- Real-valued oriented Box distance lifted to $\mathcal{X}$. -/
@[expose] def orientedBoxDist : MMClass → MMClass → ℝ :=
  Quotient.lift₂ MetricMeasure.orientedBoxDist
    fun _ _ _ _ h₁ h₂ ↦ orientedBoxDist_eq_of_mmIso h₁ h₂

theorem orientedBoxDist_def (X Y : MMClass) :
    X.orientedBoxDist Y = Quotient.lift₂ MetricMeasure.orientedBoxDist
      (fun _ _ _ _ h₁ h₂ ↦ orientedBoxDist_eq_of_mmIso h₁ h₂) X Y := rfl

@[simp]
theorem orientedBoxDist_mk (X Y : FullProbMMSpace) :
    (mk X).orientedBoxDist (mk Y) = MetricMeasure.orientedBoxDist X Y := rfl

theorem orientedBoxDist_nonneg (X Y : MMClass) : 0 ≤ X.orientedBoxDist Y := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  exact MetricMeasure.orientedBoxDist_nonneg A B

theorem orientedBoxDist_le_one (X Y : MMClass) : X.orientedBoxDist Y ≤ 1 := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  exact MetricMeasure.orientedBoxDist_le_one A B

/-- Gromov's Lipschitz partial order on $\mathcal{X}$, where $Y \le X$ means $Y \prec X$. -/
instance instPartialOrder : PartialOrder MMClass where
  le := Quotient.lift₂ LipschitzLe fun _ _ _ _ h₁ h₂ ↦ lipschitzLe_eq_of_mmIso h₁ h₂
  le_refl X := by
    induction X using MMClass.ind with | _ A =>
    exact lipschitzLe_refl A
  le_trans X Y Z h₁ h₂ := by
    induction X using MMClass.ind with | _ A =>
    induction Y using MMClass.ind with | _ B =>
    induction Z using MMClass.ind with | _ C =>
    exact lipschitzLe_trans h₁ h₂
  le_antisymm X Y h₁ h₂ := by
    induction X using MMClass.ind with | _ A =>
    induction Y using MMClass.ind with | _ B =>
    exact mk_eq_iff.mpr
      (lipschitzLe_antisymm (show LipschitzLe B A from h₂) (show LipschitzLe A B from h₁))

@[simp]
theorem mk_le_mk_iff {Y X : FullProbMMSpace} : mk Y ≤ mk X ↔ LipschitzLe Y X := Iff.rfl

theorem point_le (X : MMClass) : point ≤ X := by
  induction X using MMClass.ind with | _ A =>
  exact lipschitzLe_point A

theorem orientedBoxDist_le_boxDist (X Y : MMClass) : X.orientedBoxDist Y ≤ dist X Y := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  exact MetricMeasure.orientedBoxDist_le_boxDist A B

theorem orientedBoxDist_triangle (X Y Z : MMClass) :
    X.orientedBoxDist Z ≤ X.orientedBoxDist Y + Y.orientedBoxDist Z := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  induction Z using MMClass.ind with | _ C =>
  exact MetricMeasure.orientedBoxDist_triangle A B C

theorem orientedBoxDist_eq_zero_iff (X Y : MMClass) : X.orientedBoxDist Y = 0 ↔ Y ≤ X := by
  induction X using MMClass.ind with | _ A =>
  induction Y using MMClass.ind with | _ B =>
  exact MetricMeasure.orientedBoxDist_eq_zero_iff A B

/-- Oriented Box distance is $1$-Lipschitz in both arguments with respect to the Box metric. -/
theorem orientedBoxDist_sub_abs_le_boxDist (X₁ X₂ Y₁ Y₂ : MMClass) :
    |X₁.orientedBoxDist Y₁ - X₂.orientedBoxDist Y₂| ≤ dist X₁ X₂ + dist Y₁ Y₂ := by
  have hle : ∀ A₁ A₂ B₁ B₂ : MMClass,
      A₁.orientedBoxDist B₁ - A₂.orientedBoxDist B₂ ≤ dist A₁ A₂ + dist B₁ B₂ := by
    intro A₁ A₂ B₁ B₂
    have h1 : A₁.orientedBoxDist B₁ ≤
        A₁.orientedBoxDist A₂ + A₂.orientedBoxDist B₂ + B₂.orientedBoxDist B₁ := by
      rw [add_assoc]
      exact (orientedBoxDist_triangle A₁ A₂ B₁).trans
        (add_le_add le_rfl (orientedBoxDist_triangle A₂ B₂ B₁))
    have h2 : A₁.orientedBoxDist A₂ ≤ dist A₁ A₂ := orientedBoxDist_le_boxDist A₁ A₂
    have h3 : B₂.orientedBoxDist B₁ ≤ dist B₁ B₂ :=
      (orientedBoxDist_le_boxDist B₂ B₁).trans_eq (dist_comm B₂ B₁)
    linarith
  exact abs_sub_le_iff.mpr ⟨hle X₁ X₂ Y₁ Y₂,
    by simpa only [dist_comm X₂ X₁, dist_comm Y₂ Y₁] using hle X₂ X₁ Y₂ Y₁⟩

/-- The associated pyramid $\mathcal{P}_X = \{Y \in \mathcal{X} \mid Y \prec X\}$. -/
@[expose] def associatedPyramid (X : MMClass) : Set MMClass :=
  {Y | Y ≤ X}

theorem associatedPyramid_def (X : MMClass) : X.associatedPyramid = {Y | Y ≤ X} := rfl

@[simp]
theorem mem_associatedPyramid_iff {X Y : MMClass} : Y ∈ X.associatedPyramid ↔ Y ≤ X := Iff.rfl

theorem mem_associatedPyramid_self (X : MMClass) : X ∈ X.associatedPyramid :=
  le_refl X

/-- Every associated pyramid $\mathcal{P}_X$ is closed in $(\mathcal{X}, \Box)$. -/
theorem isClosed_associatedPyramid (X : MMClass) : IsClosed X.associatedPyramid := by
  have hcont : Continuous fun Y : MMClass ↦ X.orientedBoxDist Y := by
    rw [Metric.continuous_iff]
    intro Y ε hε
    refine ⟨ε, hε, fun {Y'} hY' ↦ ?_⟩
    rw [Real.dist_eq]
    calc |X.orientedBoxDist Y' - X.orientedBoxDist Y|
        ≤ dist X X + dist Y' Y := orientedBoxDist_sub_abs_le_boxDist X X Y' Y
      _ < ε := by simpa [dist_self] using hY'
  have hpre : X.associatedPyramid = (fun Y : MMClass ↦ X.orientedBoxDist Y) ⁻¹' {0} := by
    ext Y
    simp [orientedBoxDist_eq_zero_iff]
  rw [hpre]
  exact isClosed_singleton.preimage hcont

end MMClass

end MetricMeasure
