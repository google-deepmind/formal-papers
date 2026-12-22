module

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Function Graphs, One-Sided Lipschitz Bounds, and Euclidean Component Identities

This module establishes foundational graph dimension theory in metric and pseudometric spaces:
one-sided Lipschitz and anti-Lipschitz bounds for Hausdorff and box-counting dimensions, API
for Mathlib's `Set.graphOn` with projection and Lipschitz invariance bounds, $L^2$-to-max product
bi-Lipschitz equivalence, and Euclidean coordinate and linear-combination graph dimension
identities in `EuclideanSpace ℝ (Fin M)`.

## Main declarations

- `AntilipschitzOnWith.le_dimH_image`, `BiLipschitzOnWith.dimH_image`,
  `AntilipschitzOnWith.upperBoxDim_le_image`,
  `LipschitzOnWith.lowerBoxDim_image_le`, `AntilipschitzOnWith.lowerBoxDim_le_image`:
  one-sided and bi-Lipschitz subset dimension bounds.
- `MeasureTheory.graphOn_mono`, `MeasureTheory.isCompact_graphOn`,
  `MeasureTheory.graphOn_Icc_compact`, `MeasureTheory.dimH_le_dimH_graphOn`,
  `MeasureTheory.packingDim_le_packingDim_graphOn`,
  `MeasureTheory.lowerBoxDim_le_lowerBoxDim_graphOn`,
  `MeasureTheory.upperBoxDim_le_upperBoxDim_graphOn`, `MeasureTheory.one_le_dimH_graphOn_Icc`,
  `MeasureTheory.biLipschitzOnWith_graphMk_of_lipschitzOnWith`,
  `MeasureTheory.dimH_graphOn_of_lipschitzOnWith`,
  `MeasureTheory.upperBoxDim_graphOn_of_lipschitzOnWith`,
  `MeasureTheory.biLipschitzWith_toLp_prod`: graph API, projection bounds, and $L^2$ equivalence.
- `MeasureTheory.dimH_graphOn_coord_le`, `MeasureTheory.packingDim_graphOn_coord_le`,
  `MeasureTheory.lowerBoxDim_graphOn_coord_le`, `MeasureTheory.upperBoxDim_graphOn_coord_le`,
  `MeasureTheory.biLipschitzOnWith_graphOn_to_coord`,
  `MeasureTheory.biLipschitzOnWith_graphOn_coord_to_sum`, `MeasureTheory.dimH_graphOn_eq_coord`,
  `MeasureTheory.dimH_graphOn_sum_eq_coord`: component and sum graph dimension identities.

## References

* Manuj Verma, Amit Priyadarshi, Saurabh Verma, *Vector-valued fractal functions: Fractal
  dimension and Fractional calculus*, arXiv:2205.00892 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

section OneSidedLipschitz

variable {X Y : Type*}

/-- An anti-Lipschitz map on $s \subseteq X$ does not decrease Hausdorff dimension. -/
theorem AntilipschitzOnWith.le_dimH_image [EMetricSpace X] [EMetricSpace Y]
    {K : ℝ≥0} {f : X → Y} {s : Set X} (hf : AntilipschitzOnWith K f s) :
    dimH s ≤ dimH (f '' s) := by
  have hle := (antilipschitzOnWith_iff_restrict.mp hf).le_dimH_image (univ : Set s)
  have hf_img : s.domRestrict f '' univ = f '' s := by ext y; simp [Set.domRestrict]
  rw [hf_img] at hle
  calc dimH s = dimH ((Subtype.val : s → X) '' univ) := by rw [Subtype.coe_image_univ]
    _ = dimH (univ : Set s) := isometry_subtypeVal.dimH_image univ
    _ ≤ dimH (f '' s) := hle

/-- A $(K_1, K_2)$-bi-Lipschitz map on $s \subseteq X$ preserves Hausdorff dimension. -/
theorem BiLipschitzOnWith.dimH_image [EMetricSpace X] [EMetricSpace Y]
    {K₁ K₂ : ℝ≥0} {f : X → Y} {s : Set X} (hf : BiLipschitzOnWith K₁ K₂ f s) :
    dimH (f '' s) = dimH s :=
  le_antisymm hf.lipschitzOnWith.dimH_image_le hf.antilipschitzOnWith.le_dimH_image

section BoxOneSided

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma upperBoxDim_eq_zero_of_dist_zero {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (h0 : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) : Metric.upperBoxDim S = 0 := by
  refine le_antisymm ?_ zero_le
  suffices hB : Metric.HasBoxScaling 1 0 S by
    simpa only [ENNReal.coe_zero] using Metric.upperBoxDim_le_of_hasBoxScaling hB
  refine ⟨Metric.isBounded_iff.mpr ⟨0, fun x hx y hy ↦ (h0 x hx y hy).le⟩, fun ε _ _ ↦ ?_⟩
  have hed : Metric.ediam S ≤ ε :=
    (Metric.ediam_le fun a ha b hb ↦ by rw [edist_dist, h0 a ha b hb, ENNReal.ofReal_zero]).trans
      zero_le
  simpa using ENat.toENNReal_mono (Metric.coveringNumber_le_one_of_ediam_le hed)

private lemma isBounded_image_of_lipschitzOnWith {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith K f s) (hs : Bornology.IsBounded s) : Bornology.IsBounded (f '' s) := by
  rcases Metric.isBounded_iff.mp hs with ⟨D, hD⟩
  refine Metric.isBounded_iff.mpr ⟨K * max D 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K.coe_nonneg)

private lemma isBounded_of_antilipschitzOnWith {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : AntilipschitzOnWith K f s) (hfs : Bornology.IsBounded (f '' s)) :
    Bornology.IsBounded s := by
  rcases Metric.isBounded_iff.mp hfs with ⟨D, hD⟩
  refine Metric.isBounded_iff.mpr ⟨K * max D 0, fun x hx y hy ↦ (hf.le_mul_dist hx hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans (le_max_left D 0)) K.coe_nonneg

private lemma hasBoxScaling_transfer {A' : Set Y} {B' : Set X} {C s k : ℝ≥0}
    (hk1 : (1 : ℝ≥0) ≤ k) (hA'_bdd : Bornology.IsBounded A') (hB : Metric.HasBoxScaling C s B')
    (hcov : ∀ ε' : ℝ≥0, 0 < ε' → Metric.coveringNumber (k * ε') A' ≤ Metric.coveringNumber ε' B') :
    Metric.HasBoxScaling (C * k ^ (s : ℝ)) s A' := by
  refine ⟨hA'_bdd, fun ε hε0 hε1 ↦ ?_⟩
  have hk_pos : 0 < k := zero_lt_one.trans_le hk1
  let ε' : ℝ≥0 := ε / k
  have hε_eq : ε = k * ε' := by
    dsimp [ε']; ext; push_cast
    exact (mul_div_cancel₀ (ε : ℝ) (NNReal.coe_pos.mpr hk_pos).ne').symm
  have hscale : C * ε'⁻¹ ^ (s : ℝ) = (C * k ^ (s : ℝ)) * ε⁻¹ ^ (s : ℝ) := by
    dsimp [ε']; rw [inv_div, div_eq_mul_inv, NNReal.mul_rpow, ← mul_assoc]
  have hcov' := hcov ε' (div_pos hε0 hk_pos); rw [← hε_eq] at hcov'
  exact (ENat.toENNReal_mono hcov').trans
    ((hB.2 (div_pos hε0 hk_pos) ((div_le_self zero_le hk1).trans hε1)).trans_eq
      (congrArg ENNReal.ofNNReal hscale))

private lemma hasLowerBoxScaling_transfer {A' : Set Y} {B' : Set X} {C s k : ℝ≥0}
    (hk : 0 < k) (hA'_bdd : Bornology.IsBounded A') (hB : Metric.HasLowerBoxScaling C s B')
    (hcov : ∀ ε' : ℝ≥0, 0 < ε' → Metric.coveringNumber (k * ε') A' ≤ Metric.coveringNumber ε' B') :
    Metric.HasLowerBoxScaling (k ^ (s : ℝ) * C) s A' := by
  refine ⟨hA'_bdd, fun δ hδ ↦ ?_⟩
  obtain ⟨ε', hε'0, hε'δ, hcov'⟩ := hB.2 (div_pos hδ hk)
  have hscale : C * ε'⁻¹ ^ (s : ℝ) = (k ^ (s : ℝ) * C) * (k * ε')⁻¹ ^ (s : ℝ) := by
    rw [mul_inv, NNReal.mul_rpow, NNReal.inv_rpow, NNReal.inv_rpow]
    calc C * (ε' ^ (s : ℝ))⁻¹ = 1 * (C * (ε' ^ (s : ℝ))⁻¹) := (one_mul _).symm
      _ = (k ^ (s : ℝ) * (k ^ (s : ℝ))⁻¹) * (C * (ε' ^ (s : ℝ))⁻¹) := by
          rw [mul_inv_cancel₀ (NNReal.rpow_pos hk).ne']
      _ = (k ^ (s : ℝ) * C) * ((k ^ (s : ℝ))⁻¹ * (ε' ^ (s : ℝ))⁻¹) := by ring
  exact ⟨k * ε', mul_pos hk hε'0,
    (mul_le_mul_of_nonneg_left hε'δ zero_le).trans_eq (mul_div_cancel₀ δ hk.ne'),
    (ENat.toENNReal_mono (hcov ε' hε'0)).trans
      (hcov'.trans_eq (congrArg ENNReal.ofNNReal hscale))⟩

/-- A Lipschitz map on $s \subseteq X$ does not increase upper box-counting dimension. -/
private lemma LipschitzOnWith.upperBoxDim_image_le {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith K f s) : Metric.upperBoxDim (f '' s) ≤ Metric.upperBoxDim s := by
  by_cases hK0 : K = 0
  · subst hK0
    refine (upperBoxDim_eq_zero_of_dist_zero ?_).trans_le zero_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact le_antisymm (by simpa using hf.dist_le_mul x hx y hy) dist_nonneg
  · by_cases hs_bdd : Bornology.IsBounded s
    · have hfL : LipschitzOnWith (max K 1) f s := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
        (hf.dist_le_mul x hx y hy).trans
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left K 1)) dist_nonneg)
      rw [Metric.upperBoxDim_def s]
      refine le_iInf₂ fun d ⟨C, hC⟩ ↦ Metric.upperBoxDim_le_of_hasBoxScaling
        (hasBoxScaling_transfer (le_max_right K 1) (isBounded_image_of_lipschitzOnWith hf hs_bdd)
          hC fun ε' _ ↦ Metric.coveringNumber_image_le_of_lipschitzOnWith hfL)
    · rw [Metric.upperBoxDim_eq_top_of_not_isBounded hs_bdd]; exact le_top

/-- An anti-Lipschitz map on $s \subseteq X$ does not decrease upper box-counting dimension. -/
theorem AntilipschitzOnWith.upperBoxDim_le_image {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : AntilipschitzOnWith K f s) : Metric.upperBoxDim s ≤ Metric.upperBoxDim (f '' s) := by
  by_cases hK0 : K = 0
  · subst hK0
    exact (upperBoxDim_eq_zero_of_dist_zero fun x hx y hy ↦
      le_antisymm (by simpa using hf.le_mul_dist hx hy) dist_nonneg).trans_le zero_le
  · by_cases hfs_bdd : Bornology.IsBounded (f '' s)
    · rw [Metric.upperBoxDim_def (f '' s)]
      refine le_iInf₂ fun d ⟨C, hC⟩ ↦ Metric.upperBoxDim_le_of_hasBoxScaling
        (hasBoxScaling_transfer (le_max_right K 1) (isBounded_of_antilipschitzOnWith hf hfs_bdd)
          hC fun ε' _ ↦ Metric.coveringNumber_le_image_of_antilipschitzOnWith
            (hf.mono_const (le_max_left K 1)))
    · rw [Metric.upperBoxDim_eq_top_of_not_isBounded hfs_bdd]; exact le_top

/-- A Lipschitz map on $s \subseteq X$ does not increase lower box-counting dimension. -/
theorem LipschitzOnWith.lowerBoxDim_image_le {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith K f s) : Metric.lowerBoxDim (f '' s) ≤ Metric.lowerBoxDim s := by
  by_cases hK0 : K = 0
  · subst hK0
    refine ((Metric.lowerBoxDim_le_upperBoxDim (f '' s)).trans_eq
      (upperBoxDim_eq_zero_of_dist_zero ?_)).trans zero_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact le_antisymm (by simpa using hf.dist_le_mul x hx y hy) dist_nonneg
  · by_cases hs_bdd : Bornology.IsBounded s
    · rw [Metric.lowerBoxDim_def s]
      refine le_iInf₂ fun d ⟨C, hC⟩ ↦ Metric.lowerBoxDim_le_of_hasLowerBoxScaling
        (hasLowerBoxScaling_transfer (pos_iff_ne_zero.mpr hK0)
          (isBounded_image_of_lipschitzOnWith hf hs_bdd) hC fun ε' _ ↦
            Metric.coveringNumber_image_le_of_lipschitzOnWith hf)
    · rw [Metric.lowerBoxDim_eq_top_of_not_isBounded hs_bdd]; exact le_top

/-- An anti-Lipschitz map on $s \subseteq X$ does not decrease lower box-counting dimension. -/
theorem AntilipschitzOnWith.lowerBoxDim_le_image {K : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : AntilipschitzOnWith K f s) : Metric.lowerBoxDim s ≤ Metric.lowerBoxDim (f '' s) := by
  by_cases hK0 : K = 0
  · subst hK0
    exact ((Metric.lowerBoxDim_le_upperBoxDim s).trans_eq (upperBoxDim_eq_zero_of_dist_zero
      fun x hx y hy ↦ le_antisymm (by simpa using hf.le_mul_dist hx hy) dist_nonneg)).trans zero_le
  · by_cases hfs_bdd : Bornology.IsBounded (f '' s)
    · rw [Metric.lowerBoxDim_def (f '' s)]
      refine le_iInf₂ fun d ⟨C, hC⟩ ↦ Metric.lowerBoxDim_le_of_hasLowerBoxScaling
        (hasLowerBoxScaling_transfer (pos_iff_ne_zero.mpr hK0)
          (isBounded_of_antilipschitzOnWith hf hfs_bdd) hC fun ε' _ ↦
            Metric.coveringNumber_le_image_of_antilipschitzOnWith hf)
    · rw [Metric.lowerBoxDim_eq_top_of_not_isBounded hfs_bdd]; exact le_top

end BoxOneSided
end OneSidedLipschitz

namespace MeasureTheory

section FunctionGraphs

/-- Graph monotonicity in the domain subset. -/
theorem graphOn_mono {α β : Type*} (f : α → β) {s t : Set α} (hst : s ⊆ t) :
    graphOn f s ⊆ graphOn f t := fun _ h ↦
  mem_graphOn.mpr ⟨hst (mem_graphOn.mp h).1, (mem_graphOn.mp h).2⟩

/-- A continuous function on a compact set has a compact graph. -/
theorem isCompact_graphOn {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {K : Set α} (hK : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact (graphOn f K) := hK.image_of_continuousOn (continuousOn_id.prodMk hf)

/-- A function continuous on a closed interval `[a, b]` has a compact graph on `[a, b]`. -/
theorem graphOn_Icc_compact {β : Type*} [TopologicalSpace β] {f : ℝ → β} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : IsCompact (graphOn f (Icc a b)) :=
  isCompact_graphOn isCompact_Icc hf

private lemma lipschitzOnWith_one_fst_graphOn {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (f : α → β) (s : Set α) :
    LipschitzOnWith 1 (Prod.fst : α × β → α) (graphOn f s) :=
  LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_left _ _

/-- Projection lower bound for Hausdorff dimension: $\dim_{\mathrm{H}}(s) \le
\dim_{\mathrm{H}}(s.\mathrm{graphOn}\,f)$. -/
theorem dimH_le_dimH_graphOn {α β : Type*} [EMetricSpace α] [EMetricSpace β]
    (f : α → β) (s : Set α) : dimH s ≤ dimH (graphOn f s) :=
  AntilipschitzOnWith.le_dimH_image (K := 1) (f := fun x : α ↦ (x, f x)) fun _ _ _ _ ↦ by
    simp [Prod.edist_eq]

/-- Projection lower bound for packing dimension. -/
theorem packingDim_le_packingDim_graphOn {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (f : α → β) (s : Set α) :
    Metric.packingDim s ≤ Metric.packingDim (graphOn f s) := by
  simpa only [image_fst_graphOn] using (lipschitzOnWith_one_fst_graphOn f s).packingDim_image_le

/-- Projection lower bound for lower box-counting dimension. -/
theorem lowerBoxDim_le_lowerBoxDim_graphOn {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (f : α → β) (s : Set α) :
    Metric.lowerBoxDim s ≤ Metric.lowerBoxDim (graphOn f s) := by
  simpa only [image_fst_graphOn] using (lipschitzOnWith_one_fst_graphOn f s).lowerBoxDim_image_le

/-- Projection lower bound for upper box-counting dimension. -/
theorem upperBoxDim_le_upperBoxDim_graphOn {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (f : α → β) (s : Set α) :
    Metric.upperBoxDim s ≤ Metric.upperBoxDim (graphOn f s) := by
  simpa only [image_fst_graphOn] using (lipschitzOnWith_one_fst_graphOn f s).upperBoxDim_image_le

/-- For any nondegenerate interval `[a, b]` ($a < b$) and `f : ℝ → E`,
$1 \le \dim_{\mathrm{H}}(\mathrm{graphOn}\,f\,[a, b])$. -/
theorem one_le_dimH_graphOn_Icc {E : Type*} [EMetricSpace E] {f : ℝ → E} {a b : ℝ}
    (hab : a < b) : 1 ≤ dimH (graphOn f (Icc a b)) :=
  (by rw [← segment_eq_Icc hab.le]; exact (Real.dimH_segment hab.ne).symm :
    (1 : ℝ≥0∞) = dimH (Icc a b)).trans_le (dimH_le_dimH_graphOn f (Icc a b))

/-- A Lipschitz function gives a bi-Lipschitz graph map `x ↦ (x, f x)`. -/
theorem biLipschitzOnWith_graphMk_of_lipschitzOnWith {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {K : ℝ≥0} {f : α → β} {s : Set α} (hf : LipschitzOnWith K f s) :
    BiLipschitzOnWith 1 (max 1 K) (fun x : α ↦ (x, f x)) s := by
  rw [biLipschitzOnWith_iff_dist]; intro x hx y hy
  refine ⟨by rw [NNReal.coe_one, one_mul, Prod.dist_eq]; exact le_max_left _ _, ?_⟩
  rw [Prod.dist_eq, NNReal.coe_max, NNReal.coe_one, max_le_iff]
  exact ⟨le_mul_of_one_le_left dist_nonneg (le_max_left _ _),
    (hf.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩

/-- For a Lipschitz function on `s`, `dimH (graphOn f s) = dimH s`. -/
theorem dimH_graphOn_of_lipschitzOnWith {α β : Type*} [MetricSpace α] [MetricSpace β]
    {K : ℝ≥0} {f : α → β} {s : Set α} (hf : LipschitzOnWith K f s) :
    dimH (graphOn f s) = dimH s :=
  (biLipschitzOnWith_graphMk_of_lipschitzOnWith hf).dimH_image

/-- For a Lipschitz function on `s`, `upperBoxDim (graphOn f s) = upperBoxDim s`. -/
theorem upperBoxDim_graphOn_of_lipschitzOnWith {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {K : ℝ≥0} {f : α → β} {s : Set α} (hf : LipschitzOnWith K f s) :
    Metric.upperBoxDim (graphOn f s) = Metric.upperBoxDim s :=
  (biLipschitzOnWith_graphMk_of_lipschitzOnWith hf).upperBoxDim_image

/-- `WithLp.toLp 2 : α × β → WithLp 2 (α × β)` is $(1, \sqrt{2})$-bi-Lipschitz between the
max product metric and the $L^2$ product metric. -/
theorem biLipschitzWith_toLp_prod {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] :
    BiLipschitzWith 1 (Real.toNNReal (Real.sqrt 2))
      (WithLp.toLp 2 : α × β → WithLp 2 (α × β)) := by
  rw [biLipschitzWith_iff_dist]; intro p q
  have hdist2 : dist (WithLp.toLp 2 p) (WithLp.toLp 2 q) =
      Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2) := by
    rw [WithLp.prod_dist_eq_add (p := (2 : ℝ≥0∞)) (by norm_num)]; simp [Real.sqrt_eq_rpow]
  rw [hdist2, Real.coe_toNNReal _ (Real.sqrt_nonneg 2)]; refine ⟨?_, ?_⟩
  · rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
    exact ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩
  · rw [Prod.dist_eq]
    have hm1 := pow_le_pow_left₀ dist_nonneg (le_max_left (dist p.1 q.1) (dist p.2 q.2)) 2
    have hm2 := pow_le_pow_left₀ dist_nonneg (le_max_right (dist p.1 q.1) (dist p.2 q.2)) 2
    calc Real.sqrt (dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2)
        ≤ Real.sqrt (2 * (max (dist p.1 q.1) (dist p.2 q.2)) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * max (dist p.1 q.1) (dist p.2 q.2) := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (le_max_iff.mpr (Or.inl dist_nonneg))]

end FunctionGraphs

section EuclideanComponents

variable {X : Type*}

private lemma lipschitzWith_coord_graphProj [PseudoMetricSpace X] {M : ℕ} (i : Fin M) :
    LipschitzWith 1 (fun p : X × EuclideanSpace ℝ (Fin M) ↦ (p.1, p.2 i)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
    refine max_le (le_max_left _ _) ?_
    have hcoord : dist (p.2 i) (q.2 i) ≤ dist p.2 q.2 := by
      rw [Real.dist_eq, dist_eq_norm]; simpa using PiLp.norm_apply_le (p.2 - q.2) i
    exact hcoord.trans (le_max_right _ _)

private lemma image_coord_graphProj_eq {M : ℕ} (f : X → EuclideanSpace ℝ (Fin M)) (s : Set X)
    (i : Fin M) :
    (fun p : X × EuclideanSpace ℝ (Fin M) ↦ (p.1, p.2 i)) '' graphOn f s =
      graphOn (fun x ↦ f x i) s := by ext ⟨x, y⟩; simp

/-- Coordinate graph Hausdorff dimension upper bound. -/
theorem dimH_graphOn_coord_le [MetricSpace X] {M : ℕ} (f : X → EuclideanSpace ℝ (Fin M))
    (s : Set X) (i : Fin M) : dimH (graphOn (fun x ↦ f x i) s) ≤ dimH (graphOn f s) :=
  image_coord_graphProj_eq f s i ▸ (lipschitzWith_coord_graphProj i).dimH_image_le (graphOn f s)

/-- Coordinate graph packing dimension upper bound. -/
theorem packingDim_graphOn_coord_le [PseudoMetricSpace X] {M : ℕ}
    (f : X → EuclideanSpace ℝ (Fin M)) (s : Set X) (i : Fin M) :
    Metric.packingDim (graphOn (fun x ↦ f x i) s) ≤ Metric.packingDim (graphOn f s) :=
  image_coord_graphProj_eq f s i ▸
    (lipschitzWith_coord_graphProj i).lipschitzOnWith.packingDim_image_le

/-- Coordinate graph lower box-counting dimension upper bound. -/
theorem lowerBoxDim_graphOn_coord_le [PseudoMetricSpace X] {M : ℕ}
    (f : X → EuclideanSpace ℝ (Fin M)) (s : Set X) (i : Fin M) :
    Metric.lowerBoxDim (graphOn (fun x ↦ f x i) s) ≤ Metric.lowerBoxDim (graphOn f s) :=
  image_coord_graphProj_eq f s i ▸
    (lipschitzWith_coord_graphProj i).lipschitzOnWith.lowerBoxDim_image_le

/-- Coordinate graph upper box-counting dimension upper bound. -/
theorem upperBoxDim_graphOn_coord_le [PseudoMetricSpace X] {M : ℕ}
    (f : X → EuclideanSpace ℝ (Fin M)) (s : Set X) (i : Fin M) :
    Metric.upperBoxDim (graphOn (fun x ↦ f x i) s) ≤ Metric.upperBoxDim (graphOn f s) :=
  image_coord_graphProj_eq f s i ▸
    (lipschitzWith_coord_graphProj i).lipschitzOnWith.upperBoxDim_image_le

private lemma norm_euclideanSpace_le_sum_abs {M : ℕ} (v : EuclideanSpace ℝ (Fin M)) :
    ‖v‖ ≤ ∑ j : Fin M, |v j| := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ j : Fin M, |v j|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin M, ‖v j‖ ^ 2 ≤ ∑ j : Fin M, (∑ k : Fin M, |v k|) * |v j| :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs, sq]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j))
              (abs_nonneg (v j))
      _ = (∑ j : Fin M, |v j|) ^ 2 := by rw [← Finset.mul_sum, sq]
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- When all coordinates `j ≠ i` of `f : X → EuclideanSpace ℝ (Fin M)` are Lipschitz on `s`, the
projection `(x, y) ↦ (x, y i)` is bi-Lipschitz on `graphOn f s`. -/
theorem biLipschitzOnWith_graphOn_to_coord [PseudoMetricSpace X] {M : ℕ}
    {f : X → EuclideanSpace ℝ (Fin M)} {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    BiLipschitzOnWith (1 + ∑ j ∈ Finset.univ.erase i, L j) 1
      (fun p : X × EuclideanSpace ℝ (Fin M) ↦ (p.1, p.2 i)) (graphOn f s) := by
  rw [biLipschitzOnWith_iff_dist]
  rintro p hp q hq; rw [mem_graphOn] at hp hq
  refine ⟨?_, by simpa using (lipschitzWith_coord_graphProj i).dist_le_mul p q⟩
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff]
  have h1_le : (1 : ℝ) ≤ ((1 + ∑ j ∈ Finset.univ.erase i, L j : ℝ≥0) : ℝ) := by
    norm_cast; exact le_self_add
  refine ⟨(le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) h1_le), ?_⟩
  rw [dist_eq_norm, show ‖p.2 - q.2‖ = ‖f p.1 - f q.1‖ by rw [hp.2, hq.2]]
  have hterm : ∀ j : Fin M, |f p.1 j - f q.1 j| ≤ (if j = i then (1 : ℝ) else (L j : ℝ)) *
      max (dist p.1 q.1) (dist (p.2 i) (q.2 i)) := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [hp.2, hq.2, ← Real.dist_eq]
    · simp only [hj, ↓reduceIte, ← Real.dist_eq]
      exact (hL j hj |>.dist_le_mul p.1 hp.1 q.1 hq.1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (L j).coe_nonneg)
  have hcoef : (∑ j : Fin M, if j = i then (1 : ℝ) else (L j : ℝ)) =
      ((1 + ∑ j ∈ Finset.univ.erase i, L j : ℝ≥0) : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]; push_cast
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    simp [Finset.ne_of_mem_erase hj]
  calc ‖f p.1 - f q.1‖ ≤ ∑ j : Fin M, |f p.1 j - f q.1 j| := norm_euclideanSpace_le_sum_abs _
    _ ≤ ∑ j : Fin M, (if j = i then (1 : ℝ) else (L j : ℝ)) *
          max (dist p.1 q.1) (dist (p.2 i) (q.2 i)) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((1 + ∑ j ∈ Finset.univ.erase i, L j : ℝ≥0) : ℝ) *
          max (dist p.1 q.1) (dist (p.2 i) (q.2 i)) := by rw [← Finset.sum_mul, hcoef]

/-- Shear map `(x, y) ↦ (x, y + ∑ j ≠ i, f x j)` is bi-Lipschitz from `graphOn (f · i) s` onto
`graphOn (∑ j, f · j) s` when complementary coordinates are Lipschitz on `s`. -/
theorem biLipschitzOnWith_graphOn_coord_to_sum [PseudoMetricSpace X] {M : ℕ}
    {f : X → EuclideanSpace ℝ (Fin M)} {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    let Lother : ℝ≥0 := ∑ j ∈ Finset.univ.erase i, L j
    BiLipschitzOnWith (1 + Lother) (1 + Lother)
      (fun p : X × ℝ ↦ (p.1, p.2 + ∑ j ∈ Finset.univ.erase i, f p.1 j))
      (graphOn (fun x ↦ f x i) s) := by
  intro Lother
  let g : X → ℝ := fun x ↦ ∑ j ∈ Finset.univ.erase i, f x j
  have hg : LipschitzOnWith Lother g s := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq]
    calc |g x - g y| = |∑ j ∈ Finset.univ.erase i, (f x j - f y j)| := by
          simp [g, Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ Finset.univ.erase i, |f x j - f y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, (L j : ℝ) * dist x y := Finset.sum_le_sum fun j hj ↦ by
          rw [← Real.dist_eq]; exact hL j (Finset.ne_of_mem_erase hj) |>.dist_le_mul x hx y hy
      _ = (Lother : ℝ) * dist x y := by rw [← Finset.sum_mul]; push_cast [Lother]; rfl
  rw [biLipschitzOnWith_iff_dist]; rintro p hp q hq; rw [mem_graphOn] at hp hq
  have hg_dist : |g p.1 - g q.1| ≤ (Lother : ℝ) * dist p.1 q.1 := by
    simpa [Real.dist_eq] using hg.dist_le_mul p.1 hp.1 q.1 hq.1
  have h1_le : (1 : ℝ) ≤ (1 + Lother : ℝ≥0) := by norm_cast; exact le_self_add
  have hbound : ∀ u v : ℝ, |u| ≤ |v| + (Lother : ℝ) * dist p.1 q.1 →
      |u| ≤ ((1 + Lother : ℝ≥0) : ℝ) * max (dist p.1 q.1) |v| := fun u v huv ↦ by
    push_cast
    calc |u| ≤ |v| + (Lother : ℝ) * dist p.1 q.1 := huv
      _ ≤ max (dist p.1 q.1) |v| + (Lother : ℝ) * max (dist p.1 q.1) |v| :=
          add_le_add (le_max_right _ _)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) Lother.coe_nonneg)
      _ = (1 + (Lother : ℝ)) * max (dist p.1 q.1) |v| := by ring
  refine ⟨?_, ?_⟩ <;> rw [Prod.dist_eq, Prod.dist_eq, max_le_iff] <;>
    refine ⟨(le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) h1_le), ?_⟩ <;>
    rw [Real.dist_eq, Real.dist_eq]
  · have htri : |p.2 - q.2| ≤ |(p.2 + g p.1) - (q.2 + g q.1)| + |g p.1 - g q.1| := by
      rw [show p.2 - q.2 = (p.2 + g p.1 - (q.2 + g q.1)) - (g p.1 - g q.1) by ring]
      exact abs_sub _ _
    exact hbound _ _ (htri.trans (by gcongr))
  · have htri : |(p.2 + g p.1) - (q.2 + g q.1)| ≤ |p.2 - q.2| + |g p.1 - g q.1| := by
      rw [show (p.2 + g p.1) - (q.2 + g q.1) = (p.2 - q.2) + (g p.1 - g q.1) by ring]
      exact abs_add_le _ _
    exact hbound _ _ (htri.trans (by gcongr))

private lemma image_graphOn_sum_eq {M : ℕ} (f : X → EuclideanSpace ℝ (Fin M)) (s : Set X)
    (i : Fin M) :
    (fun p : X × ℝ ↦ (p.1, p.2 + ∑ j ∈ Finset.univ.erase i, f p.1 j)) ''
        graphOn (fun x ↦ f x i) s = graphOn (fun x ↦ ∑ j : Fin M, f x j) s := by
  ext ⟨x, y⟩; simp only [mem_image, mem_graphOn, Prod.ext_iff]
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨hx', hfx'⟩, hfst, hy⟩
    dsimp at hfst hfx' hy; subst hfst; rw [← hfx'] at hy
    exact ⟨hx',
      (Finset.add_sum_erase Finset.univ (fun j ↦ f x' j) (Finset.mem_univ i)).symm.trans hy⟩
  · rintro ⟨hx, rfl⟩
    refine ⟨(x, f x i), ⟨hx, rfl⟩, rfl, ?_⟩
    dsimp; exact Finset.add_sum_erase Finset.univ (fun j ↦ f x j) (Finset.mem_univ i)

/-- Hausdorff dimension equality `dimH (graphOn f s) = dimH (graphOn (f · i) s)`. -/
theorem dimH_graphOn_eq_coord [MetricSpace X] {M : ℕ} {f : X → EuclideanSpace ℝ (Fin M)}
    {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    dimH (graphOn f s) = dimH (graphOn (fun x ↦ f x i) s) :=
  image_coord_graphProj_eq f s i ▸ (biLipschitzOnWith_graphOn_to_coord hL).dimH_image.symm

/-- Packing dimension equality `packingDim (graphOn f s) = packingDim (graphOn (f · i) s)`. -/
theorem packingDim_graphOn_eq_coord [PseudoMetricSpace X] {M : ℕ}
    {f : X → EuclideanSpace ℝ (Fin M)} {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    Metric.packingDim (graphOn f s) = Metric.packingDim (graphOn (fun x ↦ f x i) s) :=
  image_coord_graphProj_eq f s i ▸ (biLipschitzOnWith_graphOn_to_coord hL).packingDim_image.symm

/-- Lower box-counting dimension equality `lowerBoxDim (graphOn f s) =
lowerBoxDim (graphOn (f · i) s)`. -/
theorem lowerBoxDim_graphOn_eq_coord [PseudoMetricSpace X] {M : ℕ}
    {f : X → EuclideanSpace ℝ (Fin M)} {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    Metric.lowerBoxDim (graphOn f s) = Metric.lowerBoxDim (graphOn (fun x ↦ f x i) s) :=
  image_coord_graphProj_eq f s i ▸ (biLipschitzOnWith_graphOn_to_coord hL).lowerBoxDim_image.symm

/-- Upper box-counting dimension equality `upperBoxDim (graphOn f s) =
upperBoxDim (graphOn (f · i) s)`. -/
theorem upperBoxDim_graphOn_eq_coord [PseudoMetricSpace X] {M : ℕ}
    {f : X → EuclideanSpace ℝ (Fin M)} {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    Metric.upperBoxDim (graphOn f s) = Metric.upperBoxDim (graphOn (fun x ↦ f x i) s) :=
  image_coord_graphProj_eq f s i ▸ (biLipschitzOnWith_graphOn_to_coord hL).upperBoxDim_image.symm

/-- Hausdorff dimension equality for `graphOn (∑ j, f · j) s` and `graphOn (f · i) s`. -/
theorem dimH_graphOn_sum_eq_coord [MetricSpace X] {M : ℕ} {f : X → EuclideanSpace ℝ (Fin M)}
    {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    dimH (graphOn (fun x ↦ ∑ j : Fin M, f x j) s) = dimH (graphOn (fun x ↦ f x i) s) :=
  image_graphOn_sum_eq f s i ▸ (biLipschitzOnWith_graphOn_coord_to_sum hL).dimH_image

/-- Packing dimension equality for `graphOn (∑ j, f · j) s` and `graphOn (f · i) s`. -/
theorem packingDim_graphOn_sum_eq_coord [PseudoMetricSpace X] {M : ℕ}
    {f : X → EuclideanSpace ℝ (Fin M)} {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    Metric.packingDim (graphOn (fun x ↦ ∑ j : Fin M, f x j) s) =
      Metric.packingDim (graphOn (fun x ↦ f x i) s) :=
  image_graphOn_sum_eq f s i ▸ (biLipschitzOnWith_graphOn_coord_to_sum hL).packingDim_image

/-- Lower box-counting dimension equality for `graphOn (∑ j, f · j) s` and `graphOn (f · i) s`. -/
theorem lowerBoxDim_graphOn_sum_eq_coord [PseudoMetricSpace X] {M : ℕ}
    {f : X → EuclideanSpace ℝ (Fin M)} {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    Metric.lowerBoxDim (graphOn (fun x ↦ ∑ j : Fin M, f x j) s) =
      Metric.lowerBoxDim (graphOn (fun x ↦ f x i) s) :=
  image_graphOn_sum_eq f s i ▸ (biLipschitzOnWith_graphOn_coord_to_sum hL).lowerBoxDim_image

/-- Upper box-counting dimension equality for `graphOn (∑ j, f · j) s` and `graphOn (f · i) s`. -/
theorem upperBoxDim_graphOn_sum_eq_coord [PseudoMetricSpace X] {M : ℕ}
    {f : X → EuclideanSpace ℝ (Fin M)} {s : Set X} {i : Fin M} {L : Fin M → ℝ≥0}
    (hL : ∀ j, j ≠ i → LipschitzOnWith (L j) (fun x ↦ f x j) s) :
    Metric.upperBoxDim (graphOn (fun x ↦ ∑ j : Fin M, f x j) s) =
      Metric.upperBoxDim (graphOn (fun x ↦ f x i) s) :=
  image_graphOn_sum_eq f s i ▸ (biLipschitzOnWith_graphOn_coord_to_sum hL).upperBoxDim_image

end EuclideanComponents

end MeasureTheory
