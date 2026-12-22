module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Piecewise Closed-Cover Gluing and Weighted Skew-Product Metric Spaces

Constructing continuous self-referential interpolants whose graphs are attractors of skew-product
iterated function systems rests on three domain-general analytical ingredients:
1. **Piecewise closed-cover gluing**: gluing an indexed family of compatible local branches
   `g : ι → X → Y` across a family of subsets `S : ι → Set X` with fallback `f₀` outside
   `⋃ i, S i` (`Set.piecewiseCover`), together with overlap-evaluation rules and relative or global
   continuity across finite and locally finite families of closed subsets.
2. **Weighted skew-product metric spaces and skew-product contractions**: the `θ`-weighted
   skew-product distance `Dynamics.weightedSkewDist θ u v = dist u.1 v.1 + θ * dist u.2 v.2` on
   `X × Y`, bi-Lipschitz comparisons with the supremum product metric, the complete metric wrapper
   `Dynamics.WeightedSkewProd X Y θ` and its underlying-pair homeomorphism
   `Dynamics.WeightedSkewProd.homeomorphProd`, the contraction factor
   `Dynamics.skewContractionFactor`, general and affine-vertical Lipschitz and strict-contraction
   theorems, and concrete positive and negative contraction witnesses for the planar shear map
   `w(x, z) = (x / 2, z / 2 + 2 x)` at `θ = 1 / 8` versus `θ = 1`.
3. **Convex-combination denominator positivity**: positivity of `1 - ∑ i, ℓ i * α i` (and strict
   sub-unit bound `|∑ i, ℓ i * α i| < 1`) over a finite index type in any strict ordered ring when
   `0 ≤ ℓ i`, `∑ i, ℓ i = 1`, and `|α i| < 1`.

## Main declarations

- `Set.piecewiseCover`, `Set.piecewiseCover_of_notMem_iUnion`, `Set.piecewiseCover_of_mem`,
  `Set.eqOn_piecewiseCover`, `Set.continuousOn_piecewiseCover_iUnion`,
  `Set.continuous_piecewiseCover_of_iUnion_eq_univ`: piecewise gluing of compatible local branches
  across indexed covers and continuity across finite closed covers.
- `Dynamics.weightedSkewDist`, `Dynamics.WeightedSkewProd`,
  `Dynamics.WeightedSkewProd.equivProd`, `Dynamics.WeightedSkewProd.homeomorphProd`: the
  `θ`-weighted skew-product distance on `X × Y`, its complete metric wrapper `X ×_θ Y` for `θ > 0`,
  and bi-Lipschitz homeomorphism with `X × Y`.
- `Dynamics.skewContractionFactor`, `Dynamics.weightedSkewDist_skewCoupling_le`,
  `Dynamics.weightedSkewDist_skewMap_le`, `Dynamics.WeightedSkewProd.lipschitzWith_skewCoupling`,
  `Dynamics.WeightedSkewProd.contractingWith_skewCoupling`,
  `Dynamics.WeightedSkewProd.lipschitzWith_skewMap`,
  `Dynamics.WeightedSkewProd.contractingWith_skewMap`: Lipschitz and strict contraction bounds for
  general and affine-vertical skew-product maps on `WeightedSkewProd`.
- `Dynamics.planarShearSkewMap`, `Dynamics.contractingWith_planarShearSkewMap_one_eighth`,
  `Dynamics.not_exists_contractingWith_planarShearSkewMap_one`,
  `Dynamics.exists_pos_and_neg_contractingWith_planarShearSkewMap`: concrete planar shear map
  strictly contracting on `ℝ ×_{1/8} ℝ` (`r = 3 / 4`) and failing strict contractivity on
  `ℝ ×_1 ℝ`.
- `Dynamics.one_sub_sum_mul_pos_of_lt_one`, `Dynamics.one_sub_sum_mul_pos_of_abs_lt_one`,
  `Dynamics.abs_sum_mul_lt_one_of_abs_lt_one`: convex-combination denominator positivity and
  sub-unit bounds in strict ordered rings.

## Source correspondence

- Section `sec:weighted-skew-prod`: module scope and analytical preliminaries for skew-product
  iterated function systems.
- Lemma `lem:piecewise-cover-gluing`: `Set.piecewiseCover`, `Set.piecewiseCover_def`,
  `Set.piecewiseCover_of_notMem_iUnion`, `Set.piecewiseCover_of_notMem`,
  `Set.piecewiseCover_of_mem`,
  `Set.eqOn_piecewiseCover`, `Set.continuousOn_piecewiseCover_iUnion_of_locallyFinite`,
  `Set.continuousOn_piecewiseCover_iUnion`, `Set.continuous_piecewiseCover_of_iUnion_eq_univ`,
  `Set.exists_continuous_piecewiseCover_fin_three`
- Definition `def:weighted-skew-prod`: `Dynamics.weightedSkewDist`, `Dynamics.weightedSkewDist_def`,
  `Dynamics.weightedSkewDist_apply`, `Dynamics.weightedSkewDist_self`,
  `Dynamics.weightedSkewDist_comm`, `Dynamics.weightedSkewDist_nonneg`,
  `Dynamics.weightedSkewDist_triangle`, `Dynamics.weightedSkewDist_eq_zero_iff`,
  `Dynamics.weightedSkewDist_le_add_mul_dist`, `Dynamics.min_mul_dist_le_weightedSkewDist`,
  `Dynamics.dist_le_max_inv_mul_weightedSkewDist`, `Dynamics.WeightedSkewProd`,
  `Dynamics.WeightedSkewProd.instNonempty`, `Dynamics.WeightedSkewProd.instInhabited`,
  `Dynamics.WeightedSkewProd.instNontrivial`, `Dynamics.WeightedSkewProd.toProd_ofProd`,
  `Dynamics.WeightedSkewProd.ofProd_toProd`, `Dynamics.WeightedSkewProd.toProd_injective`,
  `Dynamics.WeightedSkewProd.ofProd_injective`, `Dynamics.WeightedSkewProd.toProd_inj`,
  `Dynamics.WeightedSkewProd.ofProd_inj`, `Dynamics.WeightedSkewProd.equivProd`,
  `Dynamics.WeightedSkewProd.equivProd_def`,
  `Dynamics.WeightedSkewProd.instMetricSpace`, `Dynamics.WeightedSkewProd.dist_eq`,
  `Dynamics.WeightedSkewProd.dist_ofProd`, `Dynamics.WeightedSkewProd.lipschitzWith_toProd`,
  `Dynamics.WeightedSkewProd.lipschitzWith_ofProd`,
  `Dynamics.WeightedSkewProd.antilipschitzWith_toProd`,
  `Dynamics.WeightedSkewProd.antilipschitzWith_ofProd`,
  `Dynamics.WeightedSkewProd.homeomorphProd`, `Dynamics.WeightedSkewProd.homeomorphProd_def`,
  `Dynamics.WeightedSkewProd.homeomorphProd_apply`,
  `Dynamics.WeightedSkewProd.homeomorphProd_symm_apply`,
  `Dynamics.WeightedSkewProd.homeomorphProd_toEquiv`,
  `Dynamics.WeightedSkewProd.instCompleteSpace`, `Dynamics.skewContractionFactor`,
  `Dynamics.skewContractionFactor_def`, `Dynamics.skewContractionFactor_apply`,
  `Dynamics.skewContractionFactor_nonneg`, `Dynamics.skewContractionFactor_lt_one_iff`,
  `Dynamics.skewContractionFactor_lt_one`, `Dynamics.weightedSkewDist_skewCoupling_le`,
  `Dynamics.WeightedSkewProd.lipschitzWith_skewCoupling`,
  `Dynamics.WeightedSkewProd.contractingWith_skewCoupling`, `Dynamics.weightedSkewDist_skewMap_le`,
  `Dynamics.WeightedSkewProd.lipschitzWith_skewMap`,
  `Dynamics.WeightedSkewProd.contractingWith_skewMap`, `Dynamics.planarShearSkewMap`,
  `Dynamics.planarShearSkewMap_def`, `Dynamics.planarShearSkewMap_apply`,
  `Dynamics.instFactZeroLtOneEighth`,
  `Dynamics.contractingWith_planarShearSkewMap_one_eighth`,
  `Dynamics.not_exists_contractingWith_planarShearSkewMap_one`,
  `Dynamics.exists_pos_and_neg_contractingWith_planarShearSkewMap`
- Lemma `lem:one-sub-sum-mul-pos`: `Dynamics.one_sub_sum_mul_pos_of_lt_one`,
  `Dynamics.one_sub_sum_mul_pos_of_abs_lt_one`, `Dynamics.abs_sum_mul_lt_one_of_abs_lt_one`

## References

* Lai Jiang, Xiao-Hui Li, Zhen Liang, Huo-Jun Ruan, *Box dimension of the graphs of recurrent
  fractal interpolation functions*, arXiv:2510.02754 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal

/-! ### Piecewise cover gluing across closed covers -/

namespace Set

section PiecewiseCover

/-- Glue an indexed family of local branches `g : ι → X → Y` across subsets `S : ι → Set X`,
selecting `g i x` for some `i` with `x ∈ S i` when `x ∈ ⋃ i, S i` and returning the fallback value
`f₀ x` when `x ∉ ⋃ i, S i`. -/
noncomputable def piecewiseCover {ι X Y : Type*} (S : ι → Set X) (g : ι → X → Y) (f₀ : X → Y)
    (x : X) : Y := by
  classical exact if h : ∃ i, x ∈ S i then g h.choose x else f₀ x

/-- Definitional unfolding of `Set.piecewiseCover`. -/
lemma piecewiseCover_def {ι X Y : Type*} (S : ι → Set X) (g : ι → X → Y) (f₀ : X → Y)
    (x : X) :
    piecewiseCover S g f₀ x =
      @dite Y (∃ i, x ∈ S i) (Classical.propDecidable _) (fun h ↦ g h.choose x)
        (fun _ ↦ f₀ x) :=
  rfl

/-- Outside `⋃ i, S i`, `Set.piecewiseCover S g f₀` evaluates to the fallback map `f₀`. -/
@[simp]
theorem piecewiseCover_of_notMem_iUnion {ι X Y : Type*} {S : ι → Set X} {g : ι → X → Y}
    {f₀ : X → Y} {x : X} (hx : x ∉ ⋃ i, S i) :
    piecewiseCover S g f₀ x = f₀ x := by
  rw [piecewiseCover_def]
  split_ifs with hex
  · exact False.elim (hx (mem_iUnion.mpr hex))
  · rfl

/-- When `x ∉ S i` for every `i`, `Set.piecewiseCover S g f₀ x` equals `f₀ x`. -/
theorem piecewiseCover_of_notMem {ι X Y : Type*} {S : ι → Set X} {g : ι → X → Y} {f₀ : X → Y}
    {x : X} (hx : ∀ i, x ∉ S i) :
    piecewiseCover S g f₀ x = f₀ x :=
  piecewiseCover_of_notMem_iUnion fun hmem ↦
    let ⟨i, hi⟩ := mem_iUnion.mp hmem
    hx i hi

/-- If the local branches `g i` agree on all pairwise overlaps `S i ∩ S j`, then
`Set.piecewiseCover S g f₀ x = g i x` for every `i` and every `x ∈ S i`. -/
theorem piecewiseCover_of_mem {ι X Y : Type*} {S : ι → Set X} {g : ι → X → Y} {f₀ : X → Y}
    {i : ι} {x : X} (h_overlap : ∀ ⦃i j x⦄, x ∈ S i → x ∈ S j → g i x = g j x) (hx : x ∈ S i) :
    piecewiseCover S g f₀ x = g i x := by
  rw [piecewiseCover_def]
  split_ifs with hex
  · exact h_overlap hex.choose_spec hx
  · exact False.elim (hex ⟨i, hx⟩)

/-- Under pairwise overlap agreement, `Set.piecewiseCover S g f₀` agrees with `g i` on `S i` for
every index `i`. -/
theorem eqOn_piecewiseCover {ι X Y : Type*} {S : ι → Set X} {g : ι → X → Y} {f₀ : X → Y}
    (h_overlap : ∀ ⦃i j x⦄, x ∈ S i → x ∈ S j → g i x = g j x) (i : ι) :
    EqOn (piecewiseCover S g f₀) (g i) (S i) :=
  fun _ hx ↦ piecewiseCover_of_mem h_overlap hx

/-- For a locally finite family `S : ι → Set X` of closed sets, if the branches `g i` agree on
pairwise overlaps and each `g i` is continuous on `S i`, then `Set.piecewiseCover S g f₀` is
continuous on `⋃ i, S i`. -/
theorem continuousOn_piecewiseCover_iUnion_of_locallyFinite {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {S : ι → Set X} {g : ι → X → Y} {f₀ : X → Y}
    (hfin : LocallyFinite S) (hS : ∀ i, IsClosed (S i))
    (h_overlap : ∀ ⦃i j x⦄, x ∈ S i → x ∈ S j → g i x = g j x)
    (hg : ∀ i, ContinuousOn (g i) (S i)) :
    ContinuousOn (piecewiseCover S g f₀) (⋃ i, S i) :=
  hfin.continuousOn_iUnion hS fun i ↦ (hg i).congr (eqOn_piecewiseCover h_overlap i)

/-- For a finite index type `ι` and closed subsets `S i` (`i : ι`), if the branches `g i` agree on
pairwise overlaps `S i ∩ S j` and each `g i` is continuous on `S i`, then
`Set.piecewiseCover S g f₀` is continuous on `⋃ i, S i`. -/
theorem continuousOn_piecewiseCover_iUnion {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite ι] {S : ι → Set X} {g : ι → X → Y} {f₀ : X → Y}
    (hS : ∀ i, IsClosed (S i))
    (h_overlap : ∀ ⦃i j x⦄, x ∈ S i → x ∈ S j → g i x = g j x)
    (hg : ∀ i, ContinuousOn (g i) (S i)) :
    ContinuousOn (piecewiseCover S g f₀) (⋃ i, S i) :=
  continuousOn_piecewiseCover_iUnion_of_locallyFinite (locallyFinite_of_finite S) hS h_overlap hg

/-- If `S : ι → Set X` is a finite closed cover of `X` (`⋃ i, S i = univ`), the branches `g i`
agree on pairwise overlaps, and each `g i` is continuous on `S i`, then
`Set.piecewiseCover S g f₀` is globally continuous. -/
theorem continuous_piecewiseCover_of_iUnion_eq_univ {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite ι] {S : ι → Set X} {g : ι → X → Y} {f₀ : X → Y}
    (hS : ∀ i, IsClosed (S i)) (hcov : ⋃ i, S i = univ)
    (h_overlap : ∀ ⦃i j x⦄, x ∈ S i → x ∈ S j → g i x = g j x)
    (hg : ∀ i, ContinuousOn (g i) (S i)) :
    Continuous (piecewiseCover S g f₀) := by
  rw [← continuousOn_univ, ← hcov]
  exact continuousOn_piecewiseCover_iUnion hS h_overlap hg

/-- Concrete three-branch closed-cover witness on `ℝ`: gluing `0` on `(-∞, 0]`, `x` on `[0, 1]`,
and `1` on `[1, ∞)` via `Set.piecewiseCover` produces a globally continuous clamping function. -/
theorem exists_continuous_piecewiseCover_fin_three :
    ∃ (S : Fin 3 → Set ℝ) (g : Fin 3 → ℝ → ℝ),
      ⋃ i, S i = univ ∧ (∀ i, IsClosed (S i)) ∧
        Continuous (piecewiseCover S g 0) ∧
        piecewiseCover S g 0 (-1) = 0 ∧
        piecewiseCover S g 0 (1 / 2) = 1 / 2 ∧
        piecewiseCover S g 0 2 = 1 := by
  let S : Fin 3 → Set ℝ
    | ⟨0, _⟩ => Iic 0
    | ⟨1, _⟩ => Icc 0 1
    | ⟨2, _⟩ => Ici 1
  let g : Fin 3 → ℝ → ℝ
    | ⟨0, _⟩ => fun _ ↦ 0
    | ⟨1, _⟩ => fun x ↦ x
    | ⟨2, _⟩ => fun _ ↦ 1
  have hcov : ⋃ i, S i = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases le_total x 0 with hx0 | hx0
    · exact ⟨0, hx0⟩
    · rcases le_total x 1 with hx1 | hx1
      · exact ⟨1, hx0, hx1⟩
      · exact ⟨2, hx1⟩
  have hcl : ∀ i, IsClosed (S i) := by
    intro i
    fin_cases i
    · exact isClosed_Iic
    · exact isClosed_Icc
    · exact isClosed_Ici
  have hg_clamp : ∀ i, ∀ x ∈ S i, g i x = min 1 (max 0 x) := by
    intro i x hx
    fin_cases i
    · have hx0 : x ≤ 0 := hx
      rw [max_eq_left hx0, min_eq_right zero_le_one]
    · rcases hx with ⟨hx0, hx1⟩
      rw [max_eq_right hx0, min_eq_right hx1]
    · have hx1 : 1 ≤ x := hx
      rw [max_eq_right (zero_le_one.trans hx1), min_eq_left hx1]
  have hover : ∀ ⦃i j : Fin 3⦄ ⦃x : ℝ⦄, x ∈ S i → x ∈ S j → g i x = g j x :=
    fun i j x hi hj ↦ (hg_clamp i x hi).trans (hg_clamp j x hj).symm
  have hcont : ∀ i, ContinuousOn (g i) (S i) := by
    intro i
    fin_cases i
    · exact continuousOn_const
    · exact continuousOn_id
    · exact continuousOn_const
  refine ⟨S, g, hcov, hcl, continuous_piecewiseCover_of_iUnion_eq_univ hcl hcov hover hcont,
    ?_, ?_, ?_⟩
  · exact piecewiseCover_of_mem hover (i := 0) (show (-1 : ℝ) ≤ 0 by norm_num)
  · exact piecewiseCover_of_mem hover (i := 1) (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  · exact piecewiseCover_of_mem hover (i := 2) (show (1 : ℝ) ≤ 2 by norm_num)

end PiecewiseCover

end Set

/-! ### Weighted skew-product metric spaces and skew-product contractions -/

namespace Dynamics

section WeightedSkewProdMetric

/-- For a weight `θ : ℝ` and types `X, Y` equipped with distance functions, the `θ`-weighted
skew-product distance on `X × Y` is
`d_θ((x₁, y₁), (x₂, y₂)) = dist x₁ x₂ + θ * dist y₁ y₂`. -/
def weightedSkewDist {X Y : Type*} [Dist X] [Dist Y] (θ : ℝ) (u v : X × Y) : ℝ :=
  dist u.1 v.1 + θ * dist u.2 v.2

/-- Definitional unfolding of `Dynamics.weightedSkewDist`. -/
lemma weightedSkewDist_def {X Y : Type*} [Dist X] [Dist Y] (θ : ℝ) :
    weightedSkewDist (X := X) (Y := Y) θ = fun u v ↦ dist u.1 v.1 + θ * dist u.2 v.2 :=
  rfl

@[simp, grind =]
lemma weightedSkewDist_apply {X Y : Type*} [Dist X] [Dist Y] (θ : ℝ) (u v : X × Y) :
    weightedSkewDist θ u v = dist u.1 v.1 + θ * dist u.2 v.2 :=
  rfl

/-- Reflexivity of `Dynamics.weightedSkewDist θ` on a product of pseudometric spaces. -/
lemma weightedSkewDist_self {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (θ : ℝ)
    (u : X × Y) :
    weightedSkewDist θ u u = 0 := by
  simp only [weightedSkewDist_apply, dist_self, mul_zero, add_zero]

/-- Symmetry of `Dynamics.weightedSkewDist θ` on a product of pseudometric spaces. -/
lemma weightedSkewDist_comm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (θ : ℝ)
    (u v : X × Y) :
    weightedSkewDist θ u v = weightedSkewDist θ v u := by
  simp only [weightedSkewDist_apply, dist_comm]

/-- Nonnegativity of `Dynamics.weightedSkewDist θ` on pseudometric spaces when `0 ≤ θ`. -/
lemma weightedSkewDist_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {θ : ℝ}
    (hθ : 0 ≤ θ) (u v : X × Y) :
    0 ≤ weightedSkewDist θ u v :=
  add_nonneg dist_nonneg (mul_nonneg hθ dist_nonneg)

/-- Triangle inequality for `Dynamics.weightedSkewDist θ` on pseudometric spaces when `0 ≤ θ`. -/
lemma weightedSkewDist_triangle {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {θ : ℝ}
    (hθ : 0 ≤ θ) (u v w : X × Y) :
    weightedSkewDist θ u w ≤ weightedSkewDist θ u v + weightedSkewDist θ v w := by
  have h1 : dist u.1 w.1 ≤ dist u.1 v.1 + dist v.1 w.1 := dist_triangle u.1 v.1 w.1
  have h2 : θ * dist u.2 w.2 ≤ θ * (dist u.2 v.2 + dist v.2 w.2) :=
    mul_le_mul_of_nonneg_left (dist_triangle u.2 v.2 w.2) hθ
  simp only [weightedSkewDist_apply]
  linarith

/-- On metric spaces `X` and `Y` with `0 < θ`, `Dynamics.weightedSkewDist θ u v = 0` if and only
if `u = v`. -/
lemma weightedSkewDist_eq_zero_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y] {θ : ℝ}
    (hθ : 0 < θ) {u v : X × Y} :
    weightedSkewDist θ u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedSkewDist_self θ u⟩
  have h1 : 0 ≤ dist u.1 v.1 := dist_nonneg
  have h2 : 0 ≤ dist u.2 v.2 := dist_nonneg
  rw [weightedSkewDist_apply] at h
  have hu1 : dist u.1 v.1 = 0 := by nlinarith
  have hu2 : dist u.2 v.2 = 0 := by nlinarith
  exact Prod.ext (dist_eq_zero.mp hu1) (dist_eq_zero.mp hu2)

/-- Upper Lipschitz bound `weightedSkewDist θ u v ≤ (1 + θ) * dist u v` comparing the `θ`-weighted
skew-product distance with the supremum product distance when `0 ≤ θ`. -/
lemma weightedSkewDist_le_add_mul_dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {θ : ℝ} (hθ : 0 ≤ θ) (u v : X × Y) :
    weightedSkewDist θ u v ≤ (1 + θ) * dist u v := by
  have h1 : dist u.1 v.1 ≤ dist u v := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have h2 : dist u.2 v.2 ≤ dist u v := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  simp only [weightedSkewDist_apply]
  nlinarith

/-- Lower comparison bound `min 1 θ * dist u v ≤ weightedSkewDist θ u v` on `X × Y` when
`0 ≤ θ`. -/
lemma min_mul_dist_le_weightedSkewDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {θ : ℝ} (hθ : 0 ≤ θ) (u v : X × Y) :
    min 1 θ * dist u v ≤ weightedSkewDist θ u v := by
  have h1 : 0 ≤ dist u.1 v.1 := dist_nonneg
  have h2 : 0 ≤ dist u.2 v.2 := dist_nonneg
  have hm1 : min 1 θ ≤ 1 := min_le_left 1 θ
  have hm2 : min 1 θ ≤ θ := min_le_right 1 θ
  rw [Prod.dist_eq, weightedSkewDist_apply]
  rcases le_total (dist u.1 v.1) (dist u.2 v.2) with h12 | h21
  · rw [max_eq_right h12]
    nlinarith
  · rw [max_eq_left h21]
    nlinarith

/-- Inverse Lipschitz bound `dist u v ≤ max 1 θ⁻¹ * weightedSkewDist θ u v` from the `θ`-weighted
skew-product distance back to the supremum product distance when `0 < θ`. -/
lemma dist_le_max_inv_mul_weightedSkewDist {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {θ : ℝ} (hθ : 0 < θ) (u v : X × Y) :
    dist u v ≤ max 1 θ⁻¹ * weightedSkewDist θ u v := by
  rw [Prod.dist_eq, max_le_iff]
  have hm1 : 1 ≤ max 1 θ⁻¹ := le_max_left _ _
  have hm2 : θ⁻¹ ≤ max 1 θ⁻¹ := le_max_right _ _
  have hθ_inv : θ⁻¹ * (θ * dist u.2 v.2) = dist u.2 v.2 := inv_mul_cancel_left₀ hθ.ne' _
  have hw : 0 ≤ weightedSkewDist θ u v := weightedSkewDist_nonneg hθ.le u v
  refine ⟨?_, ?_⟩
  · calc dist u.1 v.1
        ≤ 1 * weightedSkewDist θ u v := by
          rw [weightedSkewDist_apply]
          linarith [mul_nonneg hθ.le (dist_nonneg (x := u.2) (y := v.2))]
      _ ≤ max 1 θ⁻¹ * weightedSkewDist θ u v := mul_le_mul_of_nonneg_right hm1 hw
  · calc dist u.2 v.2
        = θ⁻¹ * (θ * dist u.2 v.2) := hθ_inv.symm
      _ ≤ θ⁻¹ * weightedSkewDist θ u v :=
          mul_le_mul_of_nonneg_left
            (by rw [weightedSkewDist_apply]; linarith [dist_nonneg (x := u.1) (y := v.1)])
            (inv_pos.mpr hθ).le
      _ ≤ max 1 θ⁻¹ * weightedSkewDist θ u v := mul_le_mul_of_nonneg_right hm2 hw

/-- Type wrapper `X ×_θ Y` around `X × Y` carrying the `θ`-weighted skew-product metric
`dist u v = dist u.toProd.1 v.toProd.1 + θ * dist u.toProd.2 v.toProd.2` when `0 < θ`. -/
@[ext]
structure WeightedSkewProd (X Y : Type*) (θ : ℝ) where
  /-- Construct a point of `Dynamics.WeightedSkewProd X Y θ` from a pair in `X × Y`. -/
  ofProd ::
  /-- The underlying pair in `X × Y`. -/
  toProd : X × Y

namespace WeightedSkewProd

variable {X Y : Type*} {θ : ℝ}

/-- Nonemptiness of `WeightedSkewProd X Y θ` when `X` and `Y` are nonempty. -/
instance instNonempty [Nonempty X] [Nonempty Y] : Nonempty (WeightedSkewProd X Y θ) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  let ⟨y₀⟩ := ‹Nonempty Y›
  ⟨ofProd (x₀, y₀)⟩

/-- Default element of `WeightedSkewProd X Y θ` when `X` and `Y` are inhabited. -/
instance instInhabited [Inhabited X] [Inhabited Y] : Inhabited (WeightedSkewProd X Y θ) :=
  ⟨ofProd default⟩

@[simp]
lemma toProd_ofProd (x : X × Y) : (ofProd x : WeightedSkewProd X Y θ).toProd = x :=
  rfl

@[simp, grind =]
lemma ofProd_toProd (u : WeightedSkewProd X Y θ) : ofProd u.toProd = u :=
  rfl

/-- The projection `WeightedSkewProd.toProd : WeightedSkewProd X Y θ → X × Y` is injective. -/
lemma toProd_injective : Function.Injective (toProd (X := X) (Y := Y) (θ := θ)) :=
  fun _ _ ↦ WeightedSkewProd.ext

/-- The constructor `WeightedSkewProd.ofProd : X × Y → WeightedSkewProd X Y θ` is injective. -/
lemma ofProd_injective : Function.Injective (ofProd (X := X) (Y := Y) (θ := θ)) :=
  fun _ _ h ↦ congrArg toProd h

/-- `WeightedSkewProd X Y θ` is nontrivial whenever `X × Y` is nontrivial. -/
instance instNontrivial [Nontrivial (X × Y)] : Nontrivial (WeightedSkewProd X Y θ) :=
  ofProd_injective.nontrivial

@[simp, grind =]
lemma toProd_inj {u v : WeightedSkewProd X Y θ} : u.toProd = v.toProd ↔ u = v :=
  toProd_injective.eq_iff

@[grind =]
lemma ofProd_inj {x y : X × Y} :
    (ofProd x : WeightedSkewProd X Y θ) = ofProd y ↔ x = y :=
  ofProd_injective.eq_iff

variable (X Y θ) in
/-- Underlying-pair equivalence between `WeightedSkewProd X Y θ` and `X × Y`. -/
@[simps]
def equivProd : WeightedSkewProd X Y θ ≃ X × Y where
  toFun := toProd
  invFun := ofProd
  left_inv _ := rfl
  right_inv _ := rfl

variable (X Y θ) in
/-- Definitional unfolding of `WeightedSkewProd.equivProd`. -/
lemma equivProd_def :
    equivProd X Y θ = ⟨toProd, ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Metric space structure on `WeightedSkewProd X Y θ` induced by `weightedSkewDist θ` when
`0 < θ`. -/
noncomputable instance instMetricSpace [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] :
    MetricSpace (WeightedSkewProd X Y θ) where
  dist u v := weightedSkewDist θ u.toProd v.toProd
  dist_self u := weightedSkewDist_self θ u.toProd
  dist_comm u v := weightedSkewDist_comm θ u.toProd v.toProd
  dist_triangle u v w :=
    weightedSkewDist_triangle (Fact.out : 0 < θ).le u.toProd v.toProd w.toProd
  eq_of_dist_eq_zero h := WeightedSkewProd.ext ((weightedSkewDist_eq_zero_iff Fact.out).mp h)

/-- Distance formula on `WeightedSkewProd X Y θ` in terms of `weightedSkewDist θ`. -/
lemma dist_eq [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] (u v : WeightedSkewProd X Y θ) :
    dist u v = weightedSkewDist θ u.toProd v.toProd :=
  rfl

@[simp, grind =]
lemma dist_ofProd [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] (x y : X × Y) :
    dist (ofProd x : WeightedSkewProd X Y θ) (ofProd y) = weightedSkewDist θ x y :=
  rfl

/-- The projection `WeightedSkewProd.toProd : WeightedSkewProd X Y θ → X × Y` is Lipschitz with
constant `max 1 θ⁻¹`. -/
lemma lipschitzWith_toProd [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] :
    LipschitzWith ⟨max 1 θ⁻¹, le_trans zero_le_one (le_max_left _ _)⟩
      (toProd (X := X) (Y := Y) (θ := θ)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦
    dist_le_max_inv_mul_weightedSkewDist Fact.out u.toProd v.toProd

/-- The constructor `WeightedSkewProd.ofProd : X × Y → WeightedSkewProd X Y θ` is Lipschitz with
constant `1 + θ`. -/
lemma lipschitzWith_ofProd [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] :
    LipschitzWith ⟨1 + θ, by linarith [(Fact.out : 0 < θ)]⟩
      (ofProd (X := X) (Y := Y) (θ := θ)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦
    weightedSkewDist_le_add_mul_dist (Fact.out : 0 < θ).le u v

/-- The projection `WeightedSkewProd.toProd : WeightedSkewProd X Y θ → X × Y` is anti-Lipschitz
with constant `1 + θ`. -/
lemma antilipschitzWith_toProd [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] :
    AntilipschitzWith ⟨1 + θ, by linarith [(Fact.out : 0 < θ)]⟩
      (toProd (X := X) (Y := Y) (θ := θ)) :=
  AntilipschitzWith.of_le_mul_dist fun u v ↦
    weightedSkewDist_le_add_mul_dist (Fact.out : 0 < θ).le u.toProd v.toProd

/-- The constructor `WeightedSkewProd.ofProd : X × Y → WeightedSkewProd X Y θ` is anti-Lipschitz
with constant `max 1 θ⁻¹`. -/
lemma antilipschitzWith_ofProd [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] :
    AntilipschitzWith ⟨max 1 θ⁻¹, le_trans zero_le_one (le_max_left _ _)⟩
      (ofProd (X := X) (Y := Y) (θ := θ)) :=
  AntilipschitzWith.of_le_mul_dist fun x y ↦
    dist_le_max_inv_mul_weightedSkewDist Fact.out x y

variable (X Y θ) in
/-- Bi-Lipschitz homeomorphism between `WeightedSkewProd X Y θ` and `X × Y` when `0 < θ`. -/
noncomputable def homeomorphProd [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] :
    WeightedSkewProd X Y θ ≃ₜ X × Y where
  toEquiv := equivProd X Y θ
  continuous_toFun := lipschitzWith_toProd.continuous
  continuous_invFun := lipschitzWith_ofProd.continuous

variable (X Y θ) in
/-- Definitional unfolding of `WeightedSkewProd.homeomorphProd`. -/
lemma homeomorphProd_def [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] :
    homeomorphProd X Y θ =
      ⟨equivProd X Y θ, lipschitzWith_toProd.continuous, lipschitzWith_ofProd.continuous⟩ :=
  rfl

@[simp, grind =]
lemma homeomorphProd_apply [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)]
    (u : WeightedSkewProd X Y θ) :
    homeomorphProd X Y θ u = u.toProd :=
  rfl

@[simp, grind =]
lemma homeomorphProd_symm_apply [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] (x : X × Y) :
    (homeomorphProd X Y θ).symm x = ofProd x :=
  rfl

@[simp]
lemma homeomorphProd_toEquiv [MetricSpace X] [MetricSpace Y] [Fact (0 < θ)] :
    (homeomorphProd X Y θ).toEquiv = equivProd X Y θ :=
  rfl

/-- Completeness of `WeightedSkewProd X Y θ` when `X` and `Y` are complete metric spaces and
`0 < θ`. -/
instance instCompleteSpace [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [Fact (0 < θ)] :
    CompleteSpace (WeightedSkewProd X Y θ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_prod : CauchySeq (toProd ∘ u) :=
    lipschitzWith_toProd.uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu_prod
  exact ⟨ofProd x, (lipschitzWith_ofProd.continuous.tendsto x).comp hx⟩

end WeightedSkewProd

end WeightedSkewProdMetric

section SkewContractionFactor

/-- Contraction factor `max (c + θ * K) |α|` of a skew-product map with horizontal Lipschitz
constant `c`, vertical scaling factor `α`, weight `θ`, and perturbation Lipschitz constant `K`. -/
def skewContractionFactor (c α θ K : ℝ) : ℝ :=
  max (c + θ * K) |α|

/-- Definitional unfolding of `Dynamics.skewContractionFactor`. -/
lemma skewContractionFactor_def :
    skewContractionFactor = fun c α θ K ↦ max (c + θ * K) |α| :=
  rfl

@[simp, grind =]
lemma skewContractionFactor_apply (c α θ K : ℝ) :
    skewContractionFactor c α θ K = max (c + θ * K) |α| :=
  rfl

/-- Nonnegativity of `Dynamics.skewContractionFactor c α θ K`. -/
lemma skewContractionFactor_nonneg (c α θ K : ℝ) :
    0 ≤ skewContractionFactor c α θ K :=
  (abs_nonneg α).trans (le_max_right _ _)

/-- `Dynamics.skewContractionFactor c α θ K < 1` holds if and only if `c + θ * K < 1` and
`|α| < 1`. -/
theorem skewContractionFactor_lt_one_iff {c α θ K : ℝ} :
    skewContractionFactor c α θ K < 1 ↔ c + θ * K < 1 ∧ |α| < 1 :=
  max_lt_iff

/-- If `c + θ * K < 1` and `|α| < 1`, then `Dynamics.skewContractionFactor c α θ K < 1`. -/
theorem skewContractionFactor_lt_one {c α θ K : ℝ} (hc : c + θ * K < 1) (hα : |α| < 1) :
    skewContractionFactor c α θ K < 1 :=
  max_lt hc hα

/-- General weighted skew-product Lipschitz bound: if `dist (L x₁) (L x₂) ≤ c * dist x₁ x₂` and
`dist (F x₁ y₁) (F x₂ y₂) ≤ |α| * dist y₁ y₂ + K * dist x₁ x₂`, then for `0 ≤ θ` the skew-product
map `w(x, y) = (L x, F x y)` satisfies
`weightedSkewDist θ (w u) (w v) ≤ skewContractionFactor c α θ K * weightedSkewDist θ u v`. -/
theorem weightedSkewDist_skewCoupling_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {L : X → X} {F : X → Y → Y} {c α θ K : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ x₁ x₂ : X, dist (L x₁) (L x₂) ≤ c * dist x₁ x₂)
    (hF : ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
      dist (F x₁ y₁) (F x₂ y₂) ≤ |α| * dist y₁ y₂ + K * dist x₁ x₂)
    (u v : X × Y) :
    weightedSkewDist θ (L u.1, F u.1 u.2) (L v.1, F v.1 v.2) ≤
      skewContractionFactor c α θ K * weightedSkewDist θ u v := by
  have hm1 : c + θ * K ≤ skewContractionFactor c α θ K := le_max_left _ _
  have hm2 : |α| ≤ skewContractionFactor c α θ K := le_max_right _ _
  have hx : 0 ≤ dist u.1 v.1 := dist_nonneg
  have hy : 0 ≤ θ * dist u.2 v.2 := mul_nonneg hθ dist_nonneg
  calc weightedSkewDist θ (L u.1, F u.1 u.2) (L v.1, F v.1 v.2)
      ≤ c * dist u.1 v.1 + θ * (|α| * dist u.2 v.2 + K * dist u.1 v.1) :=
        add_le_add (hL u.1 v.1) (mul_le_mul_of_nonneg_left (hF u.1 v.1 u.2 v.2) hθ)
    _ = (c + θ * K) * dist u.1 v.1 + |α| * (θ * dist u.2 v.2) := by ring
    _ ≤ skewContractionFactor c α θ K * dist u.1 v.1 +
          skewContractionFactor c α θ K * (θ * dist u.2 v.2) :=
        add_le_add (mul_le_mul_of_nonneg_right hm1 hx) (mul_le_mul_of_nonneg_right hm2 hy)
    _ = skewContractionFactor c α θ K * weightedSkewDist θ u v := by
        rw [weightedSkewDist_apply]
        ring

/-- Lipschitz continuity of a general skew-product map `w(x, y) = (L x, F x y)` lifted to
`WeightedSkewProd X Y θ` when `0 < θ`. -/
theorem WeightedSkewProd.lipschitzWith_skewCoupling {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {L : X → X} {F : X → Y → Y} {c α θ K : ℝ} [Fact (0 < θ)]
    (hL : ∀ x₁ x₂ : X, dist (L x₁) (L x₂) ≤ c * dist x₁ x₂)
    (hF : ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
      dist (F x₁ y₁) (F x₂ y₂) ≤ |α| * dist y₁ y₂ + K * dist x₁ x₂) :
    LipschitzWith ⟨skewContractionFactor c α θ K, skewContractionFactor_nonneg c α θ K⟩
      (fun u : WeightedSkewProd X Y θ ↦
        (WeightedSkewProd.ofProd (L u.toProd.1, F u.toProd.1 u.toProd.2) :
          WeightedSkewProd X Y θ)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦
    weightedSkewDist_skewCoupling_le (Fact.out : 0 < θ).le hL hF u.toProd v.toProd

/-- Strict contractivity of a general skew-product map `w(x, y) = (L x, F x y)` lifted to
`WeightedSkewProd X Y θ` when `0 < θ`, `c + θ * K < 1`, and `|α| < 1`. -/
theorem WeightedSkewProd.contractingWith_skewCoupling {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {L : X → X} {F : X → Y → Y} {c α θ K : ℝ} [Fact (0 < θ)]
    (hc : c + θ * K < 1) (hα : |α| < 1)
    (hL : ∀ x₁ x₂ : X, dist (L x₁) (L x₂) ≤ c * dist x₁ x₂)
    (hF : ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
      dist (F x₁ y₁) (F x₂ y₂) ≤ |α| * dist y₁ y₂ + K * dist x₁ x₂) :
    ContractingWith ⟨skewContractionFactor c α θ K, skewContractionFactor_nonneg c α θ K⟩
      (fun u : WeightedSkewProd X Y θ ↦
        (WeightedSkewProd.ofProd (L u.toProd.1, F u.toProd.1 u.toProd.2) :
          WeightedSkewProd X Y θ)) :=
  ⟨skewContractionFactor_lt_one hc hα, WeightedSkewProd.lipschitzWith_skewCoupling hL hF⟩

/-- Affine-vertical weighted skew-product Lipschitz bound on `X × E`: for a real seminormed space
`E`, if `dist (L x₁) (L x₂) ≤ c * dist x₁ x₂` and `dist (Q x₁) (Q x₂) ≤ K * dist x₁ x₂`, then for
`0 ≤ θ` the map `w(x, z) = (L x, α • z + Q x)` satisfies
`weightedSkewDist θ (w u) (w v) ≤ skewContractionFactor c α θ K * weightedSkewDist θ u v`. -/
theorem weightedSkewDist_skewMap_le {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {L : X → X} {Q : X → E} {c α θ K : ℝ} (hθ : 0 ≤ θ)
    (hL : ∀ x₁ x₂ : X, dist (L x₁) (L x₂) ≤ c * dist x₁ x₂)
    (hQ : ∀ x₁ x₂ : X, dist (Q x₁) (Q x₂) ≤ K * dist x₁ x₂) (u v : X × E) :
    weightedSkewDist θ (L u.1, α • u.2 + Q u.1) (L v.1, α • v.2 + Q v.1) ≤
      skewContractionFactor c α θ K * weightedSkewDist θ u v := by
  refine weightedSkewDist_skewCoupling_le (F := fun x z ↦ α • z + Q x) (α := α) (K := K) hθ hL
    (fun x₁ x₂ y₁ y₂ ↦ ?_) u v
  have h1 : dist (α • y₁ + Q x₁) (α • y₂ + Q x₁) = |α| * dist y₁ y₂ := by
    rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have h2 : dist (α • y₂ + Q x₁) (α • y₂ + Q x₂) = dist (Q x₁) (Q x₂) := dist_add_left _ _ _
  exact (dist_triangle _ (α • y₂ + Q x₁) _).trans (by rw [h1, h2]; linarith [hQ x₁ x₂])

/-- Lipschitz continuity of an affine-vertical skew-product map `w(x, z) = (L x, α • z + Q x)`
lifted to `WeightedSkewProd X E θ` when `0 < θ`. -/
theorem WeightedSkewProd.lipschitzWith_skewMap {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : X → X} {Q : X → E} {c α θ K : ℝ} [Fact (0 < θ)]
    (hL : ∀ x₁ x₂ : X, dist (L x₁) (L x₂) ≤ c * dist x₁ x₂)
    (hQ : ∀ x₁ x₂ : X, dist (Q x₁) (Q x₂) ≤ K * dist x₁ x₂) :
    LipschitzWith ⟨skewContractionFactor c α θ K, skewContractionFactor_nonneg c α θ K⟩
      (fun u : WeightedSkewProd X E θ ↦
        (WeightedSkewProd.ofProd (L u.toProd.1, α • u.toProd.2 + Q u.toProd.1) :
          WeightedSkewProd X E θ)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦
    weightedSkewDist_skewMap_le (Fact.out : 0 < θ).le hL hQ u.toProd v.toProd

/-- Strict contractivity of an affine-vertical skew-product map `w(x, z) = (L x, α • z + Q x)`
lifted to `WeightedSkewProd X E θ` when `0 < θ`, `c + θ * K < 1`, and `|α| < 1`. -/
theorem WeightedSkewProd.contractingWith_skewMap {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : X → X} {Q : X → E} {c α θ K : ℝ} [Fact (0 < θ)]
    (hc : c + θ * K < 1) (hα : |α| < 1)
    (hL : ∀ x₁ x₂ : X, dist (L x₁) (L x₂) ≤ c * dist x₁ x₂)
    (hQ : ∀ x₁ x₂ : X, dist (Q x₁) (Q x₂) ≤ K * dist x₁ x₂) :
    ContractingWith ⟨skewContractionFactor c α θ K, skewContractionFactor_nonneg c α θ K⟩
      (fun u : WeightedSkewProd X E θ ↦
        (WeightedSkewProd.ofProd (L u.toProd.1, α • u.toProd.2 + Q u.toProd.1) :
          WeightedSkewProd X E θ)) :=
  ⟨skewContractionFactor_lt_one hc hα, WeightedSkewProd.lipschitzWith_skewMap hL hQ⟩

/-! ### Planar shear contraction and non-contraction witnesses -/

/-- The planar shear skew-product map `w(x, z) = (x / 2, z / 2 + 2 x)` lifted to
`WeightedSkewProd ℝ ℝ θ`. -/
noncomputable def planarShearSkewMap (θ : ℝ) (u : WeightedSkewProd ℝ ℝ θ) :
    WeightedSkewProd ℝ ℝ θ :=
  WeightedSkewProd.ofProd ((1 / 2 : ℝ) * u.toProd.1, (1 / 2 : ℝ) * u.toProd.2 + 2 * u.toProd.1)

/-- Definitional unfolding of `Dynamics.planarShearSkewMap`. -/
lemma planarShearSkewMap_def (θ : ℝ) :
    planarShearSkewMap θ = fun u ↦
      WeightedSkewProd.ofProd
        ((1 / 2 : ℝ) * u.toProd.1, (1 / 2 : ℝ) * u.toProd.2 + 2 * u.toProd.1) :=
  rfl

@[simp, grind =]
lemma planarShearSkewMap_apply (θ : ℝ) (u : WeightedSkewProd ℝ ℝ θ) :
    planarShearSkewMap θ u =
      WeightedSkewProd.ofProd
        ((1 / 2 : ℝ) * u.toProd.1, (1 / 2 : ℝ) * u.toProd.2 + 2 * u.toProd.1) :=
  rfl

/-- Scoped positivity fact `0 < (1 / 8 : ℝ)` equipping `WeightedSkewProd ℝ ℝ (1 / 8)` with its
weighted metric inside `namespace Dynamics`. -/
scoped instance instFactZeroLtOneEighth : Fact (0 < (1 / 8 : ℝ)) :=
  ⟨by norm_num⟩

/-- Positive contraction witness on `ℝ ×_{1/8} ℝ`: at weight `θ = 1 / 8`, the planar shear map
`w(x, z) = (x / 2, z / 2 + 2 x)` is a strict contraction with factor `r = 3 / 4 < 1`. -/
theorem contractingWith_planarShearSkewMap_one_eighth :
    ContractingWith (3 / 4 : ℝ≥0) (planarShearSkewMap (1 / 8)) := by
  have hfactor :
      (⟨skewContractionFactor (1 / 2) (1 / 2) (1 / 8) 2,
          skewContractionFactor_nonneg (1 / 2) (1 / 2) (1 / 8) 2⟩ : ℝ≥0) = (3 / 4 : ℝ≥0) := by
    ext
    norm_num [skewContractionFactor]
  rw [← hfactor]
  refine WeightedSkewProd.contractingWith_skewMap (L := fun x : ℝ ↦ (1 / 2 : ℝ) * x)
    (Q := fun x : ℝ ↦ 2 * x) (c := 1 / 2) (α := 1 / 2) (θ := 1 / 8) (K := 2)
    (by norm_num) (by norm_num) (fun x₁ x₂ ↦ ?_) (fun x₁ x₂ ↦ ?_)
  · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    norm_num
  · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    norm_num

/-- Negative contraction witness on `ℝ ×_1 ℝ`: at weight `θ = 1`, the planar shear map
`w(x, z) = (x / 2, z / 2 + 2 x)` is not a strict contraction for any `r : ℝ≥0`, since
`dist (w (1, 0)) (w (0, 0)) = 5 / 2 > 1 = dist (1, 0) (0, 0)`. -/
theorem not_exists_contractingWith_planarShearSkewMap_one :
    ¬∃ r : ℝ≥0, ContractingWith r (planarShearSkewMap 1) := by
  rintro ⟨r, hr_lt, hr_lip⟩
  let u : WeightedSkewProd ℝ ℝ 1 := WeightedSkewProd.ofProd (1, 0)
  let v : WeightedSkewProd ℝ ℝ 1 := WeightedSkewProd.ofProd (0, 0)
  have hle : dist (planarShearSkewMap 1 u) (planarShearSkewMap 1 v) ≤ (r : ℝ) * dist u v :=
    hr_lip.dist_le_mul u v
  have hduv : dist u v = 1 := by
    simp only [u, v, WeightedSkewProd.dist_ofProd, weightedSkewDist_apply, Real.dist_eq]
    norm_num
  have hdw : dist (planarShearSkewMap 1 u) (planarShearSkewMap 1 v) = 5 / 2 := by
    simp only [u, v, planarShearSkewMap_apply, WeightedSkewProd.dist_ofProd, weightedSkewDist_apply,
      Real.dist_eq]
    norm_num
  rw [hdw, hduv, mul_one] at hle
  have hr_real : (r : ℝ) < 1 := hr_lt
  linarith

/-- Combined positive and negative contraction witness on nontrivial spaces
`WeightedSkewProd ℝ ℝ θ`: `planarShearSkewMap θ` is strictly contracting at `θ = 1 / 8` and fails
strict contractivity at `θ = 1`. -/
theorem exists_pos_and_neg_contractingWith_planarShearSkewMap :
    (∃ r : ℝ≥0, Nontrivial (WeightedSkewProd ℝ ℝ (1 / 8)) ∧
      ContractingWith r (planarShearSkewMap (1 / 8))) ∧
    (Nontrivial (WeightedSkewProd ℝ ℝ 1) ∧
      ¬∃ r : ℝ≥0, ContractingWith r (planarShearSkewMap 1)) :=
  ⟨⟨3 / 4, inferInstance, contractingWith_planarShearSkewMap_one_eighth⟩,
    ⟨inferInstance, not_exists_contractingWith_planarShearSkewMap_one⟩⟩

end SkewContractionFactor

/-! ### Convex-combination denominator positivity in strict ordered rings -/

section ConvexCombinationDenominator

/-- Over a finite index type `ι` in any strict ordered ring `R`, if `0 ≤ ℓ i` for all `i`,
`∑ i, ℓ i = 1`, and `α i < 1` for all `i`, then `0 < 1 - ∑ i, ℓ i * α i`. -/
theorem one_sub_sum_mul_pos_of_lt_one {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {ℓ α : ι → R} (hℓ_nonneg : ∀ i, 0 ≤ ℓ i) (hℓ_sum : ∑ i, ℓ i = 1)
    (hα : ∀ i, α i < 1) :
    0 < 1 - ∑ i, ℓ i * α i := by
  have h_exists_pos : ∃ i : ι, 0 < ℓ i := by
    by_contra! h_all_nonpos
    have h0 : ∑ i, ℓ i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (h_all_nonpos i) (hℓ_nonneg i)
    exact zero_ne_one (h0.symm.trans hℓ_sum)
  obtain ⟨i₀, hi₀⟩ := h_exists_pos
  have h_le : ∀ i ∈ Finset.univ, ℓ i * α i ≤ ℓ i := fun i _ ↦
    mul_le_of_le_one_right (hℓ_nonneg i) (hα i).le
  have h_lt : ℓ i₀ * α i₀ < ℓ i₀ :=
    mul_lt_of_lt_one_right hi₀ (hα i₀)
  have h_sum_lt : ∑ i, ℓ i * α i < ∑ i, ℓ i :=
    Finset.sum_lt_sum h_le ⟨i₀, Finset.mem_univ i₀, h_lt⟩
  exact sub_pos.mpr (h_sum_lt.trans_eq hℓ_sum)

/-- Over a finite index type `ι` in any strict ordered ring `R`, if `0 ≤ ℓ i` for all `i`,
`∑ i, ℓ i = 1`, and `|α i| < 1` for all `i`, then `0 < 1 - ∑ i, ℓ i * α i`. -/
theorem one_sub_sum_mul_pos_of_abs_lt_one {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {ℓ α : ι → R} (hℓ_nonneg : ∀ i, 0 ≤ ℓ i) (hℓ_sum : ∑ i, ℓ i = 1)
    (hα : ∀ i, |α i| < 1) :
    0 < 1 - ∑ i, ℓ i * α i :=
  one_sub_sum_mul_pos_of_lt_one hℓ_nonneg hℓ_sum fun i ↦ (le_abs_self (α i)).trans_lt (hα i)

/-- Over a finite index type `ι` in any strict ordered ring `R`, if `0 ≤ ℓ i` for all `i`,
`∑ i, ℓ i = 1`, and `|α i| < 1` for all `i`, then `|∑ i, ℓ i * α i| < 1`. -/
theorem abs_sum_mul_lt_one_of_abs_lt_one {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {ℓ α : ι → R} (hℓ_nonneg : ∀ i, 0 ≤ ℓ i) (hℓ_sum : ∑ i, ℓ i = 1)
    (hα : ∀ i, |α i| < 1) :
    |∑ i, ℓ i * α i| < 1 := by
  have hpos : 0 < 1 - ∑ i, ℓ i * |α i| :=
    one_sub_sum_mul_pos_of_lt_one hℓ_nonneg hℓ_sum hα
  calc |∑ i, ℓ i * α i|
      ≤ ∑ i, |ℓ i * α i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ℓ i * |α i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hℓ_nonneg i)]
    _ < 1 := sub_pos.mp hpos

end ConvexCombinationDenominator

end Dynamics
