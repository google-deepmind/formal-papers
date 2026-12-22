module

public import PaperLib.Topology.Coarse.AssouadNagataDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.Topology.Coarse.EuclideanDimension
import PaperLib.Topology.Coarse.Invariance

/-!
# Open-Cover Refinement and Coarse Dimensions of Finite-Dimensional Normed Spaces

This module develops three foundational components of coarse and Assouad--Nagata dimension theory:

1. **Exact finite-value and lower-bound characterizations of `CoarseSpace.asymptoticDim`**: on any
   abstract coarse space `CoarseSpace X`, we characterize `(n : WithTop ℕ) ≤ asymptoticDim X`,
   `asymptoticDim X = (n : WithTop ℕ)`, and `asymptoticDim X = ((n + 1 : ℕ) : WithTop ℕ)` (together
   with their subset-level `asymptoticDimSet` counterparts) in terms of `HasAsymptoticDimLE` and
   `HasAsymptoticDimLESet`.
2. **Open-cover refinement and indexed `r`-disjoint characterizations on pseudometric spaces**: we
   introduce set-family open covers `Metric.IsOpenCover`, establish open-thickening lemmas for
   bounded scale-multiplicity covers, and prove both the Bell--Dranishnikov uniformly bounded
   open-cover refinement characterization
   (`CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_openCover_refines`) and the
   universe-intrinsic indexed `r`-disjoint cover characterization
   (`CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_indexed_disjoint`) of
   `HasAsymptoticDimLE` for `CoarseSpace.ofPseudoMetricSpace X`.
3. **Exact coarse and Assouad--Nagata dimensions of finite-dimensional real normed spaces**: via the
   bi-Lipschitz coordinate equivalence `Metric.continuousLinearEquivPiFinrank` onto
   `Fin (Module.finrank ℝ E) → ℝ`, we prove
   `asdim E = asdim_AN E = dim_AN E = Module.finrank ℝ E` for every finite-dimensional real normed
   space `E`, derive cardinal-rank evaluations requiring no `[FiniteDimensional ℝ E]` assumption,
   and provide a planar witness on `ℝ × ℝ` (`= 2`) alongside an infinite-dimensional sharpness
   counterexample on `ℕ →ᵇ ℝ` (`= ⊤`, whereas `Module.finrank ℝ (ℕ →ᵇ ℝ) = 0`).

## Main declarations

- `CoarseSpace.natCast_le_asymptoticDimSet_iff`, `CoarseSpace.natCast_le_asymptoticDim_iff`,
  `CoarseSpace.asymptoticDimSet_eq_natCast_iff`, `CoarseSpace.asymptoticDim_eq_natCast_iff`,
  `CoarseSpace.asymptoticDimSet_eq_natCast_succ_iff`,
  `CoarseSpace.asymptoticDim_eq_natCast_succ_iff`.
- `Metric.IsOpenCover`, `Metric.isOpenCover_def`, `Metric.isOpenCover_iff`,
  `Metric.IsOpenCover.isCoverFamily`, `Metric.IsOpenCover.isOpen`,
  `Metric.IsOpenCover.insert_empty`, `Metric.isOpenCover_image_thickening`,
  `Metric.isBoundedCover_image_thickening`, `Metric.hasPointMultiplicityLE_image_thickening`.
- `CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_openCover_refines`,
  `CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_indexed_disjoint`.
- `BiLipschitzWith.isCoarseEmbedding`, `Equiv.isCoarseEquiv_of_biLipschitzWith`,
  `ContinuousLinearEquiv.biLipschitzWith`, `ContinuousLinearEquiv.isCoarseEquiv`,
  `Metric.continuousLinearEquivPiFinrank`,
  `Metric.biLipschitzWith_continuousLinearEquivPiFinrank`,
  `Metric.isCoarseEquiv_continuousLinearEquivPiFinrank`.
- `Metric.asymptoticDim_of_finiteDimensional`,
  `Metric.asymptoticAssouadNagataDim_of_finiteDimensional`,
  `Metric.assouadNagataDim_of_finiteDimensional`,
  `Metric.asymptoticDim_eq_of_finrank_eq`, `Metric.asymptoticAssouadNagataDim_eq_of_finrank_eq`,
  `Metric.assouadNagataDim_eq_of_finrank_eq`,
  `Metric.asymptoticDim_eq_of_rank_eq`, `Metric.asymptoticAssouadNagataDim_eq_of_rank_eq`,
  `Metric.assouadNagataDim_eq_of_rank_eq`.
- `Metric.asymptoticDim_prod_real`, `Metric.asymptoticAssouadNagataDim_prod_real`,
  `Metric.assouadNagataDim_prod_real`, `Metric.piRealLinearIsometryBCF`,
  `Metric.not_finiteDimensional_boundedContinuousFunction_nat_real`,
  `Metric.asymptoticDim_boundedContinuousFunction_nat_real`,
  `Metric.asymptoticAssouadNagataDim_boundedContinuousFunction_nat_real`,
  `Metric.assouadNagataDim_boundedContinuousFunction_nat_real`,
  `Metric.asymptoticDim_boundedContinuousFunction_nat_real_ne_finrank`.

## References

* Ivan N. Mikhailov, *Calculating Gromov-Hausdorff distance by means of asymptotic dimension*,
  arXiv:2505.18158 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped NNReal BoundedContinuousFunction

universe u

/-! ### 1. Exact Finite-Value and Lower-Bound Characterizations of `asymptoticDim` -/

namespace CoarseSpace

section NatCastCharacterizations

variable {X : Type*} [CoarseSpace X]

/-- Lower-bound characterization of `asymptoticDimSet`: `(n : WithTop ℕ) ≤ asymptoticDimSet Y` holds
if and only if `¬ HasAsymptoticDimLESet m Y` for every `m < n`. -/
theorem natCast_le_asymptoticDimSet_iff {n : ℕ} {Y : Set X} :
    (n : WithTop ℕ) ≤ asymptoticDimSet Y ↔ ∀ m < n, ¬ HasAsymptoticDimLESet m Y := by
  refine ⟨fun hle m hmn hm ↦ ?_, fun h ↦ ?_⟩
  · exact hmn.not_ge (WithTop.coe_le_coe.mp (hle.trans (asymptoticDimSet_le_natCast_iff.mpr hm)))
  · cases hd : asymptoticDimSet Y with
    | top => exact le_top
    | coe m =>
      exact WithTop.coe_le_coe.mpr (le_of_not_gt fun hmn ↦
        h m hmn (asymptoticDimSet_le_natCast_iff.mp (hd ▸ le_rfl)))

/-- Lower-bound characterization of `asymptoticDim`: `(n : WithTop ℕ) ≤ asymptoticDim X` holds if
and only if `¬ HasAsymptoticDimLE m X` for every `m < n`. -/
theorem natCast_le_asymptoticDim_iff {n : ℕ} :
    (n : WithTop ℕ) ≤ asymptoticDim X ↔ ∀ m < n, ¬ HasAsymptoticDimLE m X :=
  natCast_le_asymptoticDimSet_iff (Y := Set.univ)

/-- Exact finite-value characterization of `asymptoticDimSet`: `asymptoticDimSet Y = n` holds if and
only if `HasAsymptoticDimLESet n Y` and `¬ HasAsymptoticDimLESet m Y` for every `m < n`. -/
theorem asymptoticDimSet_eq_natCast_iff {n : ℕ} {Y : Set X} :
    asymptoticDimSet Y = (n : WithTop ℕ) ↔
      HasAsymptoticDimLESet n Y ∧ ∀ m < n, ¬ HasAsymptoticDimLESet m Y :=
  le_antisymm_iff.trans (and_congr asymptoticDimSet_le_natCast_iff natCast_le_asymptoticDimSet_iff)

/-- Exact finite-value characterization of `asymptoticDim`: `asymptoticDim X = n` holds if and only
if `HasAsymptoticDimLE n X` and `¬ HasAsymptoticDimLE m X` for every `m < n`. -/
theorem asymptoticDim_eq_natCast_iff {n : ℕ} :
    asymptoticDim X = (n : WithTop ℕ) ↔
      HasAsymptoticDimLE n X ∧ ∀ m < n, ¬ HasAsymptoticDimLE m X :=
  asymptoticDimSet_eq_natCast_iff (Y := Set.univ)

/-- Successor characterization of `asymptoticDimSet`: `asymptoticDimSet Y = n + 1` holds if and only
if `HasAsymptoticDimLESet (n + 1) Y` and `¬ HasAsymptoticDimLESet n Y`. -/
theorem asymptoticDimSet_eq_natCast_succ_iff {n : ℕ} {Y : Set X} :
    asymptoticDimSet Y = ((n + 1 : ℕ) : WithTop ℕ) ↔
      HasAsymptoticDimLESet (n + 1) Y ∧ ¬ HasAsymptoticDimLESet n Y := by
  rw [asymptoticDimSet_eq_natCast_iff]
  exact and_congr_right' ⟨fun h ↦ h n (Nat.lt_succ_self n),
    fun hn m hmn hm ↦ hn (hm.mono_nat (Nat.lt_succ_iff.mp hmn))⟩

/-- Successor characterization of `asymptoticDim`: `asymptoticDim X = n + 1` holds if and only if
`HasAsymptoticDimLE (n + 1) X` and `¬ HasAsymptoticDimLE n X`. -/
theorem asymptoticDim_eq_natCast_succ_iff {n : ℕ} :
    asymptoticDim X = ((n + 1 : ℕ) : WithTop ℕ) ↔
      HasAsymptoticDimLE (n + 1) X ∧ ¬ HasAsymptoticDimLE n X :=
  asymptoticDimSet_eq_natCast_succ_iff (Y := Set.univ)

end NatCastCharacterizations

end CoarseSpace

/-! ### 2. Open Covers, Open Thickenings, and Metric Asymptotic Dimension Characterizations -/

namespace Metric

section OpenCovers

variable {X : Type*} [TopologicalSpace X]

/-- A set family `𝒰 : Set (Set X)` is an **open cover** of a topological space `X` if `𝒰` covers
`X` (`IsCoverFamily 𝒰`) and every member `U ∈ 𝒰` is open. -/
def IsOpenCover (𝒰 : Set (Set X)) : Prop :=
  IsCoverFamily 𝒰 ∧ ∀ U ∈ 𝒰, IsOpen U

/-- Definitional unfolding of `Metric.IsOpenCover`. -/
theorem isOpenCover_def (𝒰 : Set (Set X)) :
    IsOpenCover 𝒰 ↔ IsCoverFamily 𝒰 ∧ ∀ U ∈ 𝒰, IsOpen U := .rfl

@[simp, grind =] theorem isOpenCover_iff {𝒰 : Set (Set X)} :
    IsOpenCover 𝒰 ↔ IsCoverFamily 𝒰 ∧ ∀ U ∈ 𝒰, IsOpen U := .rfl

/-- Every `Metric.IsOpenCover` is a cover family of `X`. -/
theorem IsOpenCover.isCoverFamily {𝒰 : Set (Set X)} (h : IsOpenCover 𝒰) : IsCoverFamily 𝒰 :=
  h.1

/-- Every member of a `Metric.IsOpenCover` is an open subset of `X`. -/
theorem IsOpenCover.isOpen {𝒰 : Set (Set X)} (h : IsOpenCover 𝒰) {U : Set X} (hU : U ∈ 𝒰) :
    IsOpen U :=
  h.2 U hU

/-- Adjoining `∅` to an open cover preserves `Metric.IsOpenCover`. -/
theorem IsOpenCover.insert_empty {𝒰 : Set (Set X)} (h : IsOpenCover 𝒰) :
    IsOpenCover (insert ∅ 𝒰) :=
  ⟨h.1.mono (subset_insert ∅ 𝒰), fun U hU ↦ by
    rcases mem_insert_iff.mp hU with rfl | hU'
    · exact isOpen_empty
    · exact h.2 U hU'⟩

end OpenCovers

section OpenThickenings

variable {X : Type*} [PseudoMetricSpace X]

/-- Taking open `s`-thickenings (`0 < s`) of a cover family `𝒲` yields an open cover of `X`. -/
theorem isOpenCover_image_thickening {s : ℝ} (hs : 0 < s) {𝒲 : Set (Set X)} (h : IsCoverFamily 𝒲) :
    IsOpenCover (Metric.thickening s '' 𝒲) :=
  ⟨fun x ↦ let ⟨W, hW, hx⟩ := h x
    ⟨Metric.thickening s W, mem_image_of_mem _ hW, Metric.self_subset_thickening hs W hx⟩,
   by rintro _ ⟨W, _, rfl⟩; exact Metric.isOpen_thickening⟩

/-- Taking open `s`-thickenings of a uniformly `D`-bounded cover yields a uniformly `(D + 2 * s)`-
bounded cover. -/
theorem isBoundedCover_image_thickening {D s : ℝ} {𝒲 : Set (Set X)} (h : IsBoundedCover D 𝒲) :
    IsBoundedCover (D + 2 * s) (Metric.thickening s '' 𝒲) := by
  rintro _ ⟨W, hW, rfl⟩ x hx y hy
  obtain ⟨u, hu, hxu⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨v, hv, hyv⟩ := Metric.mem_thickening_iff.mp hy
  calc dist x y ≤ dist x u + dist u v + dist v y := dist_triangle4 x u v y
    _ = dist x u + dist u v + dist y v := by rw [dist_comm v y]
    _ ≤ s + D + s := add_le_add (add_le_add hxu.le (h W hW u hu v hv)) hyv.le
    _ = D + 2 * s := by ring

/-- Taking open `s`-thickenings of a cover of closed-ball `r`-multiplicity at most `m` (`s ≤ r`)
yields a family of point multiplicity at most `m`. -/
theorem hasPointMultiplicityLE_image_thickening {s r : ℝ} (hsr : s ≤ r) {m : ℕ} {𝒲 : Set (Set X)}
    (h : HasScaleMultiplicityLE r m 𝒲) :
    HasPointMultiplicityLE m (Metric.thickening s '' 𝒲) := fun x ↦ by
  have hsub : {U ∈ Metric.thickening s '' 𝒲 | x ∈ U} ⊆
      Metric.thickening s '' {W ∈ 𝒲 | (Metric.closedBall x r ∩ W).Nonempty} := by
    rintro _ ⟨⟨W, hW, rfl⟩, hx⟩
    obtain ⟨w, hw, hxw⟩ := Metric.mem_thickening_iff.mp hx
    refine ⟨W, ⟨hW, w, ?_, hw⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact hxw.le.trans hsr
  exact (Set.encard_mono hsub).trans ((Set.encard_image_le (Metric.thickening s) _).trans (h x))

end OpenThickenings

end Metric

namespace CoarseSpace

/-- **Bell--Dranishnikov open-cover refinement characterization of asymptotic dimension**: on any
pseudometric space `X` equipped with `CoarseSpace.ofPseudoMetricSpace X`, `HasAsymptoticDimLE n X`
holds if and only if every uniformly bounded open cover `𝒱` of `X` admits a uniformly bounded open
cover `𝒰` of `X` of point multiplicity at most `n + 1` refined by `𝒱`. -/
theorem hasAsymptoticDimLE_ofPseudoMetricSpace_iff_openCover_refines {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] :
    @HasAsymptoticDimLE n X (ofPseudoMetricSpace X) ↔
      ∀ 𝒱 : Set (Set X), Metric.IsOpenCover 𝒱 → (∃ D, 0 ≤ D ∧ Metric.IsBoundedCover D 𝒱) →
        ∃ D', 0 ≤ D' ∧ ∃ 𝒰 : Set (Set X),
          Metric.IsOpenCover 𝒰 ∧ Metric.IsBoundedCover D' 𝒰 ∧
          Metric.CoverRefines 𝒱 𝒰 ∧ Metric.HasPointMultiplicityLE (n + 1) 𝒰 := by
  refine ⟨fun h 𝒱 _ ⟨D, hD, h𝒱bdd⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨D₀, hD₀, 𝒲, h𝒲cov, h𝒲bdd, h𝒲mult⟩ :=
      hasAsymptoticDimLE_ofPseudoMetricSpace_iff_scaleMultiplicity.mp h (D + 2) (by linarith)
    refine ⟨D₀ + 2 * (D + 1), by linarith, insert ∅ (Metric.thickening (D + 1) '' 𝒲),
      (Metric.isOpenCover_image_thickening (by linarith) h𝒲cov).insert_empty,
      (Metric.isBoundedCover_image_thickening h𝒲bdd).insert_empty, fun V hV ↦ ?_,
      (Metric.hasPointMultiplicityLE_image_thickening (by linarith) h𝒲mult).insert_empty⟩
    rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨∅, mem_insert ∅ _, Subset.rfl⟩
    · obtain ⟨W, hW, hv₀W⟩ := h𝒲cov v₀
      refine ⟨Metric.thickening (D + 1) W, mem_insert_of_mem ∅ (mem_image_of_mem _ hW),
        fun v hv ↦ Metric.ball_subset_thickening hv₀W (D + 1) ?_⟩
      exact Metric.mem_ball.mpr ((h𝒱bdd V hV v hv v₀ hv₀).trans_lt (lt_add_one D))
  · refine hasAsymptoticDimLE_ofPseudoMetricSpace_iff_lebesgue.mpr fun r hr ↦ ?_
    let 𝒱 : Set (Set X) := insert ∅ (Set.range fun x : X ↦ Metric.ball x (r + 1))
    have h𝒱open : Metric.IsOpenCover 𝒱 := by
      refine Metric.IsOpenCover.insert_empty ⟨Metric.isCoverFamily_range.mpr fun x ↦
        ⟨x, Metric.mem_ball_self (by linarith)⟩, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact Metric.isOpen_ball
    have h𝒱bdd : Metric.IsBoundedCover (2 * (r + 1)) 𝒱 := by
      refine Metric.IsBoundedCover.insert_empty
        (Metric.isBoundedCover_range.mpr fun x y hy z hz ↦ ?_)
      calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
        _ = dist y x + dist z x := by rw [dist_comm x z]
        _ ≤ (r + 1) + (r + 1) := add_le_add (Metric.mem_ball.mp hy).le (Metric.mem_ball.mp hz).le
        _ = 2 * (r + 1) := (two_mul (r + 1)).symm
    obtain ⟨D', hD', 𝒰, _, h𝒰bdd, hRef, h𝒰mult⟩ := h 𝒱 h𝒱open ⟨2 * (r + 1), by linarith, h𝒱bdd⟩
    refine ⟨D', hD', 𝒰, h𝒰bdd, h𝒰mult, fun B ⟨x₀, hx₀⟩ hB ↦ ?_⟩
    obtain ⟨U, hU, hballU⟩ := hRef (Metric.ball x₀ (r + 1)) (mem_insert_of_mem ∅ ⟨x₀, rfl⟩)
    exact ⟨U, hU, fun y hy ↦
      hballU (Metric.mem_ball.mpr ((hB y hy x₀ hx₀).trans_lt (lt_add_one r)))⟩

/-- **Indexed `r`-disjoint cover characterization of asymptotic dimension**: for `X : Type u` with
`PseudoMetricSpace X`, `HasAsymptoticDimLE n X` holds for `CoarseSpace.ofPseudoMetricSpace X` if and
only if for every real scale `r : ℝ`, there exist `Type u` index types `ι : Fin (n + 1) → Type u`,
indexed subset families `U : ∀ i, ι i → Set X`, and `D ≥ 0` such that each `U i α` is `D`-bounded,
distinct indices in the same color class are separated by some `r' > r`, and the families jointly
cover `X`. -/
theorem hasAsymptoticDimLE_ofPseudoMetricSpace_iff_indexed_disjoint {n : ℕ} {X : Type u}
    [PseudoMetricSpace X] :
    @HasAsymptoticDimLE n X (ofPseudoMetricSpace X) ↔
      ∀ r : ℝ, ∃ (ι : Fin (n + 1) → Type u) (U : ∀ i, ι i → Set X) (D : ℝ),
        0 ≤ D ∧
        (∀ i α, ∀ x ∈ U i α, ∀ y ∈ U i α, dist x y ≤ D) ∧
        (∀ i α β, α ≠ β → ∃ r' > r, ∀ x ∈ U i α, ∀ y ∈ U i β, r' ≤ dist x y) ∧
        ∀ x : X, ∃ i α, x ∈ U i α := by
  refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
  · set r₁ : ℝ := max r 0 + 1
    have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (le_max_right r 0) (lt_add_one _)
    have hr_lt : r < r₁ := lt_of_le_of_lt (le_max_left r 0) (lt_add_one _)
    obtain ⟨D, hD, 𝒰, hBdd, hDisj, hCov⟩ :=
      hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring.mp h r₁ hr₁_pos
    refine ⟨fun i ↦ 𝒰 i, fun _ ↦ Subtype.val, D, hD,
      fun i α x hx y hy ↦ hBdd i α.val α.property x hx y hy,
      fun i α β hne ↦ ⟨r₁, hr_lt, fun x hx y hy ↦
        (hDisj i α.property β.property (fun heq ↦ hne (Subtype.ext heq)) x hx y hy).le⟩,
      fun x ↦ ?_⟩
    obtain ⟨W, hW, hxW⟩ := hCov x
    rcases mem_iUnion.mp hW with ⟨i, hi⟩
    exact ⟨i, ⟨W, hi⟩, hxW⟩
  · refine hasAsymptoticDimLE_ofPseudoMetricSpace_iff_coloring.mpr fun r hr ↦ ?_
    obtain ⟨ι, U, D, hD, hBdd, hSep, hCov⟩ := h r
    refine ⟨D, hD, fun i ↦ Set.range (U i),
      fun i ↦ Metric.isBoundedCover_range.mpr (hBdd i),
      fun i ↦ Metric.isScaleDisjointFamily_range_of_indexed fun α β hne x hx y hy ↦
        let ⟨r', hr'gt, hr'le⟩ := hSep i α β hne
        hr'gt.trans_le (hr'le x hx y hy),
      fun x ↦ ?_⟩
    obtain ⟨i, α, hx⟩ := hCov x
    exact ⟨U i α, mem_iUnion.mpr ⟨i, α, rfl⟩, hx⟩

end CoarseSpace

/-! ### 3. Bi-Lipschitz Coordinate Equivalence and Normed-Space Coarse Dimensions -/

section BiLipschitzCoarseBridges

/-- Every `(K₁, K₂)`-bi-Lipschitz map between pseudometric spaces is unconditionally a coarse
embedding for `CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.BiLipschitzWith.isCoarseEmbedding {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y} (hf : BiLipschitzWith K₁ K₂ f) :
    @CoarseSpace.IsCoarseEmbedding X Y
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace Y) f := by
  have hdist := biLipschitzWith_iff_dist.mp hf
  refine ⟨hf.lipschitzWith.isAsymptoticallyLipschitz.isBornologous, fun F hF ↦ ?_⟩
  rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hF with ⟨S, hS₀, hS⟩
  exact CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr
    ⟨(K₁ : ℝ) * S, mul_nonneg K₁.coe_nonneg hS₀, fun ⟨x, y⟩ hxy ↦
      (hdist x y).1.trans (mul_le_mul_of_nonneg_left (hS (f x, f y) hxy) K₁.coe_nonneg)⟩

/-- Every `(K₁, K₂)`-bi-Lipschitz equivalence `e : X ≃ Y` between pseudometric spaces is a coarse
equivalence for `CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.Equiv.isCoarseEquiv_of_biLipschitzWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K₁ K₂ : ℝ≥0} {e : X ≃ Y} (he : BiLipschitzWith K₁ K₂ e) :
    @CoarseSpace.IsCoarseEquiv X Y
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace Y) e :=
  CoarseSpace.isCoarseEquiv_ofPseudoMetricSpace_iff_isCoarseEmbedding.mpr
    ⟨he.isCoarseEmbedding, 0, le_rfl, fun y ↦ ⟨e.symm y, by simp⟩⟩

/-- Every continuous linear equivalence `e : E ≃L[𝕜] F` between seminormed spaces over a
nontrivially normed field `𝕜` is `(‖e.symm‖₊, ‖e‖₊)`-bi-Lipschitz. -/
theorem _root_.ContinuousLinearEquiv.biLipschitzWith {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) :
    BiLipschitzWith ‖e.symm.toContinuousLinearMap‖₊ ‖e.toContinuousLinearMap‖₊ e :=
  ⟨(e.symm.toContinuousLinearMap.lipschitzWith_of_opNorm_le le_rfl).to_rightInverse e.left_inv,
    e.toContinuousLinearMap.lipschitzWith_of_opNorm_le le_rfl⟩

/-- Every continuous linear equivalence `e : E ≃L[𝕜] F` between seminormed spaces over a
nontrivially normed field `𝕜` is a coarse equivalence for `CoarseSpace.ofPseudoMetricSpace`. -/
theorem _root_.ContinuousLinearEquiv.isCoarseEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) :
    @CoarseSpace.IsCoarseEquiv E F
      (CoarseSpace.ofPseudoMetricSpace E) (CoarseSpace.ofPseudoMetricSpace F) e :=
  e.toEquiv.isCoarseEquiv_of_biLipschitzWith e.biLipschitzWith

end BiLipschitzCoarseBridges

namespace Metric

section FiniteDimensionalNormedSpaces

/-- Canonical continuous `ℝ`-linear equivalence `E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)` on any
finite-dimensional real normed space `E`, induced by `Module.finBasis ℝ E`. -/
noncomputable def continuousLinearEquivPiFinrank (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

/-- Definitional unfolding of `Metric.continuousLinearEquivPiFinrank`. -/
theorem continuousLinearEquivPiFinrank_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    continuousLinearEquivPiFinrank E = (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv := rfl

@[simp, grind =] theorem continuousLinearEquivPiFinrank_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    continuousLinearEquivPiFinrank E x = (Module.finBasis ℝ E).repr x := rfl

@[simp, grind =] theorem continuousLinearEquivPiFinrank_symm_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (y : Fin (Module.finrank ℝ E) → ℝ) :
    (continuousLinearEquivPiFinrank E).symm y = ∑ i, y i • Module.finBasis ℝ E i := by
  change ((Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.symm :
    (Fin (Module.finrank ℝ E) → ℝ) → E) y = _
  rw [LinearEquiv.coe_toContinuousLinearEquiv_symm', Module.Basis.equivFun_symm_apply]

/-- The coordinate equivalence `Metric.continuousLinearEquivPiFinrank E` is bi-Lipschitz. -/
theorem biLipschitzWith_continuousLinearEquivPiFinrank (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    BiLipschitzWith ‖(continuousLinearEquivPiFinrank E).symm.toContinuousLinearMap‖₊
      ‖(continuousLinearEquivPiFinrank E).toContinuousLinearMap‖₊
      (continuousLinearEquivPiFinrank E) :=
  (continuousLinearEquivPiFinrank E).biLipschitzWith

/-- The coordinate equivalence `Metric.continuousLinearEquivPiFinrank E` is a coarse equivalence
between `E` and `Fin (Module.finrank ℝ E) → ℝ` with their metric coarse structures. -/
theorem isCoarseEquiv_continuousLinearEquivPiFinrank (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    @CoarseSpace.IsCoarseEquiv E (Fin (Module.finrank ℝ E) → ℝ)
      (CoarseSpace.ofPseudoMetricSpace E) (CoarseSpace.ofPseudoMetricSpace _)
      (continuousLinearEquivPiFinrank E) :=
  (continuousLinearEquivPiFinrank E).isCoarseEquiv

/-- **Gromov asymptotic dimension of a finite-dimensional real normed space**: for any
finite-dimensional real normed space `E`, `asdim E = Module.finrank ℝ E`. -/
theorem asymptoticDim_of_finiteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    @CoarseSpace.asymptoticDim E (CoarseSpace.ofPseudoMetricSpace E) =
      (Module.finrank ℝ E : WithTop ℕ) :=
  (@CoarseSpace.IsCoarseEquiv.asymptoticDim_eq E (Fin (Module.finrank ℝ E) → ℝ)
    (CoarseSpace.ofPseudoMetricSpace E) (CoarseSpace.ofPseudoMetricSpace _) _
    (isCoarseEquiv_continuousLinearEquivPiFinrank E)).trans
    (asymptoticDim_pi_real (Module.finrank ℝ E))

/-- **Assouad--Nagata dimension of a finite-dimensional real normed space**: for any
finite-dimensional real normed space `E`, `assouadNagataDim E = Module.finrank ℝ E`. -/
theorem assouadNagataDim_of_finiteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    assouadNagataDim E = (Module.finrank ℝ E : WithTop ℕ) :=
  ((continuousLinearEquivPiFinrank E).toEquiv.assouadNagataDim_eq_of_biLipschitzWith
    (biLipschitzWith_continuousLinearEquivPiFinrank E)).trans
    (assouadNagataDim_pi_real (Module.finrank ℝ E))

/-- **Asymptotic Assouad--Nagata dimension of a finite-dimensional real normed space**: for any
finite-dimensional real normed space `E`, `asymptoticAssouadNagataDim E = Module.finrank ℝ E`. -/
theorem asymptoticAssouadNagataDim_of_finiteDimensional (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    asymptoticAssouadNagataDim E = (Module.finrank ℝ E : WithTop ℕ) :=
  le_antisymm
    ((asymptoticAssouadNagataDim_le_assouadNagataDim E).trans_eq
      (assouadNagataDim_of_finiteDimensional E))
    ((asymptoticDim_of_finiteDimensional E).symm.le.trans
      (asymptoticDim_le_asymptoticAssouadNagataDim E))

/-- Evaluation of `asymptoticDim` on a finite-dimensional real normed space of prescribed
`Module.finrank ℝ E = n`. -/
theorem asymptoticDim_eq_of_finrank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n) :
    @CoarseSpace.asymptoticDim E (CoarseSpace.ofPseudoMetricSpace E) = n :=
  hn ▸ asymptoticDim_of_finiteDimensional E

/-- Evaluation of `asymptoticAssouadNagataDim` on a finite-dimensional real normed space of
prescribed `Module.finrank ℝ E = n`. -/
theorem asymptoticAssouadNagataDim_eq_of_finrank_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n) :
    asymptoticAssouadNagataDim E = n :=
  hn ▸ asymptoticAssouadNagataDim_of_finiteDimensional E

/-- Evaluation of `assouadNagataDim` on a finite-dimensional real normed space of prescribed
`Module.finrank ℝ E = n`. -/
theorem assouadNagataDim_eq_of_finrank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n) :
    assouadNagataDim E = n :=
  hn ▸ assouadNagataDim_of_finiteDimensional E

/-- Cardinal-rank evaluation of `asymptoticDim` on a real normed space (requiring no a priori
`[FiniteDimensional ℝ E]` assumption): if `Module.rank ℝ E = n` for `n : ℕ`, then `asdim E = n`. -/
theorem asymptoticDim_eq_of_rank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (hn : Module.rank ℝ E = n) :
    @CoarseSpace.asymptoticDim E (CoarseSpace.ofPseudoMetricSpace E) = n := by
  have : FiniteDimensional ℝ E := Module.rank_lt_aleph0_iff.mp (hn ▸ Cardinal.natCast_lt_aleph0)
  exact asymptoticDim_eq_of_finrank_eq (Module.finrank_eq_of_rank_eq hn)

/-- Cardinal-rank evaluation of `asymptoticAssouadNagataDim` on a real normed space (requiring no
a priori `[FiniteDimensional ℝ E]` assumption): if `Module.rank ℝ E = n` for `n : ℕ`, then
`asymptoticAssouadNagataDim E = n`. -/
theorem asymptoticAssouadNagataDim_eq_of_rank_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : Module.rank ℝ E = n) :
    asymptoticAssouadNagataDim E = n := by
  have : FiniteDimensional ℝ E := Module.rank_lt_aleph0_iff.mp (hn ▸ Cardinal.natCast_lt_aleph0)
  exact asymptoticAssouadNagataDim_eq_of_finrank_eq (Module.finrank_eq_of_rank_eq hn)

/-- Cardinal-rank evaluation of `assouadNagataDim` on a real normed space (requiring no a priori
`[FiniteDimensional ℝ E]` assumption): if `Module.rank ℝ E = n` for `n : ℕ`, then
`assouadNagataDim E = n`. -/
theorem assouadNagataDim_eq_of_rank_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (hn : Module.rank ℝ E = n) :
    assouadNagataDim E = n := by
  have : FiniteDimensional ℝ E := Module.rank_lt_aleph0_iff.mp (hn ▸ Cardinal.natCast_lt_aleph0)
  exact assouadNagataDim_eq_of_finrank_eq (Module.finrank_eq_of_rank_eq hn)

end FiniteDimensionalNormedSpaces

/-! ### 4. Concrete Planar Witness and Infinite-Dimensional Sharpness on `ℕ →ᵇ ℝ` -/

section WitnessesAndSharpness

/-- Concrete planar witness: `ℝ × ℝ` has Gromov asymptotic dimension `2`. -/
@[simp] theorem asymptoticDim_prod_real :
    @CoarseSpace.asymptoticDim (ℝ × ℝ) (CoarseSpace.ofPseudoMetricSpace (ℝ × ℝ)) = 2 :=
  asymptoticDim_eq_of_finrank_eq (by simp [Module.finrank_prod])

/-- Concrete planar witness: `ℝ × ℝ` has asymptotic Assouad--Nagata dimension `2`. -/
@[simp] theorem asymptoticAssouadNagataDim_prod_real :
    asymptoticAssouadNagataDim (ℝ × ℝ) = 2 :=
  asymptoticAssouadNagataDim_eq_of_finrank_eq (by simp [Module.finrank_prod])

/-- Concrete planar witness: `ℝ × ℝ` has Assouad--Nagata dimension `2`. -/
@[simp] theorem assouadNagataDim_prod_real :
    assouadNagataDim (ℝ × ℝ) = 2 :=
  assouadNagataDim_eq_of_finrank_eq (by simp [Module.finrank_prod])

/-- Canonical `ℝ`-linear isometric embedding of `Fin d → ℝ` (with the `ℓ^∞` norm) into `ℕ →ᵇ ℝ`
given by extension by `0` on indices `k ≥ d`. -/
noncomputable def piRealLinearIsometryBCF (d : ℕ) : (Fin d → ℝ) →ₗᵢ[ℝ] (ℕ →ᵇ ℝ) where
  toFun x := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k ↦ if hk : k < d then x ⟨k, hk⟩ else 0) ‖x‖ fun k ↦ by
      split_ifs with hk
      · exact norm_le_pi_norm x ⟨k, hk⟩
      · simp [norm_nonneg]
  map_add' x y := by
    ext k
    simp only [FunLike.coe_add, Pi.add_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    split_ifs <;> simp
  map_smul' r x := by
    ext k
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    split_ifs <;> simp
  norm_map' x := by
    let fx : ℕ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun k ↦ if hk : k < d then x ⟨k, hk⟩ else 0) ‖x‖ fun k ↦ by
        split_ifs with hk
        · exact norm_le_pi_norm x ⟨k, hk⟩
        · simp [norm_nonneg]
    change ‖fx‖ = ‖x‖
    refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun k ↦ ?_) ?_
    · simp only [fx, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      split_ifs with hk
      · exact norm_le_pi_norm x ⟨k, hk⟩
      · rw [norm_zero]; exact norm_nonneg x
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg fx)).mpr fun i ↦ ?_
      have hfx : fx i.val = x i := by
        simp [fx, i.isLt]
      exact hfx ▸ BoundedContinuousFunction.norm_coe_le_norm fx i.val

/-- Definitional unfolding of the underlying function of `Metric.piRealLinearIsometryBCF`. -/
theorem piRealLinearIsometryBCF_def (d : ℕ) (x : Fin d → ℝ) :
    (piRealLinearIsometryBCF d x : ℕ → ℝ) = fun k ↦ if hk : k < d then x ⟨k, hk⟩ else 0 := rfl

@[simp, grind =] theorem piRealLinearIsometryBCF_apply (d : ℕ) (x : Fin d → ℝ) (k : ℕ) :
    piRealLinearIsometryBCF d x k = if hk : k < d then x ⟨k, hk⟩ else 0 :=
  rfl

/-- The Banach space `ℕ →ᵇ ℝ` of bounded real sequences is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_boundedContinuousFunction_nat_real :
    ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) := fun hfin ↦ by
  have : FiniteDimensional ℝ (ℕ →ᵇ ℝ) := hfin
  let d : ℕ := Module.finrank ℝ (ℕ →ᵇ ℝ) + 1
  have hle : Module.finrank ℝ (Fin d → ℝ) ≤ Module.finrank ℝ (ℕ →ᵇ ℝ) :=
    LinearMap.finrank_le_finrank_of_injective (f := (piRealLinearIsometryBCF d).toLinearMap)
      (piRealLinearIsometryBCF d).injective
  rw [Module.finrank_fin_fun] at hle
  exact Nat.not_succ_le_self _ hle

/-- **Infinite-dimensional sharpness witness**: `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ, ℝ)`) has infinite Gromov
asymptotic dimension (`asdim (ℕ →ᵇ ℝ) = ⊤`). -/
@[simp] theorem asymptoticDim_boundedContinuousFunction_nat_real :
    @CoarseSpace.asymptoticDim (ℕ →ᵇ ℝ) (CoarseSpace.ofPseudoMetricSpace (ℕ →ᵇ ℝ)) = ⊤ := by
  refine (@CoarseSpace.asymptoticDim_eq_top_iff (ℕ →ᵇ ℝ)
    (CoarseSpace.ofPseudoMetricSpace (ℕ →ᵇ ℝ))).mpr fun n hn ↦ ?_
  have hEmb : @CoarseSpace.IsCoarseEmbedding (Fin (n + 1) → ℝ) (ℕ →ᵇ ℝ)
      (CoarseSpace.ofPseudoMetricSpace _) (CoarseSpace.ofPseudoMetricSpace _)
      (piRealLinearIsometryBCF (n + 1)) :=
    (piRealLinearIsometryBCF (n + 1)).isometry.biLipschitzWith.isCoarseEmbedding
  have hle : (((n + 1 : ℕ) : WithTop ℕ)) ≤ (n : WithTop ℕ) := by
    calc (((n + 1 : ℕ) : WithTop ℕ))
        = @CoarseSpace.asymptoticDim (Fin (n + 1) → ℝ) (CoarseSpace.ofPseudoMetricSpace _) :=
          (asymptoticDim_pi_real (n + 1)).symm
      _ ≤ @CoarseSpace.asymptoticDim (ℕ →ᵇ ℝ) (CoarseSpace.ofPseudoMetricSpace _) :=
          @CoarseSpace.IsCoarseEmbedding.asymptoticDim_le _ _
            (CoarseSpace.ofPseudoMetricSpace _) (CoarseSpace.ofPseudoMetricSpace _) _ hEmb
      _ ≤ (n : WithTop ℕ) :=
          (@CoarseSpace.asymptoticDim_le_natCast_iff (ℕ →ᵇ ℝ)
            (CoarseSpace.ofPseudoMetricSpace _) n).mpr hn
  exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp hle)

/-- `ℕ →ᵇ ℝ` has infinite asymptotic Assouad--Nagata dimension (`asdim_AN (ℕ →ᵇ ℝ) = ⊤`). -/
@[simp] theorem asymptoticAssouadNagataDim_boundedContinuousFunction_nat_real :
    asymptoticAssouadNagataDim (ℕ →ᵇ ℝ) = ⊤ :=
  eq_top_iff.mpr (asymptoticDim_boundedContinuousFunction_nat_real.symm.le.trans
    (asymptoticDim_le_asymptoticAssouadNagataDim (ℕ →ᵇ ℝ)))

/-- `ℕ →ᵇ ℝ` has infinite Assouad--Nagata dimension (`dim_AN (ℕ →ᵇ ℝ) = ⊤`). -/
@[simp] theorem assouadNagataDim_boundedContinuousFunction_nat_real :
    assouadNagataDim (ℕ →ᵇ ℝ) = ⊤ :=
  eq_top_iff.mpr (asymptoticDim_boundedContinuousFunction_nat_real.symm.le.trans
    (asymptoticDim_le_assouadNagataDim (ℕ →ᵇ ℝ)))

/-- Hypothesis-sharpness witness for `Metric.asymptoticDim_of_finiteDimensional`: without
`[FiniteDimensional ℝ E]`, `asdim (ℕ →ᵇ ℝ) = ⊤ ≠ 0 = Module.finrank ℝ (ℕ →ᵇ ℝ)`. -/
theorem asymptoticDim_boundedContinuousFunction_nat_real_ne_finrank :
    @CoarseSpace.asymptoticDim (ℕ →ᵇ ℝ) (CoarseSpace.ofPseudoMetricSpace (ℕ →ᵇ ℝ)) ≠
      (Module.finrank ℝ (ℕ →ᵇ ℝ) : WithTop ℕ) := by
  rw [asymptoticDim_boundedContinuousFunction_nat_real]
  exact WithTop.top_ne_coe

end WitnessesAndSharpness

end Metric
