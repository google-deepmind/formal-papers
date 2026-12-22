module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Equilateral Sets and Families in Metric and Normed Spaces

An *equilateral set* of side length `r > 0` in a pseudometric space `X` is a subset `S ⊆ X`
whose distinct points all lie at mutual distance `r`. Equivalently, an indexed family
`a : ι → X` is *`r`-equilateral* if `0 < r` and `dist (a i) (a j) = r` for all `i ≠ j`.

We develop the basic API for `PaperLib.Metric.IsEquilateralSet` and
`PaperLib.Metric.IsEquilateralFamily`, monotonicity, invariance under isometries and homotheties,
injectivity in metric spaces, and concrete domain-authentic witnesses:
- a `2`-point `1`-equilateral pair in `ℝ` and the impossibility of any `3`-point equilateral
  family in `ℝ`;
- an explicit `3`-point `1`-equilateral triangle in `EuclideanSpace ℝ (Fin 2)`;
- an infinite `1`-equilateral sequence in the Banach space `ℕ →ᵇ ℝ` of bounded functions on `ℕ`.

## Main definitions

- `PaperLib.Metric.IsEquilateralSet`: `r`-equilateral subsets of a pseudometric space.
- `PaperLib.Metric.IsEquilateralFamily`: `r`-equilateral indexed families in a pseudometric space.

## Main results

- `PaperLib.Metric.isEquilateralSet_iff`, `PaperLib.Metric.isEquilateralFamily_iff`
- `PaperLib.Metric.IsEquilateralFamily.injective`,
  `PaperLib.Metric.IsEquilateralFamily.isEquilateralSet_range`
- `PaperLib.Isometry.isEquilateralSet_image`, `PaperLib.Isometry.isEquilateralFamily_comp`
- `PaperLib.Metric.exists_isEquilateralFamily_real_fin_two`,
  `PaperLib.Metric.not_isEquilateralFamily_real_fin_three`,
  `PaperLib.Metric.exists_isEquilateralFamily_euclidean_fin_two`,
  `PaperLib.Metric.exists_isEquilateralFamily_boundedContinuous_nat`

## References

- C. M. Petty, *Equilateral sets in Minkowski spaces*, Proc. Amer. Math. Soc. 29 (1971),
  369–374, DOI `10.1090/s0002-9939-1971-0275294-8`.
- S. K. Mercourakis and G. Vassiliadis, *Equilateral sets in infinite dimensional Banach spaces*,
  Proc. Amer. Math. Soc. 142 (2014), 205–212, DOI `10.1090/s0002-9939-2013-11746-6`.
- J. Heinonen, *Lectures on Analysis on Metric Spaces*, Universitext, Springer, New York, 2001,
  DOI `10.1007/978-1-4613-0131-8`.
* Mathieu Helfter, *Sets with arbitrary Hausdorff and packing scales in infinite dimensional
  Banach spaces*, arXiv:2502.09643 (2025) (source licensed under CC BY 4.0).
-/

public section

open Function Set
open scoped BoundedContinuousFunction

namespace PaperLib.Metric

section PseudoMetric

variable {X Y ι κ : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset `S ⊆ X` of a pseudometric space is *`r`-equilateral* if `0 < r` and every pair of
distinct points of `S` has distance `r`. -/
def IsEquilateralSet (r : ℝ) (S : Set X) : Prop :=
  0 < r ∧ S.Pairwise fun x y ↦ dist x y = r

/-- Characterization of `PaperLib.Metric.IsEquilateralSet`. -/
@[grind =]
theorem isEquilateralSet_iff {r : ℝ} {S : Set X} :
    IsEquilateralSet r S ↔ 0 < r ∧ S.Pairwise fun x y ↦ dist x y = r := Iff.rfl

/-- The side length of an equilateral set is strictly positive. -/
theorem IsEquilateralSet.pos {r : ℝ} {S : Set X} (h : IsEquilateralSet r S) : 0 < r := h.1

/-- Any two distinct points of an `r`-equilateral set have distance `r`. -/
theorem IsEquilateralSet.dist_eq {r : ℝ} {S : Set X} (h : IsEquilateralSet r S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : dist x y = r := h.2 hx hy hxy

/-- Any subset of an `r`-equilateral set is `r`-equilateral. -/
theorem IsEquilateralSet.mono {r : ℝ} {S T : Set X} (h : IsEquilateralSet r T) (hST : S ⊆ T) :
    IsEquilateralSet r S := ⟨h.1, h.2.mono hST⟩

/-- The empty set is `r`-equilateral for every `r > 0`. -/
theorem isEquilateralSet_empty {r : ℝ} (hr : 0 < r) : IsEquilateralSet r (∅ : Set X) :=
  ⟨hr, pairwise_empty _⟩

/-- Every singleton is `r`-equilateral for every `r > 0`. -/
theorem isEquilateralSet_singleton {r : ℝ} (hr : 0 < r) (x : X) :
    IsEquilateralSet r ({x} : Set X) := ⟨hr, pairwise_singleton _ _⟩

/-- An indexed family `a : ι → X` is *`r`-equilateral* if `0 < r` and `dist (a i) (a j) = r` for
all `i ≠ j`. -/
def IsEquilateralFamily (r : ℝ) (a : ι → X) : Prop :=
  0 < r ∧ Pairwise fun i j ↦ dist (a i) (a j) = r

/-- Characterization of `PaperLib.Metric.IsEquilateralFamily`. -/
@[grind =]
theorem isEquilateralFamily_iff {r : ℝ} {a : ι → X} :
    IsEquilateralFamily r a ↔ 0 < r ∧ Pairwise fun i j ↦ dist (a i) (a j) = r := Iff.rfl

/-- The side length of an equilateral family is strictly positive. -/
theorem IsEquilateralFamily.pos {r : ℝ} {a : ι → X} (h : IsEquilateralFamily r a) : 0 < r := h.1

/-- Distinct indices in an `r`-equilateral family lie at distance `r`. -/
theorem IsEquilateralFamily.dist_eq {r : ℝ} {a : ι → X} (h : IsEquilateralFamily r a) {i j : ι}
    (hij : i ≠ j) : dist (a i) (a j) = r := h.2 hij

/-- Reindexing an equilateral family along an injection preserves
`PaperLib.Metric.IsEquilateralFamily`. -/
theorem IsEquilateralFamily.comp_injective {r : ℝ} {a : ι → X} (h : IsEquilateralFamily r a)
    {e : κ → ι} (he : Injective e) : IsEquilateralFamily r (a ∘ e) :=
  ⟨h.1, fun _ _ hij ↦ h.2 (he.ne hij)⟩

/-- The range of an `r`-equilateral family is an `r`-equilateral set. -/
theorem IsEquilateralFamily.isEquilateralSet_range {r : ℝ} {a : ι → X}
    (h : IsEquilateralFamily r a) : IsEquilateralSet r (range a) := by
  refine ⟨h.1, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact h.dist_eq fun hij ↦ hne (congrArg a hij)

/-- In a metric space, every `r`-equilateral family is injective. -/
theorem IsEquilateralFamily.injective {X' : Type*} [MetricSpace X'] {r : ℝ} {a : ι → X'}
    (h : IsEquilateralFamily r a) : Injective a := fun i j hij ↦ by
  by_contra hne
  have hd := h.dist_eq hne
  rw [hij, dist_self] at hd
  exact h.pos.ne hd

/-- Positive homothety scales the side length of an equilateral family. -/
theorem IsEquilateralFamily.of_homothety {r c : ℝ} (hc : 0 < c) {a : ι → X}
    (h : IsEquilateralFamily r a) {f : X → Y} (hf : ∀ x y, dist (f x) (f y) = c * dist x y) :
    IsEquilateralFamily (c * r) (f ∘ a) :=
  ⟨mul_pos hc h.pos, fun _ _ hij ↦ by simp only [comp_apply, hf, h.dist_eq hij]⟩

end PseudoMetric

end PaperLib.Metric

namespace PaperLib.Isometry

section IsometryTransfer

variable {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Isometries preserve `PaperLib.Metric.IsEquilateralSet` on images. -/
theorem isEquilateralSet_image {f : X → Y} (hf : Isometry f) {r : ℝ} {S : Set X}
    (h : PaperLib.Metric.IsEquilateralSet r S) :
    PaperLib.Metric.IsEquilateralSet r (f '' S) := by
  refine ⟨h.pos, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  rw [hf.dist_eq]
  exact h.dist_eq hx hy fun hxy ↦ hne (congrArg f hxy)

/-- Isometries preserve `PaperLib.Metric.IsEquilateralFamily` under composition. -/
theorem isEquilateralFamily_comp {f : X → Y} (hf : Isometry f) {r : ℝ} {a : ι → X}
    (h : PaperLib.Metric.IsEquilateralFamily r a) :
    PaperLib.Metric.IsEquilateralFamily r (f ∘ a) :=
  ⟨h.pos, fun _ _ hij ↦ by simp only [Function.comp_apply, hf.dist_eq, h.dist_eq hij]⟩

end IsometryTransfer

end PaperLib.Isometry

namespace PaperLib.Metric

section Witnesses

/-- Positive witness: `{0, 1}` forms a `1`-equilateral pair in `ℝ`. -/
theorem exists_isEquilateralFamily_real_fin_two :
    ∃ a : Fin 2 → ℝ, IsEquilateralFamily 1 a := by
  refine ⟨fun i ↦ (i : ℝ), one_pos, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [Real.dist_eq]

/-- Negative witness: `ℝ` admits no `3`-point equilateral family of any positive side length. -/
theorem not_isEquilateralFamily_real_fin_three (r : ℝ) (a : Fin 3 → ℝ) :
    ¬ IsEquilateralFamily r a := by
  intro h
  have hr : 0 < r := h.pos
  have h01 : |a 0 - a 1| = r := by
    simpa [Real.dist_eq] using h.dist_eq (by decide : (0 : Fin 3) ≠ 1)
  have h02 : |a 0 - a 2| = r := by
    simpa [Real.dist_eq] using h.dist_eq (by decide : (0 : Fin 3) ≠ 2)
  have h12 : |a 1 - a 2| = r := by
    simpa [Real.dist_eq] using h.dist_eq (by decide : (1 : Fin 3) ≠ 2)
  rcases abs_eq hr.le |>.mp h01 with d01 | d01 <;>
    rcases abs_eq hr.le |>.mp h02 with d02 | d02 <;>
    rcases abs_eq hr.le |>.mp h12 with d12 | d12 <;>
    linarith [show a 1 - a 2 = (a 0 - a 2) - (a 0 - a 1) by ring]

/-- Positive witness: `EuclideanSpace ℝ (Fin 2)` contains an equilateral triangle of side `1`. -/
theorem exists_isEquilateralFamily_euclidean_fin_two :
    ∃ a : Fin 3 → EuclideanSpace ℝ (Fin 2), IsEquilateralFamily 1 a := by
  let v0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let v1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v2 : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), Real.sqrt 3 / 2]
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v0, v1, v2]
  have hdist : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := fun x y ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      Real.sqrt_eq_rpow]
  have h01 : dist v0 v1 = 1 := by
    rw [hdist]; simp [v0, v1]
  have h02 : dist v0 v2 = 1 := by
    rw [hdist]
    have hsq : ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2 = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [v0, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (0 - 1 / 2 : ℝ) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 from hsq, Real.sqrt_one]
  have h12 : dist v1 v2 = 1 := by
    rw [hdist]
    have hsq : ((1 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2 = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [v1, v2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (1 - 1 / 2 : ℝ) ^ 2 + (0 - Real.sqrt 3 / 2) ^ 2 = 1 from hsq, Real.sqrt_one]
  refine ⟨a, one_pos, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · rw [dist_comm]; exact h01
  · exact absurd rfl hij
  · exact h12
  · rw [dist_comm]; exact h02
  · rw [dist_comm]; exact h12
  · exact absurd rfl hij

/-- Positive witness: `ℕ →ᵇ ℝ` admits an infinite `1`-equilateral sequence given by Kronecker
indicator functions `n ↦ δ_n`. -/
theorem exists_isEquilateralFamily_boundedContinuous_nat :
    ∃ a : ℕ → (ℕ →ᵇ ℝ), IsEquilateralFamily 1 a := by
  classical
  let a : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (fun k ↦ if k = n then (1 : ℝ) else 0)
      continuous_of_discreteTopology 1 fun k ↦ by split_ifs <;> norm_num
  refine ⟨a, one_pos, fun i j hij ↦ ?_⟩
  dsimp only
  rw [dist_eq_norm]
  refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).2 fun k ↦ ?_) ?_
  · simp only [FunLike.coe_sub, Pi.sub_apply, a,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    split_ifs <;> norm_num
  · have hle := (a i - a j).norm_coe_le_norm i
    simpa [a, hij] using hle

end Witnesses

end PaperLib.Metric
