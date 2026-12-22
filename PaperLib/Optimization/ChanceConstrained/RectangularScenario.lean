module

public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Quantile

/-!
# Rectangular Scenario Bounding Boxes and Margellos–Goulart–Lygeros Sample Bounds

This file develops the rectangular scenario bounding-box method in chance-constrained optimization
(Margellos, Goulart, and Lygeros, *IEEE Trans. Automat. Control* 59(8):2258–2263, 2014; Alamo,
Tempo, and Luque, *Proc. Amer. Control Conf.*, 2010):

1. **Hyperrectangle vertices and convex-hull representation**: `ChanceConstrained.boxVertex`
   parametrizes the `2 ^ |ι|` extreme vertices of `Set.Icc lower upper` in `ι → ℝ` via Boolean
   masks `v : ι → Bool`. Whenever `lower ≤ upper`, `Set.Icc lower upper` equals
   `convexHull ℝ (Set.range (boxVertex lower upper))`, yielding exact equivalence between robust
   constraint satisfaction over `Set.Icc lower upper` and finite verification at all `2 ^ |ι|`
   vertices for convex-in-`ξ` constraints and affine recourse systems `A *ᵥ (z + Z *ᵥ ξ) ≤ b`.
2. **Sample bounding box**: `ChanceConstrained.sampleBoxLower`,
   `ChanceConstrained.sampleBoxUpper`, and `ChanceConstrained.sampleBoundingBox` construct the
   coordinatewise minimal enclosing hyperrectangle of `N` sample draws (`0 < N`), with sample
   membership, minimal-enclosure optimality, Borel measurability, and measurability of probability
   coverage `ω ↦ P.real (sampleBoundingBox hN ω)`.
3. **Margellos–Goulart–Lygeros sample bound and confidence guarantees**:
   `ChanceConstrained.margellosSampleBound` encodes
   `⌈(1 / η) * (e / (e - 1)) * (2 * p - 1 + log (1 / β))⌉₊`. Via Alamo–Tempo–Luque Chernoff
   bounding of the binomial tail and an elementary sequential lexicographic peeling argument with
   independent uniform tie-breaking, any probability measure `P` on `ι → ℝ` satisfies
   `(P^N).real {ω | P.real (sampleBoundingBox hN ω) < 1 - η} ≤ β`, giving confidence `1 - β` for
   joint chance constraints enforced at the `2 ^ |ι|` sample-box vertices.
4. **Concrete examples and sharpness**: two-dimensional (`Fin 2 → ℝ`) affine recourse
   verification, failure of vertex equivalence without convexity in `ξ`, and zero coverage for
   single-sample (`N = 1`) bounding boxes under atomless product laws.

## Main declarations

- `ChanceConstrained.boxVertex`, `ChanceConstrained.mem_convexHull_range_boxVertex`,
  `ChanceConstrained.convexHull_range_boxVertex`,
  `ChanceConstrained.forall_mem_Icc_le_iff_forall_boxVertex`,
  `ChanceConstrained.forall_mem_Icc_jointSatisfied_iff_forall_boxVertex`,
  `ChanceConstrained.forall_mem_Icc_mulVec_affine_le_iff_forall_boxVertex`,
  `ChanceConstrained.isMeasureJCCFeasible_of_boxVertex`,
  `ChanceConstrained.measureReal_mulVec_affine_ge_of_boxVertex`.
- `ChanceConstrained.sampleBoxLower`, `ChanceConstrained.sampleBoxUpper`,
  `ChanceConstrained.sampleBoundingBox`, `ChanceConstrained.sampleBoxLower_le_sampleBoxUpper`,
  `ChanceConstrained.mem_sampleBoundingBox_self`,
  `ChanceConstrained.sampleBoundingBox_subset_Icc_iff`,
  `ChanceConstrained.measurableSet_sampleBoundingBox`,
  `ChanceConstrained.measurable_measureReal_sampleBoundingBox`.
- `ChanceConstrained.margellosSampleBound`, `ChanceConstrained.two_mul_le_margellosSampleBound`,
  `ChanceConstrained.pos_of_margellosSampleBound`,
  `ChanceConstrained.binomialTail_le_of_margellosSampleBound`,
  `ChanceConstrained.measureReal_sampleBoundingBox_lt_le_binomialTail`,
  `ChanceConstrained.measureReal_sampleBoundingBox_lt_le_beta`,
  `ChanceConstrained.measureReal_sampleBoundingBox_ge_one_sub_beta`,
  `ChanceConstrained.measureReal_isMeasureJCCFeasible_of_sampleBoxVertex_ge_one_sub_beta`,
  `ChanceConstrained.measureReal_mulVec_affine_of_sampleBoxVertex_ge_one_sub_beta`.

## References

* Vladimir Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson,
  *Differentially Private Convex Optimization with Feasibility Guarantees*, arXiv:2006.12338
  (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace ChanceConstrained

/-! ### Hyperrectangle vertices and convex-hull robust equivalence -/

section BoxVertices
variable {ι X : Type*} {m : ℕ}

/-- Vertex of the axis-aligned hyperrectangle `[lower, upper]` indexed by `v : ι → Bool`,
selecting `upper j` when `v j = true` and `lower j` when `v j = false`. -/
def boxVertex (lower upper : ι → ℝ) (v : ι → Bool) : ι → ℝ :=
  fun j ↦ if v j then upper j else lower j

theorem boxVertex_def (lower upper : ι → ℝ) (v : ι → Bool) :
    boxVertex lower upper v = fun j ↦ if v j then upper j else lower j := by rfl

@[simp, grind =] theorem boxVertex_apply (lower upper : ι → ℝ) (v : ι → Bool) (j : ι) :
    boxVertex lower upper v j = if v j then upper j else lower j := by rfl

@[simp] theorem boxVertex_false (lower upper : ι → ℝ) :
    boxVertex lower upper (fun _ ↦ false) = lower := by rfl

@[simp] theorem boxVertex_true (lower upper : ι → ℝ) :
    boxVertex lower upper (fun _ ↦ true) = upper := by rfl

/-- Every vertex `boxVertex lower upper v` lies in `Set.Icc lower upper` when `lower ≤ upper`. -/
theorem boxVertex_mem_Icc {lower upper : ι → ℝ} (hle : lower ≤ upper) (v : ι → Bool) :
    boxVertex lower upper v ∈ Set.Icc lower upper :=
  ⟨fun j ↦ by by_cases hv : v j <;> simp [boxVertex_apply, hv, hle j],
   fun j ↦ by by_cases hv : v j <;> simp [boxVertex_apply, hv, hle j]⟩

/-- The number of distinct vertices of `Set.Icc lower upper` is at most `2 ^ Fintype.card ι`. -/
theorem natCard_range_boxVertex_le [Fintype ι] (lower upper : ι → ℝ) :
    Nat.card (Set.range (boxVertex lower upper)) ≤ 2 ^ Fintype.card ι := by
  classical
  calc Nat.card (Set.range (boxVertex lower upper))
      ≤ Nat.card (ι → Bool) := Finite.card_range_le _
    _ = Fintype.card (ι → Bool) := Nat.card_eq_fintype_card
    _ = 2 ^ Fintype.card ι := by simp

/-- When `lower j < upper j` in every coordinate, `boxVertex lower upper` has `2 ^ |ι|` distinct
vertices. -/
theorem natCard_range_boxVertex_eq [Fintype ι] {lower upper : ι → ℝ}
    (hlt : ∀ j, lower j < upper j) :
    Nat.card (Set.range (boxVertex lower upper)) = 2 ^ Fintype.card ι := by
  classical
  have hinj : Injective (boxVertex lower upper) := fun v₁ v₂ hv ↦ funext fun j ↦ by
    have hj := congrFun hv j
    cases hv₁ : v₁ j <;> cases hv₂ : v₂ j
    · rfl
    · simp only [boxVertex_apply, hv₁, hv₂, ↓reduceIte] at hj
      exact absurd hj (hlt j).ne
    · simp only [boxVertex_apply, hv₁, hv₂, ↓reduceIte] at hj
      exact absurd hj (hlt j).ne'
    · rfl
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp

private noncomputable def boxCoordWeight (lower upper ξ : ι → ℝ) (j : ι) : ℝ :=
  if upper j = lower j then 0 else (ξ j - lower j) / (upper j - lower j)

private lemma boxCoordWeight_mem_Icc {lower upper ξ : ι → ℝ} (hle : lower ≤ upper)
    (hξ : ξ ∈ Set.Icc lower upper) (j : ι) :
    boxCoordWeight lower upper ξ j ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [boxCoordWeight]; split_ifs with heq
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < upper j - lower j := sub_pos.mpr (lt_of_le_of_ne (hle j) (Ne.symm heq))
    exact ⟨div_nonneg (sub_nonneg.mpr (hξ.1 j)) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right (hξ.2 j) _)⟩

private lemma boxCoordWeight_comb {lower upper ξ : ι → ℝ} (hξ : ξ ∈ Set.Icc lower upper) (j : ι) :
    boxCoordWeight lower upper ξ j * upper j +
      (1 - boxCoordWeight lower upper ξ j) * lower j = ξ j := by
  dsimp only [boxCoordWeight]; split_ifs with heq
  · linarith [hξ.1 j, hξ.2 j]
  · have : upper j - lower j ≠ 0 := sub_ne_zero.mpr heq; field_simp; ring

/-- Every point of `Set.Icc lower upper` (`lower ≤ upper`) belongs to the convex hull of the
`2 ^ |ι|` vertices `boxVertex lower upper v`. -/
theorem mem_convexHull_range_boxVertex [Finite ι] {lower upper ξ : ι → ℝ} (hle : lower ≤ upper)
    (hξ : ξ ∈ Set.Icc lower upper) :
    ξ ∈ convexHull ℝ (Set.range (boxVertex lower upper)) := by
  classical
  cases nonempty_fintype ι
  let θ : ι → ℝ := boxCoordWeight lower upper ξ
  let w : (ι → Bool) → ℝ := fun v ↦ ∏ j : ι, if v j then θ j else 1 - θ j
  have hw0 : ∀ v ∈ (Finset.univ : Finset (ι → Bool)), 0 ≤ w v := fun v _ ↦
    Finset.prod_nonneg fun j _ ↦ by
      have hθ := boxCoordWeight_mem_Icc hle hξ j; split_ifs <;> linarith [hθ.1, hθ.2]
  have hw1 : ∑ v : ι → Bool, w v = 1 := by
    change ∑ v : ι → Bool, ∏ j : ι, (if v j then θ j else 1 - θ j) = 1
    rw [← Fintype.prod_sum (fun j (b : Bool) ↦ if b then θ j else 1 - θ j)]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  have hcomb : ∑ v : ι → Bool, w v • boxVertex lower upper v = ξ := by
    ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, boxVertex_apply]
    let F : ι → Bool → ℝ := fun j b ↦
      if j = k then (if b then θ k * upper k else (1 - θ k) * lower k)
      else (if b then θ j else 1 - θ j)
    have hterm : ∀ v : ι → Bool, w v * (if v k then upper k else lower k) = ∏ j : ι, F j (v j) := by
      intro v
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ F j (v j)) (Finset.mem_univ k),
        show w v = (if v k then θ k else 1 - θ k) *
          ∏ j ∈ Finset.univ.erase k, (if v j then θ j else 1 - θ j) from
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm]
      have hk : (if v k then θ k else 1 - θ k) * (if v k then upper k else lower k) = F k (v k) :=
        by cases v k <;> simp [F]
      have her : ∏ j ∈ Finset.univ.erase k, (if v j then θ j else 1 - θ j) =
          ∏ j ∈ Finset.univ.erase k, F j (v j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [F, Finset.ne_of_mem_erase hj]
      rw [← hk, ← her]; ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum F,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ b : Bool, F j b) (Finset.mem_univ k)]
    have hk : ∑ b : Bool, F k b = ξ k := by
      simp only [F, ↓reduceIte, Fintype.sum_bool]; exact boxCoordWeight_comb hξ k
    have her : ∏ j ∈ Finset.univ.erase k, ∑ b : Bool, F j b = 1 :=
      Finset.prod_eq_one fun j hj ↦ by simp [F, Finset.ne_of_mem_erase hj]
    rw [hk, her, mul_one]
  have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (ι → Bool)) hw0
    (by rw [hw1]; exact zero_lt_one) (z := boxVertex lower upper) (fun v _ ↦ Set.mem_range_self v)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hw1, hcomb] at hcm

/-- The convex hull of the vertex set `Set.range (boxVertex lower upper)` equals
`Set.Icc lower upper` whenever `lower ≤ upper`. -/
theorem convexHull_range_boxVertex [Finite ι] {lower upper : ι → ℝ} (hle : lower ≤ upper) :
    convexHull ℝ (Set.range (boxVertex lower upper)) = Set.Icc lower upper :=
  le_antisymm
    (convexHull_min (by rintro _ ⟨v, rfl⟩; exact boxVertex_mem_Icc hle v) (convex_Icc lower upper))
    (fun _ hξ ↦ mem_convexHull_range_boxVertex hle hξ)

/-- A function `f` convex on `Set.Icc lower upper` (`lower ≤ upper`) is bounded above by `c` on
all of `Set.Icc lower upper` if and only if it is bounded above by `c` at all `2 ^ |ι|` vertices
`boxVertex lower upper v`. -/
theorem forall_mem_Icc_le_iff_forall_boxVertex [Finite ι] {lower upper : ι → ℝ}
    (hle : lower ≤ upper) {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ (Set.Icc lower upper) f) (c : ℝ) :
    (∀ ξ ∈ Set.Icc lower upper, f ξ ≤ c) ↔ ∀ v : ι → Bool, f (boxVertex lower upper v) ≤ c := by
  refine ⟨fun h v ↦ h _ (boxVertex_mem_Icc hle v), fun h ξ hξ ↦ ?_⟩
  have hsub : Set.range (boxVertex lower upper) ⊆ {y ∈ Set.Icc lower upper | f y ≤ c} := by
    rintro _ ⟨v, rfl⟩; exact ⟨boxVertex_mem_Icc hle v, h v⟩
  exact (convexHull_min hsub (hf.convex_le c) (mem_convexHull_range_boxVertex hle hξ)).2

/-- Joint constraint satisfaction over `Set.Icc lower upper` (`lower ≤ upper`) is equivalent to
joint satisfaction at all `2 ^ |ι|` vertices when each `g i x` is convex on
`Set.Icc lower upper`. -/
theorem forall_mem_Icc_jointSatisfied_iff_forall_boxVertex [Finite ι] {lower upper : ι → ℝ}
    (hle : lower ≤ upper) (g : Fin m → X → (ι → ℝ) → ℝ) (x : X)
    (hg : ∀ i : Fin m, ConvexOn ℝ (Set.Icc lower upper) (g i x)) :
    (∀ ξ ∈ Set.Icc lower upper, JointSatisfied g x ξ) ↔
      ∀ v : ι → Bool, JointSatisfied g x (boxVertex lower upper v) := by
  simp only [jointSatisfied_iff]
  calc (∀ ξ ∈ Set.Icc lower upper, ∀ j : Fin m, g j x ξ ≤ 0)
      ↔ ∀ j : Fin m, ∀ ξ ∈ Set.Icc lower upper, g j x ξ ≤ 0 :=
        ⟨fun h j ξ hξ ↦ h ξ hξ j, fun h ξ hξ j ↦ h j ξ hξ⟩
    _ ↔ ∀ j : Fin m, ∀ v : ι → Bool, g j x (boxVertex lower upper v) ≤ 0 :=
        forall_congr' fun i ↦ forall_mem_Icc_le_iff_forall_boxVertex hle (hg i) 0
    _ ↔ ∀ v : ι → Bool, ∀ j : Fin m, g j x (boxVertex lower upper v) ≤ 0 := forall_comm

/-- Robust affine recourse satisfaction `∀ ξ ∈ Set.Icc lower upper, A *ᵥ (z + Z *ᵥ ξ) ≤ b` is
equivalent to vertex linear inequalities `∀ v, A *ᵥ z ≤ b - A *ᵥ (Z *ᵥ boxVertex lower upper v)`
whenever `lower ≤ upper`. -/
theorem forall_mem_Icc_mulVec_affine_le_iff_forall_boxVertex {κ τ : Type*} [Fintype τ] [Fintype ι]
    {lower upper : ι → ℝ} (hle : lower ≤ upper) (A : Matrix κ τ ℝ) (z : τ → ℝ)
    (Z : Matrix τ ι ℝ) (b : κ → ℝ) :
    (∀ ξ ∈ Set.Icc lower upper, A *ᵥ (z + Z *ᵥ ξ) ≤ b) ↔
      ∀ v : ι → Bool, A *ᵥ z ≤ b - A *ᵥ (Z *ᵥ boxVertex lower upper v) := by
  have hconv : ∀ i : κ, ConvexOn ℝ (Set.Icc lower upper) (fun ξ ↦ (A *ᵥ (z + Z *ᵥ ξ)) i) := by
    intro i; refine ⟨convex_Icc lower upper, fun ξ₁ _ ξ₂ _ a c ha hc hac ↦ ?_⟩
    dsimp only
    have hlin : z + Z *ᵥ (a • ξ₁ + c • ξ₂) = a • (z + Z *ᵥ ξ₁) + c • (z + Z *ᵥ ξ₂) := by
      ext r; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      calc z r + (a * (Z *ᵥ ξ₁) r + c * (Z *ᵥ ξ₂) r)
          = (a + c) * z r + (a * (Z *ᵥ ξ₁) r + c * (Z *ᵥ ξ₂) r) := by rw [hac, one_mul]
        _ = a * (z r + (Z *ᵥ ξ₁) r) + c * (z r + (Z *ᵥ ξ₂) r) := by ring
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; simp [smul_eq_mul]
  refine ⟨fun h v i ↦ ?_, fun h ξ hξ i ↦ ?_⟩
  · have hi := h _ (boxVertex_mem_Icc hle v) i
    rw [Matrix.mulVec_add, Pi.add_apply] at hi; simp only [Pi.sub_apply]; linarith
  · refine (forall_mem_Icc_le_iff_forall_boxVertex hle (hconv i) (b i)).mpr (fun v ↦ ?_) ξ hξ
    have hi := h v i; rw [Matrix.mulVec_add, Pi.add_apply]; simp only [Pi.sub_apply] at hi; linarith

/-- If `Set.Icc lower upper` carries probability mass at least `1 - η` under a finite measure `P`
and `x` satisfies convex-in-`ξ` constraints at all `2 ^ |ι|` vertices, then `x` is measure-JCC
feasible at risk level `η`. -/
theorem isMeasureJCCFeasible_of_boxVertex [Finite ι] {P : Measure (ι → ℝ)} [IsFiniteMeasure P]
    {lower upper : ι → ℝ} (hle : lower ≤ upper) {g : Fin m → X → (ι → ℝ) → ℝ} {x : X}
    (hg : ∀ i : Fin m, ConvexOn ℝ (Set.Icc lower upper) (g i x)) {η : ℝ}
    (hmass : 1 - η ≤ P.real (Set.Icc lower upper))
    (hvert : ∀ v : ι → Bool, JointSatisfied g x (boxVertex lower upper v)) :
    IsMeasureJCCFeasible P g η x := by
  rw [isMeasureJCCFeasible_iff]
  exact hmass.trans (measureReal_mono fun ξ hξ ↦ mem_jointSatisfiedEvent_iff.mpr
    ((forall_mem_Icc_jointSatisfied_iff_forall_boxVertex hle g x hg).mpr hvert ξ hξ))

/-- If `Set.Icc lower upper` has `P.real`-mass at least `1 - η` and `(z, Z)` satisfies the
`2 ^ |ι|` vertex affine recourse inequalities, then `A *ᵥ (z + Z *ᵥ ξ) ≤ b` holds with
`P.real`-mass at least `1 - η`. -/
theorem measureReal_mulVec_affine_ge_of_boxVertex {κ τ : Type*} [Fintype τ] [Fintype ι]
    {P : Measure (ι → ℝ)} [IsFiniteMeasure P] {lower upper : ι → ℝ} (hle : lower ≤ upper)
    (A : Matrix κ τ ℝ) (z : τ → ℝ) (Z : Matrix τ ι ℝ) (b : κ → ℝ) {η : ℝ}
    (hmass : 1 - η ≤ P.real (Set.Icc lower upper))
    (hvert : ∀ v : ι → Bool, A *ᵥ z ≤ b - A *ᵥ (Z *ᵥ boxVertex lower upper v)) :
    1 - η ≤ P.real {ξ : ι → ℝ | A *ᵥ (z + Z *ᵥ ξ) ≤ b} :=
  hmass.trans (measureReal_mono
    ((forall_mem_Icc_mulVec_affine_le_iff_forall_boxVertex hle A z Z b).mpr hvert))

end BoxVertices

/-! ### Sample bounding box from `N` draws and Margellos sample bound -/

section SampleBoundingBox
variable {ι : Type*} {N : ℕ}

/-- Coordinatewise sample minimum `min_{k : Fin N} ω k j` for `0 < N` draws in `ι → ℝ`. -/
def sampleBoxLower (hN : 0 < N) (ω : Fin N → ι → ℝ) (j : ι) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (fun k ↦ ω k j)

theorem sampleBoxLower_def (hN : 0 < N) (ω : Fin N → ι → ℝ) :
    sampleBoxLower hN ω = fun j ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun k ↦ ω k j) := by rfl

@[simp, grind =] theorem sampleBoxLower_apply (hN : 0 < N) (ω : Fin N → ι → ℝ) (j : ι) :
    sampleBoxLower hN ω j =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun k ↦ ω k j) := by rfl

/-- Coordinatewise sample maximum `max_{k : Fin N} ω k j` for `0 < N` draws in `ι → ℝ`. -/
def sampleBoxUpper (hN : 0 < N) (ω : Fin N → ι → ℝ) (j : ι) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (fun k ↦ ω k j)

theorem sampleBoxUpper_def (hN : 0 < N) (ω : Fin N → ι → ℝ) :
    sampleBoxUpper hN ω = fun j ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun k ↦ ω k j) := by rfl

@[simp, grind =] theorem sampleBoxUpper_apply (hN : 0 < N) (ω : Fin N → ι → ℝ) (j : ι) :
    sampleBoxUpper hN ω j =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun k ↦ ω k j) := by rfl

/-- The empirical axis-aligned bounding box `Set.Icc (sampleBoxLower hN ω) (sampleBoxUpper hN ω)`
generated by `N` draws `ω : Fin N → ι → ℝ` (`0 < N`). -/
def sampleBoundingBox (hN : 0 < N) (ω : Fin N → ι → ℝ) : Set (ι → ℝ) :=
  Set.Icc (sampleBoxLower hN ω) (sampleBoxUpper hN ω)

theorem sampleBoundingBox_def (hN : 0 < N) (ω : Fin N → ι → ℝ) :
    sampleBoundingBox hN ω = Set.Icc (sampleBoxLower hN ω) (sampleBoxUpper hN ω) := by rfl

@[simp, grind =] theorem mem_sampleBoundingBox_iff {hN : 0 < N} {ω : Fin N → ι → ℝ} {ξ : ι → ℝ} :
    ξ ∈ sampleBoundingBox hN ω ↔ sampleBoxLower hN ω ≤ ξ ∧ ξ ≤ sampleBoxUpper hN ω := by rfl

/-- `sampleBoxLower hN ω j` bounds every sample coordinate `ω k j` from below. -/
theorem sampleBoxLower_le_apply (hN : 0 < N) (ω : Fin N → ι → ℝ) (k : Fin N) (j : ι) :
    sampleBoxLower hN ω j ≤ ω k j := by
  rw [sampleBoxLower_apply]; exact Finset.inf'_le _ (Finset.mem_univ k)

/-- `sampleBoxUpper hN ω j` bounds every sample coordinate `ω k j` from above. -/
theorem le_sampleBoxUpper_apply (hN : 0 < N) (ω : Fin N → ι → ℝ) (k : Fin N) (j : ι) :
    ω k j ≤ sampleBoxUpper hN ω j := by
  rw [sampleBoxUpper_apply]; exact Finset.le_sup' (fun m ↦ ω m j) (Finset.mem_univ k)

/-- Ordering `sampleBoxLower hN ω ≤ sampleBoxUpper hN ω` for `0 < N`. -/
theorem sampleBoxLower_le_sampleBoxUpper (hN : 0 < N) (ω : Fin N → ι → ℝ) :
    sampleBoxLower hN ω ≤ sampleBoxUpper hN ω := fun j ↦
  (sampleBoxLower_le_apply hN ω ⟨0, hN⟩ j).trans (le_sampleBoxUpper_apply hN ω ⟨0, hN⟩ j)

/-- Every sample draw `ω k` lies inside `sampleBoundingBox hN ω`. -/
theorem mem_sampleBoundingBox_self (hN : 0 < N) (ω : Fin N → ι → ℝ) (k : Fin N) :
    ω k ∈ sampleBoundingBox hN ω :=
  mem_sampleBoundingBox_iff.mpr
    ⟨fun j ↦ sampleBoxLower_le_apply hN ω k j, fun j ↦ le_sampleBoxUpper_apply hN ω k j⟩

/-- `sampleBoundingBox hN ω` is the smallest axis-aligned hyperrectangle `Set.Icc lower upper`
containing all `N` sample draws `ω k`. -/
theorem sampleBoundingBox_subset_Icc_iff {hN : 0 < N} {ω : Fin N → ι → ℝ}
    {lower upper : ι → ℝ} :
    sampleBoundingBox hN ω ⊆ Set.Icc lower upper ↔ ∀ k : Fin N, ω k ∈ Set.Icc lower upper := by
  refine ⟨fun h k ↦ h (mem_sampleBoundingBox_self hN ω k), fun h ξ hξ ↦ ?_⟩
  rw [mem_sampleBoundingBox_iff] at hξ
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · exact ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ (h k).1 j).trans (hξ.1 j)
  · exact (hξ.2 j).trans ((Finset.sup'_le_iff _ _).mpr fun k _ ↦ (h k).2 j)

/-- Measurability of `ω ↦ sampleBoxLower hN ω j`. -/
theorem measurable_sampleBoxLower (hN : 0 < N) (j : ι) :
    Measurable fun ω : Fin N → ι → ℝ ↦ sampleBoxLower hN ω j := by
  refine measurable_of_Iic fun c ↦ ?_
  have heq : (fun ω : Fin N → ι → ℝ ↦ sampleBoxLower hN ω j) ⁻¹' Set.Iic c =
      ⋃ k : Fin N, {ω : Fin N → ι → ℝ | ω k j ≤ c} := by
    ext ω; simp [sampleBoxLower_apply, Finset.inf'_le_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    measurableSet_le ((measurable_pi_apply j).comp (measurable_pi_apply k)) measurable_const

/-- Measurability of `ω ↦ sampleBoxUpper hN ω j`. -/
theorem measurable_sampleBoxUpper (hN : 0 < N) (j : ι) :
    Measurable fun ω : Fin N → ι → ℝ ↦ sampleBoxUpper hN ω j := by
  refine measurable_of_Iic fun c ↦ ?_
  have heq : (fun ω : Fin N → ι → ℝ ↦ sampleBoxUpper hN ω j) ⁻¹' Set.Iic c =
      ⋂ k : Fin N, {ω : Fin N → ι → ℝ | ω k j ≤ c} := by
    ext ω; simp [sampleBoxUpper_apply, Finset.sup'_le_iff]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_le ((measurable_pi_apply j).comp (measurable_pi_apply k)) measurable_const

/-- For countable `ι`, `sampleBoundingBox hN ω` is Borel measurable in `ι → ℝ`. -/
theorem measurableSet_sampleBoundingBox [Countable ι] (hN : 0 < N) (ω : Fin N → ι → ℝ) :
    MeasurableSet (sampleBoundingBox hN ω) := by
  have heq : sampleBoundingBox hN ω =
      ⋂ j : ι, {ξ : ι → ℝ | sampleBoxLower hN ω j ≤ ξ j ∧ ξ j ≤ sampleBoxUpper hN ω j} := by
    ext ξ; simp [mem_sampleBoundingBox_iff, Pi.le_def, forall_and]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_le measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) measurable_const)

/-- For countable `ι` and `SFinite` measure `P`, the sample-box probability mass
`ω ↦ P.real (sampleBoundingBox hN ω)` is measurable. -/
theorem measurable_measureReal_sampleBoundingBox [Countable ι] (P : Measure (ι → ℝ)) [SFinite P]
    (hN : 0 < N) :
    Measurable fun ω : Fin N → ι → ℝ ↦ P.real (sampleBoundingBox hN ω) := by
  have hjoint : MeasurableSet {q : (Fin N → ι → ℝ) × (ι → ℝ) | q.2 ∈ sampleBoundingBox hN q.1} := by
    have heq : {q : (Fin N → ι → ℝ) × (ι → ℝ) | q.2 ∈ sampleBoundingBox hN q.1} =
        ⋂ j : ι, {q : (Fin N → ι → ℝ) × (ι → ℝ) |
          sampleBoxLower hN q.1 j ≤ q.2 j ∧ q.2 j ≤ sampleBoxUpper hN q.1 j} := by
      ext q; simp [mem_sampleBoundingBox_iff, Pi.le_def, forall_and]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_le ((measurable_sampleBoxLower hN j).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
          ((measurable_sampleBoxUpper hN j).comp measurable_fst))
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hjoint)

end SampleBoundingBox

/-! ### Margellos–Goulart–Lygeros sample size and binomial tail bound -/

section MargellosBound

/-- The Margellos–Goulart–Lygeros / Alamo–Tempo–Luque explicit scenario sample size
`⌈(1 / η) * (e / (e - 1)) * (2 * p - 1 + log (1 / β))⌉₊` for uncertainty dimension `p`,
violation tolerance `η`, and confidence parameter `β`. -/
noncomputable def margellosSampleBound (p : ℕ) (η β : ℝ) : ℕ :=
  ⌈(1 / η) * (Real.exp 1 / (Real.exp 1 - 1)) * (2 * (p : ℝ) - 1 + Real.log (1 / β))⌉₊

theorem margellosSampleBound_def (p : ℕ) (η β : ℝ) :
    margellosSampleBound p η β =
      ⌈(1 / η) * (Real.exp 1 / (Real.exp 1 - 1)) *
        (2 * (p : ℝ) - 1 + Real.log (1 / β))⌉₊ := by rfl

/-- Real-valued lower bound implied by `margellosSampleBound p η β ≤ N`. -/
theorem le_cast_of_margellosSampleBound_le {p N : ℕ} {η β : ℝ}
    (hN : margellosSampleBound p η β ≤ N) :
    (1 / η) * (Real.exp 1 / (Real.exp 1 - 1)) * (2 * (p : ℝ) - 1 + Real.log (1 / β)) ≤ (N : ℝ) := by
  rw [margellosSampleBound_def] at hN
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)

/-- Whenever `1 ≤ p`, `η ∈ (0, 1)`, and `β ∈ (0, 1)`, `margellosSampleBound p η β` is at least
the support-rank threshold `2 * p`. -/
theorem two_mul_le_margellosSampleBound {p : ℕ} (hp : 1 ≤ p) {η β : ℝ}
    (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) :
    2 * p ≤ margellosSampleBound p η β := by
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h1η : 1 < 1 / η := one_lt_one_div hη.1 hη.2
  have hlog : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ.1 hβ.2)
  have he_frac : (3 : ℝ) / 2 < Real.exp 1 / (Real.exp 1 - 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hlt : ((2 * p - 1 : ℕ) : ℝ) <
      (1 / η) * (Real.exp 1 / (Real.exp 1 - 1)) * (2 * (p : ℝ) - 1 + Real.log (1 / β)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hstep1 : (3 : ℝ) / 2 < (1 / η) * (Real.exp 1 / (Real.exp 1 - 1)) := by nlinarith
    nlinarith
  have hceil : 2 * p - 1 < margellosSampleBound p η β := by
    rw [margellosSampleBound_def]; exact Nat.lt_ceil.mpr hlt
  omega

/-- Any sample count `N ≥ margellosSampleBound p η β` with `1 ≤ p` and `η, β ∈ (0, 1)` is
strictly positive (`0 < N`). -/
theorem pos_of_margellosSampleBound {p N : ℕ} (hp : 1 ≤ p) {η β : ℝ}
    (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hN : margellosSampleBound p η β ≤ N) :
    0 < N := by
  have h2p := two_mul_le_margellosSampleBound hp hη hβ; omega

/-- Alamo–Tempo–Luque Chernoff binomial-tail inequality: for `1 ≤ d`, `η ∈ (0, 1)`, `β ∈ (0, 1)`,
and `(1 / η) * (e / (e - 1)) * (d - 1 + log (1 / β)) ≤ N`, the lower binomial tail up to `d - 1`
is bounded above by `β`. -/
theorem binomialTail_le_of_margellosSampleBound {d N : ℕ} (hd : 1 ≤ d) {η β : ℝ}
    (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hN : (1 / η) * (Real.exp 1 / (Real.exp 1 - 1)) * ((d : ℝ) - 1 + Real.log (1 / β)) ≤
      (N : ℝ)) :
    ∑ k ∈ Finset.range d, (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) ≤ β := by
  set e := Real.exp 1
  have he1 : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he0 : 0 < e := zero_lt_one.trans he1
  have he_sub : 0 < e - 1 := sub_pos.mpr he1
  have hη0 : 0 < η := hη.1
  have h1η0 : 0 < 1 - η := sub_pos.mpr hη.2
  have hfilter : ∑ k ∈ Finset.range d, (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) =
      ∑ k ∈ (Finset.range d).filter (· ≤ N), (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (not_le.mp fun hle ↦ hnot (Finset.mem_filter.mpr ⟨hk, hle⟩))]
  have hterm : ∀ k ∈ (Finset.range d).filter (· ≤ N),
      (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) ≤
        e ^ (d - 1) * ((η / e) ^ k * (1 - η) ^ (N - k) * (N.choose k : ℝ)) := by
    intro k hk
    have hkd : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have h1le : 1 ≤ e ^ (d - 1) * (e ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (pow_pos he0 k)]
      exact pow_le_pow_right₀ he1.le hkd
    have hnonneg : 0 ≤ (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) := by positivity
    calc (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k)
        ≤ (e ^ (d - 1) * (e ^ k)⁻¹) * ((N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k)) :=
          le_mul_of_one_le_left hnonneg h1le
      _ = e ^ (d - 1) * ((η / e) ^ k * (1 - η) ^ (N - k) * (N.choose k : ℝ)) := by
          rw [div_pow, div_eq_mul_inv]; ring
  have hsub_range : (Finset.range d).filter (· ≤ N) ⊆ Finset.range (N + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
  have hsum_le : ∑ k ∈ Finset.range d, (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) ≤
      e ^ (d - 1) * (η / e + (1 - η)) ^ N := by
    rw [hfilter, add_pow]
    calc ∑ k ∈ (Finset.range d).filter (· ≤ N), (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k)
        ≤ ∑ k ∈ (Finset.range d).filter (· ≤ N),
            e ^ (d - 1) * ((η / e) ^ k * (1 - η) ^ (N - k) * (N.choose k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            e ^ (d - 1) * ((η / e) ^ k * (1 - η) ^ (N - k) * (N.choose k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun k _ _ ↦ by positivity
      _ = e ^ (d - 1) *
            ∑ k ∈ Finset.range (N + 1), (η / e) ^ k * (1 - η) ^ (N - k) * (N.choose k : ℝ) := by
          rw [← Finset.mul_sum]
  have hbase_eq : η / e + (1 - η) = 1 - η * ((e - 1) / e) := by field_simp; ring
  have hbase_nonneg : 0 ≤ 1 - η * ((e - 1) / e) := by rw [← hbase_eq]; positivity
  have hexp_pow : (η / e + (1 - η)) ^ N ≤ Real.exp (-(N : ℝ) * (η * ((e - 1) / e))) := by
    rw [hbase_eq]
    calc (1 - η * ((e - 1) / e)) ^ N
        ≤ (Real.exp (-(η * ((e - 1) / e)))) ^ N :=
          pow_le_pow_left₀ hbase_nonneg (by linarith [Real.add_one_le_exp (-(η * ((e - 1) / e)))]) N
      _ = Real.exp (-(N : ℝ) * (η * ((e - 1) / e))) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hed : e ^ (d - 1) = Real.exp ((d : ℝ) - 1) := by
    rw [show e ^ (d - 1) = (Real.exp 1) ^ (d - 1) from rfl, ← Real.exp_natCast_mul, mul_one,
      Nat.cast_sub hd, Nat.cast_one]
  have hexponent : ((d : ℝ) - 1) - (N : ℝ) * (η * ((e - 1) / e)) ≤ Real.log β := by
    have hpos_fac : 0 < η * ((e - 1) / e) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hN hpos_fac.le
    have hsimp : (1 / η) * (e / (e - 1)) * ((d : ℝ) - 1 + Real.log (1 / β)) *
        (η * ((e - 1) / e)) = (d : ℝ) - 1 - Real.log β := by
      rw [one_div β, Real.log_inv]
      have : η ≠ 0 := hη0.ne'; have : e ≠ 0 := he0.ne'; have : e - 1 ≠ 0 := he_sub.ne'
      field_simp; ring
    linarith
  calc ∑ k ∈ Finset.range d, (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k)
      ≤ e ^ (d - 1) * (η / e + (1 - η)) ^ N := hsum_le
    _ ≤ Real.exp ((d : ℝ) - 1) * Real.exp (-(N : ℝ) * (η * ((e - 1) / e))) := by
        rw [hed]; exact mul_le_mul_of_nonneg_left hexp_pow (Real.exp_pos _).le
    _ = Real.exp (((d : ℝ) - 1) - (N : ℝ) * (η * ((e - 1) / e))) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr hexponent
    _ = β := Real.exp_log hβ.1

end MargellosBound

/-! ### Sequential lexicographic peeling and probabilistic confidence guarantees -/

section PeelingAndConfidence

private def lexLt (p q : ℝ × ℝ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private lemma lexLt_asymm {p q : ℝ × ℝ} (h : lexLt p q) : ¬ lexLt q p := by
  rcases h with h1 | ⟨heq, h2⟩ <;> rintro (h1' | ⟨heq', h2'⟩)
  · exact lt_asymm h1 h1'
  · exact h1.ne heq'.symm
  · exact h1'.ne heq.symm
  · exact lt_asymm h2 h2'

private lemma lexLt_trans {p q r : ℝ × ℝ} (h₁ : lexLt p q) (h₂ : lexLt q r) : lexLt p r := by
  rcases h₁ with ha | ⟨ha, hb⟩ <;> rcases h₂ with hc | ⟨hc, hd⟩
  · exact Or.inl (ha.trans hc)
  · exact Or.inl (ha.trans_eq hc)
  · exact Or.inl (ha.symm ▸ hc)
  · exact Or.inr ⟨ha.trans hc, hb.trans hd⟩

private lemma lexLt_trichotomy (p q : ℝ × ℝ) : lexLt p q ∨ p = q ∨ lexLt q p := by
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

private lemma measurableSet_lexLt_prod :
    MeasurableSet {x : (ℝ × ℝ) × (ℝ × ℝ) | lexLt x.1 x.2} :=
  (measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).union
    ((measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)))

private lemma measurable_lexTail (ν : Measure (ℝ × ℝ)) [SFinite ν] :
    Measurable fun p : ℝ × ℝ ↦ ν.real {q : ℝ × ℝ | lexLt p q} :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left measurableSet_lexLt_prod)

private lemma measureReal_Ioi_lt_eq_of_noAtoms (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hnull : ∀ t : ℝ, μ {t} = 0) {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ μ.real Set.univ) :
    μ.real {t : ℝ | μ.real (Set.Ioi t) < u} = u := by
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · have hemp : {t : ℝ | μ.real (Set.Ioi t) < 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t (ht : μ.real (Set.Ioi t) < 0) ↦
        ht.not_ge measureReal_nonneg
    rw [hemp, measureReal_empty]
  · have hMpos : 0 < μ.real Set.univ := hupos.trans_le huM
    have hμ_ne : μ Set.univ ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hMpos
    let ρ : Measure ℝ := (μ Set.univ)⁻¹ • μ
    have hprob : IsProbabilityMeasure ρ :=
      ⟨by simp [ρ, smul_apply, ENNReal.inv_mul_cancel hμ_ne (measure_ne_top μ Set.univ)]⟩
    have hnull_ρ : NullSingletonClass ρ := ⟨fun t ↦ by simp [ρ, smul_apply, hnull t]⟩
    have hIoi_eq : ∀ t : ℝ, μ.real (Set.Ioi t) = μ.real Set.univ * (1 - cdf ρ t) := fun t ↦ by
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf ρ t]
      have hρr : ρ.real (Set.Ioi t) = (μ.real Set.univ)⁻¹ * μ.real (Set.Ioi t) := by
        simp [ρ, Measure.real, smul_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [hρr, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
    have hset : {t : ℝ | μ.real (Set.Ioi t) < u} =
        cdf ρ ⁻¹' Set.Ioi (1 - u / μ.real Set.univ) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, hIoi_eq]
      constructor <;> intro h
      · have h1 : μ.real Set.univ - u < cdf ρ t * μ.real Set.univ := by linarith
        have h2 := (div_lt_iff₀ hMpos).mpr h1
        rwa [sub_div, div_self hMpos.ne'] at h2
      · have h1 : (μ.real Set.univ - u) / μ.real Set.univ < cdf ρ t := by
          rwa [sub_div, div_self hMpos.ne']
        have h2 := (div_lt_iff₀ hMpos).mp h1
        linarith
    have hρ_eval : ρ (cdf ρ ⁻¹' Set.Ioi (1 - u / μ.real Set.univ)) =
        ENNReal.ofReal (u / μ.real Set.univ) := by
      rw [← Measure.map_apply (monotone_cdf ρ).measurable measurableSet_Ioi,
        Measure.cdf_map_eq_volume_restrict ρ, Measure.restrict_apply measurableSet_Ioi]
      have hinter : Set.Ioi (1 - u / μ.real Set.univ) ∩ Set.Icc (0 : ℝ) 1 =
          Set.Ioc (1 - u / μ.real Set.univ) 1 := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        have hle1 : u / μ.real Set.univ ≤ 1 := (div_le_one hMpos).mpr huM
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
      rw [hinter, Real.volume_Ioc]; ring_nf
    rw [hset]
    have hμ_eval : μ (cdf ρ ⁻¹' Set.Ioi (1 - u / μ.real Set.univ)) =
        μ Set.univ * ρ (cdf ρ ⁻¹' Set.Ioi (1 - u / μ.real Set.univ)) := by
      simp only [ρ, smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hμ_ne (measure_ne_top μ Set.univ), one_mul]
    rw [Measure.real, hμ_eval, hρ_eval, ENNReal.toReal_mul, ← Measure.real,
      ENNReal.toReal_ofReal (div_nonneg hupos.le hMpos.le), mul_div_cancel₀ _ hMpos.ne']

private lemma measureReal_lexTail_lt_eq (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (hfib : ∀ t : ℝ, ν (Set.univ ×ˢ {t}) = 0) {s : ℝ}
    (hs0 : 0 < s) (hsM : s < ν.real Set.univ) :
    ν.real {p : ℝ × ℝ | ν.real {q : ℝ × ℝ | lexLt p q} < s} = s := by
  let M := ν.real Set.univ
  have hMpos : 0 < M := hs0.trans hsM
  have hν_ne : ν Set.univ ≠ 0 := fun h0 ↦ by simp [M, Measure.real, h0] at hMpos
  let ν₀ : Measure (ℝ × ℝ) := (ν Set.univ)⁻¹ • ν
  have hprob₀ : IsProbabilityMeasure ν₀ :=
    ⟨by simp [ν₀, smul_apply, ENNReal.inv_mul_cancel hν_ne (measure_ne_top ν Set.univ)]⟩
  let ν₁ : Measure ℝ := ν₀.map (fun p : ℝ × ℝ ↦ -p.1)
  have hfm : Measurable (fun p : ℝ × ℝ ↦ -p.1) := measurable_fst.neg
  have hprob₁ : IsProbabilityMeasure ν₁ :=
    ⟨by rw [Measure.map_apply hfm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let q := s / M
  have hq0 : 0 < q := div_pos hs0 hMpos
  have hq1 : q < 1 := (div_lt_one hMpos).mpr hsM
  let bStar := ν₁.quantile q
  let aStar := -bStar
  let mPlus := ν.real {p : ℝ × ℝ | aStar < p.1}
  let μa : Measure ℝ := (ν.restrict ({aStar} ×ˢ Set.univ)).map Prod.snd
  have hν₀_scale : ∀ {E : Set (ℝ × ℝ)}, ν.real E = M * ν₀.real E := fun {E} ↦ by
    have hM_def : (ν Set.univ).toReal = M := rfl
    simp only [ν₀, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, hM_def]
    rw [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul]
  have hcdf_eq : ∀ x : ℝ, M * cdf ν₁ x = ν.real {p : ℝ × ℝ | -x ≤ p.1} := fun x ↦ by
    rw [cdf_eq_real, Measure.real, Measure.map_apply hfm measurableSet_Iic, ← Measure.real,
      ← hν₀_scale]
    congr 1; ext p; simp [neg_le]
  have hμa_apply : ∀ {E : Set ℝ}, MeasurableSet E → μa E = ν ({aStar} ×ˢ E) := fun hE ↦ by
    rw [Measure.map_apply measurable_snd hE,
      Measure.restrict_apply' ((measurableSet_singleton aStar).prod MeasurableSet.univ)]
    congr 1; ext p; simp [and_comm]
  have hμa_real : ∀ {E : Set ℝ}, MeasurableSet E → μa.real E = ν.real ({aStar} ×ˢ E) :=
    fun hE ↦ by simp [Measure.real, hμa_apply hE]
  have hmPlus_le : mPlus ≤ s := by
    have h1 := ν₁.measureReal_Iio_quantile_le hq0
    rw [Measure.real, Measure.map_apply hfm measurableSet_Iio, ← Measure.real] at h1
    have hpre : (fun p : ℝ × ℝ ↦ -p.1) ⁻¹' Set.Iio bStar = {p : ℝ × ℝ | aStar < p.1} := by
      ext p; simp [aStar, neg_lt]
    rw [hpre] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hMpos.le
    rwa [← hν₀_scale, show M * q = s from mul_div_cancel₀ s hMpos.ne'] at hmul
  have hs_le_sum : s ≤ mPlus + μa.real Set.univ := by
    have hge_split : ν.real {p : ℝ × ℝ | aStar ≤ p.1} = mPlus + μa.real Set.univ := by
      have heq : {p : ℝ × ℝ | aStar ≤ p.1} =
          {p : ℝ × ℝ | aStar < p.1} ∪ ({aStar} ×ˢ Set.univ) := by
        ext p; simp [le_iff_lt_or_eq, eq_comm]
      have hdisj : Disjoint {p : ℝ × ℝ | aStar < p.1} ({aStar} ×ˢ Set.univ) :=
        Set.disjoint_left.mpr fun p (hp1 : aStar < p.1) hp2 ↦ hp1.ne' hp2.1
      rw [heq, measureReal_union hdisj ((measurableSet_singleton aStar).prod MeasurableSet.univ),
        hμa_real MeasurableSet.univ]
    have h2 := mul_le_mul_of_nonneg_left (ν₁.le_cdf_quantile hq1) hMpos.le
    rw [hcdf_eq bStar, show -bStar = aStar from rfl, hge_split,
      show M * q = s from mul_div_cancel₀ s hMpos.ne'] at h2
    exact h2
  have hdecomp : {p : ℝ × ℝ | ν.real {w : ℝ × ℝ | lexLt p w} < s} =
      {p : ℝ × ℝ | aStar < p.1} ∪ ({aStar} ×ˢ {t : ℝ | μa.real (Set.Ioi t) < s - mPlus}) := by
    ext ⟨a, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff]
    rcases lt_trichotomy a aStar with hlt | rfl | hgt
    · refine iff_of_false (not_lt.mpr ?_) (by rintro (h | ⟨rfl, -⟩) <;> linarith)
      have hge := mul_le_mul_of_nonneg_left (ν₁.le_cdf_quantile hq1) hMpos.le
      rw [hcdf_eq bStar, show -bStar = aStar from rfl,
        show M * q = s from mul_div_cancel₀ s hMpos.ne'] at hge
      exact hge.trans (measureReal_mono fun w (hw : aStar ≤ w.1) ↦ Or.inl (hlt.trans_le hw))
    · have hφ_eq : ν.real {w : ℝ × ℝ | lexLt (aStar, t) w} = mPlus + μa.real (Set.Ioi t) := by
        have heq : {w : ℝ × ℝ | lexLt (aStar, t) w} =
            {w : ℝ × ℝ | aStar < w.1} ∪ ({aStar} ×ˢ Set.Ioi t) := by
          ext w; simp [lexLt, eq_comm]
        have hdisj : Disjoint {w : ℝ × ℝ | aStar < w.1} ({aStar} ×ˢ Set.Ioi t) :=
          Set.disjoint_left.mpr fun w (hw1 : aStar < w.1) hw2 ↦ hw1.ne' hw2.1
        rw [heq, measureReal_union hdisj ((measurableSet_singleton aStar).prod measurableSet_Ioi),
          hμa_real measurableSet_Ioi]
      rw [hφ_eq]
      exact ⟨fun h ↦ Or.inr ⟨rfl, by linarith⟩, fun h ↦ by rcases h with h | ⟨-, h⟩ <;> linarith⟩
    · refine iff_of_true ?_ (Or.inl hgt)
      have hneg_lt : -a < bStar := by dsimp only [aStar] at hgt; linarith
      have hcdf_lt := mul_lt_mul_of_pos_left ((ν₁.lt_quantile_iff hq0 hq1).mp hneg_lt) hMpos
      rw [hcdf_eq (-a), neg_neg, show M * q = s from mul_div_cancel₀ s hMpos.ne'] at hcdf_lt
      refine (measureReal_mono (s₁ := {w : ℝ × ℝ | lexLt (a, t) w})
        (s₂ := {p : ℝ × ℝ | a ≤ p.1}) fun w hw ↦ ?_).trans_lt hcdf_lt
      rcases hw with (hw1 : a < w.1) | ⟨hw1 : a = w.1, -⟩
      · exact hw1.le
      · exact hw1.le
  have hE_meas : MeasurableSet {t : ℝ | μa.real (Set.Ioi t) < s - mPlus} :=
    (show Antitone fun t : ℝ ↦ μa.real (Set.Ioi t) from
      fun _ _ ht ↦ measureReal_mono (Set.Ioi_subset_Ioi ht)).measurable measurableSet_Iio
  have hnull_μa : ∀ t : ℝ, μa {t} = 0 := fun t ↦
    nonpos_iff_eq_zero.mp (((hμa_apply (measurableSet_singleton t)).trans_le
      (measure_mono (Set.prod_mono (Set.subset_univ _) Subset.rfl))).trans_eq (hfib t))
  have hdisj_dec : Disjoint {p : ℝ × ℝ | aStar < p.1}
      ({aStar} ×ˢ {t : ℝ | μa.real (Set.Ioi t) < s - mPlus}) :=
    Set.disjoint_left.mpr fun p (hp1 : aStar < p.1) hp2 ↦ hp1.ne' hp2.1
  rw [hdecomp, measureReal_union hdisj_dec ((measurableSet_singleton aStar).prod hE_meas),
    ← hμa_real hE_meas, measureReal_Ioi_lt_eq_of_noAtoms μa hnull_μa (by linarith) (by linarith)]
  dsimp only [mPlus]; ring

private lemma map_lexTail_eq_volume_restrict (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν]
    (hfib : ∀ t : ℝ, ν (Set.univ ×ˢ {t}) = 0) :
    ν.map (fun p : ℝ × ℝ ↦ ν.real {q : ℝ × ℝ | lexLt p q}) =
      volume.restrict (Set.Icc 0 (ν.real Set.univ)) := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ ν.real {q : ℝ × ℝ | lexLt p q}
  let M := ν.real Set.univ
  refine Measure.ext_of_Iic _ _ fun s ↦ ?_
  rw [Measure.map_apply (measurable_lexTail ν) measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hemp1 : φ ⁻¹' Set.Iic s = ∅ :=
      Set.eq_empty_of_forall_notMem fun p (hp : φ p ≤ s) ↦
        (hs0.trans_le' hp).not_ge measureReal_nonneg
    have hemp2 : Set.Iic s ∩ Set.Icc 0 M = ∅ :=
      Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2, _⟩ ↦ hs0.not_ge (hx2.trans hx1)
    rw [hemp1, hemp2, measure_empty, measure_empty]
  · rcases lt_or_ge s M with hsM | hsM
    · have hinter : Set.Iic s ∩ Set.Icc 0 M = Set.Icc 0 s := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hsM.le⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]
      let seq : ℕ → ℝ := fun n ↦ s + (M - s) / ((n : ℝ) + 2)
      have hseq_pos : ∀ n, 0 < seq n := fun n ↦
        add_pos_of_nonneg_of_pos hs0 (div_pos (sub_pos.mpr hsM) (by positivity))
      have hseq_lt : ∀ n, seq n < M := fun n ↦ by
        dsimp only [seq]
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [div_lt_self (sub_pos.mpr hsM) hgt1]
      have hanti : Antitone (fun n : ℕ ↦ φ ⁻¹' Set.Iio (seq n)) := by
        intro m n hmn p (hp : φ p < seq n)
        change φ p < seq m
        have hdiv : (M - s) / ((n : ℝ) + 2) ≤ (M - s) / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left (sub_pos.mpr hsM).le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 2)
        dsimp only [seq] at hp ⊢
        linarith
      have hi : (⋂ n : ℕ, φ ⁻¹' Set.Iio (seq n)) = φ ⁻¹' Set.Iic s := by
        ext p; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Set.mem_Iic]
        refine ⟨fun h ↦ le_of_not_gt fun hgt ↦ ?_, fun hle n ↦ ?_⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hgt) (sub_pos.mpr hsM))
          have h1 : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          have h2 := mul_lt_mul_of_pos_left (h1.trans hn) (sub_pos.mpr hsM)
          rw [mul_one_div, mul_div_cancel₀ _ (sub_pos.mpr hsM).ne'] at h2
          dsimp only [seq] at h; linarith [h n]
        · dsimp only [seq]
          linarith [div_pos (sub_pos.mpr hsM) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have htend_m := tendsto_measure_iInter_atTop
        (fun n ↦ ((measurable_lexTail ν) measurableSet_Iio).nullMeasurableSet) hanti
        ⟨0, measure_ne_top ν _⟩
      rw [hi] at htend_m
      have heval : (ν ∘ fun n : ℕ ↦ φ ⁻¹' Set.Iio (seq n)) =
          fun n ↦ ENNReal.ofReal (seq n) := funext fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← Measure.real]
        exact congrArg ENNReal.ofReal (measureReal_lexTail_lt_eq ν hfib (hseq_pos n) (hseq_lt n))
      rw [heval] at htend_m
      have htend_seq : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (seq n)) atTop
          (𝓝 (ENNReal.ofReal s)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (by simpa [seq] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
      exact tendsto_nhds_unique htend_m htend_seq
    · have huniv : φ ⁻¹' Set.Iic s = Set.univ :=
        Set.eq_univ_of_forall fun p ↦ (measureReal_mono (Set.subset_univ _)).trans hsM
      have hinter : Set.Iic s ∩ Set.Icc 0 M = Set.Icc 0 M := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.trans hsM, h1, h2⟩⟩
      rw [huniv, hinter, Real.volume_Icc, sub_zero]; dsimp only [M]
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]

private def peelMem {Ω : Type*} (τ : Ω → ℝ) :
    List (Ω → ℝ) → ∀ {N : ℕ}, (Fin N → Ω) → Ω → Prop
  | [], _, _, _ => True
  | _ :: _, 0, _, _ => False
  | f :: fs, _ + 1, z, y =>
      ∃ i, (∀ k, k ≠ i → lexLt (f (z i), τ (z i)) (f (z k), τ (z k))) ∧
        lexLt (f (z i), τ (z i)) (f y, τ y) ∧
        peelMem τ fs (fun k ↦ z (i.succAbove k)) y

private lemma measurableSet_peelMem {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ}
    (hτ : Measurable τ) :
    ∀ (L : List (Ω → ℝ)), (∀ f ∈ L, Measurable f) → ∀ (N : ℕ),
      MeasurableSet {q : (Fin N → Ω) × Ω | peelMem τ L q.1 q.2}
  | [], _, _ => MeasurableSet.univ
  | _ :: _, _, 0 => MeasurableSet.empty
  | f :: fs, hL, n + 1 => by
      have hf : Measurable f := hL f List.mem_cons_self
      have hfs : ∀ g ∈ fs, Measurable g := fun g hg ↦ hL g (List.mem_cons_of_mem f hg)
      have heq : {q : (Fin (n + 1) → Ω) × Ω | peelMem τ (f :: fs) q.1 q.2} =
          ⋃ i : Fin (n + 1),
            (⋂ k : Fin (n + 1), {q : (Fin (n + 1) → Ω) × Ω |
              k ≠ i → lexLt (f (q.1 i), τ (q.1 i)) (f (q.1 k), τ (q.1 k))}) ∩
            {q : (Fin (n + 1) → Ω) × Ω | lexLt (f (q.1 i), τ (q.1 i)) (f q.2, τ q.2)} ∩
            ((fun q : (Fin (n + 1) → Ω) × Ω ↦ (fun k : Fin n ↦ q.1 (i.succAbove k), q.2)) ⁻¹'
              {r : (Fin n → Ω) × Ω | peelMem τ fs r.1 r.2}) := by
        ext q; simp [peelMem, and_assoc]
      rw [heq]
      refine MeasurableSet.iUnion fun i ↦ ?_
      have hm_pair : ∀ m : Fin (n + 1), Measurable fun q : (Fin (n + 1) → Ω) × Ω ↦
          (f (q.1 m), τ (q.1 m)) := fun m ↦
        (hf.comp ((measurable_pi_apply m).comp measurable_fst)).prodMk
          (hτ.comp ((measurable_pi_apply m).comp measurable_fst))
      have hm_y : Measurable fun q : (Fin (n + 1) → Ω) × Ω ↦ (f q.2, τ q.2) :=
        (hf.comp measurable_snd).prodMk (hτ.comp measurable_snd)
      refine ((MeasurableSet.iInter fun k ↦ ?_).inter
        (measurableSet_lexLt_prod.preimage ((hm_pair i).prodMk hm_y))).inter
        ((measurableSet_peelMem hτ fs hfs n).preimage
          ((Measurable.of_eval fun k ↦
            (measurable_pi_apply (i.succAbove k)).comp measurable_fst).prodMk measurable_snd))
      by_cases hki : k = i
      · subst hki; simp
      · simpa [hki] using measurableSet_lexLt_prod.preimage ((hm_pair i).prodMk (hm_pair k))

private lemma peelMem_exists_le {Ω : Type*} {τ : Ω → ℝ} :
    ∀ (L : List (Ω → ℝ)) {N : ℕ} (z : Fin N → Ω) {y : Ω},
      peelMem τ L z y → ∀ g ∈ L, ∃ m : Fin N, g (z m) ≤ g y
  | [], _, _, _, _, _, hg => nomatch hg
  | _ :: _, 0, _, _, hp, _, _ => False.elim hp
  | f :: fs, _ + 1, z, y, ⟨i, _, hlex, hrest⟩, g, hg => by
      rcases List.mem_cons.mp hg with rfl | hgfs
      · exact ⟨i, hlex.elim le_of_lt fun h ↦ h.1.le⟩
      · obtain ⟨k, hk⟩ := peelMem_exists_le fs (fun k ↦ z (i.succAbove k)) hrest g hgfs
        exact ⟨i.succAbove k, hk⟩

private lemma exists_lexMin_of_injective {Ω : Type*} (f τ : Ω → ℝ) {n : ℕ}
    (z : Fin (n + 1) → Ω) (hinj : Injective (fun k ↦ τ (z k))) :
    ∃ i : Fin (n + 1), ∀ k : Fin (n + 1), k ≠ i →
      lexLt (f (z i), τ (z i)) (f (z k), τ (z k)) := by
  induction n with
  | zero => exact ⟨0, fun k hk ↦ absurd (Fin.eq_zero k) hk⟩
  | succ m ih =>
      obtain ⟨i₀, hi₀⟩ := ih (fun k ↦ z k.castSucc) fun a b hab ↦ Fin.castSucc_inj.mp (hinj hab)
      rcases lexLt_trichotomy (f (z i₀.castSucc), τ (z i₀.castSucc))
        (f (z (Fin.last (m + 1))), τ (z (Fin.last (m + 1)))) with hlt | heq | hgt
      · exact ⟨i₀.castSucc, Fin.lastCases (fun _ ↦ hlt) fun k hk ↦
          hi₀ k fun h ↦ hk (congrArg Fin.castSucc h)⟩
      · exact absurd (congrArg Prod.snd heq) fun hτeq ↦
          (Fin.castSucc_lt_last i₀).ne (hinj hτeq)
      · refine ⟨Fin.last (m + 1), Fin.lastCases (fun hk ↦ absurd rfl hk) fun k _ ↦ ?_⟩
        by_cases hk : k = i₀
        · subst hk; exact hgt
        · exact lexLt_trans hgt (hi₀ k hk)

private lemma measure_not_injective_eq_zero {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsFiniteMeasure Q] {τ : Ω → ℝ} (hτ : Measurable τ)
    (hnull : ∀ t : ℝ, Q (τ ⁻¹' {t}) = 0) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ Q) {z : Fin m → Ω | ¬ Injective (fun k ↦ τ (z k))} = 0 := by
  have hsub : {z : Fin m → Ω | ¬ Injective (fun k ↦ τ (z k))} ⊆
      ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), {z : Fin m → Ω | τ (z i) = τ (z j)} := by
    intro z hz; simp only [Injective, Set.mem_ofPred_eq, not_forall] at hz
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hz
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij_ne, hij_eq⟩⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ ?_)
  cases m with
  | zero => exact i.elim0
  | succ n =>
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) i
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) i
      have hmeas_eq : MeasurableSet {p : Ω × (Fin n → Ω) | τ p.1 = τ (p.2 k)} :=
        measurableSet_eq_fun (hτ.comp measurable_fst)
          (hτ.comp ((measurable_pi_apply k).comp measurable_snd))
      have hpre : {z : Fin (n + 1) → Ω | τ (z i) = τ (z (i.succAbove k))} =
          e ⁻¹' {p : Ω × (Fin n → Ω) | τ p.1 = τ (p.2 k)} := by
        ext z; simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply]
      rw [hpre, hmp.measure_preimage hmeas_eq.nullMeasurableSet, Measure.prod_apply hmeas_eq]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas_eq)).mpr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hsec : Prod.mk x ⁻¹' {p : Ω × (Fin n → Ω) | τ p.1 = τ (p.2 k)} =
          Set.univ.pi (fun r : Fin n ↦ if r = k then τ ⁻¹' {τ x} else Set.univ) := by
        ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
        refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
        · split_ifs with hr
          · subst hr; exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr h.symm)
          · exact Set.mem_univ _
        · have hk := h k
          simp only [↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at hk
          exact hk.symm
      rw [hsec, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hnull (τ x)])

private noncomputable def peelUpper (n d : ℕ) (c s : ℝ) : ℝ :=
  if s < c then s ^ n else ∑ j ∈ Finset.range d, (n.choose j : ℝ) * (s - c) ^ j * c ^ (n - j)

private lemma integrableOn_peelUpper (n d : ℕ) {c M : ℝ} (hc0 : 0 < c) (hcM : c ≤ M) :
    IntegrableOn (peelUpper n d c) (Set.Icc 0 M) volume := by
  rw [(Set.Ico_union_Icc_eq_Icc hc0.le hcM).symm]
  refine IntegrableOn.union ?_ ?_
  · exact ((continuous_pow n).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).congr_fun
      (fun s hs ↦ by simp [peelUpper, hs.2]) measurableSet_Ico
  · have hcont : Continuous fun s : ℝ ↦
        ∑ j ∈ Finset.range d, (n.choose j : ℝ) * (s - c) ^ j * c ^ (n - j) := by fun_prop
    exact hcont.integrableOn_Icc.congr_fun
      (fun s hs ↦ by simp [peelUpper, not_lt.mpr hs.1]) measurableSet_Icc

private lemma mul_setIntegral_peelUpper_eq {n d : ℕ} {c M : ℝ} (hc0 : 0 < c) (hcM : c ≤ M) :
    ((n : ℝ) + 1) * ∫ s in Set.Icc 0 M, peelUpper n d c s =
      ∑ k ∈ Finset.range (d + 1), ((n + 1).choose k : ℝ) * (M - c) ^ k * c ^ (n + 1 - k) := by
  have hint := integrableOn_peelUpper n d hc0 hcM
  have hIcc : Set.Icc 0 M = Set.Ico 0 c ∪ Set.Icc c M :=
    (Set.Ico_union_Icc_eq_Icc hc0.le hcM).symm
  have hdisj : Disjoint (Set.Ico 0 c) (Set.Icc c M) :=
    Set.disjoint_left.mpr fun s (h1 : s ∈ Set.Ico 0 c) (h2 : s ∈ Set.Icc c M) ↦ h1.2.not_ge h2.1
  rw [hIcc, setIntegral_union hdisj measurableSet_Icc
    (hint.mono_set (hIcc ▸ Set.subset_union_left))
    (hint.mono_set (hIcc ▸ Set.subset_union_right))]
  have hp1 : ∫ s in Set.Ico 0 c, peelUpper n d c s = c ^ (n + 1) / ((n : ℝ) + 1) := by
    have hcongr1 : ∫ s in Set.Ico 0 c, peelUpper n d c s = ∫ s in Set.Ico 0 c, s ^ n :=
      setIntegral_congr_fun measurableSet_Ico fun s hs ↦ by simp [peelUpper, hs.2]
    rw [hcongr1, Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc0.le,
      integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  have hp2 : ∫ s in Set.Icc c M, peelUpper n d c s =
      ∑ j ∈ Finset.range d,
        (n.choose j : ℝ) * c ^ (n - j) * ((M - c) ^ (j + 1) / ((j : ℝ) + 1)) := by
    have hcongr2 : ∫ s in Set.Icc c M, peelUpper n d c s =
        ∫ s in Set.Icc c M,
          ∑ j ∈ Finset.range d, (n.choose j : ℝ) * (s - c) ^ j * c ^ (n - j) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp [peelUpper, not_lt.mpr hs.1]
    rw [hcongr2, integral_finsetSum (Finset.range d)
      (f := fun j (s : ℝ) ↦ (n.choose j : ℝ) * (s - c) ^ j * c ^ (n - j))
      fun j _ ↦ (by fun_prop : Continuous _).integrableOn_Icc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hcM]
    have hfn : (fun s : ℝ ↦ (n.choose j : ℝ) * (s - c) ^ j * c ^ (n - j)) =
        fun s : ℝ ↦ ((n.choose j : ℝ) * c ^ (n - j)) * (s - c) ^ j := by ext s; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s ^ j) c, sub_self, integral_pow,
      zero_pow (Nat.succ_ne_zero j), sub_zero]
  rw [hp1, hp2, mul_add, mul_div_cancel₀ _ (by positivity), Finset.mul_sum,
    Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_mul,
    Nat.sub_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : ((n : ℝ) + 1) * (n.choose j : ℝ) =
      ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  have hchoose_id : ((n : ℝ) + 1) * (n.choose j : ℝ) / ((j : ℝ) + 1) =
      ((n + 1).choose (j + 1) : ℝ) := by rw [hcast, mul_div_cancel_right₀ _ (by positivity)]
  rw [Nat.succ_sub_succ_eq_sub n j, ← hchoose_id]; ring

private lemma measureReal_peelMem_lt_le {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → ℝ}
    (hτ : Measurable τ) :
    ∀ (L : List (Ω → ℝ)), (∀ f ∈ L, Measurable f) →
      ∀ {N : ℕ}, L.length ≤ N → ∀ (Q : Measure Ω) [IsFiniteMeasure Q],
      (∀ t : ℝ, Q (τ ⁻¹' {t}) = 0) → ∀ {c : ℝ}, 0 < c → c ≤ Q.real Set.univ →
      (Measure.pi fun _ : Fin N ↦ Q).real
        {z : Fin N → Ω | Q.real {y : Ω | peelMem τ L z y} < c} ≤
        ∑ k ∈ Finset.range L.length,
          (N.choose k : ℝ) * (Q.real Set.univ - c) ^ k * c ^ (N - k)
  | [], _, N, _, Q, _, _, c, _, hcM => by
      have hemp : {z : Fin N → Ω | Q.real {y : Ω | peelMem τ [] z y} < c} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z (hz : Q.real {y : Ω | peelMem τ [] z y} < c) ↦ by
          simp only [peelMem, Set.ofPred_true] at hz
          exact hz.not_ge hcM
      rw [hemp, measureReal_empty]
      simp
  | _ :: _, _, 0, hlen, _, _, _, _, _, _ => absurd hlen (by simp)
  | f :: fs, hL, n + 1, hlen, Q, _, hnull, c, hc0, hcM => by
      have hf : Measurable f := hL f List.mem_cons_self
      have hfs : ∀ g ∈ fs, Measurable g := fun g hg ↦ hL g (List.mem_cons_of_mem f hg)
      have hlen' : fs.length ≤ n := Nat.le_of_succ_le_succ hlen
      let d := fs.length
      let M := Q.real Set.univ
      let A : Ω → Set Ω := fun x ↦ {y : Ω | lexLt (f x, τ x) (f y, τ y)}
      have hA_meas : ∀ x : Ω, MeasurableSet (A x) := fun x ↦
        measurableSet_lexLt_prod.preimage (measurable_const.prodMk (hf.prodMk hτ))
      let C : Fin (n + 1) → Set (Fin (n + 1) → Ω) := fun i ↦
        {z | ∀ k : Fin (n + 1), k ≠ i → lexLt (f (z i), τ (z i)) (f (z k), τ (z k))}
      have hC_meas : ∀ i, MeasurableSet (C i) := fun i ↦ by
        have heq : C i = ⋂ k : Fin (n + 1), {z : Fin (n + 1) → Ω |
            k ≠ i → lexLt (f (z i), τ (z i)) (f (z k), τ (z k))} := by ext z; simp [C]
        rw [heq]; refine MeasurableSet.iInter fun k ↦ ?_
        by_cases hki : k = i
        · subst hki; simp
        · simpa [hki] using measurableSet_lexLt_prod.preimage
            (((hf.comp (measurable_pi_apply i)).prodMk (hτ.comp (measurable_pi_apply i))).prodMk
              ((hf.comp (measurable_pi_apply k)).prodMk (hτ.comp (measurable_pi_apply k))))
      have hC_disj : Pairwise (Disjoint on C) := fun i j hij ↦
        Set.disjoint_left.mpr fun z (hzi : z ∈ C i) (hzj : z ∈ C j) ↦
          lexLt_asymm (hzi j hij.symm) (hzj i hij)
      let Bad : Set (Fin (n + 1) → Ω) := {z | Q.real {y : Ω | peelMem τ (f :: fs) z y} < c}
      have hC_compl_null : (Measure.pi fun _ : Fin (n + 1) ↦ Q) (⋃ i, C i)ᶜ = 0 := by
        refine measure_mono_null ?_ (measure_not_injective_eq_zero Q hτ hnull (n + 1))
        intro z hz hinj
        obtain ⟨i, hi⟩ := exists_lexMin_of_injective f τ z hinj
        exact hz (Set.mem_iUnion.mpr ⟨i, hi⟩)
      have hBad_decomp : (Measure.pi fun _ : Fin (n + 1) ↦ Q).real Bad =
          ∑ i : Fin (n + 1), (Measure.pi fun _ : Fin (n + 1) ↦ Q).real (Bad ∩ C i) := by
        have hBad_meas : MeasurableSet Bad :=
          (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
            (measurableSet_peelMem hτ (f :: fs) hL (n + 1)))) measurableSet_Iio
        let Ppi := Measure.pi fun _ : Fin (n + 1) ↦ Q
        have hBad_eq : Ppi Bad = Ppi (Bad ∩ ⋃ i, C i) := by
          refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
          calc Ppi Bad
              ≤ Ppi ((Bad ∩ ⋃ i, C i) ∪ (⋃ i, C i)ᶜ) :=
                measure_mono fun z hz ↦ by
                  by_cases h : z ∈ ⋃ i, C i
                  · exact Or.inl ⟨hz, h⟩
                  · exact Or.inr h
            _ ≤ Ppi (Bad ∩ ⋃ i, C i) + Ppi (⋃ i, C i)ᶜ := measure_union_le _ _
            _ = Ppi (Bad ∩ ⋃ i, C i) := by rw [hC_compl_null, add_zero]
        change (Ppi Bad).toReal = ∑ i : Fin (n + 1), (Ppi (Bad ∩ C i)).toReal
        rw [hBad_eq, Set.inter_iUnion,
          measure_iUnion (fun i j hij ↦ (hC_disj hij).mono Set.inter_subset_right
            Set.inter_subset_right) (fun i ↦ hBad_meas.inter (hC_meas i)),
          tsum_fintype, ENNReal.toReal_sum fun i _ ↦ measure_ne_top _ _]
      let E : Set (Ω × (Fin n → Ω)) :=
        {p | (∀ k : Fin n, p.2 k ∈ A p.1) ∧
          (Q.restrict (A p.1)).real {y : Ω | peelMem τ fs p.2 y} < c}
      have hE_meas : MeasurableSet E := by
        have hE1 : MeasurableSet {p : Ω × (Fin n → Ω) | ∀ k : Fin n, p.2 k ∈ A p.1} := by
          have heq : {p : Ω × (Fin n → Ω) | ∀ k : Fin n, p.2 k ∈ A p.1} =
              ⋂ k : Fin n, {p : Ω × (Fin n → Ω) |
                lexLt (f p.1, τ p.1) (f (p.2 k), τ (p.2 k))} := by ext p; simp [A]
          rw [heq]; exact MeasurableSet.iInter fun k ↦ measurableSet_lexLt_prod.preimage
            (((hf.comp measurable_fst).prodMk (hτ.comp measurable_fst)).prodMk
              ((hf.comp ((measurable_pi_apply k).comp measurable_snd)).prodMk
                (hτ.comp ((measurable_pi_apply k).comp measurable_snd))))
        have hjoint : MeasurableSet {q : (Ω × (Fin n → Ω)) × Ω |
            q.2 ∈ A q.1.1 ∧ peelMem τ fs q.1.2 q.2} :=
          (measurableSet_lexLt_prod.preimage
            (((hf.comp (measurable_fst.comp measurable_fst)).prodMk
              (hτ.comp (measurable_fst.comp measurable_fst))).prodMk
              ((hf.comp measurable_snd).prodMk (hτ.comp measurable_snd)))).inter
            ((measurableSet_peelMem hτ fs hfs n).preimage
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hfn_eq : (fun p : Ω × (Fin n → Ω) ↦
            (Q.restrict (A p.1)).real {y : Ω | peelMem τ fs p.2 y}) =
            fun p ↦ (Q (Prod.mk p ⁻¹' {q : (Ω × (Fin n → Ω)) × Ω |
              q.2 ∈ A q.1.1 ∧ peelMem τ fs q.1.2 q.2})).toReal := by
          ext p; rw [Measure.real, Measure.restrict_apply' (hA_meas p.1)]
          congr 2; ext y; simp [and_comm]
        have hm2 : Measurable (fun p : Ω × (Fin n → Ω) ↦
            (Q.restrict (A p.1)).real {y : Ω | peelMem τ fs p.2 y}) := by
          rw [hfn_eq]
          exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hjoint)
        exact hE1.inter (hm2 measurableSet_Iio)
      have hterm_eq : ∀ i : Fin (n + 1),
          (Measure.pi fun _ : Fin (n + 1) ↦ Q).real (Bad ∩ C i) =
            (Q.prod (Measure.pi fun _ : Fin n ↦ Q)).real E := by
        intro i
        let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) i
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) i
        have hpre : Bad ∩ C i = ei ⁻¹' E := by
          ext z
          have hei1 : (ei z).1 = z i := rfl
          have hei2 : (ei z).2 = fun k ↦ z (i.succAbove k) :=
            funext fun k ↦ Fin.removeNth_apply ..
          have hci_iff : z ∈ C i ↔ ∀ k : Fin n, z (i.succAbove k) ∈ A (z i) :=
            ⟨fun hci k ↦ hci (i.succAbove k) (Fin.succAbove_ne i k),
             fun hsub k hki ↦ let ⟨m, hm⟩ := Fin.exists_succAbove_eq hki; hm ▸ hsub m⟩
          have hpeel_of_ci : z ∈ C i → {y : Ω | peelMem τ (f :: fs) z y} =
              {y : Ω | peelMem τ fs (fun k ↦ z (i.succAbove k)) y} ∩ A (z i) := fun hci ↦ by
            ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, peelMem, A]
            refine ⟨fun ⟨j, hj1, hj2, hj3⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨i, hci, h2, h1⟩⟩
            have hji : j = i := by
              by_contra hne; exact lexLt_asymm (hj1 i (Ne.symm hne)) (hci j hne)
            subst hji; exact ⟨hj3, hj2⟩
          simp only [Set.mem_inter_iff, Set.mem_preimage, E, Set.mem_ofPred_eq, hei1, hei2]
          refine ⟨fun ⟨hbad, hci⟩ ↦ ⟨hci_iff.mp hci, ?_⟩, fun ⟨hsub, hbad⟩ ↦ ?_⟩
          · have hbad' : Q.real {y : Ω | peelMem τ (f :: fs) z y} < c := hbad
            rwa [hpeel_of_ci hci, Measure.real,
              ← Measure.restrict_apply' (hA_meas (z i)), ← Measure.real] at hbad'
          · have hci := hci_iff.mpr hsub
            refine ⟨?_, hci⟩
            change Q.real {y : Ω | peelMem τ (f :: fs) z y} < c
            rwa [hpeel_of_ci hci, Measure.real,
              ← Measure.restrict_apply' (hA_meas (z i)), ← Measure.real]
        rw [hpre, Measure.real, hmp.measure_preimage hE_meas.nullMeasurableSet, ← Measure.real]
      rw [hBad_decomp, Finset.sum_congr rfl fun i _ ↦ hterm_eq i, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      let u : Ω → ℝ := fun x ↦ Q.real (A x)
      let ν : Measure (ℝ × ℝ) := Q.map (fun y ↦ (f y, τ y))
      have hν_fib : ∀ t : ℝ, ν (Set.univ ×ˢ {t}) = 0 := fun t ↦ by
        rw [Measure.map_apply (hf.prodMk hτ) (MeasurableSet.univ.prod (measurableSet_singleton t))]
        convert hnull t using 2; ext y; simp
      have hu_eq : u = (fun p : ℝ × ℝ ↦ ν.real {q : ℝ × ℝ | lexLt p q}) ∘
          (fun x : Ω ↦ (f x, τ x)) := by
        ext x; simp only [u, ν, A, Function.comp_apply, Measure.real]
        have hset_meas : MeasurableSet {q : ℝ × ℝ | lexLt (f x, τ x) q} :=
          measurableSet_lexLt_prod.preimage (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply (hf.prodMk hτ) hset_meas]; rfl
      have hu_map : Q.map u = volume.restrict (Set.Icc 0 M) := by
        rw [hu_eq, ← Measure.map_map (measurable_lexTail ν) (hf.prodMk hτ),
          map_lexTail_eq_volume_restrict ν hν_fib]
        have hM_eq : ν.real Set.univ = M := by
          simp [ν, M, Measure.real, Measure.map_apply (hf.prodMk hτ) MeasurableSet.univ]
        rw [hM_eq]
      have hsec_bound : ∀ x : Ω,
          (Measure.pi fun _ : Fin n ↦ Q) (Prod.mk x ⁻¹' E) ≤
            ENNReal.ofReal (peelUpper n d c (u x)) := by
        intro x
        have hpre : Prod.mk x ⁻¹' E =
            {w : Fin n → Ω | (Q.restrict (A x)).real {y : Ω | peelMem τ fs w y} < c} ∩
              Set.univ.pi (fun _ : Fin n ↦ A x) := by ext w; simp [E, and_comm]
        rw [hpre, ← Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ hA_meas x),
          Measure.restrict_pi_pi, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        change (Measure.pi fun _ : Fin n ↦ Q.restrict (A x)).real
          {w : Fin n → Ω | (Q.restrict (A x)).real {y : Ω | peelMem τ fs w y} < c} ≤
          peelUpper n d c (u x)
        have hu_res : (Q.restrict (A x)).real Set.univ = u x := by
          simp [u, Measure.real]
        dsimp only [peelUpper]; split_ifs with hlt
        · calc (Measure.pi fun _ : Fin n ↦ Q.restrict (A x)).real _
              ≤ (Measure.pi fun _ : Fin n ↦ Q.restrict (A x)).real Set.univ :=
                measureReal_mono (Set.subset_univ _)
            _ = (u x) ^ n := by
                rw [Measure.real, ← Set.pi_univ Set.univ, Measure.pi_pi]
                simp [u, Measure.real, ENNReal.toReal_pow]
        · have hnull_res : ∀ t : ℝ, (Q.restrict (A x)) (τ ⁻¹' {t}) = 0 := fun t ↦
            nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (hnull t))
          simpa only [hu_res] using measureReal_peelMem_lt_le hτ fs hfs hlen'
            (Q.restrict (A x)) hnull_res hc0 (hu_res ▸ not_lt.mp hlt)
      have hΨ_meas : Measurable (peelUpper n d c) :=
        Measurable.ite measurableSet_Iio (measurable_id.pow_const n)
          (Finset.measurable_sum _ fun j _ ↦
            ((measurable_const.mul ((measurable_id.sub measurable_const).pow_const j)).mul
              measurable_const))
      have hΨ_nonneg : ∀ s ∈ Set.Icc 0 M, 0 ≤ peelUpper n d c s := by
        rintro s ⟨hs0, _⟩; dsimp only [peelUpper]; split_ifs with hlt
        · positivity
        · refine Finset.sum_nonneg fun j _ ↦ ?_
          have : 0 ≤ s - c := sub_nonneg.mpr (not_lt.mp hlt); positivity
      have hprod_le : (Q.prod (Measure.pi fun _ : Fin n ↦ Q)).real E ≤
          ∫ s in Set.Icc 0 M, peelUpper n d c s := by
        have hlin : (Q.prod (Measure.pi fun _ : Fin n ↦ Q)) E ≤
            ENNReal.ofReal (∫ s in Set.Icc 0 M, peelUpper n d c s) := by
          have hu_meas : Measurable u := by
            rw [hu_eq]; exact (measurable_lexTail ν).comp (hf.prodMk hτ)
          rw [Measure.prod_apply hE_meas,
            ofReal_integral_eq_lintegral_ofReal (integrableOn_peelUpper n d hc0 hcM)
              ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hΨ_nonneg)),
            ← hu_map, lintegral_map (f := fun s ↦ ENNReal.ofReal (peelUpper n d c s))
              (ENNReal.measurable_ofReal.comp hΨ_meas) hu_meas]
          exact lintegral_mono hsec_bound
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
          (ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hΨ_nonneg))
      calc ((n : ℝ) + 1) * (Q.prod (Measure.pi fun _ : Fin n ↦ Q)).real E
          ≤ ((n : ℝ) + 1) * ∫ s in Set.Icc 0 M, peelUpper n d c s :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = ∑ k ∈ Finset.range (f :: fs).length,
              ((n + 1).choose k : ℝ) * (M - c) ^ k * c ^ (n + 1 - k) :=
            mul_setIntegral_peelUpper_eq hc0 hcM

/-- Exact distribution-free binomial-tail bound for the violation probability of
`sampleBoundingBox`: for any probability measure `P` on `ι → ℝ` (`[Fintype ι] [Nonempty ι]`),
`0 < N`, and `η ∈ [0, 1]`, the `P^N`-probability that `sampleBoundingBox hN ω` has `P`-mass
strictly below `1 - η` is at most
`∑ k ∈ Finset.range (2 * Fintype.card ι), C(N, k) η^k (1 - η)^{N - k}`. -/
theorem measureReal_sampleBoundingBox_lt_le_binomialTail {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) {η : ℝ}
    (hη : η ∈ Set.Icc 0 1) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → ι → ℝ | P.real (sampleBoundingBox hN ω) < 1 - η} ≤
      ∑ k ∈ Finset.range (2 * Fintype.card ι),
        (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) := by
  classical
  have hp : 1 ≤ Fintype.card ι := Fintype.card_pos
  rcases eq_or_lt_of_le hη.2 with rfl | hη1
  · have hemp : {ω : Fin N → ι → ℝ | P.real (sampleBoundingBox hN ω) < 1 - 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (hω : P.real (sampleBoundingBox hN ω) < 1 - 1) ↦
        (by simpa using hω : P.real (sampleBoundingBox hN ω) < 0).not_ge measureReal_nonneg
    rw [hemp, measureReal_empty]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
  · rcases eq_or_lt_of_le hη.1 with rfl | hη0
    · have hk0 : (0 : ℕ) ∈ Finset.range (2 * Fintype.card ι) := Finset.mem_range.mpr (by omega)
      let f0 : ℕ → ℝ := fun k ↦ (N.choose k : ℝ) * (0 : ℝ) ^ k * (1 - 0) ^ (N - k)
      have hge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (2 * Fintype.card ι), f0 k := by
        calc (1 : ℝ) = f0 0 := by simp [f0]
          _ ≤ ∑ k ∈ Finset.range (2 * Fintype.card ι), f0 k :=
            Finset.single_le_sum (f := f0) (fun k _ ↦ by dsimp only [f0]; positivity) hk0
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hge1
    · by_cases hN2p : 2 * Fintype.card ι ≤ N
      · let U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
        have hnull_U : NullSingletonClass U := by
          dsimp only [U]; rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
        let Q : Measure ((ι → ℝ) × ℝ) := P.prod U
        let L : List (((ι → ℝ) × ℝ) → ℝ) :=
          Finset.univ.toList.flatMap fun j : ι ↦ [fun w ↦ w.1 j, fun w ↦ -w.1 j]
        have hL_len : L.length = 2 * Fintype.card ι := by simp [L, List.length_flatMap, mul_comm]
        have hL_meas : ∀ f ∈ L, Measurable f := by
          intro f hf
          simp only [L, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
            List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with ⟨j, rfl | rfl⟩
          · exact (measurable_pi_apply j).comp measurable_fst
          · exact ((measurable_pi_apply j).comp measurable_fst).neg
        have hnull_Q : ∀ t : ℝ, Q (Prod.snd ⁻¹' {t}) = 0 := fun t ↦ by
          have hpre : (Prod.snd ⁻¹' ({t} : Set ℝ) : Set ((ι → ℝ) × ℝ)) = Set.univ ×ˢ {t} := by
            ext w; simp
          rw [hpre, Measure.prod_prod, measure_singleton, mul_zero]
        have hpi_map : (Measure.pi fun _ : Fin N ↦ Q).map (fun z k ↦ (z k).1) =
            Measure.pi fun _ : Fin N ↦ P := by
          have hfst : Q.map Prod.fst = P := by simp [Q, Measure.map_fst_prod]
          simpa [hfst] using
            (Measure.pi_map_pi (μ := fun _ : Fin N ↦ Q) (fun _ ↦ measurable_fst.aemeasurable))
        have hbad_meas : MeasurableSet
            {ω : Fin N → ι → ℝ | P.real (sampleBoundingBox hN ω) < 1 - η} :=
          (measurable_measureReal_sampleBoundingBox P hN) measurableSet_Iio
        have hsub : ((fun z : Fin N → (ι → ℝ) × ℝ ↦ fun k ↦ (z k).1) ⁻¹'
            {ω : Fin N → ι → ℝ | P.real (sampleBoundingBox hN ω) < 1 - η}) ⊆
            {z : Fin N → (ι → ℝ) × ℝ | Q.real {y | peelMem Prod.snd L z y} < 1 - η} := by
          intro z (hz : P.real (sampleBoundingBox hN (fun k ↦ (z k).1)) < 1 - η)
          change Q.real {y | peelMem Prod.snd L z y} < 1 - η
          refine lt_of_le_of_lt ?_ hz
          have hbox_sub : {y : (ι → ℝ) × ℝ | peelMem Prod.snd L z y} ⊆
              sampleBoundingBox hN (fun k ↦ (z k).1) ×ˢ Set.univ := by
            rintro ⟨ξ, t⟩ hmem
            refine ⟨mem_sampleBoundingBox_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩, trivial⟩
            · obtain ⟨m, hm⟩ := peelMem_exists_le L z hmem (fun w ↦ w.1 j)
                (List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp⟩)
              exact (sampleBoxLower_le_apply hN (fun k ↦ (z k).1) m j).trans hm
            · obtain ⟨m, hm⟩ := peelMem_exists_le L z hmem (fun w ↦ -w.1 j)
                (List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), by simp⟩)
              exact (neg_le_neg_iff.mp hm).trans (le_sampleBoxUpper_apply hN (fun k ↦ (z k).1) m j)
          calc Q.real {y | peelMem Prod.snd L z y}
              ≤ Q.real (sampleBoundingBox hN (fun k ↦ (z k).1) ×ˢ Set.univ) :=
                measureReal_mono hbox_sub
            _ = P.real (sampleBoundingBox hN (fun k ↦ (z k).1)) := by
                simp [Q, Measure.real, Measure.prod_prod]
        have hproj_meas : Measurable (fun z : Fin N → (ι → ℝ) × ℝ ↦ fun k : Fin N ↦ (z k).1) :=
          Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
        rw [← hpi_map, Measure.real, Measure.map_apply hproj_meas hbad_meas, ← Measure.real]
        refine (measureReal_mono hsub).trans ?_
        have hQ_univ : Q.real Set.univ = 1 := probReal_univ
        have hpeel := measureReal_peelMem_lt_le measurable_snd L hL_meas
          (hL_len.trans_le hN2p) Q hnull_Q (sub_pos.mpr hη1) (by rw [hQ_univ]; linarith)
        rw [hL_len, hQ_univ, show (1 : ℝ) - (1 - η) = η by ring] at hpeel
        exact hpeel
      · have hN_lt : N + 1 ≤ 2 * Fintype.card ι := by omega
        have hge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range (2 * Fintype.card ι),
            (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) := by
          calc (1 : ℝ) = (η + (1 - η)) ^ N := by ring
            _ = ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) := by
                rw [add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ ≤ ∑ k ∈ Finset.range (2 * Fintype.card ι),
                  (N.choose k : ℝ) * η ^ k * (1 - η) ^ (N - k) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_lt)
                  fun k _ _ ↦ by have : 0 ≤ 1 - η := (sub_pos.mpr hη1).le; positivity
        exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans hge1

/-- Margellos–Goulart–Lygeros tail bound: for any probability measure `P` on `ι → ℝ`
(`[Fintype ι] [Nonempty ι]`), `η, β ∈ (0, 1)`, and `N ≥ margellosSampleBound |ι| η β`,
`(P^N).real {ω | P.real (sampleBoundingBox hN ω) < 1 - η} ≤ β`. -/
theorem measureReal_sampleBoundingBox_lt_le_beta {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {η β : ℝ}
    (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) {N : ℕ}
    (hN_bound : margellosSampleBound (Fintype.card ι) η β ≤ N)
    (hN : 0 < N := pos_of_margellosSampleBound Fintype.card_pos hη hβ hN_bound) :
    (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → ι → ℝ | P.real (sampleBoundingBox hN ω) < 1 - η} ≤ β := by
  refine (measureReal_sampleBoundingBox_lt_le_binomialTail P hN ⟨hη.1.le, hη.2.le⟩).trans ?_
  have hd : 1 ≤ 2 * Fintype.card ι := by have := Fintype.card_pos (α := ι); omega
  have hreal := le_cast_of_margellosSampleBound_le hN_bound
  rw [show (2 * (Fintype.card ι : ℝ) : ℝ) = ((2 * Fintype.card ι : ℕ) : ℝ) by push_cast; rfl]
    at hreal
  exact binomialTail_le_of_margellosSampleBound hd hη hβ hreal

/-- Margellos–Goulart–Lygeros probabilistic coverage guarantee: with confidence at least `1 - β`
over `N ≥ margellosSampleBound |ι| η β` i.i.d. draws `ω ~ P^N`, `sampleBoundingBox hN ω` has
`P.real`-mass at least `1 - η`. -/
theorem measureReal_sampleBoundingBox_ge_one_sub_beta {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] {η β : ℝ}
    (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) {N : ℕ}
    (hN_bound : margellosSampleBound (Fintype.card ι) η β ≤ N)
    (hN : 0 < N := pos_of_margellosSampleBound Fintype.card_pos hη hβ hN_bound) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → ι → ℝ | 1 - η ≤ P.real (sampleBoundingBox hN ω)} := by
  have hmeas : MeasurableSet {ω : Fin N → ι → ℝ | P.real (sampleBoundingBox hN ω) < 1 - η} :=
    (measurable_measureReal_sampleBoundingBox P hN) measurableSet_Iio
  have hcompl : {ω : Fin N → ι → ℝ | 1 - η ≤ P.real (sampleBoundingBox hN ω)} =
      {ω : Fin N → ι → ℝ | P.real (sampleBoundingBox hN ω) < 1 - η}ᶜ := by ext ω; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  linarith [measureReal_sampleBoundingBox_lt_le_beta P hη hβ hN_bound hN]

/-- Joint chance-constraint confidence guarantee: if a (possibly sample-dependent) decision rule
`x : (Fin N → ι → ℝ) → X` has convex-in-`ξ` constraints on `sampleBoundingBox hN ω` and satisfies
all `2 ^ |ι|` vertex constraints, then `IsMeasureJCCFeasible P g η (x ω)` holds with
`P^N`-probability at least `1 - β`. -/
theorem measureReal_isMeasureJCCFeasible_of_sampleBoxVertex_ge_one_sub_beta
    {ι X : Type*} [Fintype ι] [Nonempty ι] {m N : ℕ}
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (g : Fin m → X → (ι → ℝ) → ℝ) (x : (Fin N → ι → ℝ) → X)
    {η β : ℝ} (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hN_bound : margellosSampleBound (Fintype.card ι) η β ≤ N)
    (hN : 0 < N := pos_of_margellosSampleBound Fintype.card_pos hη hβ hN_bound)
    (hg : ∀ ω i, ConvexOn ℝ (sampleBoundingBox hN ω) (g i (x ω)))
    (hvert : ∀ ω (v : ι → Bool),
      JointSatisfied g (x ω) (boxVertex (sampleBoxLower hN ω) (sampleBoxUpper hN ω) v)) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → ι → ℝ | IsMeasureJCCFeasible P g η (x ω)} :=
  (measureReal_sampleBoundingBox_ge_one_sub_beta P hη hβ hN_bound hN).trans
    (measureReal_mono fun ω hmass ↦
      isMeasureJCCFeasible_of_boxVertex (sampleBoxLower_le_sampleBoxUpper hN ω)
        (hg ω) hmass (hvert ω))

/-- Affine recourse chance-constraint confidence guarantee: if `(z ω, Z ω)` satisfies the
`2 ^ |ι|` vertex linear inequalities of `sampleBoundingBox hN ω` for `N ≥ margellosSampleBound
|ι| η β`, then `1 - η ≤ P.real {ξ | A *ᵥ (z ω + Z ω *ᵥ ξ) ≤ b}` holds with `P^N`-probability at
least `1 - β`. -/
theorem measureReal_mulVec_affine_of_sampleBoxVertex_ge_one_sub_beta
    {ι κ τ : Type*} [Fintype ι] [Nonempty ι] [Fintype τ] {N : ℕ}
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (A : Matrix κ τ ℝ) (z : (Fin N → ι → ℝ) → τ → ℝ) (Z : (Fin N → ι → ℝ) → Matrix τ ι ℝ)
    (b : κ → ℝ) {η β : ℝ} (hη : η ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hN_bound : margellosSampleBound (Fintype.card ι) η β ≤ N)
    (hN : 0 < N := pos_of_margellosSampleBound Fintype.card_pos hη hβ hN_bound)
    (hvert : ∀ ω (v : ι → Bool),
      A *ᵥ z ω ≤ b - A *ᵥ (Z ω *ᵥ boxVertex (sampleBoxLower hN ω) (sampleBoxUpper hN ω) v)) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {ω : Fin N → ι → ℝ | 1 - η ≤ P.real {ξ : ι → ℝ | A *ᵥ (z ω + Z ω *ᵥ ξ) ≤ b}} :=
  (measureReal_sampleBoundingBox_ge_one_sub_beta P hη hβ hN_bound hN).trans
    (measureReal_mono fun ω hmass ↦
      measureReal_mulVec_affine_ge_of_boxVertex (sampleBoxLower_le_sampleBoxUpper hN ω)
        A (z ω) (Z ω) b hmass (hvert ω))

end PeelingAndConfidence

/-! ### Two-dimensional intended-domain witness and hypothesis sharpness -/

section Sharpness

/-- Concrete two-dimensional (`Fin 2 → ℝ`) affine recourse feasibility witness over `[0, 1]²`
verified via the `4` vertices `boxVertex 0 1 v`. -/
theorem fin2_affine_recourse_boxVertex_feasible :
    ∀ ξ ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ((fun _ ↦ (1 : ℝ)) + (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ξ) ≤ fun _ ↦ (2 : ℝ) := by
  refine (forall_mem_Icc_mulVec_affine_le_iff_forall_boxVertex (fun _ ↦ zero_le_one)
    1 (fun _ ↦ 1) 1 (fun _ ↦ 2)).mpr fun v i ↦ ?_
  simp only [Matrix.one_mulVec, Pi.sub_apply, boxVertex_apply]
  cases v i <;> norm_num

/-- Sharpness of convexity in `ξ`: on `Fin 2 → ℝ`, there exists a continuous concave function
satisfying `f (boxVertex 0 1 v) ≤ 0` at all `4` vertices of `[0, 1]²`, yet strictly positive at
the interior point `(1 / 2, 1 / 2) ∈ Set.Icc 0 1`. -/
theorem exists_concave_boxVertex_le_zero_and_mem_Icc_pos :
    ∃ f : (Fin 2 → ℝ) → ℝ,
      (∀ v : Fin 2 → Bool, f (boxVertex 0 1 v) ≤ 0) ∧
      ∃ ξ ∈ Set.Icc (0 : Fin 2 → ℝ) 1, 0 < f ξ := by
  refine ⟨fun ξ ↦ ∑ j : Fin 2, ξ j * (1 - ξ j), fun v ↦ ?_, fun _ ↦ 1 / 2, ?_, ?_⟩
  · refine (Finset.sum_eq_zero fun j _ ↦ ?_).le
    cases hv : v j <;> simp [hv]
  · exact ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · norm_num [Fin.sum_univ_two]

/-- Sharpness of sample-size threshold: a single draw (`N = 1`) from the atomless uniform product
measure on `Fin 2 → ℝ` produces a singleton bounding box of probability mass `0`, so coverage of
`1 - η` (`η < 1`) occurs with probability `0`. -/
theorem measureReal_sampleBoundingBox_one_eq_zero {η : ℝ} (hη : η < 1) :
    (Measure.pi fun _ : Fin 1 ↦
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {ω : Fin 1 → Fin 2 → ℝ |
        1 - η ≤ (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1).real
          (sampleBoundingBox Nat.one_pos ω)} = 0 := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  have hnull_U : NullSingletonClass U := by
    dsimp only [U]; rw [TauCeti.Probability.uniformMeasure_eq_withDensity]; infer_instance
  let P := Measure.pi fun _ : Fin 2 ↦ U
  have hemp : {ω : Fin 1 → Fin 2 → ℝ | 1 - η ≤ P.real (sampleBoundingBox Nat.one_pos ω)} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω (hω : 1 - η ≤ P.real _) ↦ ?_
    have hbox : sampleBoundingBox Nat.one_pos ω = {ω 0} := by
      ext ξ
      simp only [mem_sampleBoundingBox_iff, Set.mem_singleton_iff, Pi.le_def,
        sampleBoxLower_apply, sampleBoxUpper_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.inf'_singleton, Finset.sup'_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ funext fun j ↦ le_antisymm (h2 j) (h1 j),
        fun h ↦ by subst h; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩
    have hsing : P {ω 0} = 0 := by
      have hpi : ({ω 0} : Set (Fin 2 → ℝ)) = Set.univ.pi fun j : Fin 2 ↦ {ω 0 j} := by
        ext ξ; simp [funext_iff]
      rw [hpi, Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (measure_singleton _)
    have hzero : P.real (sampleBoundingBox Nat.one_pos ω) = 0 := by
      simp [hbox, Measure.real, hsing]
    linarith
  change (Measure.pi fun _ : Fin 1 ↦ P).real
    {ω | 1 - η ≤ P.real (sampleBoundingBox Nat.one_pos ω)} = 0
  rw [hemp, measureReal_empty]

end Sharpness

end ChanceConstrained
