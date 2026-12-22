module

public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Analysis.Convex.Extreme

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card

/-!
# Extreme Points, Combinatorial Equivalence, and Symmetry of the Uniform Bounded Simplex

Extreme-point geometry, combinatorial representation, Minkowski–Carathéodory convex-hull
reconstruction, permutation symmetry, and facet-asymmetry witnesses for the `[0, 1]`-bounded
budget simplex `uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)` in `EuclideanSpace ℝ ι`:

1. **Hypersimplex bridge & binary indicators**: equivalence with `Matroid.hypersimplex ι k` and
   `(Matroid.unif k n).basePolytope`, `BoxProjection.binarySetIndicator S`, injectivity, sum,
   feasibility, and Hamming Euclidean distance `√(2 * (S \ T).card)`.
2. **Extreme points & convex hull**: `z ∈ Set.extremePoints ℝ (uniformBoxSimplexSet 0 1 k)` iff
   `z ∈ {0, 1}^ι` and `∑ i, z i = k`, explicit equivalence with `{S : Finset ι // S.card = k}`,
   vertex count `Nat.choose (Fintype.card ι) k`, and `IsCompact.convexHull_extremePoints`.
3. **Permutation symmetry & vertex-transitivity**: `BoxProjection.permLinearIsometry`, invariance
   of feasibility and extreme points, and transitive `Equiv.Perm ι` action on extreme points.
4. **Facet counts & concrete polytopes**: coordinate-facet vertex counts `C(|ι| - 1, k)` and
   `C(|ι| - 1, k - 1)`, `Fin 3` equilateral triangles (`k = 1, 2`, side `√2`) and singleton
   (`k = 3`), and `Fin 5, k = 2` facet asymmetry (`4 ≠ 6`).

## Main declarations

- `BoxProjection.convex_uniformBoxSimplexSet`, `BoxProjection.isCompact_uniformBoxSimplexSet`,
  `BoxProjection.mem_uniformBoxSimplexSet_zero_one_iff_hypersimplex`,
  `BoxProjection.mem_uniformBoxSimplexSet_zero_one_iff_basePolytope_unif`.
- `BoxProjection.binarySetIndicator`, `BoxProjection.binarySetIndicator_apply`,
  `BoxProjection.binarySetIndicator_injective`, `BoxProjection.sum_binarySetIndicator`,
  `BoxProjection.binarySetIndicator_mem_uniformBoxSimplexSet_iff`,
  `BoxProjection.dist_sq_binarySetIndicator`, `BoxProjection.dist_binarySetIndicator_of_card_eq`.
- `BoxProjection.mem_extremePoints_uniformBoxSimplexSet_iff`,
  `BoxProjection.extremePoints_uniformBoxSimplexSet_eq_image`,
  `BoxProjection.kSubsetEquivExtremePoints`,
  `BoxProjection.ncard_extremePoints_uniformBoxSimplexSet`,
  `BoxProjection.convexHull_extremePoints_uniformBoxSimplexSet`.
- `BoxProjection.permLinearIsometry`, `BoxProjection.permLinearIsometry_apply`,
  `BoxProjection.permLinearIsometry_mem_uniformBoxSimplexSet_iff`,
  `BoxProjection.permLinearIsometry_mem_extremePoints_iff`,
  `BoxProjection.exists_permLinearIsometry_eq_of_mem_extremePoints`.
- `BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_inter_coord_eq_zero`,
  `BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_inter_coord_eq_one`,
  `BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_fin3_one`,
  `BoxProjection.dist_eq_sqrt_two_of_mem_extremePoints_fin3_one`,
  `BoxProjection.uniformBoxSimplexSet_fin3_three_eq_singleton`,
  `BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_fin5_two_inter_zero`,
  `BoxProjection.ncard_extremePoints_uniformBoxSimplexSet_fin5_two_inter_one`.

## References

* Ajinkya Kadu, Tristan van Leeuwen, K. Joost Batenburg, *CoShaRP: A Convex Program for
  Single-shot Tomographic Shape Sensing*, arXiv:2012.04551 (2020) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped Topology

namespace BoxProjection

/-! ### 1. Hypersimplex Identification and Binary Set Indicators -/

section HypersimplexAndIndicators

variable {ι : Type*}

section FiniteSimplex

variable [Fintype ι]

/-- Convexity of the uniform box-simplex set `uniformBoxSimplexSet gMin gMax B`. -/
theorem convex_uniformBoxSimplexSet (gMin gMax B : ℝ) :
    Convex ℝ (uniformBoxSimplexSet (ι := ι) gMin gMax B) := by
  rw [uniformBoxSimplexSet_eq_boxSimplexSet]; exact convex_boxSimplexSet _ _ _

/-- Compactness of the uniform box-simplex set `uniformBoxSimplexSet gMin gMax B`. -/
theorem isCompact_uniformBoxSimplexSet (gMin gMax B : ℝ) :
    IsCompact (uniformBoxSimplexSet (ι := ι) gMin gMax B) := by
  rw [uniformBoxSimplexSet_eq_boxSimplexSet]; exact isCompact_boxSimplexSet _ _ _

/-- Membership in `uniformBoxSimplexSet 0 1 (k : ℝ)` coincides with `Matroid.hypersimplex ι k`
via `WithLp.ofLp`. -/
theorem mem_uniformBoxSimplexSet_zero_one_iff_hypersimplex {k : ℕ} {z : EuclideanSpace ℝ ι} :
    z ∈ uniformBoxSimplexSet (0 : ℝ) 1 (k : ℝ) ↔ z.ofLp ∈ Matroid.hypersimplex ι k := by
  simp only [mem_uniformBoxSimplexSet_iff, isUniformBoxSimplexFeasible_iff,
    Matroid.mem_hypersimplex_iff]
  exact ⟨fun ⟨h, hs⟩ ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2, hs⟩,
    fun ⟨h0, h1, hs⟩ ↦ ⟨fun i ↦ ⟨h0 i, h1 i⟩, hs⟩⟩

/-- Over `Fin n`, membership in `uniformBoxSimplexSet 0 1 (k : ℝ)` (`k ≤ n`) coincides with
membership in the base polytope `(Matroid.unif k n).basePolytope`. -/
theorem mem_uniformBoxSimplexSet_zero_one_iff_basePolytope_unif {k n : ℕ} (hk : k ≤ n)
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ uniformBoxSimplexSet (0 : ℝ) 1 (k : ℝ) ↔ z.ofLp ∈ (Matroid.unif k n).basePolytope := by
  rw [mem_uniformBoxSimplexSet_zero_one_iff_hypersimplex,
    Matroid.basePolytope_unif_eq_hypersimplex hk]

end FiniteSimplex

/-- The `0/1` binary indicator vector in `EuclideanSpace ℝ ι` supported on a `Finset ι`. -/
noncomputable def binarySetIndicator (S : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ by classical exact if i ∈ S then (1 : ℝ) else 0

/-- Unfolded definition of `BoxProjection.binarySetIndicator`. -/
theorem binarySetIndicator_def (S : Finset ι) :
    binarySetIndicator S =
      WithLp.toLp 2 fun i ↦ by classical exact if i ∈ S then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem binarySetIndicator_apply (S : Finset ι) (i : ι) :
    binarySetIndicator S i = by classical exact if i ∈ S then (1 : ℝ) else 0 := by rfl

theorem binarySetIndicator_nonneg (S : Finset ι) (i : ι) : 0 ≤ binarySetIndicator S i := by
  classical simp only [binarySetIndicator_apply]; split_ifs <;> norm_num

theorem binarySetIndicator_le_one (S : Finset ι) (i : ι) : binarySetIndicator S i ≤ 1 := by
  classical simp only [binarySetIndicator_apply]; split_ifs <;> norm_num

theorem binarySetIndicator_eq_zero_or_one (S : Finset ι) (i : ι) :
    binarySetIndicator S i = 0 ∨ binarySetIndicator S i = 1 := by
  classical
  simp only [binarySetIndicator_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- `BoxProjection.binarySetIndicator` is injective on `Finset ι`. -/
theorem binarySetIndicator_injective : Function.Injective (binarySetIndicator (ι := ι)) := by
  classical
  intro S T hST; ext i
  have hi : binarySetIndicator S i = binarySetIndicator T i := congrArg (fun v ↦ v i) hST
  simp only [binarySetIndicator_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

/-- Identification of `(binarySetIndicator S).ofLp` with `Matroid.baseIndicator (S : Set ι)`. -/
theorem ofLp_binarySetIndicator_eq_baseIndicator (S : Finset ι) :
    (binarySetIndicator S).ofLp = Matroid.baseIndicator (S : Set ι) := by
  classical
  ext i; by_cases hi : i ∈ S <;> simp [binarySetIndicator_apply, hi]

section FiniteIndicator

variable [Fintype ι]

/-- Summing all coordinates of `binarySetIndicator S` yields `(S.card : ℝ)`. -/
theorem sum_binarySetIndicator (S : Finset ι) :
    ∑ i : ι, binarySetIndicator S i = (S.card : ℝ) := by
  classical
  calc ∑ i : ι, binarySetIndicator S i
      = ∑ i : ι, if i ∈ S then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [binarySetIndicator_apply]
    _ = ∑ _i ∈ S, (1 : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = (S.card : ℝ) := by simp

/-- Feasibility of `binarySetIndicator S` in `uniformBoxSimplexSet 0 1 (k : ℝ)` holds if and
only if `S.card = k`. -/
theorem binarySetIndicator_mem_uniformBoxSimplexSet_iff {S : Finset ι} {k : ℕ} :
    binarySetIndicator S ∈ uniformBoxSimplexSet (0 : ℝ) 1 (k : ℝ) ↔ S.card = k := by
  rw [mem_uniformBoxSimplexSet_iff, isUniformBoxSimplexFeasible_iff, sum_binarySetIndicator]
  exact ⟨fun ⟨_, hs⟩ ↦ Nat.cast_injective hs, fun h ↦
    ⟨fun i ↦ ⟨binarySetIndicator_nonneg S i, binarySetIndicator_le_one S i⟩, congrArg Nat.cast h⟩⟩

/-- Squared Euclidean distance between two binary set indicators equals
`(S \ T).card + (T \ S).card`. -/
theorem dist_sq_binarySetIndicator [DecidableEq ι] (S T : Finset ι) :
    dist (binarySetIndicator S) (binarySetIndicator T) ^ 2 =
      ((S \ T).card : ℝ) + ((T \ S).card : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq]
  have hcoord : ∀ i : ι, dist (binarySetIndicator S i) (binarySetIndicator T i) ^ 2 =
      (if i ∈ S \ T then (1 : ℝ) else 0) + (if i ∈ T \ S then (1 : ℝ) else 0) := fun i ↦ by
    rw [Real.dist_eq, sq_abs]; simp only [binarySetIndicator_apply, Finset.mem_sdiff]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
  have hsum_ind : ∀ A : Finset ι, (∑ i : ι, if i ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) :=
    fun A ↦ by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
  calc ∑ i : ι, dist (binarySetIndicator S i) (binarySetIndicator T i) ^ 2
      = ∑ i : ι, ((if i ∈ S \ T then (1 : ℝ) else 0) + (if i ∈ T \ S then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = (∑ i : ι, if i ∈ S \ T then (1 : ℝ) else 0) +
          (∑ i : ι, if i ∈ T \ S then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ = ((S \ T).card : ℝ) + ((T \ S).card : ℝ) := by rw [hsum_ind, hsum_ind]

/-- Exact Euclidean distance between equicardinal binary set indicators:
`dist (binarySetIndicator S) (binarySetIndicator T) = √(2 * (S \ T).card)`. -/
theorem dist_binarySetIndicator_of_card_eq [DecidableEq ι] {S T : Finset ι}
    (hcard : S.card = T.card) :
    dist (binarySetIndicator S) (binarySetIndicator T) = √(2 * ((S \ T).card : ℝ)) := by
  have hsdiff : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2; omega
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) dist_nonneg, dist_sq_binarySetIndicator, hsdiff,
    two_mul]

end FiniteIndicator

end HypersimplexAndIndicators

/-! ### 2. Extreme Points, Subset Bijection, and Convex Hull Reconstruction -/

section ExtremePointsAndHull

variable {ι : Type*} [Fintype ι]

private lemma exists_mem_Ioo_ne_of_mem_Ioo {z : EuclideanSpace ℝ ι} {k : ℕ}
    (hz01 : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (hzsum : ∑ i, z i = (k : ℝ))
    {i₀ : ι} (hi₀ : 0 < z i₀ ∧ z i₀ < 1) :
    ∃ i₁ : ι, i₁ ≠ i₀ ∧ 0 < z i₁ ∧ z i₁ < 1 := by
  classical
  by_contra hnone; push Not at hnone
  have hbinary : ∀ i ∈ Finset.univ.erase i₀, z i = 0 ∨ z i = 1 := fun i hi ↦ by
    rcases eq_or_lt_of_le (hz01 i).1 with h0 | hpos
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le (hz01 i).2 with h1 | hlt
      · exact Or.inr h1
      · exact False.elim ((hnone i (Finset.mem_erase.mp hi).1 hpos).not_gt hlt)
  let T : Finset ι := (Finset.univ.erase i₀).filter (fun i ↦ z i = 1)
  have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, z i = (T.card : ℝ) := by
    calc ∑ i ∈ Finset.univ.erase i₀, z i
        = ∑ i ∈ Finset.univ.erase i₀, if z i = 1 then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun i hi ↦ by rcases hbinary i hi with h | h <;> simp [h]
      _ = (T.card : ℝ) := by rw [← Finset.sum_filter]; simp [T]
  have hsplit := (Finset.add_sum_erase Finset.univ z (Finset.mem_univ i₀)).symm
  have hzi₀ : z i₀ = (k : ℝ) - (T.card : ℝ) := by linarith
  rcases le_or_gt k T.card with hle | hlt
  · have : (k : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hle; linarith [hi₀.1]
  · have hsuccR : (T.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (hlt : T.card + 1 ≤ k)
    linarith [hi₀.2]

private lemma mem_uniformBoxSimplexSet_perturb {z : EuclideanSpace ℝ ι} {k : ℕ}
    (hz : z ∈ uniformBoxSimplexSet (0 : ℝ) 1 (k : ℝ)) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    {eps : ℝ} (heps0 : 0 ≤ eps) (hi₀ : z i₀ + eps ≤ 1) (hi₁ : 0 ≤ z i₁ - eps) :
    (WithLp.toLp 2 fun i ↦ by
        classical exact if i = i₀ then z i + eps else if i = i₁ then z i - eps else z i) ∈
      uniformBoxSimplexSet (0 : ℝ) 1 (k : ℝ) := by
  classical
  rw [mem_uniformBoxSimplexSet_iff, isUniformBoxSimplexFeasible_iff] at hz ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h0 h1
    · exact ⟨by linarith [(hz.1 i).1], h0 ▸ hi₀⟩
    · exact ⟨h1 ▸ hi₁, by linarith [(hz.1 i).2]⟩
    · exact hz.1 i
  · have hcoord : ∀ i : ι, (if i = i₀ then z i + eps else if i = i₁ then z i - eps else z i) =
        z i + (if i = i₀ then eps else 0) + (if i = i₁ then -eps else 0) := fun i ↦ by
      by_cases h0 : i = i₀
      · subst h0; simp [hne]
      · by_cases h1 : i = i₁
        · subst h1; simp [h0]; ring
        · simp [h0, h1]
    have hsum1 : ∑ i : ι, (if i = i₀ then eps else (0 : ℝ)) = eps := by simp
    have hsum2 : ∑ i : ι, (if i = i₁ then -eps else (0 : ℝ)) = -eps := by simp
    simp_rw [hcoord, Finset.sum_add_distrib, hz.2, hsum1, hsum2]
    ring

/-- Characterization of extreme points of the `[0, 1]`-bounded simplex `uniformBoxSimplexSet 0 1 k`:
a point `z` is extreme if and only if every coordinate is `0` or `1` and `∑ i, z i = k`. -/
theorem mem_extremePoints_uniformBoxSimplexSet_iff {k : ℕ} {z : EuclideanSpace ℝ ι} :
    z ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)) ↔
      (∀ i, z i = 0 ∨ z i = 1) ∧ ∑ i, z i = (k : ℝ) := by
  classical
  rw [mem_extremePoints]
  refine ⟨fun ⟨hz, hext⟩ ↦ ⟨fun i₀ ↦ ?_, (mem_uniformBoxSimplexSet_iff.mp hz).2⟩,
    fun ⟨h01, hsum⟩ ↦ ⟨mem_uniformBoxSimplexSet_iff.mpr ⟨fun i ↦ ?_, hsum⟩, ?_⟩⟩
  · by_contra hnot; push Not at hnot
    have hzbounds := (mem_uniformBoxSimplexSet_iff.mp hz).1
    have hi₀ : 0 < z i₀ ∧ z i₀ < 1 :=
      ⟨lt_of_le_of_ne (hzbounds i₀).1 hnot.1.symm, lt_of_le_of_ne (hzbounds i₀).2 hnot.2⟩
    obtain ⟨i₁, hne, hi₁⟩ := exists_mem_Ioo_ne_of_mem_Ioo hzbounds hz.2 hi₀
    let eps : ℝ := min (min (z i₀) (1 - z i₀)) (min (z i₁) (1 - z i₁))
    have heps : 0 < eps :=
      lt_min (lt_min hi₀.1 (sub_pos.mpr hi₀.2)) (lt_min hi₁.1 (sub_pos.mpr hi₁.2))
    have heps_le : eps ≤ z i₀ ∧ eps ≤ 1 - z i₀ ∧ eps ≤ z i₁ ∧ eps ≤ 1 - z i₁ :=
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
       (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    let x₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
      if i = i₀ then z i + eps else if i = i₁ then z i - eps else z i
    let x₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
      if i = i₁ then z i + eps else if i = i₀ then z i - eps else z i
    have hx₁ := mem_uniformBoxSimplexSet_perturb hz hne.symm heps.le (by linarith) (by linarith)
    have hx₂ := mem_uniformBoxSimplexSet_perturb hz hne heps.le (by linarith) (by linarith)
    have hseg : z ∈ openSegment ℝ x₁ x₂ := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x₁, x₂]
      by_cases h0 : i = i₀
      · subst h0; simp [hne.symm]; ring
      · by_cases h1 : i = i₁
        · subst h1; simp [h0]; ring
        · simp [h0, h1]; ring
    have hci₀ : x₁ i₀ = z i₀ := congrArg (fun v ↦ v i₀) (hext x₁ hx₁ x₂ hx₂ hseg).1
    simp only [x₁, ↓reduceIte] at hci₀; linarith
  · rcases h01 i with h | h <;> simp [h]
  · rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
    rw [mem_uniformBoxSimplexSet_iff, isUniformBoxSimplexFeasible_iff] at hx₁ hx₂
    have hcoord : ∀ i, x₁ i = z i ∧ x₂ i = z i := fun i ↦ by
      have hci : a * x₁ i + b * x₂ i = z i := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hcomb
      have hx₁b := hx₁.1 i; have hx₂b := hx₂.1 i
      rcases h01 i with h0 | h1
      · have ha0 : a * x₁ i = 0 := by nlinarith
        have hb0 : b * x₂ i = 0 := by nlinarith
        exact ⟨(mul_eq_zero.mp ha0).resolve_left ha.ne' |>.trans h0.symm,
          (mul_eq_zero.mp hb0).resolve_left hb.ne' |>.trans h0.symm⟩
      · have h1sum : a * (1 - x₁ i) + b * (1 - x₂ i) = 0 := by
          calc a * (1 - x₁ i) + b * (1 - x₂ i) = (a + b) - (a * x₁ i + b * x₂ i) := by ring
            _ = 0 := by rw [hab, hci, h1, sub_self]
        have ha1 : a * (1 - x₁ i) = 0 := by nlinarith
        have hb1 : b * (1 - x₂ i) = 0 := by nlinarith
        exact ⟨by linarith [(mul_eq_zero.mp ha1).resolve_left ha.ne'],
          by linarith [(mul_eq_zero.mp hb1).resolve_left hb.ne']⟩
    exact ⟨(by ext i; exact (hcoord i).1), (by ext i; exact (hcoord i).2)⟩

/-- The extreme points of `uniformBoxSimplexSet 0 1 (k : ℝ)` coincide with the image of `k`-element
subsets of `ι` under `BoxProjection.binarySetIndicator`. -/
theorem extremePoints_uniformBoxSimplexSet_eq_image (k : ℕ) :
    Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)) =
      binarySetIndicator '' {S : Finset ι | S.card = k} := by
  classical
  ext z
  simp only [mem_extremePoints_uniformBoxSimplexSet_iff, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hz01, hzsum⟩ ↦ ?_, ?_⟩
  · refine ⟨Finset.univ.filter (fun i ↦ z i = 1), ?_, ?_⟩
    · have hsum_ind : ∑ i : ι, binarySetIndicator (Finset.univ.filter fun j ↦ z j = 1) i =
          (k : ℝ) := by
        rw [← hzsum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hz01 i with h | h
        · simp [binarySetIndicator_apply, h]
        · simp [binarySetIndicator_apply, h]
      rw [sum_binarySetIndicator] at hsum_ind; exact Nat.cast_injective hsum_ind
    · ext i
      rcases hz01 i with h | h
      · simp [binarySetIndicator_apply, h]
      · simp [binarySetIndicator_apply, h]
  · rintro ⟨S, rfl, rfl⟩
    exact ⟨fun i ↦ binarySetIndicator_eq_zero_or_one S i, sum_binarySetIndicator S⟩

private lemma card_filter_eq_one_of_mem_extremePoints {k : ℕ} {z : EuclideanSpace ℝ ι}
    (hz : z ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ))) :
    ((by classical exact Finset.univ.filter (fun i ↦ z i = 1) : Finset ι)).card = k := by
  classical
  rw [extremePoints_uniformBoxSimplexSet_eq_image] at hz
  obtain ⟨S, hSk, rfl⟩ := hz
  have hfilt : Finset.univ.filter (fun i ↦ binarySetIndicator S i = 1) = S := by
    ext i; by_cases hi : i ∈ S <;> simp [binarySetIndicator_apply, hi]
  simpa [hfilt] using hSk

/-- Canonical bijection between `k`-element subsets of `ι` and the extreme points of
`uniformBoxSimplexSet 0 1 (k : ℝ)`. -/
noncomputable def kSubsetEquivExtremePoints (k : ℕ) :
    {S : Finset ι // S.card = k} ≃
      ↥(Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ))) where
  toFun S := ⟨binarySetIndicator S.val, by
    rw [extremePoints_uniformBoxSimplexSet_eq_image]; exact ⟨S.val, S.property, rfl⟩⟩
  invFun z := ⟨by classical exact Finset.univ.filter (fun i ↦ (z : EuclideanSpace ℝ ι) i = 1),
    card_filter_eq_one_of_mem_extremePoints z.property⟩
  left_inv S := by
    classical
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ S.val <;> simp [binarySetIndicator_apply, hi]
  right_inv z := by
    classical
    apply Subtype.ext
    ext i
    rcases (mem_extremePoints_uniformBoxSimplexSet_iff.mp z.property).1 i with h | h
    · simp [binarySetIndicator_apply, h]
    · simp [binarySetIndicator_apply, h]

@[simp, grind =]
theorem kSubsetEquivExtremePoints_apply (k : ℕ)
    (S : {S : Finset ι // S.card = k}) :
    (kSubsetEquivExtremePoints (ι := ι) k S : EuclideanSpace ℝ ι) =
      binarySetIndicator S.val := by rfl

@[simp, grind =]
theorem kSubsetEquivExtremePoints_symm_apply (k : ℕ)
    (z : ↥(Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)))) :
    ((kSubsetEquivExtremePoints (ι := ι) k).symm z : Finset ι) =
      (by classical exact Finset.univ.filter (fun i ↦ (z : EuclideanSpace ℝ ι) i = 1) :
        Finset ι) := by rfl

theorem mem_kSubsetEquivExtremePoints_symm_iff (k : ℕ)
    (z : ↥(Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)))) (i : ι) :
    i ∈ ((kSubsetEquivExtremePoints (ι := ι) k).symm z).val ↔
      (z : EuclideanSpace ℝ ι) i = 1 := by
  classical simp [kSubsetEquivExtremePoints_symm_apply]

/-- Vertex count of the uniform `[0, 1]`-bounded `k`-simplex:
`(Set.extremePoints ℝ (uniformBoxSimplexSet 0 1 k)).ncard = Nat.choose (Fintype.card ι) k`. -/
theorem ncard_extremePoints_uniformBoxSimplexSet (k : ℕ) :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ))).ncard =
      Nat.choose (Fintype.card ι) k := by
  classical
  have hpow : {S : Finset ι | S.card = k} =
      (((Finset.univ : Finset ι).powersetCard k : Finset (Finset ι)) : Set (Finset ι)) := by
    ext S; simp
  rw [extremePoints_uniformBoxSimplexSet_eq_image, hpow,
    Set.ncard_image_of_injective _ binarySetIndicator_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ]

/-- Finite-dimensional Minkowski–Carathéodory reconstruction: `uniformBoxSimplexSet 0 1 (k : ℝ)`
equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_uniformBoxSimplexSet (k : ℕ) :
    convexHull ℝ (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ))) =
      uniformBoxSimplexSet 0 1 (k : ℝ) :=
  (isCompact_uniformBoxSimplexSet 0 1 (k : ℝ)).convexHull_extremePoints
    (convex_uniformBoxSimplexSet 0 1 (k : ℝ))

/-- Representation of `uniformBoxSimplexSet 0 1 (k : ℝ)` as the convex hull of the `k`-element
binary indicator vectors. -/
theorem uniformBoxSimplexSet_eq_convexHull_binarySetIndicator (k : ℕ) :
    uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ) =
      convexHull ℝ (binarySetIndicator '' {S : Finset ι | S.card = k}) := by
  rw [← extremePoints_uniformBoxSimplexSet_eq_image, convexHull_extremePoints_uniformBoxSimplexSet]

end ExtremePointsAndHull

/-! ### 3. Coordinate Permutation Isometries and Vertex-Transitivity -/

section Symmetry

variable {ι : Type*} [Fintype ι]

/-- Coordinate permutation on `EuclideanSpace ℝ ι` as a linear isometric equivalence. -/
noncomputable def permLinearIsometry (σ : Equiv.Perm ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

/-- Unfolded definition of `BoxProjection.permLinearIsometry`. -/
theorem permLinearIsometry_def (σ : Equiv.Perm ι) :
    permLinearIsometry σ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ := by rfl

@[simp, grind =]
theorem permLinearIsometry_apply (σ : Equiv.Perm ι) (z : EuclideanSpace ℝ ι) (i : ι) :
    permLinearIsometry σ z i = z (σ.symm i) := by rfl

@[simp]
theorem permLinearIsometry_symm (σ : Equiv.Perm ι) :
    (permLinearIsometry σ).symm = permLinearIsometry σ.symm :=
  LinearIsometryEquiv.piLpCongrLeft_symm σ

theorem permLinearIsometry_binarySetIndicator (σ : Equiv.Perm ι) (S : Finset ι) :
    permLinearIsometry σ (binarySetIndicator S) = binarySetIndicator (S.map σ.toEmbedding) := by
  classical
  ext i
  by_cases hi : σ.symm i ∈ S
  · simp [permLinearIsometry_apply, binarySetIndicator_apply, hi]
  · simp [permLinearIsometry_apply, binarySetIndicator_apply, hi]

/-- Membership in any `uniformBoxSimplexSet gMin gMax B` is invariant under coordinate
permutations. -/
theorem permLinearIsometry_mem_uniformBoxSimplexSet_iff {gMin gMax B : ℝ}
    (σ : Equiv.Perm ι) (z : EuclideanSpace ℝ ι) :
    permLinearIsometry σ z ∈ uniformBoxSimplexSet gMin gMax B ↔
      z ∈ uniformBoxSimplexSet gMin gMax B := by
  simp only [mem_uniformBoxSimplexSet_iff, isUniformBoxSimplexFeasible_iff,
    permLinearIsometry_apply]
  rw [← Equiv.sum_comp σ.symm (fun i ↦ z i)]
  exact and_congr (Equiv.forall_congr_right (e := σ.symm) (q := fun j ↦ gMin ≤ z j ∧ z j ≤ gMax))
    Iff.rfl

/-- Extreme points of any `uniformBoxSimplexSet gMin gMax B` are invariant under coordinate
permutations. -/
theorem permLinearIsometry_mem_extremePoints_iff {gMin gMax B : ℝ}
    (σ : Equiv.Perm ι) (z : EuclideanSpace ℝ ι) :
    permLinearIsometry σ z ∈ Set.extremePoints ℝ (uniformBoxSimplexSet gMin gMax B) ↔
      z ∈ Set.extremePoints ℝ (uniformBoxSimplexSet gMin gMax B) := by
  have himg : permLinearIsometry σ '' uniformBoxSimplexSet gMin gMax B =
      uniformBoxSimplexSet gMin gMax B := by
    ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨permLinearIsometry σ.symm y,
      (permLinearIsometry_mem_uniformBoxSimplexSet_iff σ.symm y).mpr hy, by
        simpa [permLinearIsometry_symm] using (permLinearIsometry σ).apply_symm_apply y⟩⟩
    subst hxy
    exact (permLinearIsometry_mem_uniformBoxSimplexSet_iff σ x).mpr hx
  have hext : permLinearIsometry σ '' Set.extremePoints ℝ (uniformBoxSimplexSet gMin gMax B) =
      Set.extremePoints ℝ (uniformBoxSimplexSet gMin gMax B) := by
    rw [image_extremePoints, himg]
  conv_lhs => rw [← hext]
  exact (permLinearIsometry σ).injective.mem_set_image

private lemma exists_perm_map_eq_of_card_eq {ι : Type*} {S T : Finset ι} (hST : S.card = T.card) :
    ∃ σ : Equiv.Perm ι, S.map σ.toEmbedding = T := by
  classical
  have hsdiff : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2; omega
  let e : ↥(S \ T) ≃ ↥(T \ S) := Finset.equivOfCardEq hsdiff
  let f : ι → ι := fun i ↦
    if h1 : i ∈ S \ T then (e ⟨i, h1⟩).val
    else if h2 : i ∈ T \ S then (e.symm ⟨i, h2⟩).val else i
  let g : ι → ι := fun i ↦
    if h1 : i ∈ T \ S then (e.symm ⟨i, h1⟩).val
    else if h2 : i ∈ S \ T then (e ⟨i, h2⟩).val else i
  have hf_of_ST : ∀ {i : ι} (h : i ∈ S \ T), f i = (e ⟨i, h⟩).val := fun h ↦ by
    simp only [f, h, ↓reduceDIte]
  have hf_of_TS : ∀ {i : ι} (h : i ∈ T \ S), f i = (e.symm ⟨i, h⟩).val := fun {i} h ↦ by
    have h1 : i ∉ S \ T := fun h' ↦ (Finset.mem_sdiff.mp h').2 (Finset.mem_sdiff.mp h).1
    simp only [f, h1, h, ↓reduceDIte]
  have hf_of_neither : ∀ {i : ι}, i ∉ S \ T → i ∉ T \ S → f i = i := fun h1 h2 ↦ by
    simp only [f, h1, h2, ↓reduceDIte]
  have hg_of_TS : ∀ {i : ι} (h : i ∈ T \ S), g i = (e.symm ⟨i, h⟩).val := fun h ↦ by
    simp only [g, h, ↓reduceDIte]
  have hg_of_ST : ∀ {i : ι} (h : i ∈ S \ T), g i = (e ⟨i, h⟩).val := fun {i} h ↦ by
    have h1 : i ∉ T \ S := fun h' ↦ (Finset.mem_sdiff.mp h').2 (Finset.mem_sdiff.mp h).1
    simp only [g, h1, h, ↓reduceDIte]
  have hg_of_neither : ∀ {i : ι}, i ∉ T \ S → i ∉ S \ T → g i = i := fun h1 h2 ↦ by
    simp only [g, h1, h2, ↓reduceDIte]
  let σ : Equiv.Perm ι :=
    { toFun := f
      invFun := g
      left_inv := fun i ↦ by
        by_cases h1 : i ∈ S \ T
        · rw [hf_of_ST h1, hg_of_TS (e ⟨i, h1⟩).property]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨i, h1⟩)
        · by_cases h2 : i ∈ T \ S
          · rw [hf_of_TS h2, hg_of_ST (e.symm ⟨i, h2⟩).property]
            exact congrArg Subtype.val (e.apply_symm_apply ⟨i, h2⟩)
          · rw [hf_of_neither h1 h2, hg_of_neither h2 h1]
      right_inv := fun i ↦ by
        by_cases h1 : i ∈ T \ S
        · rw [hg_of_TS h1, hf_of_ST (e.symm ⟨i, h1⟩).property]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨i, h1⟩)
        · by_cases h2 : i ∈ S \ T
          · rw [hg_of_ST h2, hf_of_TS (e ⟨i, h2⟩).property]
            exact congrArg Subtype.val (e.symm_apply_apply ⟨i, h2⟩)
          · rw [hg_of_neither h1 h2, hf_of_neither h2 h1] }
  refine ⟨σ, ?_⟩
  ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun hj ↦ ?_⟩
  · rintro ⟨i, hi, rfl⟩
    change f i ∈ T
    by_cases h1 : i ∈ S \ T
    · rw [hf_of_ST h1]; exact (Finset.mem_sdiff.mp (e ⟨i, h1⟩).property).1
    · rw [Finset.mem_sdiff, not_and_or] at h1
      have hiT : i ∈ T := not_not.mp (h1.resolve_left (not_not.mpr hi))
      have h2 : i ∉ T \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hi
      have h1' : i ∉ S \ T := fun h ↦ (Finset.mem_sdiff.mp h).2 hiT
      rwa [hf_of_neither h1' h2]
  · by_cases hjS : j ∈ S
    · have h1 : j ∉ S \ T := fun h ↦ (Finset.mem_sdiff.mp h).2 hj
      have h2 : j ∉ T \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hjS
      exact ⟨j, hjS, hf_of_neither h1 h2⟩
    · have hjTS : j ∈ T \ S := Finset.mem_sdiff.mpr ⟨hj, hjS⟩
      have hiST : (e.symm ⟨j, hjTS⟩).val ∈ S \ T := (e.symm ⟨j, hjTS⟩).property
      refine ⟨(e.symm ⟨j, hjTS⟩).val, (Finset.mem_sdiff.mp hiST).1, ?_⟩
      change f (e.symm ⟨j, hjTS⟩).val = j
      rw [hf_of_ST hiST]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j, hjTS⟩)

/-- Vertex-transitivity of `uniformBoxSimplexSet 0 1 (k : ℝ)`: for any two extreme points
`u, v`, there exists a coordinate permutation `σ : Equiv.Perm ι` with
`permLinearIsometry σ u = v`. -/
theorem exists_permLinearIsometry_eq_of_mem_extremePoints {k : ℕ}
    {u v : EuclideanSpace ℝ ι}
    (hu : u ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)))
    (hv : v ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ))) :
    ∃ σ : Equiv.Perm ι, permLinearIsometry σ u = v := by
  rw [extremePoints_uniformBoxSimplexSet_eq_image] at hu hv
  obtain ⟨S, hSk, rfl⟩ := hu; obtain ⟨T, hTk, rfl⟩ := hv
  obtain ⟨σ, hmap⟩ := exists_perm_map_eq_of_card_eq (hSk.trans hTk.symm)
  exact ⟨σ, by rw [permLinearIsometry_binarySetIndicator, hmap]⟩

end Symmetry

/-! ### 4. Facet Vertex Counts and Concrete Polytope Examples -/

section FacetsAndConcrete

variable {ι : Type*} [Fintype ι]

/-- Number of vertices of `uniformBoxSimplexSet 0 1 (k : ℝ)` lying on the lower coordinate
facet `z i₀ = 0` equals `Nat.choose (Fintype.card ι - 1) k`. -/
theorem ncard_extremePoints_uniformBoxSimplexSet_inter_coord_eq_zero (i₀ : ι) (k : ℕ) :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)) ∩
        {z : EuclideanSpace ℝ ι | z i₀ = 0}).ncard =
      Nat.choose (Fintype.card ι - 1) k := by
  classical
  let F : Finset (Finset ι) := (Finset.univ.erase i₀).powersetCard k
  have himg : Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)) ∩
      {z : EuclideanSpace ℝ ι | z i₀ = 0} = binarySetIndicator '' (F : Set (Finset ι)) := by
    rw [extremePoints_uniformBoxSimplexSet_eq_image]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, F,
      Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨S, hSk, rfl⟩, hzi₀⟩
      refine ⟨S, ⟨fun i hi hEq ↦ ?_, hSk⟩, rfl⟩
      subst hEq; simp [binarySetIndicator_apply, hi] at hzi₀
    · rintro ⟨S, ⟨hsub, hSk⟩, rfl⟩
      have hi₀ : i₀ ∉ S := fun h ↦ hsub h rfl
      exact ⟨⟨S, hSk, rfl⟩, by simp [binarySetIndicator_apply, hi₀]⟩
  rw [himg, Set.ncard_image_of_injective _ binarySetIndicator_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]

/-- Number of vertices of `uniformBoxSimplexSet 0 1 (k : ℝ)` lying on the upper coordinate
facet `z i₀ = 1` equals `if k = 0 then 0 else Nat.choose (Fintype.card ι - 1) (k - 1)`. -/
theorem ncard_extremePoints_uniformBoxSimplexSet_inter_coord_eq_one (i₀ : ι) (k : ℕ) :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)) ∩
        {z : EuclideanSpace ℝ ι | z i₀ = 1}).ncard =
      if k = 0 then 0 else Nat.choose (Fintype.card ι - 1) (k - 1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [↓reduceIte]
    have hempty : Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 ((0 : ℕ) : ℝ)) ∩
        {z : EuclideanSpace ℝ ι | z i₀ = 1} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hzi₀
      rw [extremePoints_uniformBoxSimplexSet_eq_image] at hz
      obtain ⟨S, hS0, rfl⟩ := hz
      rw [Set.mem_ofPred_eq, Finset.card_eq_zero] at hS0; subst hS0
      simp [binarySetIndicator_apply] at hzi₀
    rw [hempty, Set.ncard_empty]
  · simp only [hk.ne', ↓reduceIte]
    let ins : Finset ι → EuclideanSpace ℝ ι := fun S ↦ binarySetIndicator (insert i₀ S)
    let P : Finset (Finset ι) := (Finset.univ.erase i₀).powersetCard (k - 1)
    have hins_inj : Set.InjOn ins (P : Set (Finset ι)) := by
      intro S hS T hT hEq
      have hSsub : i₀ ∉ S := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 h)).1 rfl
      have hTsub : i₀ ∉ T := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
      have hins : insert i₀ S = insert i₀ T := binarySetIndicator_injective hEq
      ext i; have hmem := congrArg (i ∈ ·) hins
      by_cases hi : i = i₀
      · subst hi; simp [hSsub, hTsub]
      · simpa [Finset.mem_insert, hi] using hmem
    have himg : Set.extremePoints ℝ (uniformBoxSimplexSet (ι := ι) 0 1 (k : ℝ)) ∩
        {z : EuclideanSpace ℝ ι | z i₀ = 1} = ins '' (P : Set (Finset ι)) := by
      rw [extremePoints_uniformBoxSimplexSet_eq_image]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, P,
        Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true,
        ins]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨S, hSk, rfl⟩, hzi₀⟩
        have hi₀ : i₀ ∈ S := by by_contra hnot; simp [binarySetIndicator_apply, hnot] at hzi₀
        refine ⟨S.erase i₀, ⟨fun i hi ↦ (Finset.mem_erase.mp hi).1, ?_⟩, ?_⟩
        · rw [Finset.card_erase_of_mem hi₀, hSk]
        · rw [Finset.insert_erase hi₀]
      · rintro ⟨S, ⟨hsub, hSk⟩, rfl⟩
        have hi₀ : i₀ ∉ S := fun h ↦ hsub h rfl
        refine ⟨⟨insert i₀ S, ?_, rfl⟩, by simp [binarySetIndicator_apply]⟩
        rw [Finset.card_insert_of_notMem hi₀, hSk]; omega
    rw [himg, hins_inj.ncard_image, Set.ncard_coe_finset, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]

/-- When the budget equals `Fintype.card ι`, `uniformBoxSimplexSet 0 1 (Fintype.card ι)` collapses
to the singleton `{WithLp.toLp 2 fun _ ↦ 1}`. -/
theorem uniformBoxSimplexSet_zero_one_card_eq_singleton :
    uniformBoxSimplexSet (ι := ι) 0 1 (Fintype.card ι : ℝ) =
      {WithLp.toLp 2 fun _ ↦ (1 : ℝ)} := by
  ext z
  simp only [mem_uniformBoxSimplexSet_iff, isUniformBoxSimplexFeasible_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz, hsum⟩ ↦ ?_, ?_⟩
  · have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ 1 - z i :=
      fun i _ ↦ sub_nonneg.mpr (hz i).2
    have hzero : ∑ i : ι, (1 - z i) = 0 := by simp [Finset.sum_sub_distrib, hsum]
    have hcoord := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    ext i; linarith [hcoord i (Finset.mem_univ i)]
  · rintro rfl; exact ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- Vertex count `3` for the `Fin 3`, `k = 1` simplex. -/
theorem ncard_extremePoints_uniformBoxSimplexSet_fin3_one :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ))).ncard = 3 := by
  simpa using ncard_extremePoints_uniformBoxSimplexSet (ι := Fin 3) 1

/-- Vertex count `3` for the `Fin 3`, `k = 2` simplex. -/
theorem ncard_extremePoints_uniformBoxSimplexSet_fin3_two :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ))).ncard = 3 := by
  simpa using ncard_extremePoints_uniformBoxSimplexSet (ι := Fin 3) 2

/-- Vertex count `1` for the `Fin 3`, `k = 3` simplex. -/
theorem ncard_extremePoints_uniformBoxSimplexSet_fin3_three :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (3 : ℝ))).ncard = 1 := by
  simpa using ncard_extremePoints_uniformBoxSimplexSet (ι := Fin 3) 3

private lemma dist_eq_sqrt_two_of_sdiff_le_one {S T : Finset (Fin 3)}
    (hcard : S.card = T.card) (hST : S ≠ T) (hle : (S \ T).card ≤ 1) :
    dist (binarySetIndicator S) (binarySetIndicator T) = √2 := by
  have hdiff_ne : (S \ T).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hST (Finset.eq_of_subset_of_card_le hemp hcard.ge)
  have hcard1 : (S \ T).card = 1 := le_antisymm hle hdiff_ne.card_pos
  rw [dist_binarySetIndicator_of_card_eq hcard, hcard1]; simp

/-- Every pair of distinct vertices of `uniformBoxSimplexSet (ι := Fin 3) 0 1 1` lies at Euclidean
distance `√2` (regular equilateral triangle). -/
theorem dist_eq_sqrt_two_of_mem_extremePoints_fin3_one {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ)))
    (hv : v ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ)))
    (huv : u ≠ v) : dist u v = √2 := by
  rw [show uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ) =
      uniformBoxSimplexSet 0 1 ((1 : ℕ) : ℝ) by simp,
    extremePoints_uniformBoxSimplexSet_eq_image] at hu hv
  obtain ⟨S, hS, rfl⟩ := hu; obtain ⟨T, hT, rfl⟩ := hv
  exact dist_eq_sqrt_two_of_sdiff_le_one (hS.trans hT.symm)
    (fun h ↦ huv (congrArg binarySetIndicator h))
    ((Finset.card_le_card Finset.sdiff_subset).trans_eq hS)

/-- Every pair of distinct vertices of `uniformBoxSimplexSet (ι := Fin 3) 0 1 2` lies at Euclidean
distance `√2` (regular equilateral triangle). -/
theorem dist_eq_sqrt_two_of_mem_extremePoints_fin3_two {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ)))
    (hv : v ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ)))
    (huv : u ≠ v) : dist u v = √2 := by
  rw [show uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ) =
      uniformBoxSimplexSet 0 1 ((2 : ℕ) : ℝ) by simp,
    extremePoints_uniformBoxSimplexSet_eq_image] at hu hv
  obtain ⟨S, hS, rfl⟩ := hu; obtain ⟨T, hT, rfl⟩ := hv
  have hle : (S \ T).card ≤ 1 := by
    calc (S \ T).card ≤ (Tᶜ).card :=
          Finset.card_le_card fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      _ = Fintype.card (Fin 3) - T.card := Finset.card_compl T
      _ = 1 := by rw [Fintype.card_fin, hT]
  exact dist_eq_sqrt_two_of_sdiff_le_one (hS.trans hT.symm)
    (fun h ↦ huv (congrArg binarySetIndicator h)) hle

/-- Non-vacuity witness: `uniformBoxSimplexSet (ι := Fin 3) 0 1 1` possesses distinct extreme
points `!₂[1, 0, 0]` and `!₂[0, 1, 0]` at distance `√2`. -/
theorem exists_distinct_extremePoints_fin3_one :
    ∃ u v : EuclideanSpace ℝ (Fin 3),
      u ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ)) ∧
      v ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ)) ∧
      u ≠ v ∧ dist u v = √2 := by
  have h1 : uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ) =
      uniformBoxSimplexSet 0 1 ((1 : ℕ) : ℝ) := by simp
  have hu : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ)) := by
    rw [h1, mem_extremePoints_uniformBoxSimplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩
  have hv : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (1 : ℝ)) := by
    rw [h1, mem_extremePoints_uniformBoxSimplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩
  have hne : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[0, 1, 0] := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; norm_num at h0
  exact ⟨!₂[1, 0, 0], !₂[0, 1, 0], hu, hv, hne,
    dist_eq_sqrt_two_of_mem_extremePoints_fin3_one hu hv hne⟩

/-- Non-vacuity witness: `uniformBoxSimplexSet (ι := Fin 3) 0 1 2` possesses distinct extreme
points `!₂[1, 1, 0]` and `!₂[1, 0, 1]` at distance `√2`. -/
theorem exists_distinct_extremePoints_fin3_two :
    ∃ u v : EuclideanSpace ℝ (Fin 3),
      u ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ)) ∧
      v ∈ Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ)) ∧
      u ≠ v ∧ dist u v = √2 := by
  have h2 : uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ) =
      uniformBoxSimplexSet 0 1 ((2 : ℕ) : ℝ) := by simp
  have hu : (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ)) := by
    rw [h2, mem_extremePoints_uniformBoxSimplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by simp [Fin.sum_univ_three]; norm_num⟩
  have hv : (!₂[1, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈
      Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 3) 0 1 (2 : ℝ)) := by
    rw [h2, mem_extremePoints_uniformBoxSimplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> simp, by simp [Fin.sum_univ_three]; norm_num⟩
  have hne : (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[1, 0, 1] := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; norm_num at h1
  exact ⟨!₂[1, 1, 0], !₂[1, 0, 1], hu, hv, hne,
    dist_eq_sqrt_two_of_mem_extremePoints_fin3_two hu hv hne⟩

/-- At full budget `k = 3`, `uniformBoxSimplexSet (ι := Fin 3) 0 1 3` collapses to the singleton
`{WithLp.toLp 2 fun _ ↦ 1}`. -/
theorem uniformBoxSimplexSet_fin3_three_eq_singleton :
    uniformBoxSimplexSet (ι := Fin 3) 0 1 (3 : ℝ) = {WithLp.toLp 2 fun _ ↦ (1 : ℝ)} := by
  simpa using uniformBoxSimplexSet_zero_one_card_eq_singleton (ι := Fin 3)

/-- In `Fin 5` at budget `k = 2`, the lower facet `z 0 = 0` contains `6` extreme points. -/
theorem ncard_extremePoints_uniformBoxSimplexSet_fin5_two_inter_zero :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 5) 0 1 (2 : ℝ)) ∩
        {z : EuclideanSpace ℝ (Fin 5) | z 0 = 0}).ncard = 6 := by
  rw [show uniformBoxSimplexSet (ι := Fin 5) 0 1 (2 : ℝ) =
      uniformBoxSimplexSet 0 1 ((2 : ℕ) : ℝ) by simp,
    ncard_extremePoints_uniformBoxSimplexSet_inter_coord_eq_zero]
  decide

/-- In `Fin 5` at budget `k = 2`, the upper facet `z 0 = 1` contains `4` extreme points. -/
theorem ncard_extremePoints_uniformBoxSimplexSet_fin5_two_inter_one :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 5) 0 1 (2 : ℝ)) ∩
        {z : EuclideanSpace ℝ (Fin 5) | z 0 = 1}).ncard = 4 := by
  rw [show uniformBoxSimplexSet (ι := Fin 5) 0 1 (2 : ℝ) =
      uniformBoxSimplexSet 0 1 ((2 : ℕ) : ℝ) by simp,
    ncard_extremePoints_uniformBoxSimplexSet_inter_coord_eq_one]
  decide

/-- Facet asymmetry of the `(2, 5)`-hypersimplex: despite `Equiv.Perm (Fin 5)` vertex-transitivity,
the lower facet `z 0 = 0` (`6` vertices) and upper facet `z 0 = 1` (`4` vertices) have unequal
vertex counts. -/
theorem ncard_extremePoints_fin5_two_facet_ne :
    (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 5) 0 1 (2 : ℝ)) ∩
        {z : EuclideanSpace ℝ (Fin 5) | z 0 = 1}).ncard ≠
      (Set.extremePoints ℝ (uniformBoxSimplexSet (ι := Fin 5) 0 1 (2 : ℝ)) ∩
        {z : EuclideanSpace ℝ (Fin 5) | z 0 = 0}).ncard := by
  rw [ncard_extremePoints_uniformBoxSimplexSet_fin5_two_inter_one,
    ncard_extremePoints_uniformBoxSimplexSet_fin5_two_inter_zero]
  decide

end FacetsAndConcrete

end BoxProjection
