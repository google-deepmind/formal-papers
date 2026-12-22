/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess

import PaperLib.Statistics.HighDimensional.SparsePacking

/-!
# Exponential Unit-Sphere Packings via Rademacher Cube Separation

Constructive exponential packings of the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` for every `1 ≤ d` via scaled Rademacher sign
vectors, Hoeffding's lemma on the Boolean hypercube under `rademacherProductMeasure (Fin d)`, and
the greedy Gilbert–Varshamov packing theorem. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.rademacherSphereVec`: scaled Rademacher embedding of `Fin d → Bool`
  into `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.ProbabilityTheory.rademacherHammingSign`: centered coordinate discrepancy sign on
  `Fin d → Bool` relative to a reference vector `u₀`.

## Main results

- `PaperLib.ProbabilityTheory.norm_rademacherSphereVec`,
  `PaperLib.ProbabilityTheory.mem_sphere_rademacherSphereVec`,
  `PaperLib.ProbabilityTheory.dist_sq_rademacherSphereVec`,
  `PaperLib.ProbabilityTheory.rademacherSphereVec_injective`: unit-sphere membership, exact
  Euclidean-to-Hamming squared-distance identity, and injectivity for `1 ≤ d`.
- `PaperLib.ProbabilityTheory.rademacherProductMeasure_real_singleton`,
  `PaperLib.ProbabilityTheory.rademacherProductMeasure_real_finset`,
  `PaperLib.ProbabilityTheory.integral_rademacherHammingSign`,
  `PaperLib.ProbabilityTheory.sum_rademacherHammingSign`,
  `PaperLib.ProbabilityTheory.hasSubgaussianMGF_sum_rademacherHammingSign`,
  `PaperLib.ProbabilityTheory.probReal_hammingDist_le_div_eight_le`,
  `PaperLib.ProbabilityTheory.card_filter_hammingDist_le_div_eight_le`: uniform counting on
  `J → Bool`, `(d / 4)`-sub-Gaussianity of the centered Hamming discrepancy sum, and Hoeffding
  Hamming-ball volume bound at radius `d / 8`.
- `PaperLib.ProbabilityTheory.exists_hypercube_hamming_packing`,
  `PaperLib.ProbabilityTheory.exists_finset_sphere_packing`,
  `PaperLib.ProbabilityTheory.exists_sphere_packing_fin`,
  `PaperLib.ProbabilityTheory.exists_sphere_packing_fin_half`,
  `PaperLib.ProbabilityTheory.not_exists_sphere_packing_zero`: greedy Gilbert–Varshamov
  exponential unit-sphere packing of size at least $\exp((9 / 32) d)$ and separation exceeding
  $1 / \sqrt{2}$ (hence at least $1 / 2$) for `1 ≤ d`, plus emptiness of the unit sphere at
  `d = 0`.

## References

- Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics **47**, Cambridge
  University Press, 2018, `doi:10.1017/9781108231596`.
- Martin J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  Series in Statistical and Probabilistic Mathematics **48**, Cambridge University Press, 2019,
  `doi:10.1017/9781108627771`.
* Abhinav Chakraborty, Subha Maity, *The Statistical Cost of Adaptation in Multi-Source Transfer
  Learning*, arXiv:2605.09471 (2026) (source licensed under CC BY 4.0).

## Tags

sphere packing, Rademacher vectors, Hamming distance, Hoeffding inequality, Gilbert–Varshamov bound
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory MeasureTheory Real
open scoped ENNReal NNReal _root_.ProbabilityTheory

/-! ### 1. Rademacher Unit-Sphere Embedding -/

section RademacherSphereVec

/-- Scaled Rademacher sign vector $u \mapsto d^{-1/2} (\pm 1)_{j < d} \in \mathbb{R}^d$
mapping `Fin d → Bool` into the Euclidean unit sphere when `1 ≤ d`. -/
noncomputable def rademacherSphereVec (d : ℕ) (u : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt d)⁻¹ • rademacherEuclideanVec (Fin d) u

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherSphereVec`. -/
theorem rademacherSphereVec_def (d : ℕ) (u : Fin d → Bool) :
    rademacherSphereVec d u = (Real.sqrt d)⁻¹ • rademacherEuclideanVec (Fin d) u := by rfl

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.rademacherSphereVec`. -/
@[simp, grind =] theorem rademacherSphereVec_apply (d : ℕ) (u : Fin d → Bool) (j : Fin d) :
    rademacherSphereVec d u j = (Real.sqrt d)⁻¹ * if u j then 1 else -1 := by
  simp [rademacherSphereVec_def]

/-- In dimension `0`, `rademacherSphereVec` vanishes identically. -/
@[simp] theorem rademacherSphereVec_zero (u : Fin 0 → Bool) :
    rademacherSphereVec 0 u = 0 := by
  simp [rademacherSphereVec_def]

/-- In dimension `0`, `rademacherSphereVec` has norm `0`. -/
theorem norm_rademacherSphereVec_zero (u : Fin 0 → Bool) :
    ‖rademacherSphereVec 0 u‖ = 0 := by
  simp

/-- Every `rademacherSphereVec d u` has Euclidean unit norm whenever `1 ≤ d`. -/
@[simp] theorem norm_rademacherSphereVec {d : ℕ} (hd : 1 ≤ d) (u : Fin d → Bool) :
    ‖rademacherSphereVec d u‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [rademacherSphereVec_def, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_rademacherEuclideanVec, Fintype.card_fin]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hd_pos)

/-- Every `rademacherSphereVec d u` lies on the unit sphere `Metric.sphere 0 1` whenever
`1 ≤ d`. -/
theorem mem_sphere_rademacherSphereVec {d : ℕ} (hd : 1 ≤ d) (u : Fin d → Bool) :
    rademacherSphereVec d u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  simp [norm_rademacherSphereVec hd u]

/-- Exact squared Euclidean distance formula for `rademacherSphereVec`:
`dist (rademacherSphereVec d u) (rademacherSphereVec d v) ^ 2 = 4 * (hammingDist u v : ℝ) / d`. -/
theorem dist_sq_rademacherSphereVec {d : ℕ} (u v : Fin d → Bool) :
    dist (rademacherSphereVec d u) (rademacherSphereVec d v) ^ 2 =
      4 * (hammingDist u v : ℝ) / d := by
  rw [EuclideanSpace.dist_sq_eq]
  have hcoord : ∀ i : Fin d,
      dist (rademacherSphereVec d u i) (rademacherSphereVec d v i) ^ 2 =
        (d : ℝ)⁻¹ * (if u i ≠ v i then (4 : ℝ) else 0) := fun i ↦ by
    rw [Real.dist_eq, sq_abs, rademacherSphereVec_apply, rademacherSphereVec_apply, ← mul_sub,
      mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    congr 1
    cases u i <;> cases v i <;> norm_num
  simp_rw [hcoord, ← Finset.mul_sum]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    hammingDist]
  ring

/-- The map `rademacherSphereVec d : (Fin d → Bool) → EuclideanSpace ℝ (Fin d)` is injective
whenever `1 ≤ d`. -/
theorem rademacherSphereVec_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (rademacherSphereVec d) := by
  intro u v huv
  have hsq : dist (rademacherSphereVec d u) (rademacherSphereVec d v) ^ 2 = 0 := by
    simp [huv]
  rw [dist_sq_rademacherSphereVec] at hsq
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hham : (hammingDist u v : ℝ) = 0 := by
    have h4 : 4 * (hammingDist u v : ℝ) = 0 := (div_eq_zero_iff.mp hsq).resolve_right hd_pos.ne'
    linarith
  exact eq_of_hammingDist_eq_zero (Nat.cast_eq_zero.mp hham)

end RademacherSphereVec

/-! ### 2. Uniform Counting and Hoeffding Hamming-Ball Volume Bound -/

section HammingBallVolume

/-- Under `rademacherProductMeasure J`, every singleton `{u}` has probability `2⁻¹ ^ |J|`. -/
theorem rademacherProductMeasure_real_singleton {J : Type*} [Fintype J] (u : J → Bool) :
    (rademacherProductMeasure J).real {u} = (2 : ℝ)⁻¹ ^ Fintype.card J := by
  rw [Measure.real, rademacherProductMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hterm : ∀ j : J,
      (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ {u j}).toReal =
        (2 : ℝ)⁻¹ := fun j ↦ by
    change (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩).real {u j} =
      (2 : ℝ)⁻¹
    cases u j
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
        (by decide) rfl]
      norm_num
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        rfl (by decide)]
      norm_num
  simp_rw [hterm, Finset.prod_const, Finset.card_univ]

/-- Under `rademacherProductMeasure J`, every finite subset `S : Finset (J → Bool)` has
probability `S.card / 2 ^ |J|`. -/
theorem rademacherProductMeasure_real_finset {J : Type*} [Fintype J] (S : Finset (J → Bool)) :
    (rademacherProductMeasure J).real (S : Set (J → Bool)) =
      (S.card : ℝ) / (2 : ℝ) ^ Fintype.card J := by
  have hmeas : ∀ u ∈ S, MeasurableSet ({u} : Set (J → Bool)) := fun u _ ↦ by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.pi Set.countable_univ fun j _ ↦ measurableSet_singleton _
  have hdisj : (S : Set (J → Bool)).PairwiseDisjoint (fun u ↦ ({u} : Set (J → Bool))) :=
    fun _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv
  have hcov : (S : Set (J → Bool)) = ⋃ u ∈ S, ({u} : Set (J → Bool)) := by
    ext u; simp
  rw [hcov, measureReal_biUnion_finset hdisj hmeas]
  simp_rw [rademacherProductMeasure_real_singleton, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    inv_pow]

/-- Centered coordinate discrepancy indicator comparing `u i` against a reference point `u₀ i`:
`-1 / 2` when `u i = u₀ i` and `+1 / 2` when `u i ≠ u₀ i`. -/
noncomputable def rademacherHammingSign {d : ℕ} (u₀ : Fin d → Bool) (i : Fin d)
    (u : Fin d → Bool) : ℝ :=
  if u i = u₀ i then (-1 / 2 : ℝ) else (1 / 2 : ℝ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rademacherHammingSign`. -/
theorem rademacherHammingSign_def {d : ℕ} (u₀ : Fin d → Bool) (i : Fin d)
    (u : Fin d → Bool) :
    rademacherHammingSign u₀ i u = if u i = u₀ i then (-1 / 2 : ℝ) else (1 / 2 : ℝ) := by rfl

/-- Each centered discrepancy sign `rademacherHammingSign u₀ i` is Borel measurable on
`Fin d → Bool`. -/
@[fun_prop]
theorem measurable_rademacherHammingSign {d : ℕ} (u₀ : Fin d → Bool) (i : Fin d) :
    Measurable (rademacherHammingSign u₀ i) := by
  let φ : Bool → ℝ := fun b ↦ if b = u₀ i then (-1 / 2 : ℝ) else (1 / 2 : ℝ)
  exact (Measurable.of_discrete : Measurable φ).comp (measurable_pi_apply i)

/-- Every centered discrepancy sign has absolute value `1 / 2`. -/
@[simp] theorem abs_rademacherHammingSign {d : ℕ} (u₀ : Fin d → Bool) (i : Fin d)
    (u : Fin d → Bool) :
    |rademacherHammingSign u₀ i u| = 1 / 2 := by
  rw [rademacherHammingSign_def]
  split_ifs <;> norm_num

/-- Each centered discrepancy sign has mean zero under `rademacherProductMeasure (Fin d)`. -/
theorem integral_rademacherHammingSign {d : ℕ} (u₀ : Fin d → Bool) (i : Fin d) :
    ∫ u, rademacherHammingSign u₀ i u ∂rademacherProductMeasure (Fin d) = 0 := by
  let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let φ : Bool → ℝ := fun b ↦ if b = u₀ i then (-1 / 2 : ℝ) else (1 / 2 : ℝ)
  have hφ : Measurable φ := Measurable.of_discrete
  have heq : (fun u : Fin d → Bool ↦ rademacherHammingSign u₀ i u) = fun u ↦ φ (u i) := by
    ext u; rfl
  rw [heq, rademacherProductMeasure_def]
  have hint : ∫ u : Fin d → Bool, φ (u i) ∂Measure.pi (fun _ : Fin d ↦ μ₀) =
      ∫ b, φ b ∂μ₀ := by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin d ↦ μ₀) i).map_eq]
    exact (integral_map (measurable_pi_apply i).aemeasurable hφ.aestronglyMeasurable).symm
  rw [hint]
  dsimp only [μ₀, φ]
  rw [integral_bernoulliMeasure]
  cases u₀ i <;> norm_num

/-- Summing `rademacherHammingSign u₀ i u` over `i : Fin d` yields
`(hammingDist u u₀ : ℝ) - d / 2`. -/
theorem sum_rademacherHammingSign {d : ℕ} (u₀ u : Fin d → Bool) :
    ∑ i : Fin d, rademacherHammingSign u₀ i u = (hammingDist u u₀ : ℝ) - (d : ℝ) / 2 := by
  have hterm : ∀ i : Fin d,
      rademacherHammingSign u₀ i u = (if u i ≠ u₀ i then (1 : ℝ) else 0) - 1 / 2 := fun i ↦ by
    rw [rademacherHammingSign_def]
    by_cases hi : u i = u₀ i <;> simp [hi] <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hammingDist]
  ring

/-- The centered Hamming discrepancy sum `u ↦ ∑ i, rademacherHammingSign u₀ i u` is
`(d / 4)`-sub-Gaussian under `rademacherProductMeasure (Fin d)`. -/
theorem hasSubgaussianMGF_sum_rademacherHammingSign {d : ℕ} (u₀ : Fin d → Bool) :
    HasSubgaussianMGF (fun u ↦ ∑ i : Fin d, rademacherHammingSign u₀ i u)
      ((d : ℝ≥0) / 4) (rademacherProductMeasure (Fin d)) := by
  let φ : Fin d → Bool → ℝ := fun i b ↦ if b = u₀ i then (-1 / 2 : ℝ) else (1 / 2 : ℝ)
  have hφ : ∀ i : Fin d, Measurable (φ i) := fun _ ↦ Measurable.of_discrete
  have hindep : iIndepFun (fun (i : Fin d) (u : Fin d → Bool) ↦ rademacherHammingSign u₀ i u)
      (rademacherProductMeasure (Fin d)) := by
    have hcomp : (fun (i : Fin d) (u : Fin d → Bool) ↦ rademacherHammingSign u₀ i u) =
        fun i u ↦ φ i (u i) := rfl
    rw [hcomp, rademacherProductMeasure_def]
    exact iIndepFun_pi fun i ↦ (hφ i).aemeasurable
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasSubgaussianMGF (rademacherHammingSign u₀ i) (1 / 4 : ℝ≥0)
        (rademacherProductMeasure (Fin d)) := fun i _ ↦ by
    have hmeas : AEMeasurable (rademacherHammingSign u₀ i) (rademacherProductMeasure (Fin d)) :=
      (measurable_rademacherHammingSign u₀ i).aemeasurable
    have hmem : ∀ᵐ u ∂rademacherProductMeasure (Fin d),
        rademacherHammingSign u₀ i u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      ae_of_all _ fun u ↦ by
        rw [Set.mem_Icc]
        have habs := abs_le.mp (abs_rademacherHammingSign u₀ i u).le
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    have hpar : ((‖(1 / 2 : ℝ) - (-1 / 2 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
      ext; norm_num
    exact hpar ▸ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hmem
      (integral_rademacherHammingSign u₀ i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep hsubG
  have hproxy : (∑ _i ∈ (Finset.univ : Finset (Fin d)), (1 / 4 : ℝ≥0)) = (d : ℝ≥0) / 4 := by
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  exact hproxy ▸ hsum

/-- Exponential Hoeffding bound for the probability of a Hamming ball of radius `d / 8` under
`rademacherProductMeasure (Fin d)` when `1 ≤ d`:
`P.real {u | hammingDist u u₀ ≤ d / 8} ≤ Real.exp (-(9 / 32 : ℝ) * d)`. -/
theorem probReal_hammingDist_le_div_eight_le {d : ℕ} (hd : 1 ≤ d) (u₀ : Fin d → Bool) :
    (rademacherProductMeasure (Fin d)).real {u | hammingDist u u₀ ≤ d / 8} ≤
      Real.exp (-(9 / 32 : ℝ) * d) := by
  let S : (Fin d → Bool) → ℝ := fun u ↦ ∑ i : Fin d, rademacherHammingSign u₀ i u
  -- Step 1: Negate `S` and verify the event inclusion `{d_H(u, u₀) ≤ d / 8} ⊆ {(3/8)d ≤ -S(u)}`.
  have hneg : HasSubgaussianMGF (-S) ((d : ℝ≥0) / 4) (rademacherProductMeasure (Fin d)) :=
    (hasSubgaussianMGF_sum_rademacherHammingSign u₀).neg
  have hc_pos : (0 : ℝ≥0) < (d : ℝ≥0) / 4 := div_pos (by exact_mod_cast hd) (by norm_num)
  have hε_nn : 0 ≤ (3 / 8 : ℝ) * d := by positivity
  have hsub : {u : Fin d → Bool | hammingDist u u₀ ≤ d / 8} ⊆
      {u : Fin d → Bool | (3 / 8 : ℝ) * d ≤ (-S) u} := fun u (hu : hammingDist u u₀ ≤ d / 8) ↦ by
    change (3 / 8 : ℝ) * d ≤ -(∑ i : Fin d, rademacherHammingSign u₀ i u)
    rw [sum_rademacherHammingSign]
    have h8 : ((d / 8 : ℕ) : ℝ) ≤ (d : ℝ) / 8 := by
      have hnat : 8 * (d / 8) ≤ d := Nat.mul_div_le d 8
      have hreal : 8 * ((d / 8 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
      linarith
    have hham : (hammingDist u u₀ : ℝ) ≤ ((d / 8 : ℕ) : ℝ) := by exact_mod_cast hu
    linarith
  -- Step 2: Apply the one-sided sub-Gaussian Chernoff bound and simplify the exponent.
  have hmono := measureReal_mono hsub (measure_ne_top (rademacherProductMeasure (Fin d)) _)
  have htail := hneg.measure_ge_le_of_pos hc_pos hε_nn
  have hexp_eq : -((3 / 8 : ℝ) * d) ^ 2 / (2 * (((d : ℝ≥0) / 4 : ℝ≥0) : ℝ)) =
      -(9 / 32 : ℝ) * d := by
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    push_cast
    field_simp [hd_ne]
    ring
  rw [hexp_eq] at htail
  exact hmono.trans htail

/-- Uniform Hamming-ball cardinality upper bound on `Fin d → Bool` at radius `d / 8` when
`1 ≤ d`: `(Finset.univ.filter (fun u ↦ hammingDist u u₀ ≤ d / 8)).card ≤
2 ^ d * exp (-(9 / 32) * d)`. -/
theorem card_filter_hammingDist_le_div_eight_le {d : ℕ} (hd : 1 ≤ d) (u₀ : Fin d → Bool) :
    ((Finset.univ.filter (fun u : Fin d → Bool ↦ hammingDist u u₀ ≤ d / 8)).card : ℝ) ≤
      (2 : ℝ) ^ d * Real.exp (-(9 / 32 : ℝ) * d) := by
  let ball : Finset (Fin d → Bool) := Finset.univ.filter (fun u ↦ hammingDist u u₀ ≤ d / 8)
  have hcoe : (ball : Set (Fin d → Bool)) = {u : Fin d → Bool | hammingDist u u₀ ≤ d / 8} := by
    ext u; simp [ball]
  have hprob := probReal_hammingDist_le_div_eight_le hd u₀
  rw [← hcoe, rademacherProductMeasure_real_finset, Fintype.card_fin] at hprob
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp hprob |>.trans_eq (mul_comm _ _)

end HammingBallVolume

/-! ### 3. Greedy Gilbert–Varshamov Exponential Unit-Sphere Packing -/

section SpherePacking

/-- Greedy Gilbert–Varshamov Hamming packing on the Boolean hypercube `Fin d → Bool` for every
`1 ≤ d`: produces a subset `A` of cardinality at least `max 2 (exp ((9 / 32) * d))` with
pairwise Hamming distance strictly greater than `d / 8`. -/
theorem exists_hypercube_hamming_packing {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : Finset (Fin d → Bool),
      2 ≤ A.card ∧
      Real.exp ((9 / 32 : ℝ) * d) ≤ (A.card : ℝ) ∧
      ∀ u ∈ A, ∀ v ∈ A, u ≠ v → d / 8 < hammingDist u v := by
  -- Step 1: Bound every `(d / 8)`-Hamming ball by `B` and invoke Gilbert–Varshamov.
  let B : ℕ := Nat.floor ((2 : ℝ) ^ d * Real.exp (-(9 / 32 : ℝ) * d))
  have hball : ∀ u ∈ (Finset.univ : Finset (Fin d → Bool)),
      (Finset.univ.filter fun v : Fin d → Bool ↦ hammingDist u v ≤ d / 8).card ≤ B := by
    intro u _
    have hcomm : Finset.univ.filter (fun v : Fin d → Bool ↦ hammingDist u v ≤ d / 8) =
        Finset.univ.filter (fun v : Fin d → Bool ↦ hammingDist v u ≤ d / 8) := by
      ext v; simp [hammingDist_comm]
    rw [hcomm]
    exact Nat.le_floor (card_filter_hammingDist_le_div_eight_le hd u)
  obtain ⟨A, -, hsep, hcard⟩ := exists_maximal_separated_subset_card_ge
    (Finset.univ : Finset (Fin d → Bool)) hammingDist
    (fun u _ ↦ hammingDist_self u) (fun u _ v _ ↦ hammingDist_comm u v) (d / 8) B hball
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  -- Step 2: Deduce `B < 2 ^ d` and hence `2 ≤ A.card`.
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hB_lt : B < 2 ^ d := by
    have hexp_lt : Real.exp (-(9 / 32 : ℝ) * d) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hprod_lt : (2 : ℝ) ^ d * Real.exp (-(9 / 32 : ℝ) * d) < ((2 ^ d : ℕ) : ℝ) := by
      simpa using mul_lt_mul_of_pos_left hexp_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)
    by_contra hle
    have hle_nat : 2 ^ d ≤ B := not_lt.mp hle
    have hle_real : ((2 ^ d : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hle_nat
    have hfloor : (B : ℝ) ≤ (2 : ℝ) ^ d * Real.exp (-(9 / 32 : ℝ) * d) :=
      Nat.floor_le (by positivity)
    linarith
  have hA_two : 2 ≤ A.card := by
    by_contra hlt
    have hA_le : A.card ≤ 1 := by omega
    have hmul : A.card * B ≤ B := by simpa using Nat.mul_le_mul_right B hA_le
    omega
  -- Step 3: Convert `2 ^ d ≤ A.card * B` into `exp ((9 / 32) * d) ≤ A.card`.
  have hA_exp : Real.exp ((9 / 32 : ℝ) * d) ≤ (A.card : ℝ) := by
    have hcard_r : (2 : ℝ) ^ d ≤ (A.card : ℝ) * (B : ℝ) := by exact_mod_cast hcard
    have hfloor : (B : ℝ) ≤ (2 : ℝ) ^ d * Real.exp (-(9 / 32 : ℝ) * d) :=
      Nat.floor_le (by positivity)
    have hmul_le : (A.card : ℝ) * (B : ℝ) ≤
        (A.card : ℝ) * ((2 : ℝ) ^ d * Real.exp (-(9 / 32 : ℝ) * d)) :=
      mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)
    have hcomb : (2 : ℝ) ^ d ≤
        ((A.card : ℝ) * Real.exp (-(9 / 32 : ℝ) * d)) * (2 : ℝ) ^ d := by
      linarith
    have h1 : 1 ≤ (A.card : ℝ) * Real.exp (-(9 / 32 : ℝ) * d) :=
      le_of_mul_le_mul_right (by simpa using hcomb) (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)
    have hmul_exp := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((9 / 32 : ℝ) * d)).le
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul_exp
    simpa [neg_mul] using hmul_exp
  exact ⟨A, hA_two, hA_exp, hsep⟩

/-- Exponential unit-sphere packing (`Finset` form): for every `1 ≤ d`, the Euclidean unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` contains a finite subset `P` with `2 ≤ P.card`,
`(9 / 32 : ℝ) * d ≤ Real.log P.card`, and pairwise distance strictly exceeding `1 / √2`. -/
theorem exists_finset_sphere_packing {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      2 ≤ P.card ∧
      (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      (9 / 32 : ℝ) * d ≤ Real.log P.card ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 / Real.sqrt 2 < dist x y := by
  obtain ⟨A, hA_two, hA_exp, hA_sep⟩ := exists_hypercube_hamming_packing hd
  let f : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) := rademacherSphereVec d
  have hf_inj : Function.Injective f := rademacherSphereVec_injective hd
  let P : Finset (EuclideanSpace ℝ (Fin d)) := A.image f
  have hP_card : P.card = A.card := Finset.card_image_of_injective A hf_inj
  refine ⟨P, by omega, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact mem_sphere_rademacherSphereVec hd u
  · rw [hP_card]
    have hlog := Real.log_le_log (Real.exp_pos ((9 / 32 : ℝ) * d)) hA_exp
    rwa [Real.log_exp] at hlog
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have huv : u ≠ v := fun heq ↦ hxy (congrArg f heq)
    have hham_nat : d / 8 < hammingDist u v := hA_sep u hu v hv huv
    have hd_lt : d < 8 * hammingDist u v := by omega
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hhd_real : (d : ℝ) < 8 * (hammingDist u v : ℝ) := by exact_mod_cast hd_lt
    have hdist_sq : (1 / Real.sqrt 2) ^ 2 < dist (f u) (f v) ^ 2 := by
      rw [dist_sq_rademacherSphereVec, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [lt_div_iff₀ hd_pos]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hdist_sq

/-- Exponential unit-sphere packing (`Fin M`-indexed form): for every `1 ≤ d`, there exist `M ≥ 2`
and `v : Fin M → EuclideanSpace ℝ (Fin d)` of unit vectors with `(9 / 32 : ℝ) * d ≤ Real.log M`
and pairwise separation `1 / √2 < dist (v j) (v k)` for `j ≠ k`. -/
theorem exists_sphere_packing_fin {d : ℕ} (hd : 1 ≤ d) :
    ∃ (M : ℕ) (v : Fin M → EuclideanSpace ℝ (Fin d)),
      2 ≤ M ∧
      (9 / 32 : ℝ) * d ≤ Real.log M ∧
      (∀ j, ‖v j‖ = 1) ∧
      ∀ j k, j ≠ k → 1 / Real.sqrt 2 < dist (v j) (v k) := by
  obtain ⟨P, hP_two, hP_sub, hP_log, hP_sep⟩ := exists_finset_sphere_packing hd
  let e := P.equivFin.symm
  let v : Fin P.card → EuclideanSpace ℝ (Fin d) := fun j ↦ (e j).val
  refine ⟨P.card, v, hP_two, hP_log, ?_, ?_⟩
  · intro j
    have hmem : v j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := hP_sub (e j).property
    simpa [Metric.mem_sphere, dist_zero_right] using hmem
  · intro j k hjk
    have hvjk : v j ≠ v k := fun heq ↦ hjk (e.injective (Subtype.ext heq))
    exact hP_sep (v j) (e j).property (v k) (e k).property hvjk

/-- Convenience `1 / 2`-separation form of
`PaperLib.ProbabilityTheory.exists_sphere_packing_fin`: for every `1 ≤ d`, there exist `M ≥ 2` and
`v : Fin M → EuclideanSpace ℝ (Fin d)` of unit vectors with `(9 / 32 : ℝ) * d ≤ Real.log M` and
`1 / 2 ≤ dist (v j) (v k)` for `j ≠ k`. -/
theorem exists_sphere_packing_fin_half {d : ℕ} (hd : 1 ≤ d) :
    ∃ (M : ℕ) (v : Fin M → EuclideanSpace ℝ (Fin d)),
      2 ≤ M ∧
      (9 / 32 : ℝ) * d ≤ Real.log M ∧
      (∀ j, ‖v j‖ = 1) ∧
      ∀ j k, j ≠ k → 1 / 2 ≤ dist (v j) (v k) := by
  obtain ⟨M, v, hM, hlog, hnorm, hsep⟩ := exists_sphere_packing_fin hd
  have hhalf : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hsqrt_lt
  exact ⟨M, v, hM, hlog, hnorm, fun j k hjk ↦ le_of_lt (lt_trans hhalf (hsep j k hjk))⟩

end SpherePacking

/-! ### 4. Dimension-Zero Impossibility and Concrete Examples -/

section Examples

/-- Dimension `0` impossibility: `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅`, so no
nonempty finite subset of `EuclideanSpace ℝ (Fin 0)` can lie on the unit sphere. -/
theorem not_exists_sphere_packing_zero :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ ∧
    ¬ ∃ P : Finset (EuclideanSpace ℝ (Fin 0)),
      P.Nonempty ∧ (P : Set (EuclideanSpace ℝ (Fin 0))) ⊆ Metric.sphere 0 1 := by
  have hempty : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
    ext x
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  refine ⟨hempty, ?_⟩
  rintro ⟨P, ⟨x, hx⟩, hsub⟩
  have hmem : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 := hsub hx
  rw [hempty] at hmem
  exact Set.notMem_empty x hmem

private lemma nine_div_sixteen_lt_log_two : (9 / 16 : ℝ) < Real.log 2 := by
  have hexp_neg : (23 / 32 : ℝ) ≤ Real.exp (-(9 / 32 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(9 / 32 : ℝ))]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hexp_neg
  have hexp_sq : Real.exp (9 / 16 : ℝ) = Real.exp (9 / 32 : ℝ) ^ 2 := by
    rw [← exp_natCast_mul]; congr 1; norm_num
  have hexp_lt : Real.exp (9 / 16 : ℝ) < 2 := by
    rw [hexp_sq]
    have hle : Real.exp (9 / 32 : ℝ) ≤ 32 / 23 := by linarith
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hle 2
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt

private theorem exists_spherePacking_witness_one :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 1)),
      P = {EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        -EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} ∧
      P.card = 2 ∧
      (P : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.sphere 0 1 ∧
      (9 / 32 : ℝ) * (1 : ℕ) ≤ Real.log P.card ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → dist x y = 2 ∧ 1 / Real.sqrt 2 < dist x y := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hne : e₀ ≠ -e₀ := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp [e₀] at h0
    norm_num at h0
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := {e₀, -e₀}
  have hP_card : P.card = 2 := by simp [P, hne]
  have hnorm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdist_e₀ : dist e₀ (-e₀) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, Real.norm_of_nonneg (by norm_num),
      hnorm_e₀, mul_one]
  have hgt_sqrt : 1 / Real.sqrt 2 < 2 := by
    have h1 : 1 < 2 * Real.sqrt 2 := by
      have hge1 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    exact (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr h1
  refine ⟨P, rfl, hP_card, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, P] at hx
    rcases hx with rfl | rfl <;> simp [hnorm_e₀]
  · rw [hP_card]
    have h16 := nine_div_sixteen_lt_log_two
    norm_num
    linarith
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton, P] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨hdist_e₀, hdist_e₀ ▸ hgt_sqrt⟩
    · rw [dist_comm]
      exact ⟨hdist_e₀, hdist_e₀ ▸ hgt_sqrt⟩
    · exact absurd rfl hxy

private theorem exists_spherePacking_witness_eight :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 8)),
      P.card = 16 ∧
      (P : Set (EuclideanSpace ℝ (Fin 8))) ⊆ Metric.sphere 0 1 ∧
      (9 / 32 : ℝ) * (8 : ℕ) ≤ Real.log P.card ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ dist x y ∧ 1 / Real.sqrt 2 < dist x y := by
  let dbl : (Fin 4 → Bool) → (Fin 8 → Bool) := fun x i ↦ x ⟨i.val / 2, by omega⟩
  have hdbl_inj : Function.Injective dbl := by
    intro x y hxy
    funext j
    simpa [dbl, show 2 * j.val / 2 = j.val by omega] using congrFun hxy ⟨2 * j.val, by omega⟩
  let g : (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 8) := fun x ↦ rademacherSphereVec 8 (dbl x)
  have hg_inj : Function.Injective g := (rademacherSphereVec_injective (d := 8) (by omega)).comp
    hdbl_inj
  let P : Finset (EuclideanSpace ℝ (Fin 8)) := Finset.univ.image g
  have hP_card : P.card = 16 := by
    rw [Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hlog : (9 / 32 : ℝ) * (8 : ℕ) ≤ Real.log P.card := by
    rw [hP_card, show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    have h16 := nine_div_sixteen_lt_log_two
    norm_num
    linarith
  have hhalf_lt : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨P, hP_card, ?_, hlog, ?_⟩
  · intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact mem_sphere_rademacherSphereVec (d := 8) (by omega) (dbl x)
  · intro z₁ hz₁ z₂ hz₂ hzne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz₂
    have hxy : x ≠ y := fun h ↦ hzne (congrArg g h)
    have hex : ∃ j : Fin 4, x j ≠ y j := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨j, hj⟩ := hex
    let i₀ : Fin 8 := ⟨2 * j.val, by omega⟩
    let i₁ : Fin 8 := ⟨2 * j.val + 1, by omega⟩
    have hi_ne : i₀ ≠ i₁ := by
      intro h
      have hv := congrArg Fin.val h
      simp [i₀, i₁] at hv
    have hi₀ : dbl x i₀ ≠ dbl y i₀ := by
      simpa [dbl, i₀, show 2 * j.val / 2 = j.val by omega] using hj
    have hi₁ : dbl x i₁ ≠ dbl y i₁ := by
      simpa [dbl, i₁, show (2 * j.val + 1) / 2 = j.val by omega] using hj
    have hsub : ({i₀, i₁} : Finset (Fin 8)) ⊆
        Finset.univ.filter (fun i : Fin 8 ↦ dbl x i ≠ dbl y i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
    have hham : 2 ≤ hammingDist (dbl x) (dbl y) := by
      have hcard_two : ({i₀, i₁} : Finset (Fin 8)).card = 2 := Finset.card_pair hi_ne
      simpa [hammingDist, hcard_two] using Finset.card_le_card hsub
    have hdist_sq : 1 ≤ dist (g x) (g y) ^ 2 := by
      dsimp only [g]
      rw [dist_sq_rademacherSphereVec]
      have hham_r : (2 : ℝ) ≤ (hammingDist (dbl x) (dbl y) : ℝ) := by exact_mod_cast hham
      linarith
    have hdist_one : 1 ≤ dist (g x) (g y) :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) dist_nonneg (by simpa using hdist_sq)
    exact ⟨hdist_one, lt_of_lt_of_le hhalf_lt hdist_one⟩

end Examples

end PaperLib.ProbabilityTheory
