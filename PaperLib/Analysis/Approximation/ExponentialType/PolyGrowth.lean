module

public import Mathlib.Algebra.Algebra.Subalgebra.Order
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial-Growth Continuous Algebras, Moment Operators, and Bernstein–Stancu Operators

This module develops the polynomial-growth function spaces and concrete polynomial approximation
operators underlying simultaneous asymptotic expansions for positive linear operators of
exponential and Holhoș type on real intervals:

1. **Polynomial-growth functions (`Real.IsPolyGrowthOn`)**: functions `f : ℝ → ℝ` on `I : Set ℝ`
   that are bounded on `I` when `I` is bounded, and locally bounded on `I` with
   `f(t) = O(|t|^s)` along `Filter.cocompact ℝ ⊓ 𝓟 I` when `I` is unbounded, together with the
   uniform majorant equivalence `∃ M ≥ 0, ∀ t ∈ I, |f t| ≤ M * (1 + |t| ^ s)` valid across all
   `s : ℕ` and all subsets `I : Set ℝ`.
2. **Polynomial-growth continuous subalgebra (`ContinuousMap.polyGrowthSubalgebra`)**: the
   ordered `ℝ`-subalgebra of `C(I, ℝ)` consisting of continuous functions of polynomial growth on
   `I`, its canonical monomials `polyGrowthMonomial` and centered shifts `polyGrowthCenterShift`,
   and their binomial expansions.
3. **Evaluation and central-moment functions (`PositiveLinearMap.evalOn`,
   `PositiveLinearMap.polyCentralMomentFun`)**: zero-extended real evaluation on `ℝ` for positive
   linear operators `ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)`, monotonicity
   and two-sided majorant bounds, and central-moment binomial identities.
4. **Bernstein–Stancu and classical Bernstein operators (`PositiveLinearMap.stancuExpTypeOp`,
   `PositiveLinearMap.bernsteinExpTypeOp`)**: concrete positive linear operators on
   `Set.Ioo (0 : ℝ) 1`, their first central moments, and the first-order differential identity
   linking `HasDerivAt ((stancuExpTypeOp a b ha hab n).evalOn f)` to shifted-product evaluations.

## Main declarations
- `Real.IsPolyGrowthOn`, `Real.isPolyGrowthOn_iff_exists_bound`, `Real.IsPolyGrowthOn.mono_deg`,
  `Real.isPolyGrowthOn_eval_polynomial`.
- `ContinuousMap.polyGrowthSubalgebra`, `ContinuousMap.ofPolyGrowthOn`,
  `ContinuousMap.polyGrowthSubalgebra_eq_top_of_isCompact`, `ContinuousMap.polyGrowthMonomial`,
  `ContinuousMap.polyGrowthCenterShift`, `ContinuousMap.polyGrowthCenterShift_pow_eq_sum`,
  `ContinuousMap.polyGrowthCenterShift_pow_mul_eq_sum`.
- `PositiveLinearMap.evalOn`, `PositiveLinearMap.abs_evalOn_le_of_le`,
  `PositiveLinearMap.polyCentralMomentFun`, `PositiveLinearMap.polyCentralMomentFun_eq_sum`,
  `PositiveLinearMap.evalOn_centerShift_pow_mul_eq_sum`.
- `PositiveLinearMap.closure_Ioo_zero_one`, `PositiveLinearMap.stancuNode`,
  `PositiveLinearMap.stancuExpTypeOp`, `PositiveLinearMap.bernsteinExpTypeOp`,
  `PositiveLinearMap.stancuExpTypeOp_polyCentralMomentFun_one`,
  `PositiveLinearMap.bernsteinExpTypeOp_polyCentralMomentFun_one`,
  `PositiveLinearMap.hasDerivAt_stancuExpTypeOp_evalOn`,
  `PositiveLinearMap.hasDerivAt_bernsteinExpTypeOp_evalOn`.

## References

* Ulrich Abel, *Simultaneous approximation by operators of exponential type*, arXiv:2309.09099
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology Filter Polynomial

private lemma abs_pow_le_one_add_abs_pow {r s : ℕ} (hrs : r ≤ s) (t : ℝ) :
    |t| ^ r ≤ 1 + |t| ^ s := by
  by_cases ht : |t| ≤ 1
  · linarith [pow_le_one₀ (abs_nonneg t) ht (n := r), pow_nonneg (abs_nonneg t) s]
  · push Not at ht
    linarith [pow_le_pow_right₀ ht.le hrs]

private lemma one_add_abs_pow_le_two_mul {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (t : ℝ) :
    1 + |t| ^ s₁ ≤ 2 * (1 + |t| ^ s₂) := by
  linarith [abs_pow_le_one_add_abs_pow hs t, pow_nonneg (abs_nonneg t) s₂]

private lemma mul_one_add_abs_pow_le_three_mul (s₁ s₂ : ℕ) (t : ℝ) :
    (1 + |t| ^ s₁) * (1 + |t| ^ s₂) ≤ 3 * (1 + |t| ^ (s₁ + s₂)) := by
  have h1 := abs_pow_le_one_add_abs_pow (Nat.le_add_right s₁ s₂) t
  have h2 := abs_pow_le_one_add_abs_pow (Nat.le_add_left s₂ s₁) t
  have hmul : |t| ^ s₁ * |t| ^ s₂ = |t| ^ (s₁ + s₂) := (pow_add |t| s₁ s₂).symm
  linarith

namespace Real

/-- `Real.IsPolyGrowthOn I s f` states that `f : ℝ → ℝ` belongs to the polynomial-growth class
of order `s` on `I`: bounded on `I` when `I` is bounded, and bounded on bounded subsets of `I`
with `f(t) = O(|t|^s)` along `Filter.cocompact ℝ ⊓ 𝓟 I` when `I` is unbounded. -/
def IsPolyGrowthOn (I : Set ℝ) (s : ℕ) (f : ℝ → ℝ) : Prop :=
  @ite Prop (Bornology.IsBounded I) (Classical.propDecidable _) (Bornology.IsBounded (f '' I))
    ((∀ R > 0, Bornology.IsBounded (f '' (I ∩ Set.Icc (-R) R))) ∧
      f =O[Filter.cocompact ℝ ⊓ 𝓟 I] fun t ↦ |t| ^ s)

/-- Definitional equation for `Real.IsPolyGrowthOn`. -/
lemma isPolyGrowthOn_def (I : Set ℝ) (s : ℕ) (f : ℝ → ℝ) :
    IsPolyGrowthOn I s f =
      @ite Prop (Bornology.IsBounded I) (Classical.propDecidable _) (Bornology.IsBounded (f '' I))
        ((∀ R > 0, Bornology.IsBounded (f '' (I ∩ Set.Icc (-R) R))) ∧
          f =O[Filter.cocompact ℝ ⊓ 𝓟 I] fun t ↦ |t| ^ s) := rfl

@[simp, grind =]
theorem isPolyGrowthOn_of_isBounded {I : Set ℝ} (hI : Bornology.IsBounded I) {s : ℕ}
    {f : ℝ → ℝ} : IsPolyGrowthOn I s f ↔ Bornology.IsBounded (f '' I) := by
  simp [isPolyGrowthOn_def, hI]

@[simp, grind =]
theorem isPolyGrowthOn_of_not_isBounded {I : Set ℝ} (hI : ¬ Bornology.IsBounded I) {s : ℕ}
    {f : ℝ → ℝ} :
    IsPolyGrowthOn I s f ↔
      (∀ R > 0, Bornology.IsBounded (f '' (I ∩ Set.Icc (-R) R))) ∧
        f =O[Filter.cocompact ℝ ⊓ 𝓟 I] fun t ↦ |t| ^ s := by
  simp [isPolyGrowthOn_def, hI]

/-- Uniform majorant characterization of `Real.IsPolyGrowthOn`: for every subset `I : Set ℝ`
(bounded or unbounded) and every degree `s : ℕ`, `IsPolyGrowthOn I s f` holds if and only if
`|f t| ≤ M * (1 + |t| ^ s)` on `I` for some `M ≥ 0`. -/
theorem isPolyGrowthOn_iff_exists_bound {I : Set ℝ} {s : ℕ} {f : ℝ → ℝ} :
    IsPolyGrowthOn I s f ↔ ∃ M ≥ 0, ∀ t ∈ I, |f t| ≤ M * (1 + |t| ^ s) := by
  by_cases hI : Bornology.IsBounded I
  · rw [isPolyGrowthOn_of_isBounded hI]
    constructor
    · intro hf
      obtain ⟨C, hC⟩ := hf.subset_closedBall 0
      refine ⟨max 0 C, le_max_left 0 C, fun t ht ↦ ?_⟩
      have hft : |f t| ≤ max 0 C := by
        have h := Metric.mem_closedBall.mp (hC (mem_image_of_mem f ht))
        rw [dist_zero_right, Real.norm_eq_abs] at h
        exact h.trans (le_max_right 0 C)
      have h1 : 1 ≤ 1 + |t| ^ s := le_add_of_nonneg_right (pow_nonneg (abs_nonneg t) s)
      exact hft.trans ((mul_one (max 0 C)).symm.trans_le
        (mul_le_mul_of_nonneg_left h1 (le_max_left 0 C)))
    · rintro ⟨M, hM0, hM⟩
      obtain ⟨R, hR⟩ := hI.subset_closedBall 0
      refine Metric.isBounded_closedBall (x := 0) (r := M * (1 + max 0 R ^ s)) |>.subset ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have htR : |t| ≤ max 0 R := by
        have h := Metric.mem_closedBall.mp (hR ht)
        rw [dist_zero_right, Real.norm_eq_abs] at h
        exact h.trans (le_max_right 0 R)
      exact (hM t ht).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (pow_le_pow_left₀ (abs_nonneg t) htR s)) hM0)
  · rw [isPolyGrowthOn_of_not_isBounded hI]
    constructor
    · rintro ⟨hloc, hbigO⟩
      obtain ⟨C, hCpos, hCev⟩ := hbigO.exists_pos
      rw [Asymptotics.isBigOWith_iff, eventually_inf_principal] at hCev
      obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp hCev
      obtain ⟨R₀, hR₀⟩ := hKcomp.isBounded.subset_closedBall 0
      let R : ℝ := max 1 R₀
      obtain ⟨B, hB⟩ := (hloc R (lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀))).subset_closedBall 0
      let M : ℝ := max C (max 0 B)
      have hM0 : 0 ≤ M := le_trans hCpos.le (le_max_left _ _)
      refine ⟨M, hM0, fun t ht ↦ ?_⟩
      have hpow0 : 0 ≤ |t| ^ s := pow_nonneg (abs_nonneg t) s
      by_cases htR : |t| ≤ R
      · have hft : |f t| ≤ max 0 B := by
          have h := Metric.mem_closedBall.mp
            (hB (mem_image_of_mem f ⟨ht, abs_le.mp htR⟩))
          rw [dist_zero_right, Real.norm_eq_abs] at h
          exact h.trans (le_max_right 0 B)
        exact (hft.trans (le_max_right _ _)).trans ((mul_one M).symm.trans_le
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpow0) hM0))
      · push Not at htR
        have htnotK : t ∈ Kᶜ := fun htK ↦ by
          have h := Metric.mem_closedBall.mp (hR₀ htK)
          rw [dist_zero_right, Real.norm_eq_abs] at h
          linarith [le_max_right 1 R₀]
        have hft : |f t| ≤ C * |t| ^ s := by
          simpa [Real.norm_eq_abs, abs_of_nonneg hpow0] using hKsub htnotK ht
        exact (hft.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM0)
    · rintro ⟨M, hM0, hM⟩
      refine ⟨fun R _ ↦ ?_, ?_⟩
      · refine Metric.isBounded_closedBall (x := 0) (r := M * (1 + R ^ s)) |>.subset ?_
        rintro _ ⟨t, ⟨htI, htIcc⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact (hM t htI).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr htIcc) s)) hM0)
      · refine Asymptotics.IsBigO.of_bound (2 * M) ?_
        rw [eventually_inf_principal]
        refine Filter.mem_of_superset (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact
          fun t htnot htI ↦ ?_
        have ht1 : 1 ≤ |t| := by
          by_contra hlt; push Not at hlt; exact htnot (abs_le.mp hlt.le)
        have h1pow : 1 ≤ |t| ^ s := one_le_pow₀ ht1
        have hpow0 : 0 ≤ |t| ^ s := pow_nonneg (abs_nonneg t) s
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0]
        linarith [hM t htI, mul_le_mul_of_nonneg_left h1pow hM0]

/-- Monotonicity of `Real.IsPolyGrowthOn` in the degree `s`. -/
theorem IsPolyGrowthOn.mono_deg {I : Set ℝ} {s₁ s₂ : ℕ} {f : ℝ → ℝ}
    (hf : IsPolyGrowthOn I s₁ f) (hs : s₁ ≤ s₂) : IsPolyGrowthOn I s₂ f := by
  obtain ⟨M, hM0, hM⟩ := isPolyGrowthOn_iff_exists_bound.mp hf
  refine isPolyGrowthOn_iff_exists_bound.mpr ⟨2 * M, by positivity, fun t ht ↦ ?_⟩
  calc
    |f t| ≤ M * (1 + |t| ^ s₁) := hM t ht
    _ ≤ M * (2 * (1 + |t| ^ s₂)) :=
      mul_le_mul_of_nonneg_left (one_add_abs_pow_le_two_mul hs t) hM0
    _ = (2 * M) * (1 + |t| ^ s₂) := by ring

/-- Antitonicity of `Real.IsPolyGrowthOn` with respect to set inclusion. -/
theorem IsPolyGrowthOn.mono_set {I J : Set ℝ} {s : ℕ} {f : ℝ → ℝ}
    (hf : IsPolyGrowthOn J s f) (hIJ : I ⊆ J) : IsPolyGrowthOn I s f := by
  obtain ⟨M, hM0, hM⟩ := isPolyGrowthOn_iff_exists_bound.mp hf
  exact isPolyGrowthOn_iff_exists_bound.mpr ⟨M, hM0, fun t ht ↦ hM t (hIJ ht)⟩

/-- Every constant function has polynomial growth of arbitrary degree `s` on `I`. -/
theorem isPolyGrowthOn_const (I : Set ℝ) (s : ℕ) (c : ℝ) :
    IsPolyGrowthOn I s (fun _ ↦ c) :=
  isPolyGrowthOn_iff_exists_bound.mpr ⟨|c|, abs_nonneg c, fun t _ ↦ by
    have h0 : 0 ≤ |c| * |t| ^ s := mul_nonneg (abs_nonneg c) (pow_nonneg (abs_nonneg t) s)
    linarith⟩

/-- The identity map `id : ℝ → ℝ` has polynomial growth of order `1` on `I`. -/
theorem isPolyGrowthOn_id (I : Set ℝ) : IsPolyGrowthOn I 1 id :=
  isPolyGrowthOn_iff_exists_bound.mpr ⟨1, zero_le_one, fun t _ ↦ by simp⟩

/-- The `r`-th power map `t ↦ t ^ r` has polynomial growth of order `r` on `I`. -/
theorem isPolyGrowthOn_pow (I : Set ℝ) (r : ℕ) :
    IsPolyGrowthOn I r (fun t ↦ t ^ r) :=
  isPolyGrowthOn_iff_exists_bound.mpr ⟨1, zero_le_one, fun t _ ↦ by simp [abs_pow]⟩

/-- Closure of `Real.IsPolyGrowthOn I s` under addition. -/
theorem IsPolyGrowthOn.add {I : Set ℝ} {s : ℕ} {f g : ℝ → ℝ}
    (hf : IsPolyGrowthOn I s f) (hg : IsPolyGrowthOn I s g) :
    IsPolyGrowthOn I s (f + g) := by
  obtain ⟨Mf, hMf0, hMf⟩ := isPolyGrowthOn_iff_exists_bound.mp hf
  obtain ⟨Mg, hMg0, hMg⟩ := isPolyGrowthOn_iff_exists_bound.mp hg
  refine isPolyGrowthOn_iff_exists_bound.mpr ⟨Mf + Mg, add_nonneg hMf0 hMg0, fun t ht ↦ ?_⟩
  calc
    |f t + g t| ≤ |f t| + |g t| := abs_add_le _ _
    _ ≤ Mf * (1 + |t| ^ s) + Mg * (1 + |t| ^ s) := add_le_add (hMf t ht) (hMg t ht)
    _ = (Mf + Mg) * (1 + |t| ^ s) := by ring

/-- Closure of `Real.IsPolyGrowthOn I s` under negation. -/
theorem IsPolyGrowthOn.neg {I : Set ℝ} {s : ℕ} {f : ℝ → ℝ}
    (hf : IsPolyGrowthOn I s f) : IsPolyGrowthOn I s (-f) := by
  obtain ⟨M, hM0, hM⟩ := isPolyGrowthOn_iff_exists_bound.mp hf
  exact isPolyGrowthOn_iff_exists_bound.mpr ⟨M, hM0, fun t ht ↦ by simpa using hM t ht⟩

/-- Closure of `Real.IsPolyGrowthOn I s` under subtraction. -/
theorem IsPolyGrowthOn.sub {I : Set ℝ} {s : ℕ} {f g : ℝ → ℝ}
    (hf : IsPolyGrowthOn I s f) (hg : IsPolyGrowthOn I s g) :
    IsPolyGrowthOn I s (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Closure of `Real.IsPolyGrowthOn I s` under scalar multiplication. -/
theorem IsPolyGrowthOn.const_mul {I : Set ℝ} {s : ℕ} {f : ℝ → ℝ}
    (hf : IsPolyGrowthOn I s f) (c : ℝ) :
    IsPolyGrowthOn I s (fun t ↦ c * f t) := by
  obtain ⟨M, hM0, hM⟩ := isPolyGrowthOn_iff_exists_bound.mp hf
  refine isPolyGrowthOn_iff_exists_bound.mpr ⟨|c| * M, mul_nonneg (abs_nonneg c) hM0, fun t ht ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM t ht) (abs_nonneg c)

/-- Product rule for `Real.IsPolyGrowthOn`: multiplying growth orders `s₁` and `s₂` yields growth
order `s₁ + s₂`. -/
theorem IsPolyGrowthOn.mul {I : Set ℝ} {s₁ s₂ : ℕ} {f g : ℝ → ℝ}
    (hf : IsPolyGrowthOn I s₁ f) (hg : IsPolyGrowthOn I s₂ g) :
    IsPolyGrowthOn I (s₁ + s₂) (f * g) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := isPolyGrowthOn_iff_exists_bound.mp hf
  obtain ⟨M₂, hM₂0, hM₂⟩ := isPolyGrowthOn_iff_exists_bound.mp hg
  refine isPolyGrowthOn_iff_exists_bound.mpr ⟨3 * M₁ * M₂, by positivity, fun t ht ↦ ?_⟩
  have h10 : 0 ≤ 1 + |t| ^ s₁ := by positivity
  calc
    |f t * g t| = |f t| * |g t| := abs_mul _ _
    _ ≤ (M₁ * (1 + |t| ^ s₁)) * (M₂ * (1 + |t| ^ s₂)) :=
      mul_le_mul (hM₁ t ht) (hM₂ t ht) (abs_nonneg _) (mul_nonneg hM₁0 h10)
    _ = M₁ * M₂ * ((1 + |t| ^ s₁) * (1 + |t| ^ s₂)) := by ring
    _ ≤ M₁ * M₂ * (3 * (1 + |t| ^ (s₁ + s₂))) :=
      mul_le_mul_of_nonneg_left (mul_one_add_abs_pow_le_three_mul s₁ s₂ t) (mul_nonneg hM₁0 hM₂0)
    _ = (3 * M₁ * M₂) * (1 + |t| ^ (s₁ + s₂)) := by ring

/-- Closure of `Real.IsPolyGrowthOn I s` under pointwise absolute value. -/
theorem IsPolyGrowthOn.abs {I : Set ℝ} {s : ℕ} {f : ℝ → ℝ}
    (hf : IsPolyGrowthOn I s f) : IsPolyGrowthOn I s (fun t ↦ |f t|) := by
  obtain ⟨M, hM0, hM⟩ := isPolyGrowthOn_iff_exists_bound.mp hf
  exact isPolyGrowthOn_iff_exists_bound.mpr ⟨M, hM0, fun t ht ↦ by simpa using hM t ht⟩

private lemma isPolyGrowthOn_finset_sum {ι : Type*} (I : Set ℝ) (s : ℕ) (S : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ S, IsPolyGrowthOn I s (g i)) :
    IsPolyGrowthOn I s (fun t ↦ ∑ i ∈ S, g i t) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using isPolyGrowthOn_const I s 0
  | @insert a S ha ih =>
    have hadd := (hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha, Pi.add_def] using hadd

/-- Every polynomial `p : ℝ[X]` has polynomial growth of order `p.natDegree` on `I`. -/
theorem isPolyGrowthOn_eval_polynomial (I : Set ℝ) (p : ℝ[X]) :
    IsPolyGrowthOn I p.natDegree (fun t ↦ p.eval t) := by
  have heq : (fun t ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i := by
    ext t; exact Polynomial.eval_eq_sum_range t
  rw [heq]
  refine isPolyGrowthOn_finset_sum I p.natDegree (Finset.range (p.natDegree + 1)) _ fun i hi ↦ ?_
  exact ((isPolyGrowthOn_pow I i).const_mul (p.coeff i)).mono_deg
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
end Real

namespace ContinuousMap

/-- Subalgebra of `C(I, ℝ)` consisting of continuous functions on `I` of polynomial growth. -/
noncomputable def polyGrowthSubalgebra (I : Set ℝ) : Subalgebra ℝ C(I, ℝ) where
  carrier := {f : C(I, ℝ) | ∃ (s : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ t : I, |f t| ≤ M * (1 + |(t : ℝ)| ^ s)}
  mul_mem' {f g} hf hg := by
    obtain ⟨s₁, M₁, hM₁0, hM₁⟩ := hf
    obtain ⟨s₂, M₂, hM₂0, hM₂⟩ := hg
    refine ⟨s₁ + s₂, 3 * M₁ * M₂, by positivity, fun t ↦ ?_⟩
    calc
      |(f * g) t| = |f t| * |g t| := abs_mul _ _
      _ ≤ (M₁ * (1 + |(t : ℝ)| ^ s₁)) * (M₂ * (1 + |(t : ℝ)| ^ s₂)) :=
        mul_le_mul (hM₁ t) (hM₂ t) (abs_nonneg _) (by positivity)
      _ = M₁ * M₂ * ((1 + |(t : ℝ)| ^ s₁) * (1 + |(t : ℝ)| ^ s₂)) := by ring
      _ ≤ M₁ * M₂ * (3 * (1 + |(t : ℝ)| ^ (s₁ + s₂))) :=
        mul_le_mul_of_nonneg_left (mul_one_add_abs_pow_le_three_mul s₁ s₂ (t : ℝ))
          (mul_nonneg hM₁0 hM₂0)
      _ = (3 * M₁ * M₂) * (1 + |(t : ℝ)| ^ (s₁ + s₂)) := by ring
  one_mem' := ⟨0, 1, zero_le_one, fun _ ↦ by simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨s₁, M₁, hM₁0, hM₁⟩ := hf
    obtain ⟨s₂, M₂, hM₂0, hM₂⟩ := hg
    refine ⟨max s₁ s₂, 2 * (M₁ + M₂), by positivity, fun t ↦ ?_⟩
    calc
      |(f + g) t| ≤ |f t| + |g t| := abs_add_le _ _
      _ ≤ M₁ * (1 + |(t : ℝ)| ^ s₁) + M₂ * (1 + |(t : ℝ)| ^ s₂) := add_le_add (hM₁ t) (hM₂ t)
      _ ≤ M₁ * (2 * (1 + |(t : ℝ)| ^ max s₁ s₂)) + M₂ * (2 * (1 + |(t : ℝ)| ^ max s₁ s₂)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (one_add_abs_pow_le_two_mul (le_max_left s₁ s₂) _) hM₁0)
          (mul_le_mul_of_nonneg_left (one_add_abs_pow_le_two_mul (le_max_right s₁ s₂) _) hM₂0)
      _ = 2 * (M₁ + M₂) * (1 + |(t : ℝ)| ^ max s₁ s₂) := by ring
  zero_mem' := ⟨0, 0, le_rfl, fun _ ↦ by simp⟩
  algebraMap_mem' c := ⟨0, |c|, abs_nonneg c, fun t ↦ by
    change |c| ≤ |c| * (1 + |(t : ℝ)| ^ 0); rw [pow_zero]; linarith [abs_nonneg c]⟩

/-- Definitional carrier equation for `ContinuousMap.polyGrowthSubalgebra`. -/
lemma polyGrowthSubalgebra_def (I : Set ℝ) :
    (polyGrowthSubalgebra I : Set C(I, ℝ)) =
      {f : C(I, ℝ) | ∃ (s : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ t : I, |f t| ≤ M * (1 + |(t : ℝ)| ^ s)} := rfl

@[simp, grind =]
theorem mem_polyGrowthSubalgebra_iff {I : Set ℝ} {f : C(I, ℝ)} :
    f ∈ polyGrowthSubalgebra I ↔
      ∃ (s : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ t : I, |f t| ≤ M * (1 + |(t : ℝ)| ^ s) := Iff.rfl

/-- Bundle a function `f : ℝ → ℝ` continuous on `I` and satisfying `Real.IsPolyGrowthOn I s f`
into `ContinuousMap.polyGrowthSubalgebra I`. -/
noncomputable def ofPolyGrowthOn {I : Set ℝ} {s : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hf_growth : Real.IsPolyGrowthOn I s f) :
    polyGrowthSubalgebra I :=
  ⟨⟨I.domRestrict f, hf_cont.domRestrict⟩, by
    obtain ⟨M, hM0, hM⟩ := Real.isPolyGrowthOn_iff_exists_bound.mp hf_growth
    exact ⟨s, M, hM0, fun t ↦ hM t.val t.property⟩⟩

/-- Definitional underlying continuous map of `ContinuousMap.ofPolyGrowthOn`. -/
lemma ofPolyGrowthOn_def {I : Set ℝ} {s : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hf_growth : Real.IsPolyGrowthOn I s f) :
    (ofPolyGrowthOn hf_cont hf_growth : C(I, ℝ)) = ⟨I.domRestrict f, hf_cont.domRestrict⟩ := rfl

@[simp, grind =]
theorem coe_ofPolyGrowthOn_apply {I : Set ℝ} {s : ℕ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hf_growth : Real.IsPolyGrowthOn I s f) (t : I) :
    (ofPolyGrowthOn hf_cont hf_growth : C(I, ℝ)) t = f t := rfl

/-- On a compact subset `I : Set ℝ`, every continuous function is bounded, so
`ContinuousMap.polyGrowthSubalgebra I` coincides with the whole algebra `⊤`. -/
theorem polyGrowthSubalgebra_eq_top_of_isCompact {I : Set ℝ} (hI : IsCompact I) :
    polyGrowthSubalgebra I = ⊤ := by
  rw [eq_top_iff]; intro f _
  have : CompactSpace I := isCompact_iff_compactSpace.mp hI
  obtain ⟨M, hM⟩ := (isCompact_range f.continuous).isBounded.subset_closedBall 0
  refine ⟨0, max 0 M, le_max_left 0 M, fun t ↦ ?_⟩
  have hft : |f t| ≤ max 0 M := by
    have h := Metric.mem_closedBall.mp (hM ⟨t, rfl⟩)
    rw [dist_zero_right, Real.norm_eq_abs] at h; exact h.trans (le_max_right 0 M)
  linarith [le_max_left 0 M]

/-- The `r`-th monomial `t ↦ (t : ℝ) ^ r` in `ContinuousMap.polyGrowthSubalgebra I`. -/
noncomputable def polyGrowthMonomial (I : Set ℝ) (r : ℕ) : polyGrowthSubalgebra I :=
  ofPolyGrowthOn (continuous_pow r).continuousOn (Real.isPolyGrowthOn_pow I r)

/-- Definitional equation for `ContinuousMap.polyGrowthMonomial`. -/
lemma polyGrowthMonomial_def (I : Set ℝ) (r : ℕ) :
    polyGrowthMonomial I r =
      ofPolyGrowthOn (continuous_pow r).continuousOn (Real.isPolyGrowthOn_pow I r) := rfl

@[simp, grind =]
theorem coe_polyGrowthMonomial_apply {I : Set ℝ} (r : ℕ) (t : I) :
    (polyGrowthMonomial I r : C(I, ℝ)) t = (t : ℝ) ^ r := rfl

@[simp, grind =]
theorem polyGrowthMonomial_zero {I : Set ℝ} : polyGrowthMonomial I 0 = 1 := by
  apply Subtype.ext; ext t; simp

/-- Powers of the linear monomial `polyGrowthMonomial I 1` reproduce `polyGrowthMonomial I r`. -/
theorem polyGrowthMonomial_one_pow {I : Set ℝ} (r : ℕ) :
    polyGrowthMonomial I 1 ^ r = polyGrowthMonomial I r := by
  apply Subtype.ext; ext t; simp

/-- Multiplication law for `ContinuousMap.polyGrowthMonomial`. -/
theorem polyGrowthMonomial_mul {I : Set ℝ} (p q : ℕ) :
    polyGrowthMonomial I p * polyGrowthMonomial I q = polyGrowthMonomial I (p + q) := by
  apply Subtype.ext; ext t; simp [pow_add]

/-- The centered linear shift `ψ_x(t) = t - x` in `ContinuousMap.polyGrowthSubalgebra I`. -/
noncomputable def polyGrowthCenterShift (I : Set ℝ) (x : ℝ) : polyGrowthSubalgebra I :=
  ofPolyGrowthOn (continuous_id.sub continuous_const).continuousOn
    ((Real.isPolyGrowthOn_id I).sub (Real.isPolyGrowthOn_const I 1 x))

/-- Definitional equation for `ContinuousMap.polyGrowthCenterShift`. -/
lemma polyGrowthCenterShift_def (I : Set ℝ) (x : ℝ) :
    polyGrowthCenterShift I x =
      ofPolyGrowthOn (continuous_id.sub continuous_const).continuousOn
        ((Real.isPolyGrowthOn_id I).sub (Real.isPolyGrowthOn_const I 1 x)) := rfl

@[simp, grind =]
theorem coe_polyGrowthCenterShift_apply {I : Set ℝ} (x : ℝ) (t : I) :
    (polyGrowthCenterShift I x : C(I, ℝ)) t = (t : ℝ) - x := rfl

/-- Decomposition `ψ_x = e_1 - x • 1` in `ContinuousMap.polyGrowthSubalgebra I`. -/
theorem polyGrowthCenterShift_eq_sub {I : Set ℝ} (x : ℝ) :
    polyGrowthCenterShift I x =
      polyGrowthMonomial I 1 - algebraMap ℝ (polyGrowthSubalgebra I) x := by
  apply Subtype.ext; ext t; simp

private lemma coe_finset_sum_apply {I : Set ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → polyGrowthSubalgebra I) (t : I) :
    ((∑ i ∈ s, g i : polyGrowthSubalgebra I) : C(I, ℝ)) t = ∑ i ∈ s, (g i : C(I, ℝ)) t := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, add_apply, ih]

/-- Binomial expansion of `polyGrowthCenterShift I x ^ s` in the monomial basis of
`ContinuousMap.polyGrowthSubalgebra I`. -/
theorem polyGrowthCenterShift_pow_eq_sum (I : Set ℝ) (x : ℝ) (s : ℕ) :
    polyGrowthCenterShift I x ^ s =
      ∑ k ∈ Finset.range (s + 1),
        ((s.choose k : ℝ) * (-x) ^ (s - k)) • polyGrowthMonomial I k := by
  apply Subtype.ext; ext t
  rw [Subalgebra.coe_pow, pow_apply, coe_polyGrowthCenterShift_apply, coe_finset_sum_apply,
    sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [SetLike.val_smul, smul_apply, coe_polyGrowthMonomial_apply, smul_eq_mul]
  ring

/-- Binomial expansion of `polyGrowthCenterShift I x ^ m * f` in
`ContinuousMap.polyGrowthSubalgebra I`. -/
theorem polyGrowthCenterShift_pow_mul_eq_sum (I : Set ℝ) (x : ℝ) (m : ℕ)
    (f : polyGrowthSubalgebra I) :
    polyGrowthCenterShift I x ^ m * f =
      ∑ k ∈ Finset.range (m + 1),
        ((m.choose k : ℝ) * (-x) ^ (m - k)) • (polyGrowthMonomial I k * f) := by
  rw [polyGrowthCenterShift_pow_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ smul_mul_assoc _ _ _

/-- Linear shift product identity `ψ_x * f = e_1 * f - x • f` in
`ContinuousMap.polyGrowthSubalgebra I`. -/
theorem polyGrowthCenterShift_mul_eq_sub (I : Set ℝ) (x : ℝ) (f : polyGrowthSubalgebra I) :
    polyGrowthCenterShift I x * f = polyGrowthMonomial I 1 * f - x • f := by
  rw [polyGrowthCenterShift_eq_sub, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
end ContinuousMap

namespace PositiveLinearMap

section EvalAndMoments
variable {I : Set ℝ} (L : ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ))

/-- Zero-extended real evaluation `(L.evalOn f) x` on `ℝ` for a positive linear operator
`L : ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)`. -/
noncomputable def evalOn (f : ContinuousMap.polyGrowthSubalgebra (closure I)) (x : ℝ) : ℝ :=
  @dite ℝ (x ∈ I) (Classical.propDecidable _) (fun hx ↦ L f ⟨x, hx⟩) (fun _ ↦ 0)

/-- Definitional equation for `PositiveLinearMap.evalOn`. -/
lemma evalOn_def (f : ContinuousMap.polyGrowthSubalgebra (closure I)) (x : ℝ) :
    L.evalOn f x =
      @dite ℝ (x ∈ I) (Classical.propDecidable _) (fun hx ↦ L f ⟨x, hx⟩) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem evalOn_of_mem (f : ContinuousMap.polyGrowthSubalgebra (closure I)) {x : ℝ} (hx : x ∈ I) :
    L.evalOn f x = L f ⟨x, hx⟩ := by simp [evalOn_def, hx]

/-- Outside `I`, `PositiveLinearMap.evalOn` vanishes identically. -/
theorem evalOn_of_notMem (f : ContinuousMap.polyGrowthSubalgebra (closure I)) {x : ℝ}
    (hx : x ∉ I) : L.evalOn f x = 0 := by simp [evalOn_def, hx]

@[simp, grind =]
theorem evalOn_zero (x : ℝ) : L.evalOn 0 x = 0 := by
  by_cases hx : x ∈ I <;> simp [evalOn_def, hx]

/-- Additivity of `PositiveLinearMap.evalOn`. -/
theorem evalOn_add (f g : ContinuousMap.polyGrowthSubalgebra (closure I)) (x : ℝ) :
    L.evalOn (f + g) x = L.evalOn f x + L.evalOn g x := by
  by_cases hx : x ∈ I <;> simp [evalOn_def, hx]

/-- Subtraction law for `PositiveLinearMap.evalOn`. -/
theorem evalOn_sub (f g : ContinuousMap.polyGrowthSubalgebra (closure I)) (x : ℝ) :
    L.evalOn (f - g) x = L.evalOn f x - L.evalOn g x := by
  by_cases hx : x ∈ I <;> simp [evalOn_def, hx, map_sub]

/-- Negation law for `PositiveLinearMap.evalOn`. -/
theorem evalOn_neg (f : ContinuousMap.polyGrowthSubalgebra (closure I)) (x : ℝ) :
    L.evalOn (-f) x = -L.evalOn f x := by
  by_cases hx : x ∈ I <;> simp [evalOn_def, hx, map_neg]

/-- Scalar multiplication law for `PositiveLinearMap.evalOn`. -/
theorem evalOn_smul (c : ℝ) (f : ContinuousMap.polyGrowthSubalgebra (closure I)) (x : ℝ) :
    L.evalOn (c • f) x = c * L.evalOn f x := by
  by_cases hx : x ∈ I <;> simp [evalOn_def, hx]

/-- Finite sum linearity of `PositiveLinearMap.evalOn`. -/
theorem evalOn_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ContinuousMap.polyGrowthSubalgebra (closure I)) (x : ℝ) :
    L.evalOn (∑ i ∈ s, f i) x = ∑ i ∈ s, L.evalOn (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, L.evalOn_add, ih]

/-- Constant-preservation for `PositiveLinearMap.evalOn` on `I` when `L 1 = 1`. -/
theorem evalOn_algebraMap_of_map_one {c x : ℝ} (h1 : L 1 = 1) (hx : x ∈ I) :
    L.evalOn (algebraMap ℝ (ContinuousMap.polyGrowthSubalgebra (closure I)) c) x = c := by
  rw [Algebra.algebraMap_eq_smul_one, L.evalOn_smul, L.evalOn_of_mem 1 hx, h1]; simp

/-- Positivity of `PositiveLinearMap.evalOn` for functions nonnegative on `closure I`. -/
theorem evalOn_nonneg {f : ContinuousMap.polyGrowthSubalgebra (closure I)}
    (hf : ∀ t : closure I, 0 ≤ (f : C(closure I, ℝ)) t) (x : ℝ) : 0 ≤ L.evalOn f x := by
  by_cases hx : x ∈ I
  · rw [L.evalOn_of_mem f hx]
    exact L.map_nonneg (ContinuousMap.le_def.mpr hf) ⟨x, hx⟩
  · rw [L.evalOn_of_notMem f hx]

/-- Monotonicity of `PositiveLinearMap.evalOn` with respect to pointwise order on `closure I`. -/
theorem evalOn_mono {f g : ContinuousMap.polyGrowthSubalgebra (closure I)}
    (hfg : ∀ t : closure I, (f : C(closure I, ℝ)) t ≤ (g : C(closure I, ℝ)) t) (x : ℝ) :
    L.evalOn f x ≤ L.evalOn g x := by
  rw [← sub_nonneg, ← L.evalOn_sub]
  exact L.evalOn_nonneg (fun t ↦ sub_nonneg.mpr (hfg t)) x

/-- Two-sided majorant bound `|L.evalOn g x| ≤ L.evalOn w x` when `|g| ≤ w` pointwise on
`closure I`. -/
theorem abs_evalOn_le_of_le {g w : ContinuousMap.polyGrowthSubalgebra (closure I)}
    (hgw : ∀ t : closure I, |(g : C(closure I, ℝ)) t| ≤ (w : C(closure I, ℝ)) t) (x : ℝ) :
    |L.evalOn g x| ≤ L.evalOn w x := by
  refine abs_le.mpr ⟨?_, L.evalOn_mono (fun t ↦ (abs_le.mp (hgw t)).2) x⟩
  rw [neg_le, ← L.evalOn_neg]
  exact L.evalOn_mono (fun t ↦ neg_le.mp (abs_le.mp (hgw t)).1) x

/-- The `s`-th central moment function `μ_{L, s}(x) = L((t - x)^s)(x)` on `ℝ` (extended by `0`
outside `I`). -/
noncomputable def polyCentralMomentFun (s : ℕ) (x : ℝ) : ℝ :=
  L.evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ s) x

/-- Definitional equation for `PositiveLinearMap.polyCentralMomentFun`. -/
lemma polyCentralMomentFun_def (s : ℕ) (x : ℝ) :
    L.polyCentralMomentFun s x =
      L.evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ s) x := rfl

@[simp, grind =]
theorem polyCentralMomentFun_zero {x : ℝ} (hx : x ∈ I) (h1 : L 1 = 1) :
    L.polyCentralMomentFun 0 x = 1 := by
  rw [polyCentralMomentFun_def, pow_zero, L.evalOn_of_mem 1 hx, h1]; rfl

/-- Formula for the first central moment `L.polyCentralMomentFun 1 x = (L e_1)(x) - x` when
`L 1 = 1` and `x ∈ I`. -/
theorem polyCentralMomentFun_one_eq (h1 : L 1 = 1) {x : ℝ} (hx : x ∈ I) :
    L.polyCentralMomentFun 1 x =
      L.evalOn (ContinuousMap.polyGrowthMonomial (closure I) 1) x - x := by
  rw [polyCentralMomentFun_def, pow_one, ContinuousMap.polyGrowthCenterShift_eq_sub,
    L.evalOn_sub, L.evalOn_algebraMap_of_map_one h1 hx]

/-- Every even central moment of a positive linear operator is nonnegative on `ℝ`. -/
theorem polyCentralMomentFun_even_nonneg {s : ℕ} (hs : Even s) (x : ℝ) :
    0 ≤ L.polyCentralMomentFun s x :=
  L.evalOn_nonneg (fun t ↦ by
    simp only [Subalgebra.coe_pow, FunLike.coe_pow, Pi.pow_apply]
    exact hs.pow_nonneg _) x

/-- Binomial expansion of `L.polyCentralMomentFun s x` in terms of raw monomial evaluations. -/
theorem polyCentralMomentFun_eq_sum (s : ℕ) (x : ℝ) :
    L.polyCentralMomentFun s x =
      ∑ k ∈ Finset.range (s + 1),
        (s.choose k : ℝ) * (-x) ^ (s - k) *
          L.evalOn (ContinuousMap.polyGrowthMonomial (closure I) k) x := by
  rw [polyCentralMomentFun_def, ContinuousMap.polyGrowthCenterShift_pow_eq_sum,
    L.evalOn_finset_sum]
  exact Finset.sum_congr rfl fun k _ ↦ L.evalOn_smul _ _ x

/-- Binomial expansion of `L.evalOn (ψ_x ^ m * f) x` in terms of monomial-weighted evaluations. -/
theorem evalOn_centerShift_pow_mul_eq_sum
    (f : ContinuousMap.polyGrowthSubalgebra (closure I)) (m : ℕ) (x : ℝ) :
    L.evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ m * f) x =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (-x) ^ (m - k) *
          L.evalOn (ContinuousMap.polyGrowthMonomial (closure I) k * f) x := by
  rw [ContinuousMap.polyGrowthCenterShift_pow_mul_eq_sum, L.evalOn_finset_sum]
  exact Finset.sum_congr rfl fun k _ ↦ L.evalOn_smul _ _ x
end EvalAndMoments

section BernsteinStancu

/-- The closure of the open unit interval `Set.Ioo (0 : ℝ) 1` is `Set.Icc 0 1`. -/
theorem closure_Ioo_zero_one : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 :=
  closure_Ioo zero_ne_one

/-- The `(n, k)`-th Stancu sample node `(k + a) / (n + b)` in `closure (Set.Ioo (0 : ℝ) 1)` for
`0 ≤ a ≤ b` and `k ≤ n` (taking the value `0` in the degenerate case `(n : ℝ) + b = 0`). -/
noncomputable def stancuNode (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n k : ℕ) (hk : k ≤ n) :
    closure (Set.Ioo (0 : ℝ) 1) :=
  ⟨if 0 < (n : ℝ) + b then ((k : ℝ) + a) / ((n : ℝ) + b) else 0, by
    rw [closure_Ioo_zero_one]
    split_ifs with hpos
    · refine ⟨div_nonneg (by positivity) hpos.le, (div_le_one hpos).mpr ?_⟩
      have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
      linarith
    · exact ⟨le_rfl, zero_le_one⟩⟩

/-- Definitional equation for `PositiveLinearMap.stancuNode`. -/
lemma stancuNode_def (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n k : ℕ) (hk : k ≤ n) :
    (stancuNode a b ha hab n k hk : ℝ) =
      if 0 < (n : ℝ) + b then ((k : ℝ) + a) / ((n : ℝ) + b) else 0 := rfl

@[simp, grind =]
theorem coe_stancuNode {a b : ℝ} {ha : 0 ≤ a} {hab : a ≤ b} {n k : ℕ} (hn : 1 ≤ n)
    {hk : k ≤ n} :
    (stancuNode a b ha hab n k hk : ℝ) = ((k : ℝ) + a) / ((n : ℝ) + b) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpos : 0 < (n : ℝ) + b := by linarith
  simp [stancuNode_def, hpos]

private lemma bernsteinPolynomial_eval_nonneg (n k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval x := by
  rw [bernsteinPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  positivity

private lemma eval_finset_sum_eq {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (x : ℝ) :
    (∑ k ∈ s, P k).eval x = ∑ k ∈ s, (P k).eval x := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom x) P s

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, Pi.add_def] using Continuous.add
      (hg a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- The `n`-th Bernstein–Stancu positive linear operator `P_n^{(a, b)}` mapping
`ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1))` to `C(Set.Ioo (0 : ℝ) 1, ℝ)`. -/
noncomputable def stancuExpTypeOp (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)) →ₚ[ℝ]
      C(Set.Ioo (0 : ℝ) 1, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦
        ⟨fun x ↦ ∑ k ∈ (Finset.range (n + 1)).attach,
          (bernsteinPolynomial ℝ n k.val).eval (x : ℝ) *
            (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
              (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)),
          by
            exact continuous_sum_aux _ _ fun k _ ↦
              ((bernsteinPolynomial ℝ n k.val).continuous.comp continuous_subtypeVal).mul
                continuous_const⟩
      map_add' := fun f g ↦ by ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by ext x; simp [Finset.mul_sum, mul_left_comm] }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      change 0 ≤ ∑ k ∈ (Finset.range (n + 1)).attach,
        (bernsteinPolynomial ℝ n k.val).eval (x : ℝ) *
          (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
            (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property))
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (bernsteinPolynomial_eval_nonneg n k.val x.property.1.le x.property.2.le) ?_
      have hf' : (0 : C(closure (Set.Ioo (0 : ℝ) 1), ℝ)) ≤ f := hf
      exact hf' _

/-- Definitional pointwise formula for `PositiveLinearMap.stancuExpTypeOp`. -/
lemma stancuExpTypeOp_def (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ)
    (f : ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)))
    (x : Set.Ioo (0 : ℝ) 1) :
    stancuExpTypeOp a b ha hab n f x =
      ∑ k ∈ (Finset.range (n + 1)).attach,
        (bernsteinPolynomial ℝ n k.val).eval (x : ℝ) *
          (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
            (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)) := rfl

@[simp, grind =]
theorem stancuExpTypeOp_apply (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ)
    (f : ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)))
    (x : Set.Ioo (0 : ℝ) 1) :
    stancuExpTypeOp a b ha hab n f x =
      ∑ k ∈ (Finset.range (n + 1)).attach,
        (bernsteinPolynomial ℝ n k.val).eval (x : ℝ) *
          (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
            (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)) := rfl

private lemma sum_bernsteinPolynomial_eval (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) = 1 := by
  rw [← eval_finset_sum_eq, bernsteinPolynomial.sum, Polynomial.eval_one]

private lemma sum_mul_bernsteinPolynomial_eval (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (bernsteinPolynomial ℝ n k).eval x) = (n : ℝ) * x := by
  have h := congr_arg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ n)
  rw [eval_finset_sum_eq] at h; simpa [nsmul_eq_mul] using h

@[simp, grind =]
theorem stancuExpTypeOp_one (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    stancuExpTypeOp a b ha hab n 1 = 1 := by
  ext x; rw [stancuExpTypeOp_apply, one_apply]
  have h1 : (∑ k ∈ (Finset.range (n + 1)).attach,
      (bernsteinPolynomial ℝ n k.val).eval (x : ℝ) *
        ((1 : ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1))) :
          C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
          (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property))) =
      ∑ k ∈ (Finset.range (n + 1)).attach, (bernsteinPolynomial ℝ n k.val).eval (x : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ mul_one _
  rw [h1, Finset.sum_attach (Finset.range (n + 1))
    (fun k ↦ (bernsteinPolynomial ℝ n k).eval (x : ℝ))]
  exact sum_bernsteinPolynomial_eval n (x : ℝ)

/-- Explicit `evalOn` formula for `PositiveLinearMap.stancuExpTypeOp` at `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem stancuExpTypeOp_evalOn_of_mem (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ)
    (f : ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (stancuExpTypeOp a b ha hab n).evalOn f x =
      ∑ k ∈ (Finset.range (n + 1)).attach,
        (bernsteinPolynomial ℝ n k.val).eval x *
          (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
            (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)) := by
  rw [evalOn_of_mem _ _ hx, stancuExpTypeOp_apply]

/-- The `n`-th classical Bernstein operator on `Set.Ioo (0 : ℝ) 1`, realized as the `a = b = 0`
specialization of `PositiveLinearMap.stancuExpTypeOp`. -/
noncomputable def bernsteinExpTypeOp (n : ℕ) :
    ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)) →ₚ[ℝ]
      C(Set.Ioo (0 : ℝ) 1, ℝ) :=
  stancuExpTypeOp 0 0 le_rfl le_rfl n

/-- Definitional equation for `PositiveLinearMap.bernsteinExpTypeOp`. -/
lemma bernsteinExpTypeOp_def (n : ℕ) :
    bernsteinExpTypeOp n = stancuExpTypeOp 0 0 le_rfl le_rfl n := rfl

@[simp, grind =]
theorem bernsteinExpTypeOp_one (n : ℕ) : bernsteinExpTypeOp n 1 = 1 :=
  stancuExpTypeOp_one 0 0 le_rfl le_rfl n

/-- Explicit `evalOn` formula for `PositiveLinearMap.bernsteinExpTypeOp` at
`x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem bernsteinExpTypeOp_evalOn_of_mem (n : ℕ)
    (f : ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bernsteinExpTypeOp n).evalOn f x =
      ∑ k ∈ (Finset.range (n + 1)).attach,
        (bernsteinPolynomial ℝ n k.val).eval x *
          (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
            (stancuNode 0 0 le_rfl le_rfl n k.val (Finset.mem_range_succ_iff.mp k.property)) :=
  stancuExpTypeOp_evalOn_of_mem 0 0 le_rfl le_rfl n f hx

/-- Evaluation of `stancuExpTypeOp a b ha hab n` on the first monomial `e_1(t) = t` for `1 ≤ n`
and `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem stancuExpTypeOp_evalOn_monomial_one (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (stancuExpTypeOp a b ha hab n).evalOn
        (ContinuousMap.polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) 1) x =
      ((n : ℝ) * x + a) / ((n : ℝ) + b) := by
  have hnb : (n : ℝ) + b ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  rw [stancuExpTypeOp_evalOn_of_mem a b ha hab n _ hx]
  have hsum :
      (∑ k ∈ (Finset.range (n + 1)).attach,
          (bernsteinPolynomial ℝ n k.val).eval x *
            ((ContinuousMap.polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) 1 :
              C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
              (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)))) =
        ∑ k ∈ Finset.range (n + 1),
          (bernsteinPolynomial ℝ n k).eval x * (((k : ℝ) + a) / ((n : ℝ) + b)) := by
    rw [← Finset.sum_attach (Finset.range (n + 1))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [coe_stancuNode hn]
  rw [hsum]
  calc
    (∑ k ∈ Finset.range (n + 1),
        (bernsteinPolynomial ℝ n k).eval x * (((k : ℝ) + a) / ((n : ℝ) + b)))
      = ((∑ k ∈ Finset.range (n + 1), (k : ℝ) * (bernsteinPolynomial ℝ n k).eval x) +
          a * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x)) /
            ((n : ℝ) + b) := by
        simp_rw [div_eq_mul_inv]
        rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ((n : ℝ) * x + a) / ((n : ℝ) + b) := by
        rw [sum_mul_bernsteinPolynomial_eval, sum_bernsteinPolynomial_eval, mul_one]

/-- First central moment of `PositiveLinearMap.stancuExpTypeOp` on `Set.Ioo (0 : ℝ) 1` for
`1 ≤ n`: `(P_n^{(a, b)} ψ_x)(x) = (a - b * x) / (n + b)`. -/
theorem stancuExpTypeOp_polyCentralMomentFun_one (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (stancuExpTypeOp a b ha hab n).polyCentralMomentFun 1 x =
      (a - b * x) / ((n : ℝ) + b) := by
  have hnb : (n : ℝ) + b ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  rw [(stancuExpTypeOp a b ha hab n).polyCentralMomentFun_one_eq
    (stancuExpTypeOp_one a b ha hab n) hx, stancuExpTypeOp_evalOn_monomial_one a b ha hab hn hx]
  field_simp
  ring

/-- First central moment of the classical Bernstein operator `PositiveLinearMap.bernsteinExpTypeOp`
vanishes on `Set.Ioo (0 : ℝ) 1` for `1 ≤ n`. -/
theorem bernsteinExpTypeOp_polyCentralMomentFun_one {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bernsteinExpTypeOp n).polyCentralMomentFun 1 x = 0 := by
  rw [bernsteinExpTypeOp_def, stancuExpTypeOp_polyCentralMomentFun_one 0 0 le_rfl le_rfl hn hx]
  simp

private lemma mul_one_sub_X_derivative_bernsteinPolynomial (n ν : ℕ) :
    Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (bernsteinPolynomial ℝ n ν) =
      ((ν : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) * bernsteinPolynomial ℝ n ν := by
  by_cases hνn : ν ≤ n
  · rw [bernsteinPolynomial]
    rcases ν with _ | ν
    · rcases n with _ | n
      · simp
      · simp [Polynomial.derivative_pow]; ring
    · rcases Nat.eq_or_lt_of_le hνn with rfl | hlt
      · simp [Polynomial.derivative_pow]; ring
      · obtain ⟨m, hm⟩ : ∃ m, n - (ν + 1) = m + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
        have hnm : (n : ℝ[X]) = (ν : ℝ[X]) + 1 + (m : ℝ[X]) + 1 := by
          rw [show n = ν + 1 + (m + 1) by omega]; push_cast; ring
        rw [hm, Polynomial.derivative_mul, Polynomial.derivative_mul,
          Polynomial.derivative_natCast, zero_mul, zero_add, Polynomial.derivative_X_pow,
          Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
          Polynomial.derivative_X, hnm]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
          Polynomial.C_1, Polynomial.C_eq_natCast]; ring
  · simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hνn)]

/-- First-order Holhoș differential identity on `Set.Ioo (0 : ℝ) 1` for the Bernstein–Stancu
operator `PositiveLinearMap.stancuExpTypeOp` with `1 ≤ n`. -/
theorem hasDerivAt_stancuExpTypeOp_evalOn (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    {n : ℕ} (hn : 1 ≤ n)
    (f : ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt ((stancuExpTypeOp a b ha hab n).evalOn f)
      ((((n : ℝ) + b) / (x * (1 - x))) *
        ((stancuExpTypeOp a b ha hab n).evalOn
            (ContinuousMap.polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) x * f) x -
          (stancuExpTypeOp a b ha hab n).polyCentralMomentFun 1 x *
            (stancuExpTypeOp a b ha hab n).evalOn f x)) x := by
  let P : ℝ[X] := ∑ k ∈ (Finset.range (n + 1)).attach,
    bernsteinPolynomial ℝ n k.val *
      Polynomial.C ((f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
        (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)))
  have hev : (fun y ↦ P.eval y) =ᶠ[𝓝 x] (stancuExpTypeOp a b ha hab n).evalOn f := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ ?_
    simp [P, eval_finset_sum_eq, stancuExpTypeOp_evalOn_of_mem a b ha hab n f hy]
  have hd : HasDerivAt ((stancuExpTypeOp a b ha hab n).evalOn f)
      ((Polynomial.derivative P).eval x) x :=
    (P.hasDerivAt x).congr_of_eventuallyEq hev.symm
  convert hd using 1
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hnb : (n : ℝ) + b ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hderiv_mul :
      x * (1 - x) * (Polynomial.derivative P).eval x =
        ∑ k ∈ (Finset.range (n + 1)).attach,
          ((k.val : ℝ) - (n : ℝ) * x) * (bernsteinPolynomial ℝ n k.val).eval x *
            (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
              (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)) := by
    rw [show Polynomial.derivative P = ∑ k ∈ (Finset.range (n + 1)).attach,
        Polynomial.derivative (bernsteinPolynomial ℝ n k.val) *
          Polynomial.C ((f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
            (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property))) by
      simp [P, map_sum], eval_finset_sum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbern := congr_arg (Polynomial.eval x)
      (mul_one_sub_X_derivative_bernsteinPolynomial n k.val)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_natCast] at hbern
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    calc
      x * (1 - x) * ((Polynomial.derivative (bernsteinPolynomial ℝ n k.val)).eval x *
          (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
            (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)))
        = (x * (1 - x) * (Polynomial.derivative (bernsteinPolynomial ℝ n k.val)).eval x) *
            (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
              (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)) := by ring
      _ = ((k.val : ℝ) - (n : ℝ) * x) * (bernsteinPolynomial ℝ n k.val).eval x *
            (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
              (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property)) := by
          rw [hbern, mul_assoc]
  have hrhs :
      (stancuExpTypeOp a b ha hab n).evalOn
          (ContinuousMap.polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) x * f) x -
        (stancuExpTypeOp a b ha hab n).polyCentralMomentFun 1 x *
          (stancuExpTypeOp a b ha hab n).evalOn f x =
        (∑ k ∈ (Finset.range (n + 1)).attach,
          ((k.val : ℝ) - (n : ℝ) * x) * (bernsteinPolynomial ℝ n k.val).eval x *
            (f : C(closure (Set.Ioo (0 : ℝ) 1), ℝ))
              (stancuNode a b ha hab n k.val (Finset.mem_range_succ_iff.mp k.property))) /
          ((n : ℝ) + b) := by
    rw [stancuExpTypeOp_polyCentralMomentFun_one a b ha hab hn hx,
      stancuExpTypeOp_evalOn_of_mem a b ha hab n _ hx,
      stancuExpTypeOp_evalOn_of_mem a b ha hab n f hx,
      Finset.mul_sum, ← Finset.sum_sub_distrib,
      div_eq_mul_inv (a := ∑ k ∈ (Finset.range (n + 1)).attach, _), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [MulMemClass.coe_mul, mul_apply,
      ContinuousMap.coe_polyGrowthCenterShift_apply, coe_stancuNode hn, ← div_eq_mul_inv]
    field_simp
    ring
  rw [hrhs, ← hderiv_mul]
  field_simp

/-- First-order exponential-type differential identity on `Set.Ioo (0 : ℝ) 1` for the classical
Bernstein operator `PositiveLinearMap.bernsteinExpTypeOp` with `1 ≤ n`. -/
theorem hasDerivAt_bernsteinExpTypeOp_evalOn {n : ℕ} (hn : 1 ≤ n)
    (f : ContinuousMap.polyGrowthSubalgebra (closure (Set.Ioo (0 : ℝ) 1)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt ((bernsteinExpTypeOp n).evalOn f)
      (((n : ℝ) / (x * (1 - x))) *
        (bernsteinExpTypeOp n).evalOn
          (ContinuousMap.polyGrowthCenterShift (closure (Set.Ioo (0 : ℝ) 1)) x * f) x) x := by
  have hd := hasDerivAt_stancuExpTypeOp_evalOn 0 0 le_rfl le_rfl hn f hx
  rw [← bernsteinExpTypeOp_def, bernsteinExpTypeOp_polyCentralMomentFun_one hn hx] at hd
  simpa using hd

end BernsteinStancu

end PositiveLinearMap
