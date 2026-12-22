module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Data.Finset.Powerset

/-!
# Multilinear Polynomials and Boolean Cube Interpolation

This module develops multilinear multivariate polynomials over commutative semirings and rings via
Mathlib's `MvPolynomial.restrictDegree σ R 1` and establishes existence and uniqueness of
multilinear polynomial interpolation on the Boolean hypercube `{0, 1}^σ`:

1. **Elementwise characterization and indicator monomials
   (`MvPolynomial.mem_restrictDegree_one_iff`, `MvPolynomial.indicatorMonomial`,
   `MvPolynomial.eq_indicatorMonomial_support_of_le_one`,
   `MvPolynomial.eval_eq_sum_image_support_of_mem_restrictDegree_one`,
   `MvPolynomial.eval_eq_sum_subsets_of_mem_restrictDegree_one`)**: a polynomial
   `f : MvPolynomial σ R` belongs to `MvPolynomial.restrictDegree σ R 1` if and only if every
   monomial in `f.support` has exponent at most `1` in each coordinate, i.e., equals
   `indicatorMonomial m.support`. Consequently, `eval z f` expands over `0`-`1` indicator subsets.
2. **Boolean cube vectors and multilinear Lagrange basis (`MvPolynomial.boolCubeVec`,
   `MvPolynomial.boolLagrangeBasis`, `MvPolynomial.eval_boolLagrangeBasis`,
   `MvPolynomial.mem_restrictDegree_one_boolLagrangeBasis`)**: for finite `σ` and a commutative
   ring `R`, the basis polynomial `boolLagrangeBasis S = ∏ i : σ, if i ∈ S then X i else 1 - X i`
   belongs to `MvPolynomial.restrictDegree σ R 1` and evaluates to `1` at `boolCubeVec S` and
   `0` at `boolCubeVec T` for `T ≠ S`.
3. **Unique multilinear interpolation (`MvPolynomial.multilinearInterpolant`,
   `MvPolynomial.mem_restrictDegree_one_multilinearInterpolant`,
   `MvPolynomial.eval_multilinearInterpolant`, `MvPolynomial.eq_zero_of_eval_boolCubeVec_eq_zero`,
   `MvPolynomial.eq_of_eval_boolCubeVec_eq`,
   `MvPolynomial.existsUnique_multilinear_on_boolCube`)**: every function `g : Finset σ → R`
   admits a unique interpolant in `MvPolynomial.restrictDegree σ R 1` agreeing with `g` on all
   Boolean cube vectors `boolCubeVec S`.
4. **Concrete witnesses on `Fin 2` over `ℤ` (`MvPolynomial.boolOr_fin_two_witness`,
   `MvPolynomial.X_zero_sq_notMem_restrictDegree_one_fin_two`,
   `MvPolynomial.X_zero_sq_eval_boolCubeVec_fin_two`)**: explicit positive interpolation witness
   for the binary Boolean OR function `X 0 + X 1 - X 0 * X 1` and sharpness witness showing that
   `X 0 ^ 2 ∉ MvPolynomial.restrictDegree (Fin 2) ℤ 1` agrees with `X 0` on the Boolean cube.

## Main declarations

* `MvPolynomial.mem_restrictDegree_one_iff`, `MvPolynomial.C_mem_restrictDegree_one`,
  `MvPolynomial.X_mem_restrictDegree_one`,
  `MvPolynomial.monomial_indicatorMonomial_mem_restrictDegree_one`: membership
  characterizations and basic generators in `MvPolynomial.restrictDegree σ R 1`.
* `MvPolynomial.indicatorMonomial`, `MvPolynomial.indicatorMonomial_apply`,
  `MvPolynomial.indicatorMonomial_support`, `MvPolynomial.indicatorMonomial_inj`,
  `MvPolynomial.indicatorMonomial_eq_iff`, `MvPolynomial.eq_indicatorMonomial_support_of_le_one`,
  `MvPolynomial.eval_monomial_indicatorMonomial`,
  `MvPolynomial.eval_eq_sum_image_support_of_mem_restrictDegree_one`,
  `MvPolynomial.eval_eq_sum_subsets_of_mem_restrictDegree_one`: `0`-`1` indicator exponents and
  multilinear subset expansion.
* `MvPolynomial.boolCubeVec`, `MvPolynomial.boolCubeVec_def`, `MvPolynomial.boolCubeVec_apply`,
  `MvPolynomial.prod_boolCubeVec`: characteristic `0`-`1` vectors on the Boolean hypercube.
* `MvPolynomial.boolLagrangeBasis`, `MvPolynomial.boolLagrangeBasis_def`,
  `MvPolynomial.eval_boolLagrangeBasis`, `MvPolynomial.mem_restrictDegree_one_boolLagrangeBasis`:
  multilinear Lagrange basis polynomials on `{0, 1}^σ`.
* `MvPolynomial.multilinearInterpolant`, `MvPolynomial.multilinearInterpolant_def`,
  `MvPolynomial.mem_restrictDegree_one_multilinearInterpolant`,
  `MvPolynomial.eval_multilinearInterpolant`, `MvPolynomial.eq_zero_of_eval_boolCubeVec_eq_zero`,
  `MvPolynomial.eq_of_eval_boolCubeVec_eq`, `MvPolynomial.existsUnique_multilinear_on_boolCube`:
  existence and uniqueness of multilinear interpolation on the Boolean cube.
* `MvPolynomial.boolOr_fin_two_witness`,
  `MvPolynomial.X_zero_sq_notMem_restrictDegree_one_fin_two`,
  `MvPolynomial.X_zero_sq_eval_boolCubeVec_fin_two`: concrete positive and sharpness witnesses on
  `Fin 2` over `ℤ`.

## References

* Sidhant Saraogi, *Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector
  Families*, arXiv:2608.27859 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Multilinear polynomials and indicator monomials -/

section Indicator

variable {σ : Type*} [DecidableEq σ]

/-- The `0`-`1` exponent multi-index `σ →₀ ℕ` taking value `1` on `T : Finset σ` and `0`
outside `T`. -/
noncomputable def indicatorMonomial (T : Finset σ) : σ →₀ ℕ :=
  Finsupp.onFinset T (fun i ↦ if i ∈ T then 1 else 0) (by
    intro i hi
    by_contra hnot
    simp [hnot] at hi)

/-- Pointwise evaluation of `indicatorMonomial T` returns `1` on `T` and `0` outside `T`. -/
@[simp]
theorem indicatorMonomial_apply (T : Finset σ) (i : σ) :
    indicatorMonomial T i = if i ∈ T then 1 else 0 := by
  rfl

/-- The support of `indicatorMonomial T` equals `T`. -/
@[simp]
theorem indicatorMonomial_support (T : Finset σ) :
    (indicatorMonomial T).support = T := by
  ext i
  simp

/-- The map `T ↦ indicatorMonomial T` from finite subsets of `σ` to `σ →₀ ℕ` is injective. -/
theorem indicatorMonomial_inj {T₁ T₂ : Finset σ}
    (h : indicatorMonomial T₁ = indicatorMonomial T₂) : T₁ = T₂ := by
  rw [← indicatorMonomial_support T₁, ← indicatorMonomial_support T₂, h]

/-- Two indicator monomials coincide if and only if their underlying finite subsets coincide. -/
@[simp]
theorem indicatorMonomial_eq_iff {T₁ T₂ : Finset σ} :
    indicatorMonomial T₁ = indicatorMonomial T₂ ↔ T₁ = T₂ :=
  ⟨indicatorMonomial_inj, fun h ↦ congrArg indicatorMonomial h⟩

/-- Every exponent multi-index `m : σ →₀ ℕ` bounded coordinatewise by `1` equals
`indicatorMonomial m.support`. -/
theorem eq_indicatorMonomial_support_of_le_one {m : σ →₀ ℕ} (hm : ∀ i : σ, m i ≤ 1) :
    m = indicatorMonomial m.support := by
  ext i
  simp only [indicatorMonomial_apply, Finsupp.mem_support_iff]
  have hle := hm i
  by_cases h0 : m i = 0
  · simp [h0]
  · have h1 : m i = 1 := by omega
    simp [h1]

end Indicator

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `f : MvPolynomial σ R` belongs to
`MvPolynomial.restrictDegree σ R 1` if and only if every variable has degree at most `1` in every
monomial in `f.support`. -/
theorem mem_restrictDegree_one_iff (f : MvPolynomial σ R) :
    f ∈ MvPolynomial.restrictDegree σ R 1 ↔ ∀ m ∈ f.support, ∀ i : σ, m i ≤ 1 :=
  MvPolynomial.mem_restrictDegree σ f 1

/-- Every constant polynomial belongs to `MvPolynomial.restrictDegree σ R 1`. -/
theorem C_mem_restrictDegree_one (c : R) :
    (C c : MvPolynomial σ R) ∈ MvPolynomial.restrictDegree σ R 1 := by
  rw [C_apply]
  exact (monomial_mem_restrictSupport (σ := σ) (R := R)).mpr (Or.inl fun i ↦ Nat.zero_le 1)

/-- Every coordinate indeterminate `X i` belongs to `MvPolynomial.restrictDegree σ R 1`. -/
theorem X_mem_restrictDegree_one (i : σ) :
    (X i : MvPolynomial σ R) ∈ MvPolynomial.restrictDegree σ R 1 := by
  classical
  rw [X]
  refine (monomial_mem_restrictSupport (σ := σ) (R := R)).mpr (Or.inl fun j ↦ ?_)
  by_cases hj : i = j <;> simp [hj]

/-- Every scalar multiple of an indicator monomial belongs to `MvPolynomial.restrictDegree σ R 1`.
-/
theorem monomial_indicatorMonomial_mem_restrictDegree_one [DecidableEq σ] (T : Finset σ)
    (c : R) :
    monomial (indicatorMonomial T) c ∈ MvPolynomial.restrictDegree σ R 1 := by
  refine (monomial_mem_restrictSupport (σ := σ) (R := R)).mpr (Or.inl fun i ↦ ?_)
  rw [indicatorMonomial_apply]
  split_ifs <;> decide

/-- Evaluating `monomial (indicatorMonomial T) c` at `z : σ → R` gives `c * ∏ i ∈ T, z i`. -/
theorem eval_monomial_indicatorMonomial [DecidableEq σ] (T : Finset σ) (c : R) (z : σ → R) :
    eval z (monomial (indicatorMonomial T) c) = c * ∏ i ∈ T, z i := by
  rw [eval_monomial, Finsupp.prod, indicatorMonomial_support]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp [hi]

/-- Expansion of any polynomial `f ∈ MvPolynomial.restrictDegree σ R 1` as a sum over the finite
set `f.support.image Finsupp.support` of active variable subsets. -/
theorem eval_eq_sum_image_support_of_mem_restrictDegree_one [DecidableEq σ]
    {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.restrictDegree σ R 1) (z : σ → R) :
    eval z f =
      ∑ T ∈ f.support.image Finsupp.support,
        f.coeff (indicatorMonomial T) * ∏ i ∈ T, z i := by
  have hinj : Set.InjOn Finsupp.support (f.support : Set (σ →₀ ℕ)) := by
    intro m₁ hm₁ m₂ hm₂ hsupp
    have h1 := eq_indicatorMonomial_support_of_le_one
      ((mem_restrictDegree_one_iff f).mp hf m₁ hm₁)
    have h2 := eq_indicatorMonomial_support_of_le_one
      ((mem_restrictDegree_one_iff f).mp hf m₂ hm₂)
    rw [h1, h2, hsupp]
  rw [Finset.sum_image hinj]
  conv_lhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_eq : m = indicatorMonomial m.support :=
    eq_indicatorMonomial_support_of_le_one ((mem_restrictDegree_one_iff f).mp hf m hm)
  conv_lhs => rw [hm_eq, eval_monomial_indicatorMonomial]

/-- Expansion of any polynomial `f ∈ MvPolynomial.restrictDegree σ R 1` over a finite index type
`σ` as `∑ T : Finset σ, f.coeff (indicatorMonomial T) * ∏ i ∈ T, z i`. -/
theorem eval_eq_sum_subsets_of_mem_restrictDegree_one [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.restrictDegree σ R 1) (z : σ → R) :
    eval z f = ∑ T : Finset σ, f.coeff (indicatorMonomial T) * ∏ i ∈ T, z i := by
  rw [eval_eq_sum_image_support_of_mem_restrictDegree_one hf z]
  refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
  have hnot : indicatorMonomial T ∉ f.support := by
    intro hmem
    apply hT
    rw [Finset.mem_image]
    exact ⟨indicatorMonomial T, hmem, indicatorMonomial_support T⟩
  rw [notMem_support_iff.mp hnot, zero_mul]

end CommSemiring

/-! ### 2. Boolean cube vectors and multilinear Lagrange basis -/

section BoolCube

variable {σ R : Type*} [DecidableEq σ]

/-- Characteristic `0`-`1` vector `boolCubeVec S : σ → R` of a subset `S : Finset σ`, taking
value `1` on `S` and `0` outside `S`. -/
def boolCubeVec [Zero R] [One R] (S : Finset σ) : σ → R :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Unapplied definitional formula for `boolCubeVec`. -/
theorem boolCubeVec_def [Zero R] [One R] (S : Finset σ) :
    (boolCubeVec S : σ → R) = fun i ↦ if i ∈ S then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `boolCubeVec S` returns `1` on `S` and `0` outside `S`. -/
@[simp]
theorem boolCubeVec_apply [Zero R] [One R] (S : Finset σ) (i : σ) :
    boolCubeVec S i = if i ∈ S then (1 : R) else 0 := by
  rfl

/-- Product of the coordinates of `boolCubeVec S` over `T : Finset σ` equals `1` if `T ⊆ S` and
`0` otherwise. -/
theorem prod_boolCubeVec [CommSemiring R] (T S : Finset σ) :
    (∏ i ∈ T, (boolCubeVec S i : R)) = if T ⊆ S then 1 else 0 := by
  by_cases hTS : T ⊆ S
  · simp only [hTS, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp [hTS hi]
  · simp only [hTS, ↓reduceIte]
    rw [Finset.not_subset] at hTS
    rcases hTS with ⟨i, hiT, hiS⟩
    exact Finset.prod_eq_zero hiT (by simp [hiS])

end BoolCube

private theorem mem_restrictDegree_one_prod_boolFactor {σ R : Type*} [DecidableEq σ] [CommRing R]
    (s S : Finset σ) :
    (∏ i ∈ s, if i ∈ S then (X i : MvPolynomial σ R) else 1 - X i) ∈
        MvPolynomial.restrictDegree σ R 1 ∧
      ∀ m ∈ (∏ i ∈ s, if i ∈ S then (X i : MvPolynomial σ R) else 1 - X i).support,
        ∀ j : σ, j ∉ s → m j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · rw [← C_1]
      exact C_mem_restrictDegree_one 1
    · intro m hm j _
      rw [← C_1, mem_support_iff, coeff_C] at hm
      have hm0 : m = 0 := by
        by_contra hne
        simp [hne] at hm
      subst hm0
      rfl
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk]
    let Q : MvPolynomial σ R := if k ∈ S then X k else 1 - X k
    have hQ : ∀ q ∈ Q.support, q k ≤ 1 ∧ ∀ j : σ, j ≠ k → q j = 0 := by
      intro q hq
      have hq_cases : q = 0 ∨ q = Finsupp.single k 1 := by
        by_cases hkS : k ∈ S
        · simp only [Q, hkS, ↓reduceIte, X] at hq
          exact Or.inr (Finset.mem_singleton.mp (support_monomial_subset hq))
        · simp only [Q, hkS, ↓reduceIte, sub_eq_add_neg] at hq
          rcases Finset.mem_union.mp (support_add hq) with hq1 | hq2
          · rw [← C_1, mem_support_iff, coeff_C] at hq1
            left
            by_contra hne
            simp [hne] at hq1
          · rw [mem_support_iff] at hq2
            simp only [X, AddMonoidAlgebra.coeff_neg, FunLike.coe_neg, Pi.neg_apply,
              coeff_monomial, ne_eq, neg_eq_zero, ite_eq_right_iff, not_imp] at hq2
            exact Or.inr hq2.1
      rcases hq_cases with rfl | rfl
      · exact ⟨Nat.zero_le 1, fun j _ ↦ rfl⟩
      · exact ⟨by simp, fun j hj ↦ Finsupp.single_eq_of_ne hj⟩
    refine ⟨(mem_restrictDegree_one_iff _).mpr fun m hm j ↦ ?_, fun m hm j hj ↦ ?_⟩
    · obtain ⟨q, hq, p, hp, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
      by_cases hjk : j = k
      · subst hjk
        rw [add_apply, ih.2 p hp j hk, add_zero]
        exact (hQ q hq).1
      · rw [add_apply, (hQ q hq).2 j hjk, zero_add]
        exact (mem_restrictDegree_one_iff _).mp ih.1 p hp j
    · obtain ⟨q, hq, p, hp, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
      have hjk : j ≠ k := fun h ↦ hj (h ▸ Finset.mem_insert_self k s)
      have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
      rw [add_apply, (hQ q hq).2 j hjk, ih.2 p hp j hjs, add_zero]

section LagrangeBasis

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Multilinear Lagrange basis polynomial `∏ i : σ, if i ∈ S then X i else 1 - X i` on the
Boolean cube `{0, 1}^σ`. -/
noncomputable def boolLagrangeBasis (S : Finset σ) : MvPolynomial σ R :=
  ∏ i : σ, if i ∈ S then X i else 1 - X i

/-- Definitional product formula for `boolLagrangeBasis`. -/
theorem boolLagrangeBasis_def (S : Finset σ) :
    (boolLagrangeBasis S : MvPolynomial σ R) = ∏ i : σ, if i ∈ S then X i else 1 - X i := by
  rfl

/-- Evaluating `boolLagrangeBasis S` at `boolCubeVec T` gives `1` if `T = S` and `0` otherwise. -/
@[simp]
theorem eval_boolLagrangeBasis (S T : Finset σ) :
    eval (boolCubeVec T) (boolLagrangeBasis S : MvPolynomial σ R) = if T = S then 1 else 0 := by
  rw [boolLagrangeBasis_def, map_prod]
  by_cases hTS : T = S
  · subst hTS
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ T <;> simp [hi]
  · simp only [hTS, ↓reduceIte]
    have hex : ∃ i : σ, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      apply hTS
      ext i
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
      · simp [hS, hT]
      · exact False.elim (hall ⟨i, Or.inl ⟨hS, hT⟩⟩)
      · exact False.elim (hall ⟨i, Or.inr ⟨hS, hT⟩⟩)
      · simp [hS, hT]
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨hS, hT⟩ | ⟨hS, hT⟩ <;> simp [hS, hT]

/-- Every Boolean Lagrange basis polynomial `boolLagrangeBasis S` belongs to
`MvPolynomial.restrictDegree σ R 1`. -/
theorem mem_restrictDegree_one_boolLagrangeBasis (S : Finset σ) :
    (boolLagrangeBasis S : MvPolynomial σ R) ∈ MvPolynomial.restrictDegree σ R 1 := by
  rw [boolLagrangeBasis_def]
  exact (mem_restrictDegree_one_prod_boolFactor Finset.univ S).1

end LagrangeBasis

/-! ### 3. Canonical multilinear interpolant and uniqueness on `{0, 1}^σ` -/

section Interpolation

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Canonical multilinear interpolant `∑ S : Finset σ, C (g S) * boolLagrangeBasis S` of a
function `g : Finset σ → R` on the Boolean cube `{0, 1}^σ`. -/
noncomputable def multilinearInterpolant (g : Finset σ → R) : MvPolynomial σ R :=
  ∑ S : Finset σ, C (g S) * boolLagrangeBasis S

/-- Definitional sum formula for `multilinearInterpolant`. -/
theorem multilinearInterpolant_def (g : Finset σ → R) :
    multilinearInterpolant g = ∑ S : Finset σ, C (g S) * boolLagrangeBasis S := by
  rfl

/-- The canonical interpolant `multilinearInterpolant g` belongs to
`MvPolynomial.restrictDegree σ R 1`. -/
theorem mem_restrictDegree_one_multilinearInterpolant (g : Finset σ → R) :
    multilinearInterpolant g ∈ MvPolynomial.restrictDegree σ R 1 := by
  rw [multilinearInterpolant_def]
  refine Submodule.sum_mem (MvPolynomial.restrictDegree σ R 1) fun S _ ↦ ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ (g S) (mem_restrictDegree_one_boolLagrangeBasis S)

/-- Evaluating `multilinearInterpolant g` at `boolCubeVec T` recovers `g T`. -/
@[simp]
theorem eval_multilinearInterpolant (g : Finset σ → R) (T : Finset σ) :
    eval (boolCubeVec T) (multilinearInterpolant g) = g T := by
  rw [multilinearInterpolant_def, map_sum]
  have hterm : ∀ S : Finset σ,
      eval (boolCubeVec T) (C (g S) * boolLagrangeBasis S) = if T = S then g S else 0 := by
    intro S
    rw [map_mul, eval_C, eval_boolLagrangeBasis]
    by_cases hTS : T = S <;> simp [hTS]
  simp [hterm]

end Interpolation

section Uniqueness

variable {σ R : Type*} [DecidableEq σ] [CommRing R]

/-- Any polynomial `f ∈ MvPolynomial.restrictDegree σ R 1` that vanishes at every Boolean cube
vector `boolCubeVec S` is identically zero. -/
theorem eq_zero_of_eval_boolCubeVec_eq_zero {f : MvPolynomial σ R}
    (hf : f ∈ MvPolynomial.restrictDegree σ R 1)
    (heval : ∀ S : Finset σ, eval (boolCubeVec S) f = 0) :
    f = 0 := by
  let 𝒜 : Finset (Finset σ) := f.support.image Finsupp.support
  have hcoeff : ∀ (k : ℕ) (S : Finset σ), S.card = k →
      f.coeff (indicatorMonomial S) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hScard
      by_cases hS : S ∈ 𝒜
      · have h1 := heval S
        rw [eval_eq_sum_image_support_of_mem_restrictDegree_one hf] at h1
        simp only [prod_boolCubeVec, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
        change (∑ T ∈ 𝒜.filter (fun T ↦ T ⊆ S), f.coeff (indicatorMonomial T)) = 0 at h1
        have hSfilt : S ∈ 𝒜.filter (fun T ↦ T ⊆ S) :=
          Finset.mem_filter.mpr ⟨hS, Finset.Subset.rfl⟩
        rw [← Finset.insert_erase hSfilt,
          Finset.sum_insert (Finset.notMem_erase S (𝒜.filter (fun T ↦ T ⊆ S)))] at h1
        have hrest : (∑ T ∈ (𝒜.filter (fun T ↦ T ⊆ S)).erase S,
            f.coeff (indicatorMonomial T)) = 0 := by
          refine Finset.sum_eq_zero fun T hT ↦ ?_
          have hT_ne : T ≠ S := Finset.ne_of_mem_erase hT
          have hT_sub : T ⊆ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT)).2
          have hT_lt : T.card < k :=
            hScard ▸ Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hT_sub, hT_ne⟩)
          exact ih T.card hT_lt T rfl
        rw [hrest, add_zero] at h1
        exact h1
      · have hnot : indicatorMonomial S ∉ f.support := by
          intro hmem
          apply hS
          rw [Finset.mem_image]
          exact ⟨indicatorMonomial S, hmem, indicatorMonomial_support S⟩
        exact notMem_support_iff.mp hnot
  ext m
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
  by_cases hm : ∀ i : σ, m i ≤ 1
  · rw [eq_indicatorMonomial_support_of_le_one hm]
    exact hcoeff m.support.card m.support rfl
  · have hnot : m ∉ f.support := fun hmem ↦ hm ((mem_restrictDegree_one_iff f).mp hf m hmem)
    exact notMem_support_iff.mp hnot

/-- Two polynomials in `MvPolynomial.restrictDegree σ R 1` that agree on all Boolean cube vectors
`boolCubeVec S` are equal. -/
theorem eq_of_eval_boolCubeVec_eq {f₁ f₂ : MvPolynomial σ R}
    (hf₁ : f₁ ∈ MvPolynomial.restrictDegree σ R 1)
    (hf₂ : f₂ ∈ MvPolynomial.restrictDegree σ R 1)
    (heval : ∀ S : Finset σ, eval (boolCubeVec S) f₁ = eval (boolCubeVec S) f₂) :
    f₁ = f₂ := by
  refine sub_eq_zero.mp (eq_zero_of_eval_boolCubeVec_eq_zero
    ((MvPolynomial.restrictDegree σ R 1).sub_mem hf₁ hf₂) fun S ↦ ?_)
  rw [map_sub, heval S, sub_self]

/-- **Existence and uniqueness of multilinear interpolation on the Boolean cube**: for every
`g : Finset σ → R` over a finite index type `σ`, there exists a unique polynomial
`f ∈ MvPolynomial.restrictDegree σ R 1` such that `eval (boolCubeVec S) f = g S` for every
`S : Finset σ`. -/
theorem existsUnique_multilinear_on_boolCube [Finite σ] (g : Finset σ → R) :
    ∃! f : MvPolynomial σ R,
      f ∈ MvPolynomial.restrictDegree σ R 1 ∧
        ∀ S : Finset σ, eval (boolCubeVec S) f = g S := by
  let _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨multilinearInterpolant g,
    ⟨mem_restrictDegree_one_multilinearInterpolant g, eval_multilinearInterpolant g⟩, ?_⟩
  rintro f ⟨hf_multi, hf_eval⟩
  exact eq_of_eval_boolCubeVec_eq hf_multi (mem_restrictDegree_one_multilinearInterpolant g)
    fun S ↦ (hf_eval S).trans (eval_multilinearInterpolant g S).symm

end Uniqueness

/-! ### 4. Concrete positive and negative witnesses on `Fin 2` over `ℤ` -/

section Witnesses

/-- Positive interpolation witness on `Fin 2` over `ℤ`: the polynomial `X 0 + X 1 - X 0 * X 1`
lies in `MvPolynomial.restrictDegree (Fin 2) ℤ 1`, agrees with the binary Boolean OR indicator
`fun S ↦ if S.Nonempty then 1 else 0` on all Boolean cube points, and therefore equals its
canonical `multilinearInterpolant`. -/
theorem boolOr_fin_two_witness :
    (X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ∈
        MvPolynomial.restrictDegree (Fin 2) ℤ 1 ∧
      (∀ S : Finset (Fin 2),
        eval (boolCubeVec S) (X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
          if S.Nonempty then 1 else 0) ∧
      multilinearInterpolant (fun S : Finset (Fin 2) ↦ if S.Nonempty then (1 : ℤ) else 0) =
        X 0 + X 1 - X 0 * X 1 := by
  let p : MvPolynomial (Fin 2) ℤ := X 0 + X 1 - X 0 * X 1
  have hp_mem : p ∈ MvPolynomial.restrictDegree (Fin 2) ℤ 1 := by
    refine (MvPolynomial.restrictDegree (Fin 2) ℤ 1).sub_mem
      ((MvPolynomial.restrictDegree (Fin 2) ℤ 1).add_mem
        (X_mem_restrictDegree_one 0) (X_mem_restrictDegree_one 1)) ?_
    have hexp : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 =
        indicatorMonomial ({0, 1} : Finset (Fin 2)) := by
      ext i
      fin_cases i <;> simp
    have hmul : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
        monomial (indicatorMonomial ({0, 1} : Finset (Fin 2))) 1 := by
      rw [X, X, monomial_mul_monomial, one_mul, hexp]
    rw [hmul]
    exact monomial_indicatorMonomial_mem_restrictDegree_one {0, 1} 1
  have hp_eval : ∀ S : Finset (Fin 2),
      eval (boolCubeVec S) p = if S.Nonempty then 1 else 0 := by
    intro S
    have hne : S.Nonempty ↔ (0 : Fin 2) ∈ S ∨ (1 : Fin 2) ∈ S := by
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      · rintro (h0 | h1)
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
    simp only [p, map_sub, map_add, map_mul, eval_X, boolCubeVec_apply, hne]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1]
  refine ⟨hp_mem, hp_eval, ?_⟩
  exact eq_of_eval_boolCubeVec_eq
    (mem_restrictDegree_one_multilinearInterpolant _) hp_mem fun S ↦ by
      rw [eval_multilinearInterpolant, hp_eval S]

/-- Negative witness on `Fin 2` over `ℤ`: `X 0 ^ 2` does not belong to
`MvPolynomial.restrictDegree (Fin 2) ℤ 1`. -/
theorem X_zero_sq_notMem_restrictDegree_one_fin_two :
    (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) ∉ MvPolynomial.restrictDegree (Fin 2) ℤ 1 := by
  intro hmem
  have hsq : (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 2) 1 := by
    rw [X_pow_eq_monomial]
  have hsupp : Finsupp.single (0 : Fin 2) 2 ∈ (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ).support := by
    rw [hsq, mem_support_iff, coeff_monomial]
    simp
  have hle := (mem_restrictDegree_one_iff _).mp hmem _ hsupp 0
  simp at hle

/-- Sharpness witness showing non-uniqueness without the `MvPolynomial.restrictDegree` hypothesis:
`X 0 ^ 2` and `X 0` agree on every Boolean cube vector `boolCubeVec S` in `Fin 2` over `ℤ`, even
though `X 0 ^ 2 ≠ X 0`. -/
theorem X_zero_sq_eval_boolCubeVec_fin_two (S : Finset (Fin 2)) :
    eval (boolCubeVec S) (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) =
      eval (boolCubeVec S) (X 0 : MvPolynomial (Fin 2) ℤ) := by
  simp only [map_pow, eval_X, boolCubeVec_apply]
  split_ifs <;> norm_num

end Witnesses

end MvPolynomial
