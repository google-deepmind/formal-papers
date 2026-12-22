/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# The Bannai–Bannai–Stanton Distance-Polynomial Space $P_s(R, d)$

Formalizes the polynomial subspace $P_s(R, d) \subseteq R[\xi_1, \dots, \xi_d]$ spanned by all
products $\xi_0^{\lambda_0} \xi_1^{\lambda_1} \cdots \xi_d^{\lambda_d}$ with
$\lambda_0 + \sum_{i=1}^d \lambda_i \le s$, where $\xi_0 = \sum_{i=1}^d \xi_i^2$.

## Main declarations

* `EuclideanGeometry.sqNormPoly`: the quadratic invariant $\xi_0 = \sum_{i=1}^d X_i^2$.
* `EuclideanGeometry.distancePolySpace`: the submodule $P_s(R, d)$ over any commutative semiring
  `R`.
* `EuclideanGeometry.prod_sqDiff_sub_C_mem_distancePolySpace`: any $s$-fold product
  $\prod_{k=1}^s (\sum_{i=1}^d (X_i - x_i)^2 - a_k)$ belongs to $P_s(R, d)$.
* `EuclideanGeometry.distancePolySlice`, `EuclideanGeometry.distancePolySlice_def`,
  `EuclideanGeometry.mem_distancePolySlice_iff`, `EuclideanGeometry.distancePolyOptionFamily`,
  `EuclideanGeometry.distancePolyOptionFamily_def`,
  `EuclideanGeometry.distancePolyOptionFamily_none`,
  `EuclideanGeometry.distancePolyOptionFamily_some`,
  `EuclideanGeometry.distancePolySpace_eq_sup_iSup`,
  `EuclideanGeometry.distancePolySpace_eq_iSup_option`: canonical decomposition of $P_s(R, d)$
  into polynomials of total degree $\le s$ and $\xi_0^k \cdot H_{s-k}$ for $1 \le k \le s$.
* `EuclideanGeometry.iSupIndep_distancePolyOptionFamily`,
  `EuclideanGeometry.isInternal_distancePolyOptionFamily`: direct-sum independence and internal
  direct-sum decomposition of `distancePolySpace R d s` over any commutative ring `R`.
* `EuclideanGeometry.distancePolySpace_moduleFinite`,
  `EuclideanGeometry.distancePolySlice_moduleFinite`,
  `EuclideanGeometry.distancePolyOptionFamily_moduleFinite`,
  `EuclideanGeometry.distancePolySlice_free`, `EuclideanGeometry.distancePolyOptionFamily_free`:
  finite generation and freeness of $P_s(R, d)$ and its graded slices.
* `EuclideanGeometry.finrank_distancePolySpace_le`: unconditional bound
  $\dim_R P_s(R, d) \le \binom{d + s}{s} + \binom{d + s - 1}{s - 1}$ for all $d, s \in \mathbb{N}$
  over any commutative ring with `StrongRankCondition`.
* `EuclideanGeometry.finrank_distancePolySpace_of_pos`,
  `EuclideanGeometry.finrank_distancePolySpace`: exact rank
  $\dim_R P_s(R, d) = \binom{d + s}{s} + \binom{d + s - 1}{s - 1}$ for $d, s > 0$ over any
  integral domain `R` (and `1` when $d = 0 \lor s = 0$).

## References

* Hiroshi Nozaki, *Bounds for sets with few distances distinct modulo a prime ideal*,
  arXiv:2203.04492 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open MvPolynomial Module

section Basic

variable (R : Type*) [CommSemiring R]

/-- The quadratic invariant polynomial $\xi_0 = \sum_{i=1}^d X_i^2 \in R[X_1, \dots, X_d]$. -/
noncomputable def sqNormPoly (d : ℕ) : MvPolynomial (Fin d) R :=
  ∑ i : Fin d, (X i) ^ 2

theorem sqNormPoly_def (d : ℕ) :
    sqNormPoly R d = ∑ i : Fin d, (X i) ^ 2 := rfl

@[simp, grind =]
theorem sqNormPoly_zero : sqNormPoly R 0 = 0 := by
  simp [sqNormPoly]

@[simp, grind =]
theorem eval_sqNormPoly (d : ℕ) (x : Fin d → R) :
    eval x (sqNormPoly R d) = ∑ i : Fin d, x i ^ 2 := by
  simp [sqNormPoly]

/-- The quadratic invariant `sqNormPoly R d` is homogeneous of degree `2`. -/
theorem isHomogeneous_sqNormPoly (d : ℕ) : (sqNormPoly R d).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa [sq] using (isHomogeneous_X R i).mul (isHomogeneous_X R i)

/-- The quadratic invariant `sqNormPoly R d` lies in `homogeneousSubmodule (Fin d) R 2`. -/
theorem sqNormPoly_mem_homogeneousSubmodule (d : ℕ) :
    sqNormPoly R d ∈ homogeneousSubmodule (Fin d) R 2 :=
  (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_sqNormPoly R d)

/-- In positive dimension `d > 0` over a nontrivial commutative semiring, `sqNormPoly R d ≠ 0`. -/
theorem sqNormPoly_ne_zero [Nontrivial R] {d : ℕ} (hd : 0 < d) : sqNormPoly R d ≠ 0 := by
  intro h0
  let i0 : Fin d := ⟨0, hd⟩
  have hev := congrArg (eval fun i : Fin d ↦ if i = i0 then (1 : R) else 0) h0
  simp only [eval_sqNormPoly, map_zero] at hev
  have hsum : (∑ i : Fin d, (if i = i0 then (1 : R) else 0) ^ 2) = 1 := by
    rw [Finset.sum_eq_single i0 (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ i0) h)]
    simp
  rw [hsum] at hev
  exact one_ne_zero hev

/-- The Bannai–Bannai–Stanton polynomial space $P_s(R, d)$, spanned over `R` by
$\xi_0^{\lambda_0} X^\mu$ with $\lambda_0 + \deg(\mu) \le s$. -/
noncomputable def distancePolySpace (d s : ℕ) : Submodule R (MvPolynomial (Fin d) R) :=
  Submodule.span R
    {p : MvPolynomial (Fin d) R |
      ∃ (lam₀ : ℕ) (mu : Fin d →₀ ℕ),
        lam₀ + mu.degree ≤ s ∧ p = sqNormPoly R d ^ lam₀ * monomial mu 1}

theorem distancePolySpace_def (d s : ℕ) :
    distancePolySpace R d s =
      Submodule.span R
        {p : MvPolynomial (Fin d) R |
          ∃ (lam₀ : ℕ) (mu : Fin d →₀ ℕ),
            lam₀ + mu.degree ≤ s ∧ p = sqNormPoly R d ^ lam₀ * monomial mu 1} := rfl

/-- `distancePolySpace R d` increases monotonically with the degree parameter `s`. -/
theorem distancePolySpace_mono (d : ℕ) : Monotone (distancePolySpace R d) := by
  intro s t hst
  refine Submodule.span_mono ?_
  rintro p ⟨lam₀, mu, hdeg, rfl⟩
  exact ⟨lam₀, mu, hdeg.trans hst, rfl⟩

@[simp, grind =]
theorem distancePolySpace_zero_var (s : ℕ) :
    distancePolySpace R 0 s = Submodule.span R {1} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro p ⟨lam₀, mu, _, rfl⟩
    have hmu : mu = 0 := Subsingleton.elim mu 0
    subst hmu
    rcases lam₀ with _ | lam₀
    · simp only [pow_zero, monomial_zero', map_one, mul_one]
      exact Submodule.subset_span rfl
    · simp only [sqNormPoly_zero, zero_pow (Nat.succ_ne_zero _), zero_mul, SetLike.mem_coe]
      exact Submodule.zero_mem _
  · rintro _ rfl
    exact Submodule.subset_span ⟨0, 0, Nat.zero_le s, by simp⟩

@[simp, grind =]
theorem distancePolySpace_zero_deg (d : ℕ) :
    distancePolySpace R d 0 = Submodule.span R {1} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro p ⟨lam₀, mu, hdeg, rfl⟩
    have hlam : lam₀ = 0 := by omega
    have hmu0 : mu.degree = 0 := by omega
    have hmu : mu = 0 := by
      rw [Finsupp.degree_eq_sum] at hmu0
      exact Finsupp.ext fun i ↦ Finset.sum_eq_zero_iff.mp hmu0 i (Finset.mem_univ i)
    subst hlam hmu
    simp only [pow_zero, monomial_zero', map_one, one_mul]
    exact Submodule.subset_span rfl
  · rintro _ rfl
    exact Submodule.subset_span ⟨0, 0, le_rfl, by simp⟩

/-- The constant polynomial `1` belongs to `distancePolySpace R d s` for all `d, s`. -/
theorem one_mem_distancePolySpace (d s : ℕ) :
    (1 : MvPolynomial (Fin d) R) ∈ distancePolySpace R d s :=
  Submodule.subset_span ⟨0, 0, Nat.zero_le s, by simp⟩

/-- Every scalar multiple of a monomial of degree at most `s` lies in `distancePolySpace R d s`. -/
theorem monomial_mem_distancePolySpace {d s : ℕ} {mu : Fin d →₀ ℕ} (h : mu.degree ≤ s) (r : R) :
    monomial mu r ∈ distancePolySpace R d s := by
  rw [← mul_one r, ← smul_eq_mul, ← smul_monomial]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, mu, by simpa using h, by simp⟩)

/-- Every polynomial of total degree at most `s` belongs to `distancePolySpace R d s`. -/
theorem restrictTotalDegree_le_distancePolySpace (d s : ℕ) :
    restrictTotalDegree (Fin d) R s ≤ distancePolySpace R d s := by
  rw [restrictTotalDegree_eq_span, Submodule.span_le]
  rintro _ ⟨mu, hmu, rfl⟩
  exact monomial_mem_distancePolySpace R hmu 1

/-- Every polynomial in `distancePolySpace R d s` has total degree at most `2 * s`. -/
theorem distancePolySpace_le_restrictTotalDegree_two_mul (d s : ℕ) :
    distancePolySpace R d s ≤ restrictTotalDegree (Fin d) R (2 * s) := by
  rw [distancePolySpace_def, Submodule.span_le]
  rintro p ⟨lam₀, mu, hdeg, rfl⟩
  rw [SetLike.mem_coe, mem_restrictTotalDegree]
  have hmu_td : (monomial mu (1 : R)).totalDegree ≤ mu.degree :=
    (mem_restrictTotalDegree (Fin d) mu.degree _).mp (monomial_mem_restrictTotalDegree le_rfl 1)
  calc
    (sqNormPoly R d ^ lam₀ * monomial mu 1).totalDegree
      ≤ (sqNormPoly R d ^ lam₀).totalDegree + (monomial mu (1 : R)).totalDegree :=
          totalDegree_mul _ _
    _ ≤ lam₀ * (sqNormPoly R d).totalDegree + mu.degree := by
          gcongr
          exact totalDegree_pow _ _
    _ ≤ lam₀ * 2 + mu.degree := by
          gcongr
          exact (isHomogeneous_sqNormPoly R d).totalDegree_le
    _ ≤ 2 * s := by omega

/-- Multiplication by any coordinate variable `X i` maps `distancePolySpace R d t` into
`distancePolySpace R d (t + 1)`. -/
theorem X_mul_mem_distancePolySpace {d t : ℕ} (i : Fin d) {p : MvPolynomial (Fin d) R}
    (hp : p ∈ distancePolySpace R d t) :
    X i * p ∈ distancePolySpace R d (t + 1) := by
  rw [distancePolySpace_def] at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨lam₀, mu, hdeg, rfl⟩
    have hmul : X i * (sqNormPoly R d ^ lam₀ * monomial mu (1 : R)) =
        sqNormPoly R d ^ lam₀ * monomial (mu + Finsupp.single i 1) 1 := by
      have hX : X i = monomial (Finsupp.single i 1) (1 : R) := by
        rw [← one_mul (X i), ← C_1, C_mul_X_eq_monomial]
      rw [hX, mul_left_comm, monomial_mul_monomial, mul_one, add_comm mu]
    rw [hmul]
    refine Submodule.subset_span ⟨lam₀, mu + Finsupp.single i 1, ?_, rfl⟩
    rw [map_add, Finsupp.degree_single]
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- Multiplication by `sqNormPoly R d` maps `distancePolySpace R d t` into
`distancePolySpace R d (t + 1)`. -/
theorem sqNormPoly_mul_mem_distancePolySpace {d t : ℕ} {p : MvPolynomial (Fin d) R}
    (hp : p ∈ distancePolySpace R d t) :
    sqNormPoly R d * p ∈ distancePolySpace R d (t + 1) := by
  rw [distancePolySpace_def] at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨lam₀, mu, hdeg, rfl⟩
    rw [← mul_assoc, ← pow_succ']
    exact Submodule.subset_span ⟨lam₀ + 1, mu, by omega, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

end Basic

section RingClosure

variable {R : Type*} [CommRing R]

/-- Multiplication by any constant polynomial `C r` preserves `distancePolySpace R d t`. -/
theorem C_mul_mem_distancePolySpace {d t : ℕ} (r : R) {p : MvPolynomial (Fin d) R}
    (hp : p ∈ distancePolySpace R d t) :
    C r * p ∈ distancePolySpace R d t := by
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ r hp

/-- Multiplication by any shifted squared-distance factor `∑ i, (X i - C (x i)) ^ 2 - C a` maps
`distancePolySpace R d t` into `distancePolySpace R d (t + 1)`. -/
theorem sqDiff_sub_C_mul_mem_distancePolySpace {d t : ℕ} (x : Fin d → R) (a : R)
    {p : MvPolynomial (Fin d) R} (hp : p ∈ distancePolySpace R d t) :
    (∑ i : Fin d, (X i - C (x i)) ^ 2 - C a) * p ∈ distancePolySpace R d (t + 1) := by
  have hexp : ∑ i : Fin d, (X i - C (x i)) ^ 2 - C a =
      sqNormPoly R d - ∑ i : Fin d, C (2 * x i) * X i + C (∑ i : Fin d, x i ^ 2 - a) := by
    have hpt : ∀ i : Fin d, (X i - C (x i)) ^ 2 =
        (X i) ^ 2 - C (2 * x i) * X i + C (x i ^ 2) := fun i ↦ by
      rw [map_mul, map_ofNat, map_pow]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, map_sub, map_sum, sqNormPoly]
    ring
  rw [hexp, add_mul, sub_mul, Finset.sum_mul]
  refine add_mem (sub_mem (sqNormPoly_mul_mem_distancePolySpace R hp) ?_) ?_
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [mul_assoc]
    exact C_mul_mem_distancePolySpace _ (X_mul_mem_distancePolySpace R i hp)
  · exact C_mul_mem_distancePolySpace _ (distancePolySpace_mono R d (Nat.le_succ t) hp)

/-- Any $m$-fold distance-factor product $\prod_{k \in t} (\sum_{i=1}^d (X_i - x_i)^2 - a_k)$ lies
in `distancePolySpace R d t.card`. -/
theorem prod_sqDiff_sub_C_mem_distancePolySpace {ι : Type*} (d : ℕ)
    (x : Fin d → R) (a : ι → R) (t : Finset ι) :
    ∏ k ∈ t, (∑ i : Fin d, (X i - C (x i)) ^ 2 - C (a k)) ∈ distancePolySpace R d t.card := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty]
    exact one_mem_distancePolySpace R d 0
  | insert k t hkt ih =>
    rw [Finset.prod_insert hkt, Finset.card_insert_of_notMem hkt]
    exact sqDiff_sub_C_mul_mem_distancePolySpace x (a k) ih

/-- Evaluating `∑ i, (X i - C (f (x i))) ^ 2` at the image of `y : EuclideanSpace ℝ (Fin d)` under
a ring homomorphism `f : ℝ →+* R'` produces `f (‖y - x‖ ^ 2)`. -/
theorem eval_sqDiff_of_euclideanSpace {d : ℕ} (R' : Type*) [CommRing R'] (f : ℝ →+* R')
    (x y : EuclideanSpace ℝ (Fin d)) :
    eval (fun i ↦ f (y i)) (∑ i : Fin d, (X i - C (f (x i))) ^ 2) = f (‖y - x‖ ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [PiLp.sub_apply]

end RingClosure

section Decomposition

variable (R : Type*) [CommSemiring R]

/-- The $k$-th shifted homogeneous slice $\xi_0^{k+1} \cdot H_{s - (k+1)}$ inside
`distancePolySpace R d s`. -/
noncomputable def distancePolySlice (d s : ℕ) (k : Fin s) :
    Submodule R (MvPolynomial (Fin d) R) :=
  (homogeneousSubmodule (Fin d) R (s - (k.val + 1))).map
    (LinearMap.mulLeft R (sqNormPoly R d ^ (k.val + 1)))

theorem distancePolySlice_def (d s : ℕ) (k : Fin s) :
    distancePolySlice R d s k =
      (homogeneousSubmodule (Fin d) R (s - (k.val + 1))).map
        (LinearMap.mulLeft R (sqNormPoly R d ^ (k.val + 1))) := rfl

@[simp, grind =]
theorem mem_distancePolySlice_iff {d s : ℕ} {k : Fin s} {p : MvPolynomial (Fin d) R} :
    p ∈ distancePolySlice R d s k ↔
      ∃ q : MvPolynomial (Fin d) R,
        q.IsHomogeneous (s - (k.val + 1)) ∧ sqNormPoly R d ^ (k.val + 1) * q = p := by
  simp [distancePolySlice_def, mem_homogeneousSubmodule]

/-- Every shifted slice `distancePolySlice R d s k` is homogeneous of degree `s + (k + 1)`. -/
theorem distancePolySlice_le_homogeneousSubmodule (d s : ℕ) (k : Fin s) :
    distancePolySlice R d s k ≤ homogeneousSubmodule (Fin d) R (s + (k.val + 1)) := by
  rintro p hp
  rcases (mem_distancePolySlice_iff R).mp hp with ⟨q, hq, rfl⟩
  rw [mem_homogeneousSubmodule]
  have hpow : (sqNormPoly R d ^ (k.val + 1)).IsHomogeneous (2 * (k.val + 1)) := by
    simpa [smul_eq_mul, Nat.mul_comm] using (isHomogeneous_sqNormPoly R d).pow (k.val + 1)
  have hmul := hpow.mul hq
  rwa [show 2 * (k.val + 1) + (s - (k.val + 1)) = s + (k.val + 1) by omega] at hmul

private lemma mul_sqNormPoly_pow_mem_of_mem_homogeneous {d n k : ℕ}
    {S : Submodule R (MvPolynomial (Fin d) R)}
    (hmem : ∀ nu : Fin d →₀ ℕ, nu.degree = n →
      sqNormPoly R d ^ k * monomial nu (1 : R) ∈ S)
    {q : MvPolynomial (Fin d) R} (hq : q ∈ homogeneousSubmodule (Fin d) R n) :
    sqNormPoly R d ^ k * q ∈ S := by
  rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single] at hq
  have hq_span : q ∈ Submodule.span R
      ((monomial · (1 : R)) '' {nu : Fin d →₀ ℕ | nu.degree = n}) := by
    convert hq using 2
    ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, MvPolynomial.single_eq_monomial]
  clear hq
  induction hq_span using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨nu, hnu, rfl⟩
    exact hmem nu hnu
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- Canonical decomposition of `distancePolySpace R d s` as the join of
`restrictTotalDegree (Fin d) R s` and all shifted homogeneous slices `distancePolySlice R d s k`. -/
theorem distancePolySpace_eq_sup_iSup (d s : ℕ) :
    distancePolySpace R d s =
      restrictTotalDegree (Fin d) R s ⊔ ⨆ k : Fin s, distancePolySlice R d s k := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (sup_le (restrictTotalDegree_le_distancePolySpace R d s) (iSup_le fun k p hp ↦ ?_))
  · rintro p ⟨lam₀, mu, hdeg, rfl⟩
    have hhom : (sqNormPoly R d ^ lam₀ * monomial mu 1).IsHomogeneous (2 * lam₀ + mu.degree) := by
      have h1 : (sqNormPoly R d ^ lam₀).IsHomogeneous (2 * lam₀) := by
        simpa [smul_eq_mul, Nat.mul_comm] using (isHomogeneous_sqNormPoly R d).pow lam₀
      exact h1.mul (isHomogeneous_monomial _ (rfl : mu.degree = mu.degree))
    by_cases hle : 2 * lam₀ + mu.degree ≤ s
    · refine SetLike.mem_coe.mpr (Submodule.mem_sup_left ?_)
      exact homogeneousSubmodule_le_restrictTotalDegree (Fin d) R hle
        ((mem_homogeneousSubmodule _ _).mpr hhom)
    · push Not at hle
      set t : ℕ := 2 * lam₀ + mu.degree - s
      have ht_pos : 0 < t := by omega
      have ht_le_lam : t ≤ lam₀ := by omega
      have ht_le_s : t ≤ s := by omega
      let k : Fin s := ⟨t - 1, by omega⟩
      have hk_eq : k.val + 1 = t := by simp [k]; omega
      have hsplit : sqNormPoly R d ^ lam₀ * monomial mu (1 : R) =
          sqNormPoly R d ^ (k.val + 1) * (sqNormPoly R d ^ (lam₀ - t) * monomial mu 1) := by
        rw [hk_eq, ← mul_assoc, ← pow_add, show t + (lam₀ - t) = lam₀ by omega]
      rw [hsplit]
      refine SetLike.mem_coe.mpr (Submodule.mem_sup_right ?_)
      refine Submodule.mem_iSup_of_mem k ((mem_distancePolySlice_iff R).mpr
        ⟨sqNormPoly R d ^ (lam₀ - t) * monomial mu 1, ?_, rfl⟩)
      have h1 : (sqNormPoly R d ^ (lam₀ - t)).IsHomogeneous (2 * (lam₀ - t)) := by
        simpa [smul_eq_mul, Nat.mul_comm] using (isHomogeneous_sqNormPoly R d).pow (lam₀ - t)
      have hdeg_q : 2 * (lam₀ - t) + mu.degree = s - (k.val + 1) := by omega
      simpa [hdeg_q] using h1.mul (isHomogeneous_monomial _ (rfl : mu.degree = mu.degree))
  · rcases (mem_distancePolySlice_iff R).mp hp with ⟨q, hq, hqp⟩
    rw [← hqp]
    exact mul_sqNormPoly_pow_mem_of_mem_homogeneous R (S := distancePolySpace R d s)
      (fun nu hnu ↦ Submodule.subset_span ⟨k.val + 1, nu, by omega, rfl⟩)
      ((mem_homogeneousSubmodule _ _).mpr hq)

/-- Indexed family combining `restrictTotalDegree (Fin d) R s` (`none`) with the shifted
homogeneous slices `distancePolySlice R d s k` (`some k`). -/
noncomputable def distancePolyOptionFamily (d s : ℕ) :
    Option (Fin s) → Submodule R (MvPolynomial (Fin d) R)
  | none => restrictTotalDegree (Fin d) R s
  | some k => distancePolySlice R d s k

theorem distancePolyOptionFamily_def (d s : ℕ) (i : Option (Fin s)) :
    distancePolyOptionFamily R d s i =
      i.elim (restrictTotalDegree (Fin d) R s) (distancePolySlice R d s) := by
  cases i <;> rfl

@[simp, grind =]
theorem distancePolyOptionFamily_none (d s : ℕ) :
    distancePolyOptionFamily R d s none = restrictTotalDegree (Fin d) R s := rfl

@[simp, grind =]
theorem distancePolyOptionFamily_some (d s : ℕ) (k : Fin s) :
    distancePolyOptionFamily R d s (some k) = distancePolySlice R d s k := rfl

/-- Decomposition of `distancePolySpace R d s` as the supremum of `distancePolyOptionFamily R d s`
indexed by `Option (Fin s)`. -/
theorem distancePolySpace_eq_iSup_option (d s : ℕ) :
    distancePolySpace R d s = ⨆ i : Option (Fin s), distancePolyOptionFamily R d s i := by
  rw [distancePolySpace_eq_sup_iSup, iSup_option]
  rfl

end Decomposition

section FinrankUpper

variable (R : Type*) [CommSemiring R]

private lemma sum_fin_multichoose_rev (d s : ℕ) (hs : 0 < s) :
    ∑ k : Fin s, d.multichoose (s - (k.val + 1)) = (d + s - 1).choose (s - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hrev : ∑ k : Fin (m + 1), d.multichoose (m + 1 - (k.val + 1)) =
      ∑ j ∈ Finset.range (m + 1), d.multichoose j := by
    rw [← Fin.sum_univ_eq_sum_range (f := fun j ↦ d.multichoose j)]
    refine Finset.sum_equiv Fin.revPerm (fun _ ↦ by simp) fun k _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
  rw [hrev, Nat.sum_range_multichoose, Nat.add_succ_sub_one, Nat.succ_sub_one, Nat.add_comm m d,
    Nat.choose_symm_add]

private noncomputable def distancePolySurjection (d s : ℕ) :
    (restrictTotalDegree (Fin d) R s ×
        ((k : Fin s) → homogeneousSubmodule (Fin d) R (s - (k.val + 1)))) →ₗ[R]
      MvPolynomial (Fin d) R where
  toFun x := x.1.val + ∑ k : Fin s, sqNormPoly R d ^ (k.val + 1) * (x.2 k).val
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp [smul_add, Finset.smul_sum]

private lemma range_distancePolySurjection (d s : ℕ) :
    LinearMap.range (distancePolySurjection R d s) = distancePolySpace R d s := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [distancePolySpace_eq_sup_iSup]
    refine SetLike.mem_coe.mpr (Submodule.add_mem _ (Submodule.mem_sup_left x.1.property)
      (Submodule.mem_sup_right (Submodule.sum_mem _ fun k _ ↦
        Submodule.mem_iSup_of_mem k ((mem_distancePolySlice_iff R).mpr
          ⟨(x.2 k).val, (mem_homogeneousSubmodule _ _).mp (x.2 k).property, rfl⟩))))
  · rw [distancePolySpace_eq_sup_iSup]
    refine sup_le ?_ (iSup_le fun k p hp ↦ ?_)
    · intro p hp
      refine ⟨(⟨p, hp⟩, 0), ?_⟩
      simp [distancePolySurjection]
    · rcases (mem_distancePolySlice_iff R).mp hp with ⟨q, hq, hqp⟩
      rw [← hqp]
      refine ⟨(0, Pi.single k ⟨q, (mem_homogeneousSubmodule _ _).mpr hq⟩), ?_⟩
      dsimp only [distancePolySurjection, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.coe_zero, zero_add,
        Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp

private lemma distancePolySlice_range_eq {d s : ℕ} (k : Fin s) :
    LinearMap.range ((LinearMap.mulLeft R (sqNormPoly R d ^ (k.val + 1))).comp
      (homogeneousSubmodule (Fin d) R (s - (k.val + 1))).subtype) =
      distancePolySlice R d s k := by
  ext p
  simp [distancePolySlice_def]

/-- Every shifted homogeneous slice `distancePolySlice R d s k` is a finitely generated `R`-module
over any commutative semiring `R`. -/
instance distancePolySlice_moduleFinite (d s : ℕ) (k : Fin s) :
    Module.Finite R (distancePolySlice R d s k) := by
  classical
  exact Module.Finite.equiv (LinearEquiv.ofEq _ _ (distancePolySlice_range_eq R k))

/-- Every summand `distancePolyOptionFamily R d s i` is a finitely generated `R`-module over any
commutative semiring `R`. -/
instance distancePolyOptionFamily_moduleFinite (d s : ℕ) (i : Option (Fin s)) :
    Module.Finite R (distancePolyOptionFamily R d s i) := by
  cases i with
  | none =>
    exact Module.Finite.of_basis (basisRestrictTotalDegree (Fin d) R s)
  | some k =>
    exact distancePolySlice_moduleFinite R d s k

/-- `distancePolySpace R d s` is a finitely generated `R`-module over any commutative semiring
`R`. -/
instance distancePolySpace_moduleFinite (d s : ℕ) :
    Module.Finite R (distancePolySpace R d s) := by
  classical
  have : Module.Finite R (restrictTotalDegree (Fin d) R s) :=
    Module.Finite.of_basis (basisRestrictTotalDegree (Fin d) R s)
  exact Module.Finite.equiv
    (LinearEquiv.ofEq _ _ (range_distancePolySurjection R d s))

/-- Unconditional upper bound on the rank of $P_s(R, d)$ over any commutative semiring with
`StrongRankCondition` (in particular over any commutative ring with `Nontrivial R`, and over any
field), valid for all $d, s \in \mathbb{N}$ without positivity assumptions. -/
theorem finrank_distancePolySpace_le [StrongRankCondition R]
    (d s : ℕ) :
    finrank R (distancePolySpace R d s) ≤ (d + s).choose s + (d + s - 1).choose (s - 1) := by
  by_cases hs : s = 0
  · subst hs
    rw [distancePolySpace_zero_deg]
    refine (finrank_span_le_ncard ({(1 : MvPolynomial (Fin d) R)} : Set _)
      (Set.finite_singleton _)).trans ?_
    simp
  · classical
    have : Module.Free R (restrictTotalDegree (Fin d) R s) :=
      Module.Free.of_basis (basisRestrictTotalDegree (Fin d) R s)
    have : Module.Finite R (restrictTotalDegree (Fin d) R s) :=
      Module.Finite.of_basis (basisRestrictTotalDegree (Fin d) R s)
    rw [← range_distancePolySurjection R d s]
    calc
      finrank R (LinearMap.range (distancePolySurjection R d s))
        ≤ finrank R (restrictTotalDegree (Fin d) R s ×
            ((k : Fin s) → homogeneousSubmodule (Fin d) R (s - (k.val + 1)))) :=
          LinearMap.finrank_range_le (distancePolySurjection R d s)
      _ = finrank R (restrictTotalDegree (Fin d) R s) +
          ∑ k : Fin s, finrank R (homogeneousSubmodule (Fin d) R (s - (k.val + 1))) := by
          rw [Module.finrank_prod, Module.finrank_pi_fintype]
      _ = (d + s).choose s + (d + s - 1).choose (s - 1) := by
          rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin, Nat.add_comm s d,
            Nat.choose_symm_add]
          congr 1
          simp_rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
          exact sum_fin_multichoose_rev d s (Nat.pos_of_ne_zero hs)

end FinrankUpper

section DirectSum

variable (R : Type*) [CommRing R]

/-- The family `distancePolyOptionFamily R d s` is submodule-independent (`iSupIndep`) over any
commutative ring `R`. -/
theorem iSupIndep_distancePolyOptionFamily (d s : ℕ) :
    iSupIndep (distancePolyOptionFamily R d s) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro T f hf hsum
  have hg : ∀ k : Fin s, some k ∈ T → f (some k) = 0 := by
    intro k hk
    have hcomp := congrArg (homogeneousComponent (s + (k.val + 1))) hsum
    rw [map_sum, map_zero] at hcomp
    have hterm : ∀ i ∈ T, homogeneousComponent (s + (k.val + 1)) (f i) =
        if i = some k then f (some k) else 0 := by
      rintro (⟨_⟩ | j) hi
      · simp only [reduceCtorEq, ↓reduceIte]
        have hlt : (f none).totalDegree < s + (k.val + 1) := by
          have hmem := (mem_restrictTotalDegree (Fin d) s _).mp (hf none hi)
          omega
        exact homogeneousComponent_eq_zero (s + (k.val + 1)) (f none) hlt
      · have hhom := distancePolySlice_le_homogeneousSubmodule R d s j (hf (some j) hi)
        rw [homogeneousComponent_of_mem hhom]
        by_cases hjk : j = k
        · subst hjk
          simp
        · rw [ite_eq_right (by omega : s + (k.val + 1) ≠ s + (j.val + 1)),
            ite_eq_right (by simp [hjk])]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcomp
    simpa [hk] using hcomp
  have hnone : none ∈ T → f none = 0 := by
    intro hmem
    have hrest : ∀ i ∈ T, i ≠ none → f i = 0 := by
      rintro (⟨_⟩ | k) hi hne
      · exact absurd rfl hne
      · exact hg k hi
    rw [Finset.sum_eq_single none (fun i hi hne ↦ hrest i hi hne)
      (fun h ↦ absurd hmem h)] at hsum
    exact hsum
  rintro (⟨_⟩ | k) hi
  · exact hnone hi
  · exact hg k hi

/-- Over any commutative ring `R`, `distancePolySpace R d s` decomposes as the internal direct
sum of the restricted family `distancePolyOptionFamily R d s`. -/
theorem isInternal_distancePolyOptionFamily (d s : ℕ) :
    DirectSum.IsInternal (fun i : Option (Fin s) ↦
      (distancePolyOptionFamily R d s i).comap (distancePolySpace R d s).subtype) := by
  classical
  let p := distancePolySpace R d s
  have hp : ∀ i : Option (Fin s), distancePolyOptionFamily R d s i ≤ p := fun i ↦ by
    change distancePolyOptionFamily R d s i ≤ distancePolySpace R d s
    rw [distancePolySpace_eq_iSup_option]
    exact le_iSup _ i
  have htop : (⨆ i : Option (Fin s), (distancePolyOptionFamily R d s i).comap p.subtype) = ⊤ := by
    apply Submodule.map_injective_of_injective p.injective_subtype
    rw [Submodule.map_iSup]
    simp only [Submodule.map_comap_subtype, inf_of_le_right (hp _)]
    change (⨆ i : Option (Fin s), distancePolyOptionFamily R d s i) =
      Submodule.map (distancePolySpace R d s).subtype ⊤
    rw [← distancePolySpace_eq_iSup_option, Submodule.map_top, Submodule.range_subtype]
  have hind : iSupIndep (fun i : Option (Fin s) ↦
      (distancePolyOptionFamily R d s i).comap p.subtype) := by
    let e : Submodule R p ≃o Set.Iic p := p.mapIic
    have hcomp : (e ∘ fun i : Option (Fin s) ↦
        (distancePolyOptionFamily R d s i).comap p.subtype) =
        fun i ↦ ⟨distancePolyOptionFamily R d s i, hp i⟩ := by
      ext i m
      change m ∈ ((distancePolyOptionFamily R d s i).comap p.subtype).map p.subtype ↔ _
      rw [Submodule.map_comap_subtype, inf_of_le_right (hp i)]
    rw [← iSupIndep_map_orderIso_iff e, hcomp]
    exact .of_coe_Iic_comp (iSupIndep_distancePolyOptionFamily R d s)
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

end DirectSum

section FinrankExact

variable (R : Type*) [CommRing R] [IsDomain R]

/-- In positive dimension `0 < d` over an integral domain `R`, each shifted slice
`distancePolySlice R d s k` is a free `R`-module. -/
theorem distancePolySlice_free {d s : ℕ} (hd : 0 < d) (k : Fin s) :
    Free R (distancePolySlice R d s k) := by
  let e : homogeneousSubmodule (Fin d) R (s - (k.val + 1)) ≃ₗ[R] distancePolySlice R d s k :=
    (LinearEquiv.ofInjective _ (fun ⟨p, _⟩ ⟨q, _⟩ hpq ↦ Subtype.ext <|
      mul_left_cancel₀ (pow_ne_zero _ (sqNormPoly_ne_zero R hd)) hpq)).trans
      (LinearEquiv.ofEq _ _ (distancePolySlice_range_eq R k))
  exact Free.of_equiv e

/-- In positive dimension `0 < d` over an integral domain `R`, every summand
`distancePolyOptionFamily R d s i` is a free `R`-module. -/
theorem distancePolyOptionFamily_free {d s : ℕ} (hd : 0 < d) (i : Option (Fin s)) :
    Free R (distancePolyOptionFamily R d s i) := by
  rcases i with ⟨_⟩ | k
  · exact Free.of_basis (basisRestrictTotalDegree (Fin d) R s)
  · exact distancePolySlice_free R hd k

/-- Exact rank of $P_s(R, d)$ for $d > 0$ and $s > 0$ over any integral domain `R`:
$\dim_R P_s(R, d) = \binom{d + s}{s} + \binom{d + s - 1}{s - 1}$. -/
theorem finrank_distancePolySpace_of_pos {d s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    finrank R (distancePolySpace R d s) = (d + s).choose s + (d + s - 1).choose (s - 1) := by
  classical
  have : ∀ i : Option (Fin s), Free R (distancePolyOptionFamily R d s i) :=
    fun i ↦ distancePolyOptionFamily_free R hd i
  rw [distancePolySpace_eq_iSup_option,
    TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (iSupIndep_distancePolyOptionFamily R d s),
    Fintype.sum_option]
  have h0 : finrank R (distancePolyOptionFamily R d s none) = (d + s).choose s := by
    rw [distancePolyOptionFamily_none, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
      Nat.add_comm s d, Nat.choose_symm_add]
  have h1 : ∀ k : Fin s, finrank R (distancePolyOptionFamily R d s (some k)) =
      d.multichoose (s - (k.val + 1)) := fun k ↦ by
    let e : homogeneousSubmodule (Fin d) R (s - (k.val + 1)) ≃ₗ[R]
        distancePolyOptionFamily R d s (some k) :=
      (LinearEquiv.ofInjective _ (fun ⟨p, _⟩ ⟨q, _⟩ hpq ↦ Subtype.ext <|
        mul_left_cancel₀ (pow_ne_zero _ (sqNormPoly_ne_zero R hd)) hpq)).trans
        (LinearEquiv.ofEq _ _ (distancePolySlice_range_eq R k))
    rw [← e.finrank_eq, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
  rw [h0]
  simp_rw [h1]
  rw [sum_fin_multichoose_rev d s hs]

/-- Exact rank of $P_s(R, d)$ over any integral domain `R`: `1` when $d = 0 \lor s = 0$, and
$\binom{d + s}{s} + \binom{d + s - 1}{s - 1}$ when $d > 0$ and $s > 0$. -/
theorem finrank_distancePolySpace (d s : ℕ) :
    finrank R (distancePolySpace R d s) =
      if d = 0 ∨ s = 0 then 1 else (d + s).choose s + (d + s - 1).choose (s - 1) := by
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [distancePolySpace_zero_var]
      exact (LinearEquiv.toSpanNonzeroSingleton R (MvPolynomial (Fin 0) R)
        1 one_ne_zero).finrank_eq.symm.trans (finrank_self R)
    · rw [distancePolySpace_zero_deg]
      exact (LinearEquiv.toSpanNonzeroSingleton R (MvPolynomial (Fin d) R)
        1 one_ne_zero).finrank_eq.symm.trans (finrank_self R)
  · push Not at h
    exact finrank_distancePolySpace_of_pos R (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)

end FinrankExact

end EuclideanGeometry
