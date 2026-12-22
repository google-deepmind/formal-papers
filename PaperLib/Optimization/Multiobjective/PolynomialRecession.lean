/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.AsymptoticCone
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polynomial Recession, Euclidean Coefficient Spaces, and Sequential Asymptotic Cones

This module develops the recession polynomial (leading homogeneous part) of multivariate
polynomials, asymptotic division-by-power limit theorems over `ℝ`, the Euclidean `ℓ₂` coefficient
space `MvPolynomial.BoundedDegreePoly` of real polynomials of bounded total degree, Euler's
homogeneous identity for Euclidean Fréchet derivatives and gradients, and sequential/compactness
characterizations of `asymptoticCone ℝ K` in finite-dimensional real normed spaces:

- **Recession polynomials**: `MvPolynomial.recessionPoly p := homogeneousComponent p.totalDegree p`,
  identification `recessionPoly_eq_weightInitialForm_one` with `MvPolynomial.weightInitialForm 1`,
  homogeneity, nonvanishing equivalence, degree invariance, scaling homogeneity
  `eval (t • x) (recessionPoly p) = t ^ p.totalDegree * eval x (recessionPoly p)`, vanishing at
  the origin in positive degree, and stability under lower-degree perturbation.
- **Asymptotic limit theorems over `ℝ`**: sequential and filter-general convergence of
  `eval (x k) (pSeq k) / (t k) ^ d` to `eval v (homogeneousComponent d p)` when `t → +∞`,
  `(t k)⁻¹ • x k → v`, and `pSeq → p` coefficientwise with uniformly bounded degree `≤ d`,
  yielding the constant-polynomial recession limit, the Definition-style `t • x` ray limit,
  joint polynomial-point convergence, and homogeneous-component stability.
- **Euclidean coefficient space `BoundedDegreePoly σ d`**: bundled polynomials of total degree at
  most `d` over `ℝ`, equipped with canonical `AddCommGroup`, `Module ℝ`, finite-dimensional `ℓ₂`
  coefficient `NormedAddCommGroup` / `InnerProductSpace ℝ` / `ProperSpace` structure (via
  `EuclideanSpace ℝ {m : σ →₀ ℕ // m.degree ≤ d}`), exact dimension `(d + |σ| choose |σ|)`,
  coefficientwise convergence equivalence, joint continuity of evaluation, and openness of the
  maximal-degree locus `{p | p.toPoly.totalDegree = d}`.
- **Euclidean Euler identities**: `MvPolynomial.hasFDerivAt_eval_euclidean`,
  `MvPolynomial.differentiable_eval_euclidean`, `MvPolynomial.fderiv_eval_isHomogeneous_self`,
  `MvPolynomial.fderiv_eval_recessionPoly_self`, and
  `MvPolynomial.inner_gradient_eval_recessionPoly_self`.
- **Sequential asymptotic cones and boundedness**:
  `Multiobjective.mem_asymptoticCone_iff_exists_seq`,
  `Multiobjective.exists_unit_asymptotic_dir_of_not_isBounded`, and
  `Multiobjective.isBounded_iff_asymptoticCone_eq_singleton_zero`.

## Main declarations

- `MvPolynomial.recessionPoly`, `MvPolynomial.recessionPoly_eq_weightInitialForm_one`,
  `MvPolynomial.isHomogeneous_recessionPoly`, `MvPolynomial.recessionPoly_ne_zero_iff`,
  `MvPolynomial.totalDegree_recessionPoly`, `MvPolynomial.recessionPoly_eq_self_of_isHomogeneous`,
  `MvPolynomial.eval_recessionPoly_smul`, `MvPolynomial.recessionPoly_add_of_totalDegree_lt`.
- `MvPolynomial.tendsto_eval_div_pow_homogeneousComponent`,
  `MvPolynomial.tendsto_eval_div_pow_recessionPoly`,
  `MvPolynomial.tendsto_eval_smul_div_pow_recessionPoly`, `MvPolynomial.tendsto_eval_seq`,
  `MvPolynomial.tendsto_eval_homogeneousComponent_div_pow`.
- `MvPolynomial.BoundedDegreePoly`, `MvPolynomial.BoundedDegreePoly.norm_eq_sqrt_sum_sq`,
  `MvPolynomial.BoundedDegreePoly.tendsto_iff_coeff`,
  `MvPolynomial.BoundedDegreePoly.continuous_coeff`,
  `MvPolynomial.BoundedDegreePoly.continuous_eval`,
  `MvPolynomial.BoundedDegreePoly.isOpen_totalDegree_eq`,
  `MvPolynomial.BoundedDegreePoly.recessionPoly_eq_homogeneousComponent`.
- `MvPolynomial.hasFDerivAt_eval_euclidean`, `MvPolynomial.differentiable_eval_euclidean`,
  `MvPolynomial.fderiv_eval_isHomogeneous_self`, `MvPolynomial.fderiv_eval_recessionPoly_self`,
  `MvPolynomial.inner_gradient_eval_recessionPoly_self`.
- `Multiobjective.mem_asymptoticCone_iff_exists_seq`,
  `Multiobjective.exists_unit_asymptotic_dir_of_not_isBounded`,
  `Multiobjective.isBounded_iff_asymptoticCone_eq_singleton_zero`.

## References

* Danyang Liu, Rong Hu, Yaping Fang, *Solvability of a Regular Polynomial Vector Optimization
  Problem without Convexity*, arXiv:2101.03739 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace MvPolynomial

/-! ### Recession polynomial (leading homogeneous part) -/

section RecessionPoly

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The recession polynomial (leading homogeneous part) of `p : MvPolynomial σ R`, defined as its
homogeneous component of degree `p.totalDegree`. -/
noncomputable def recessionPoly (p : MvPolynomial σ R) : MvPolynomial σ R :=
  homogeneousComponent p.totalDegree p

/-- Definitional equality for `MvPolynomial.recessionPoly`. -/
theorem recessionPoly_def (p : MvPolynomial σ R) :
    recessionPoly p = homogeneousComponent p.totalDegree p := rfl

/-- Coefficient formula for `MvPolynomial.recessionPoly`. -/
theorem coeff_recessionPoly (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (recessionPoly p).coeff m = if m.degree = p.totalDegree then p.coeff m else 0 :=
  coeff_homogeneousComponent p.totalDegree p m

/-- `recessionPoly p` coincides with the uniform-weight initial form
`MvPolynomial.weightInitialForm 1 p`. -/
theorem recessionPoly_eq_weightInitialForm_one (p : MvPolynomial σ R) :
    recessionPoly p = weightInitialForm 1 p := by
  ext m
  rw [coeff_recessionPoly, coeff_weightInitialForm, weightedTotalDegree_one,
    Finsupp.degree_eq_weight_one]
  rfl

/-- `recessionPoly p` is homogeneous of degree `p.totalDegree`. -/
theorem isHomogeneous_recessionPoly (p : MvPolynomial σ R) :
    (recessionPoly p).IsHomogeneous p.totalDegree :=
  homogeneousComponent_isHomogeneous p.totalDegree p

/-- The recession polynomial of `0` is `0`. -/
@[simp]
theorem recessionPoly_zero : recessionPoly (0 : MvPolynomial σ R) = 0 := by
  simp only [recessionPoly_def, totalDegree_zero, map_zero]

/-- A polynomial has nonzero recession polynomial if and only if it is nonzero. -/
theorem recessionPoly_ne_zero_iff {p : MvPolynomial σ R} : recessionPoly p ≠ 0 ↔ p ≠ 0 :=
  ⟨fun h hp ↦ h (hp ▸ recessionPoly_zero),
    fun hp ↦ homogeneousComponent_totalDegree_ne_zero p hp⟩

/-- A polynomial and its recession polynomial vanish simultaneously. -/
@[simp]
theorem recessionPoly_eq_zero_iff {p : MvPolynomial σ R} : recessionPoly p = 0 ↔ p = 0 :=
  not_ne_iff.symm.trans (recessionPoly_ne_zero_iff.not.trans not_ne_iff)

/-- Taking `recessionPoly` preserves `totalDegree`. -/
@[simp]
theorem totalDegree_recessionPoly (p : MvPolynomial σ R) :
    (recessionPoly p).totalDegree = p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (isHomogeneous_recessionPoly p).totalDegree (recessionPoly_ne_zero_iff.mpr hp)

/-- Any nonzero homogeneous polynomial coincides with its own recession polynomial. -/
theorem recessionPoly_eq_self_of_isHomogeneous {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) (h0 : p ≠ 0) : recessionPoly p = p := by
  rw [recessionPoly_def, hp.totalDegree h0, homogeneousComponent_eq_self hp]

/-- Taking `recessionPoly` is idempotent. -/
@[simp]
theorem recessionPoly_recessionPoly (p : MvPolynomial σ R) :
    recessionPoly (recessionPoly p) = recessionPoly p := by
  by_cases hp : p = 0
  · simp [hp]
  · exact recessionPoly_eq_self_of_isHomogeneous
      (isHomogeneous_recessionPoly p) (recessionPoly_ne_zero_iff.mpr hp)

/-- The recession polynomial of a constant `C r` is `C r`. -/
@[simp]
theorem recessionPoly_C (r : R) : recessionPoly (C r : MvPolynomial σ R) = C r := by
  simp [recessionPoly_def]

/-- The recession polynomial of a variable `X i` is `X i`. -/
@[simp]
theorem recessionPoly_X (i : σ) : recessionPoly (X i : MvPolynomial σ R) = X i := by
  by_cases h : (X i : MvPolynomial σ R) = 0
  · simp [h]
  · exact recessionPoly_eq_self_of_isHomogeneous (isHomogeneous_X R i) h

/-- Scaling all variables by `t` multiplies the evaluation of `recessionPoly p` by
`t ^ p.totalDegree`. -/
theorem eval_recessionPoly_smul (p : MvPolynomial σ R) (x : σ → R) (t : R) :
    eval (t • x) (recessionPoly p) = t ^ p.totalDegree * eval x (recessionPoly p) := by
  simpa only [smul_eq_mul] using (isHomogeneous_recessionPoly p).eval_smul t x

/-- In positive total degree, `recessionPoly p` vanishes at the origin. -/
theorem eval_recessionPoly_zero {p : MvPolynomial σ R} (hd : 0 < p.totalDegree) :
    eval 0 (recessionPoly p) = 0 := by
  have hc : (0 : σ → R) = (0 : R) • (0 : σ → R) := by ext; simp
  rw [hc, eval_recessionPoly_smul, zero_pow hd.ne', zero_mul]

/-- Adding a polynomial of strictly smaller total degree preserves `totalDegree`. -/
theorem totalDegree_add_eq_left_of_lt {p q : MvPolynomial σ R}
    (h : q.totalDegree < p.totalDegree) : (p + q).totalDegree = p.totalDegree :=
  totalDegree_add_eq_left_of_totalDegree_lt h

/-- Adding a polynomial of strictly smaller total degree leaves `recessionPoly` unchanged. -/
theorem recessionPoly_add_of_totalDegree_lt {p q : MvPolynomial σ R}
    (h : q.totalDegree < p.totalDegree) : recessionPoly (p + q) = recessionPoly p := by
  rw [recessionPoly_def, totalDegree_add_eq_left_of_lt h, map_add,
    homogeneousComponent_eq_zero _ _ h, add_zero, recessionPoly_def]

end CommSemiring

section CommRing

variable [CommRing R]

private lemma totalDegree_neg_eq (p : MvPolynomial σ R) : (-p).totalDegree = p.totalDegree := by
  simp

/-- Negating a polynomial negates its recession polynomial. -/
@[simp]
theorem recessionPoly_neg (p : MvPolynomial σ R) : recessionPoly (-p) = -recessionPoly p := by
  rw [recessionPoly_def, totalDegree_neg_eq, map_neg, recessionPoly_def]

/-- Subtracting a polynomial of strictly smaller total degree leaves `recessionPoly` unchanged. -/
theorem recessionPoly_sub_of_totalDegree_lt {p q : MvPolynomial σ R}
    (h : q.totalDegree < p.totalDegree) : recessionPoly (p - q) = recessionPoly p := by
  rw [sub_eq_add_neg]
  exact recessionPoly_add_of_totalDegree_lt (by simpa only [totalDegree_neg_eq] using h)

end CommRing

end RecessionPoly

/-! ### Master asymptotic limit theorems over `ℝ` -/

section AsymptoticLimits

private lemma finset_degree_le_exists {σ : Type*} [Finite σ] (d : ℕ) :
    ∃ S : Finset (σ →₀ ℕ), ∀ m : σ →₀ ℕ, m ∈ S ↔ m.degree ≤ d := by
  classical
  have hfin : ({m : σ →₀ ℕ | m.degree ≤ d}).Finite := Finsupp.finite_degree_le d
  exact ⟨hfin.toFinset, fun m ↦ by simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]⟩

private lemma eval_eq_sum_of_totalDegree_le {σ : Type*} [Fintype σ]
    {S : Finset (σ →₀ ℕ)} {d : ℕ} (hS : ∀ m : σ →₀ ℕ, m ∈ S ↔ m.degree ≤ d)
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree ≤ d) (y : σ → ℝ) :
    eval y q = ∑ m ∈ S, q.coeff m * ∏ i : σ, y i ^ m i := by
  rw [eval_eq']
  refine Finset.sum_subset (fun m hm ↦ (hS m).mpr ?_) fun m _ hm ↦ ?_
  · rw [Finsupp.degree_apply]
    exact (le_totalDegree hm).trans hq
  · rw [notMem_support_iff.mp hm, zero_mul]

/-- A coefficientwise limit of polynomials of total degree at most `d` along a nontrivial filter
has total degree at most `d`. -/
theorem totalDegree_le_of_tendsto {σ α : Type*} {l : Filter α} [l.NeBot] {d : ℕ}
    {pSeq : α → MvPolynomial σ ℝ} (hpDeg : ∀ k, (pSeq k).totalDegree ≤ d)
    {p : MvPolynomial σ ℝ}
    (hp : ∀ m : σ →₀ ℕ, Tendsto (fun k ↦ (pSeq k).coeff m) l (𝓝 (p.coeff m))) :
    p.totalDegree ≤ d := by
  refine Finset.sup_le fun m hm ↦ ?_
  by_contra hlt
  push Not at hlt
  have hzero : ∀ k, (pSeq k).coeff m = 0 := fun k ↦
    coeff_eq_zero_of_totalDegree_lt ((hpDeg k).trans_lt hlt)
  have htend0 : Tendsto (fun k ↦ (pSeq k).coeff m) l (𝓝 0) :=
    tendsto_const_nhds.congr (fun k ↦ (hzero k).symm)
  exact mem_support_iff.mp hm (tendsto_nhds_unique (hp m) htend0)

/-- If polynomials `pSeq` of degree at most `d` converge coefficientwise to `p` and points
`xSeq` converge to `v`, then `eval (xSeq k) (pSeq k)` converges to `eval v p`. -/
theorem tendsto_eval_seq {σ α : Type*} [Finite σ] {l : Filter α} {d : ℕ}
    {pSeq : α → MvPolynomial σ ℝ} (hpDeg : ∀ k, (pSeq k).totalDegree ≤ d)
    {p : MvPolynomial σ ℝ}
    (hp : ∀ m : σ →₀ ℕ, Tendsto (fun k ↦ (pSeq k).coeff m) l (𝓝 (p.coeff m)))
    {xSeq : α → (σ → ℝ)} {v : σ → ℝ} (hx : Tendsto xSeq l (𝓝 v)) :
    Tendsto (fun k ↦ eval (xSeq k) (pSeq k)) l (𝓝 (eval v p)) := by
  classical
  cases nonempty_fintype σ
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨S, hS⟩ := finset_degree_le_exists (σ := σ) d
  have hp_deg : p.totalDegree ≤ d := totalDegree_le_of_tendsto hpDeg hp
  rw [eval_eq_sum_of_totalDegree_le hS hp_deg v]
  refine Tendsto.congr (fun k ↦ (eval_eq_sum_of_totalDegree_le hS (hpDeg k) (xSeq k)).symm) ?_
  refine tendsto_finsetSum S fun m _ ↦ (hp m).mul ?_
  refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
  exact ((tendsto_pi_nhds.mp hx) i).pow (m i)

/-- **Master asymptotic limit theorem**: if `pSeq` has total degree at most `d` and converges
coefficientwise to `p`, `t → +∞`, and `(t k)⁻¹ • x k → v`, then
`eval (x k) (pSeq k) / (t k) ^ d → eval v (homogeneousComponent d p)`. -/
theorem tendsto_eval_div_pow_homogeneousComponent {σ α : Type*} [Finite σ] {l : Filter α}
    {d : ℕ} {pSeq : α → MvPolynomial σ ℝ} (hpDeg : ∀ k, (pSeq k).totalDegree ≤ d)
    {p : MvPolynomial σ ℝ}
    (hp : ∀ m : σ →₀ ℕ, Tendsto (fun k ↦ (pSeq k).coeff m) l (𝓝 (p.coeff m)))
    {t : α → ℝ} {x : α → (σ → ℝ)} {v : σ → ℝ} (ht : Tendsto t l atTop)
    (hx : Tendsto (fun k ↦ (t k)⁻¹ • x k) l (𝓝 v)) :
    Tendsto (fun k ↦ eval (x k) (pSeq k) / (t k) ^ d) l
      (𝓝 (eval v (homogeneousComponent d p))) := by
  classical
  cases nonempty_fintype σ
  obtain ⟨S, hS⟩ := finset_degree_le_exists (σ := σ) d
  let u : α → (σ → ℝ) := fun k ↦ (t k)⁻¹ • x k
  have hinv0 : Tendsto (fun k ↦ (t k)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hev_pos : ∀ᶠ k in l, 0 < t k := ht.eventually (eventually_gt_atTop 0)
  have hterm : ∀ m ∈ S,
      Tendsto (fun k ↦ (pSeq k).coeff m * (∏ i : σ, u k i ^ m i) * (t k)⁻¹ ^ (d - m.degree)) l
        (𝓝 (if m.degree = d then p.coeff m * ∏ i : σ, v i ^ m i else 0)) := by
    intro m hm
    have hm_le : m.degree ≤ d := (hS m).mp hm
    have hprod : Tendsto (fun k ↦ ∏ i : σ, u k i ^ m i) l (𝓝 (∏ i : σ, v i ^ m i)) :=
      tendsto_finsetProd Finset.univ fun i _ ↦ ((tendsto_pi_nhds.mp hx) i).pow (m i)
    by_cases hmd : m.degree = d
    · simp only [hmd, Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
      exact (hp m).mul hprod
    · have hsub_pos : 0 < d - m.degree := Nat.sub_pos_of_lt (lt_of_le_of_ne hm_le hmd)
      have hpow0 : Tendsto (fun k ↦ (t k)⁻¹ ^ (d - m.degree)) l (𝓝 0) := by
        simpa [zero_pow hsub_pos.ne'] using hinv0.pow (d - m.degree)
      simpa only [ite_eq_right hmd, mul_zero] using ((hp m).mul hprod).mul hpow0
  have hsum_lim :
      Tendsto (fun k ↦ ∑ m ∈ S,
          (pSeq k).coeff m * (∏ i : σ, u k i ^ m i) * (t k)⁻¹ ^ (d - m.degree)) l
        (𝓝 (∑ m ∈ S, if m.degree = d then p.coeff m * ∏ i : σ, v i ^ m i else 0)) :=
    tendsto_finsetSum S hterm
  have hrhs : (∑ m ∈ S, if m.degree = d then p.coeff m * ∏ i : σ, v i ^ m i else 0) =
      eval v (homogeneousComponent d p) := by
    rw [eval_eq_sum_of_totalDegree_le hS (homogeneousComponent_isHomogeneous d p).totalDegree_le v]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_homogeneousComponent]
    split_ifs <;> simp
  rw [hrhs] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [hev_pos] with k htk
  rw [eval_eq_sum_of_totalDegree_le hS (hpDeg k) (x k), Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m.degree ≤ d := (hS m).mp hm
  have hx_eq : x k = t k • u k := (smul_inv_smul₀ htk.ne' (x k)).symm
  have hprod_eq : (∏ i : σ, x k i ^ m i) =
      t k ^ m.degree * ∏ i : σ, u k i ^ m i := by
    calc (∏ i : σ, x k i ^ m i)
        = ∏ i : σ, (t k * u k i) ^ m i := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi := congrFun hx_eq i
          simpa [Pi.smul_apply, smul_eq_mul] using congrArg (· ^ m i) hi
      _ = ∏ i : σ, (t k ^ m i * u k i ^ m i) := by
          refine Finset.prod_congr rfl fun i _ ↦ mul_pow (t k) (u k i) (m i)
      _ = (∏ i : σ, t k ^ m i) * (∏ i : σ, u k i ^ m i) := Finset.prod_mul_distrib
      _ = t k ^ (∑ i : σ, m i) * ∏ i : σ, u k i ^ m i := by rw [Finset.prod_pow_eq_pow_sum]
      _ = t k ^ m.degree * ∏ i : σ, u k i ^ m i := by rw [Finsupp.degree_eq_sum]
  have hpow_div : t k ^ m.degree / t k ^ d = (t k)⁻¹ ^ (d - m.degree) := by
    have hsplit : t k ^ d = t k ^ m.degree * t k ^ (d - m.degree) := by
      rw [← pow_add, Nat.add_sub_of_le hm_le]
    rw [hsplit, div_mul_eq_div_div, div_self (pow_ne_zero _ htk.ne'), one_div, inv_pow]
  calc (pSeq k).coeff m * (∏ i : σ, u k i ^ m i) * (t k)⁻¹ ^ (d - m.degree)
      = (pSeq k).coeff m * (∏ i : σ, u k i ^ m i) * (t k ^ m.degree / t k ^ d) := by
        rw [hpow_div]
    _ = ((pSeq k).coeff m * (t k ^ m.degree * ∏ i : σ, u k i ^ m i)) / t k ^ d := by ring
    _ = ((pSeq k).coeff m * ∏ i : σ, x k i ^ m i) / t k ^ d := by rw [hprod_eq]

/-- Constant-polynomial asymptotic limit: for any `p : MvPolynomial σ ℝ`, if `t → +∞` and
`(t k)⁻¹ • x k → v`, then `eval (x k) p / (t k) ^ p.totalDegree → eval v (recessionPoly p)`. -/
theorem tendsto_eval_div_pow_recessionPoly {σ α : Type*} [Finite σ] {l : Filter α}
    (p : MvPolynomial σ ℝ) {t : α → ℝ} {x : α → (σ → ℝ)} {v : σ → ℝ}
    (ht : Tendsto t l atTop) (hx : Tendsto (fun k ↦ (t k)⁻¹ • x k) l (𝓝 v)) :
    Tendsto (fun k ↦ eval (x k) p / (t k) ^ p.totalDegree) l (𝓝 (eval v (recessionPoly p))) :=
  tendsto_eval_div_pow_homogeneousComponent (pSeq := fun _ ↦ p) (fun _ ↦ le_rfl)
    (fun _ ↦ tendsto_const_nhds) ht hx

/-- Ray asymptotic limit for `recessionPoly`: as `t → +∞` in `ℝ`,
`eval (t • x) p / t ^ p.totalDegree → eval x (recessionPoly p)`. -/
theorem tendsto_eval_smul_div_pow_recessionPoly {σ : Type*} [Finite σ]
    (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    Tendsto (fun t : ℝ ↦ eval (t • x) p / t ^ p.totalDegree) atTop
      (𝓝 (eval x (recessionPoly p))) := by
  refine tendsto_eval_div_pow_recessionPoly p tendsto_id ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  exact (inv_smul_smul₀ ht x).symm

/-- Asymptotic scaling limit of the `d`-th homogeneous component along a coefficientwise convergent
sequence `pSeq → p`, `t → +∞`, and `(t k)⁻¹ • x k → v`. -/
theorem tendsto_eval_homogeneousComponent_div_pow {σ α : Type*} [Finite σ] {l : Filter α}
    (d : ℕ) {pSeq : α → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ}
    (hp : ∀ m : σ →₀ ℕ, Tendsto (fun k ↦ (pSeq k).coeff m) l (𝓝 (p.coeff m)))
    {t : α → ℝ} {x : α → (σ → ℝ)} {v : σ → ℝ} (ht : Tendsto t l atTop)
    (hx : Tendsto (fun k ↦ (t k)⁻¹ • x k) l (𝓝 v)) :
    Tendsto (fun k ↦ eval (x k) (homogeneousComponent d (pSeq k)) / (t k) ^ d) l
      (𝓝 (eval v (homogeneousComponent d p))) := by
  have hpDeg : ∀ k, (homogeneousComponent d (pSeq k)).totalDegree ≤ d := fun k ↦
    (homogeneousComponent_isHomogeneous d (pSeq k)).totalDegree_le
  have hcoeff : ∀ m : σ →₀ ℕ,
      Tendsto (fun k ↦ (homogeneousComponent d (pSeq k)).coeff m) l
        (𝓝 ((homogeneousComponent d p).coeff m)) := by
    intro m
    simp only [coeff_homogeneousComponent]
    split_ifs with hm
    · exact hp m
    · exact tendsto_const_nhds
  have hid : homogeneousComponent d (homogeneousComponent d p) = homogeneousComponent d p :=
    homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous d p)
  simpa only [hid] using tendsto_eval_div_pow_homogeneousComponent hpDeg hcoeff ht hx

end AsymptoticLimits

/-! ### Euclidean normed space of polynomials of bounded total degree -/

section BoundedDegreePoly

/-- Multivariate real polynomials in variables `σ` of total degree at most `d`. -/
@[ext]
structure BoundedDegreePoly (σ : Type*) (d : ℕ) where
  /-- Underlying multivariate polynomial. -/
  toPoly : MvPolynomial σ ℝ
  /-- Degree upper bound `toPoly.totalDegree ≤ d`. -/
  totalDegree_le : toPoly.totalDegree ≤ d

namespace BoundedDegreePoly

section Algebra

variable {σ : Type*} {d : ℕ}

/-- Smart constructor bundling `p : MvPolynomial σ ℝ` with `hp : p.totalDegree ≤ d`. -/
def ofPoly (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ d) : BoundedDegreePoly σ d := ⟨p, hp⟩

/-- Definitional equality for `BoundedDegreePoly.ofPoly`. -/
theorem ofPoly_def (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ d) :
    ofPoly p hp = ⟨p, hp⟩ := rfl

/-- Underlying polynomial of `BoundedDegreePoly.ofPoly`. -/
@[simp, grind =]
theorem toPoly_ofPoly (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ d) :
    (ofPoly p hp).toPoly = p := rfl

/-- Round-trip identity for `BoundedDegreePoly.ofPoly` and `BoundedDegreePoly.toPoly`. -/
@[simp]
theorem ofPoly_toPoly (p : BoundedDegreePoly σ d) : ofPoly p.toPoly p.totalDegree_le = p := rfl

/-- Injectivity of `BoundedDegreePoly.toPoly`. -/
theorem toPoly_injective : Function.Injective (toPoly : BoundedDegreePoly σ d → MvPolynomial σ ℝ) :=
  fun _ _ h ↦ BoundedDegreePoly.ext h

/-- Zero bounded-degree polynomial. -/
noncomputable instance : Zero (BoundedDegreePoly σ d) := ⟨⟨0, by simp⟩⟩

/-- Addition of bounded-degree polynomials. -/
noncomputable instance : Add (BoundedDegreePoly σ d) :=
  ⟨fun p q ↦ ⟨p.toPoly + q.toPoly,
    (totalDegree_add _ _).trans (max_le p.totalDegree_le q.totalDegree_le)⟩⟩

/-- Negation of a bounded-degree polynomial. -/
noncomputable instance : Neg (BoundedDegreePoly σ d) :=
  ⟨fun p ↦ ⟨-p.toPoly, by simpa only [totalDegree_neg_eq] using p.totalDegree_le⟩⟩

/-- Subtraction of bounded-degree polynomials. -/
noncomputable instance : Sub (BoundedDegreePoly σ d) :=
  ⟨fun p q ↦ ⟨p.toPoly - q.toPoly, by
    rw [sub_eq_add_neg]
    exact (totalDegree_add _ _).trans
      (max_le p.totalDegree_le (by simpa only [totalDegree_neg_eq] using q.totalDegree_le))⟩⟩

/-- Real scalar multiplication on bounded-degree polynomials. -/
noncomputable instance : SMul ℝ (BoundedDegreePoly σ d) :=
  ⟨fun a p ↦ ⟨a • p.toPoly, (totalDegree_smul_le a p.toPoly).trans p.totalDegree_le⟩⟩

/-- Underlying polynomial of `0`. -/
@[simp, grind =]
theorem toPoly_zero : (0 : BoundedDegreePoly σ d).toPoly = 0 := rfl

/-- Underlying polynomial of `p + q`. -/
@[simp, grind =]
theorem toPoly_add (p q : BoundedDegreePoly σ d) : (p + q).toPoly = p.toPoly + q.toPoly := rfl

/-- Underlying polynomial of `-p`. -/
@[simp, grind =]
theorem toPoly_neg (p : BoundedDegreePoly σ d) : (-p).toPoly = -p.toPoly := rfl

/-- Underlying polynomial of `p - q`. -/
@[simp, grind =]
theorem toPoly_sub (p q : BoundedDegreePoly σ d) : (p - q).toPoly = p.toPoly - q.toPoly := rfl

/-- Underlying polynomial of `a • p`. -/
@[simp, grind =]
theorem toPoly_smul (a : ℝ) (p : BoundedDegreePoly σ d) : (a • p).toPoly = a • p.toPoly := rfl

/-- Additive commutative group structure on `BoundedDegreePoly σ d`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BoundedDegreePoly σ d) where
  add_assoc a b c := by ext; simp [add_assoc]
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  neg_add_cancel a := by ext; simp
  sub_eq_add_neg a b := by ext; simp [sub_eq_add_neg]
  add_comm a b := by ext; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `BoundedDegreePoly σ d`. -/
noncomputable instance instModuleReal : Module ℝ (BoundedDegreePoly σ d) where
  one_smul p := by ext; simp
  mul_smul a b p := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a p q := by ext; simp [smul_add]
  add_smul a b p := by ext; simp [add_smul]
  zero_smul p := by ext; simp

/-- Canonical `ℝ`-linear inclusion `BoundedDegreePoly σ d →ₗ[ℝ] MvPolynomial σ ℝ`. -/
noncomputable def toPolyₗ (σ : Type*) (d : ℕ) : BoundedDegreePoly σ d →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun := toPoly
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `BoundedDegreePoly.toPolyₗ`. -/
@[simp]
theorem toPolyₗ_apply (p : BoundedDegreePoly σ d) : toPolyₗ σ d p = p.toPoly := rfl

/-- Canonical `ℝ`-linear equivalence between `BoundedDegreePoly σ d` and
`MvPolynomial.restrictTotalDegree σ ℝ d`. -/
noncomputable def equivRestrictTotalDegree (σ : Type*) (d : ℕ) :
    BoundedDegreePoly σ d ≃ₗ[ℝ] restrictTotalDegree σ ℝ d where
  toFun p := ⟨p.toPoly, (mem_restrictTotalDegree σ d p.toPoly).mpr p.totalDegree_le⟩
  invFun p := ⟨p.val, (mem_restrictTotalDegree σ d p.val).mp p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `BoundedDegreePoly.equivRestrictTotalDegree`. -/
@[simp]
theorem coe_equivRestrictTotalDegree_apply (p : BoundedDegreePoly σ d) :
    (equivRestrictTotalDegree σ d p : MvPolynomial σ ℝ) = p.toPoly := rfl

/-- Underlying polynomial of `equivRestrictTotalDegree.symm`. -/
@[simp]
theorem toPoly_equivRestrictTotalDegree_symm (p : restrictTotalDegree σ ℝ d) :
    ((equivRestrictTotalDegree σ d).symm p).toPoly = p.val := rfl

/-- When `p : BoundedDegreePoly σ d` has `p.toPoly.totalDegree = d`, its recession polynomial is its
degree-`d` homogeneous component. -/
theorem recessionPoly_eq_homogeneousComponent (p : BoundedDegreePoly σ d)
    (hp : p.toPoly.totalDegree = d) :
    recessionPoly p.toPoly = homogeneousComponent d p.toPoly := by
  rw [recessionPoly_def, hp]

end Algebra

section Euclidean

/-- Finiteness of `{m : σ →₀ ℕ // m.degree ≤ d}` for any finite variable type `σ`. -/
noncomputable scoped instance instFintypeDegreeLe {σ : Type*} [Finite σ] (d : ℕ) :
    Fintype {m : σ →₀ ℕ // m.degree ≤ d} :=
  Fintype.ofFinite _

/-- Linear equivalence identifying `BoundedDegreePoly σ d` with its coefficient vector in
`EuclideanSpace ℝ {m : σ →₀ ℕ // m.degree ≤ d}`. -/
noncomputable def coeffLinearEquiv (σ : Type*) [Fintype σ] (d : ℕ) :
    BoundedDegreePoly σ d ≃ₗ[ℝ] EuclideanSpace ℝ {m : σ →₀ ℕ // m.degree ≤ d} where
  toFun p := WithLp.toLp 2 fun m ↦ p.toPoly.coeff m.val
  invFun c := ⟨∑ m : {m : σ →₀ ℕ // m.degree ≤ d}, monomial m.val (c m), by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    exact (totalDegree_monomial_le m.val (c m)).trans
      (by simpa [Finsupp.sum, Finsupp.degree_apply] using m.property)⟩
  map_add' p q := by ext m; simp
  map_smul' a p := by ext m; simp
  left_inv p := by
    classical
    ext a
    rw [coeff_sum]
    by_cases ha : a.degree ≤ d
    · rw [Finset.sum_eq_single (⟨a, ha⟩ : {m : σ →₀ ℕ // m.degree ≤ d})]
      · simp
      · intro m _ hm
        rw [coeff_monomial, ite_eq_right (fun h ↦ hm (Subtype.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ (⟨a, ha⟩ : {m : σ →₀ ℕ // m.degree ≤ d})) h
    · have hzero : p.toPoly.coeff a = 0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        rw [← Finsupp.degree_apply]
        exact p.totalDegree_le.trans_lt (lt_of_not_ge ha)
      rw [hzero]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [coeff_monomial, ite_eq_right (fun (h : a = m.val) ↦ ha (h.symm ▸ m.property))]
  right_inv c := by
    classical
    ext m
    simp only [coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      rw [coeff_monomial, ite_eq_right (fun h ↦ hm' (Subtype.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ m) h

section EuclideanInstances

variable {σ : Type*} [Fintype σ] {d : ℕ}

/-- Coordinate evaluation of `BoundedDegreePoly.coeffLinearEquiv`. -/
@[simp]
theorem coeffLinearEquiv_apply (p : BoundedDegreePoly σ d) (m : {m : σ →₀ ℕ // m.degree ≤ d}) :
    coeffLinearEquiv σ d p m = p.toPoly.coeff m.val := rfl

/-- Euclidean `ℓ₂` normed additive group structure on `BoundedDegreePoly σ d`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (BoundedDegreePoly σ d) := fast_instance%
  NormedAddCommGroup.induced (BoundedDegreePoly σ d)
    (EuclideanSpace ℝ {m : σ →₀ ℕ // m.degree ≤ d})
    (coeffLinearEquiv σ d).toAddMonoidHom (coeffLinearEquiv σ d).injective

/-- Euclidean `ℝ`-normed space structure on `BoundedDegreePoly σ d`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BoundedDegreePoly σ d) where
  norm_smul_le a p := by
    change ‖coeffLinearEquiv σ d (a • p)‖ ≤ ‖a‖ * ‖coeffLinearEquiv σ d p‖
    rw [map_smul, norm_smul]

/-- Euclidean `ℓ₂` inner product space structure on `BoundedDegreePoly σ d`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (BoundedDegreePoly σ d) where
  inner p q := inner ℝ (coeffLinearEquiv σ d p) (coeffLinearEquiv σ d q)
  norm_sq_eq_re_inner p := norm_sq_eq_re_inner (coeffLinearEquiv σ d p)
  conj_inner_symm p q := inner_conj_symm (coeffLinearEquiv σ d p) (coeffLinearEquiv σ d q)
  add_left p q r := by rw [map_add, inner_add_left]
  smul_left p q a := by rw [map_smul, inner_smul_left]

end EuclideanInstances

/-- Finite dimensionality of `BoundedDegreePoly σ d` over `ℝ` when `[Finite σ]`. -/
instance instModuleFinite {σ : Type*} [Finite σ] {d : ℕ} :
    Module.Finite ℝ (BoundedDegreePoly σ d) := by
  let _ := Fintype.ofFinite σ
  exact Module.Finite.equiv (coeffLinearEquiv σ d).symm

/-- Properness (Heine–Borel compactness of closed bounded subsets) of `BoundedDegreePoly σ d`
when `[Fintype σ]`. -/
instance instProperSpace {σ : Type*} [Fintype σ] {d : ℕ} :
    ProperSpace (BoundedDegreePoly σ d) :=
  FiniteDimensional.proper ℝ (BoundedDegreePoly σ d)

/-- Linear isometric equivalence between `BoundedDegreePoly σ d` and
`EuclideanSpace ℝ {m : σ →₀ ℕ // m.degree ≤ d}`. -/
noncomputable def coeffEuclideanEquiv (σ : Type*) [Fintype σ] (d : ℕ) :
    BoundedDegreePoly σ d ≃ₗᵢ[ℝ] EuclideanSpace ℝ {m : σ →₀ ℕ // m.degree ≤ d} where
  __ := coeffLinearEquiv σ d
  norm_map' _ := rfl

/-- Dimension formula `Module.finrank ℝ (BoundedDegreePoly σ d) = (d + |σ| choose |σ|)`. -/
theorem finrank_boundedDegreePoly (σ : Type*) [Fintype σ] (d : ℕ) :
    Module.finrank ℝ (BoundedDegreePoly σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  rw [(equivRestrictTotalDegree σ d).finrank_eq, TauCeti.finrank_restrictTotalDegree]

section EuclideanAPI

variable {σ : Type*} [Fintype σ] {d : ℕ}

/-- Coordinate evaluation of `BoundedDegreePoly.coeffEuclideanEquiv`. -/
@[simp]
theorem coeffEuclideanEquiv_apply (p : BoundedDegreePoly σ d)
    (m : {m : σ →₀ ℕ // m.degree ≤ d}) :
    coeffEuclideanEquiv σ d p m = p.toPoly.coeff m.val := rfl

/-- The `ℓ₂` coefficient norm formula on `BoundedDegreePoly σ d`. -/
theorem norm_eq_sqrt_sum_sq (p : BoundedDegreePoly σ d) :
    ‖p‖ = Real.sqrt (∑ m : {m : σ →₀ ℕ // m.degree ≤ d}, (p.toPoly.coeff m.val) ^ 2) := by
  change ‖coeffLinearEquiv σ d p‖ = _
  rw [EuclideanSpace.norm_eq]
  simp only [coeffLinearEquiv_apply, Real.norm_eq_abs, sq_abs]

/-- The `ℓ₂` coefficient inner product formula on `BoundedDegreePoly σ d`. -/
theorem inner_eq_sum (p q : BoundedDegreePoly σ d) :
    inner ℝ p q = ∑ m : {m : σ →₀ ℕ // m.degree ≤
      d}, p.toPoly.coeff m.val * q.toPoly.coeff m.val := by
  change inner ℝ (coeffLinearEquiv σ d p) (coeffLinearEquiv σ d q) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [mul_comm]

/-- Every monomial coefficient functional `p ↦ p.toPoly.coeff m` is continuous on
`BoundedDegreePoly σ d`. -/
theorem continuous_coeff (m : σ →₀ ℕ) :
    Continuous fun p : BoundedDegreePoly σ d ↦ p.toPoly.coeff m := by
  by_cases hm : m.degree ≤ d
  · have heq : (fun p : BoundedDegreePoly σ d ↦ p.toPoly.coeff m) =
        (EuclideanSpace.proj (⟨m, hm⟩ : {m : σ →₀ ℕ // m.degree ≤ d}) :
          EuclideanSpace ℝ {m : σ →₀ ℕ // m.degree ≤ d} → ℝ) ∘ coeffEuclideanEquiv σ d := rfl
    rw [heq]
    exact (EuclideanSpace.proj (⟨m, hm⟩ : {m : σ →₀ ℕ // m.degree ≤ d})).continuous.comp
      (coeffEuclideanEquiv σ d).continuous
  · have hzero : (fun p : BoundedDegreePoly σ d ↦ p.toPoly.coeff m) = fun _ ↦ 0 := by
      funext p
      apply coeff_eq_zero_of_totalDegree_lt
      rw [← Finsupp.degree_apply]
      exact p.totalDegree_le.trans_lt (lt_of_not_ge hm)
    rw [hzero]
    exact continuous_const

/-- Convergence in `BoundedDegreePoly σ d` is equivalent to coefficientwise convergence. -/
theorem tendsto_iff_coeff {α : Type*} {l : Filter α} {pSeq : α → BoundedDegreePoly σ d}
    {p : BoundedDegreePoly σ d} :
    Tendsto pSeq l (𝓝 p) ↔
      ∀ m : σ →₀ ℕ, Tendsto (fun k ↦ (pSeq k).toPoly.coeff m) l (𝓝 (p.toPoly.coeff m)) := by
  constructor
  · intro hp m
    exact ((continuous_coeff m).continuousAt.tendsto).comp hp
  · intro hcoeff
    let hhomeo : Homeomorph (BoundedDegreePoly σ d)
        ({m : σ →₀ ℕ // m.degree ≤ d} → ℝ) :=
      (coeffEuclideanEquiv σ d).toHomeomorph.trans
        (EuclideanSpace.equiv {m : σ →₀ ℕ // m.degree ≤ d} ℝ).toHomeomorph
    rw [hhomeo.isEmbedding.tendsto_nhds_iff, tendsto_pi_nhds]
    intro m
    change Tendsto (fun k ↦ (pSeq k).toPoly.coeff m.val) l (𝓝 (p.toPoly.coeff m.val))
    exact hcoeff m.val

/-- Evaluation `(p, x) ↦ eval x p.toPoly` is jointly continuous on
`BoundedDegreePoly σ d × (σ → ℝ)`. -/
theorem continuous_eval :
    Continuous fun q : BoundedDegreePoly σ d × (σ → ℝ) ↦ eval q.2 q.1.toPoly := by
  rw [continuous_iff_continuousAt]
  intro q₀
  exact tendsto_eval_seq (l := 𝓝 q₀) (fun q ↦ q.1.totalDegree_le)
    (fun m ↦ ((continuous_coeff m).comp continuous_fst).continuousAt)
    continuous_snd.continuousAt

/-- The locus `{p : BoundedDegreePoly σ d | p.toPoly.totalDegree = d}` of polynomials attaining the
maximal degree bound `d` is open in `BoundedDegreePoly σ d`. -/
theorem isOpen_totalDegree_eq :
    IsOpen {p : BoundedDegreePoly σ d | p.toPoly.totalDegree = d} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : {p : BoundedDegreePoly σ 0 | p.toPoly.totalDegree = 0} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Nat.eq_zero_of_le_zero p.totalDegree_le
    rw [huniv]
    exact isOpen_univ
  · have hUnion : {p : BoundedDegreePoly σ d | p.toPoly.totalDegree = d} =
        ⋃ m : {m : σ →₀ ℕ // m.degree = d}, {p | p.toPoly.coeff m.val ≠ 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hp_deg
        have hp_ne : p.toPoly ≠ 0 := fun h0 ↦ by
          rw [h0, totalDegree_zero] at hp_deg
          exact hd.ne hp_deg
        obtain ⟨m, hm_supp, hm_sup⟩ := p.toPoly.support.exists_mem_eq_sup
          (support_nonempty.mpr hp_ne) (fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e)
        have hm_deg : m.degree = d := by
          change (m.sum fun _ e ↦ e) = d
          rw [← hm_sup]
          exact hp_deg
        exact ⟨⟨m, hm_deg⟩, mem_support_iff.mp hm_supp⟩
      · rintro ⟨⟨m, hm_deg⟩, hm_ne⟩
        refine le_antisymm p.totalDegree_le ?_
        have hle : m.degree ≤ p.toPoly.totalDegree := by
          rw [Finsupp.degree_apply]
          exact le_totalDegree (mem_support_iff.mpr hm_ne)
        exact hm_deg ▸ hle
    rw [hUnion]
    refine isOpen_iUnion fun m ↦ ?_
    exact isOpen_ne.preimage (continuous_coeff m.val)

end EuclideanAPI

end Euclidean

end BoundedDegreePoly

end BoundedDegreePoly

/-! ### Euler's homogeneous function theorem for Euclidean derivatives and gradients -/

section EuclideanEuler

/-- Explicit Fréchet derivative of polynomial evaluation on `EuclideanSpace ℝ σ`. -/
theorem hasFDerivAt_eval_euclidean {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ σ ↦ eval (WithLp.ofLp y) p)
      (∑ j : σ, eval (WithLp.ofLp x) (pderiv j p) •
        (EuclideanSpace.proj j : EuclideanSpace ℝ σ →L[ℝ] ℝ)) x := by
  have hcomp := (p.hasFDerivAt_eval (EuclideanSpace.equiv σ ℝ x)).comp x
    (EuclideanSpace.equiv σ ℝ).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp [PiLp.coe_continuousLinearEquiv, PiLp.proj_apply]

/-- Polynomial evaluation on `EuclideanSpace ℝ σ` is everywhere Fréchet differentiable. -/
theorem differentiable_eval_euclidean {σ : Type*} [Finite σ] (p : MvPolynomial σ ℝ) :
    Differentiable ℝ (fun y : EuclideanSpace ℝ σ ↦ eval (WithLp.ofLp y) p) := by
  let _ := Fintype.ofFinite σ
  exact fun x ↦ (hasFDerivAt_eval_euclidean p x).differentiableAt

/-- Explicit Euclidean gradient of polynomial evaluation `y ↦ eval (WithLp.ofLp y) p`. -/
theorem gradient_eval_euclidean {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    gradient (fun y : EuclideanSpace ℝ σ ↦ eval (WithLp.ofLp y) p) x =
      WithLp.toLp 2 (fun j ↦ eval (WithLp.ofLp x) (pderiv j p)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_eval_euclidean p x using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Euler's homogeneous function theorem** for the Euclidean Fréchet derivative: for any
degree-`d` homogeneous polynomial `p`, `fderiv ℝ (eval · p) x x = d * eval x p`. -/
theorem fderiv_eval_isHomogeneous_self {σ : Type*} [Finite σ] {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (x : EuclideanSpace ℝ σ) :
    fderiv ℝ (fun y : EuclideanSpace ℝ σ ↦ eval (WithLp.ofLp y) p) x x =
      (d : ℝ) * eval (WithLp.ofLp x) p := by
  let _ := Fintype.ofFinite σ
  have hf := fderiv_eval_euclidean_apply p x x
  have heuler := congrArg (eval (WithLp.ofLp x)) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul] at heuler
  rw [nsmul_eq_mul] at heuler
  calc fderiv ℝ (fun y : EuclideanSpace ℝ σ ↦ eval (WithLp.ofLp y) p) x x
      = ∑ i : σ, eval (WithLp.ofLp x) (pderiv i p) * x i := hf
    _ = ∑ i : σ, x i * eval (WithLp.ofLp x) (pderiv i p) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = (d : ℝ) * eval (WithLp.ofLp x) p := heuler

/-- Euler's homogeneous function theorem specialized to `recessionPoly p`. -/
theorem fderiv_eval_recessionPoly_self {σ : Type*} [Finite σ]
    (p : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    fderiv ℝ (fun y : EuclideanSpace ℝ σ ↦ eval (WithLp.ofLp y) (recessionPoly p)) x x =
      (p.totalDegree : ℝ) * eval (WithLp.ofLp x) (recessionPoly p) :=
  fderiv_eval_isHomogeneous_self (isHomogeneous_recessionPoly p) x

/-- Euler's homogeneous function theorem in Euclidean gradient form for homogeneous `p`. -/
theorem inner_gradient_eval_isHomogeneous_self {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ ℝ} {d : ℕ} (hp : p.IsHomogeneous d) (x : EuclideanSpace ℝ σ) :
    inner ℝ (gradient (fun y : EuclideanSpace ℝ σ ↦ eval (WithLp.ofLp y) p) x) x =
      (d : ℝ) * eval (WithLp.ofLp x) p := by
  rw [inner_gradient_left, fderiv_eval_isHomogeneous_self hp x]

/-- Euler's homogeneous function theorem in Euclidean gradient form for `recessionPoly p`. -/
theorem inner_gradient_eval_recessionPoly_self {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    inner ℝ (gradient (fun y : EuclideanSpace ℝ σ ↦ eval (WithLp.ofLp y) (recessionPoly p)) x) x =
      (p.totalDegree : ℝ) * eval (WithLp.ofLp x) (recessionPoly p) := by
  rw [inner_gradient_left, fderiv_eval_recessionPoly_self p x]

end EuclideanEuler

end MvPolynomial

/-! ### Sequential characterization of asymptotic cones and boundedness -/

namespace Multiobjective

section AsymptoticConeSeq

open Metric

/-- Sequential characterization of `asymptoticCone ℝ K` in a real normed space:
`v ∈ asymptoticCone ℝ K` iff there exist `t k > 0` with `t k → +∞` and `x k ∈ K` such that
`(t k)⁻¹ • x k → v`. -/
theorem mem_asymptoticCone_iff_exists_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {v : E} :
    v ∈ asymptoticCone ℝ K ↔
      ∃ (t : ℕ → ℝ) (x : ℕ → E),
        (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧ (∀ k, x k ∈ K) ∧
          Tendsto (fun k ↦ (t k)⁻¹ • x k) atTop (𝓝 v) := by
  constructor
  · intro hv
    rw [mem_asymptoticCone_iff, AffineSpace.asymptoticNhds_eq_smul, ← map₂_smul,
      ← map_prod_eq_map₂, frequently_map] at hv
    have hex : ∀ k : ℕ, ∃ z : ℝ × E,
        (z ∈ Set.Ici ((k : ℝ) + 1) ×ˢ Metric.ball v (1 / ((k : ℝ) + 1))) ∧ z.1 • z.2 ∈ K := by
      intro k
      have hmem : Set.Ici ((k : ℝ) + 1) ×ˢ Metric.ball v (1 / ((k : ℝ) + 1)) ∈
          (atTop : Filter ℝ) ×ˢ 𝓝 v :=
        prod_mem_prod (Ici_mem_atTop _) (Metric.ball_mem_nhds v (by positivity))
      exact (hv.and_eventually hmem).exists.imp fun z hz ↦ ⟨hz.2, hz.1⟩
    choose z hz_mem hzK using hex
    refine ⟨fun k ↦ (z k).1, fun k ↦ (z k).1 • (z k).2, fun k ↦ ?_, ?_, hzK, ?_⟩
    · have hk1 : (k : ℝ) + 1 ≤ (z k).1 := (hz_mem k).1
      linarith
    · have htend1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_atTop_mono (fun k ↦ (hz_mem k).1) htend1
    · have hseq : (fun k ↦ ((z k).1)⁻¹ • ((z k).1 • (z k).2)) = fun k ↦ (z k).2 := by
        funext k
        have hpos : 0 < (z k).1 := by
          have hk1 : (k : ℝ) + 1 ≤ (z k).1 := (hz_mem k).1
          linarith
        exact inv_smul_smul₀ hpos.ne' (z k).2
      rw [hseq, tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (f := fun k ↦ dist (z k).2 v) (g := fun k ↦ 1 / ((k : ℝ) + 1))
        (fun _ ↦ dist_nonneg) (fun k ↦ le_of_lt ?_) ?_
      · exact Metric.mem_ball.mp (hz_mem k).2
      · simpa only [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · rintro ⟨t, x, ht_pos, ht_top, hxK, hxt⟩
    rw [mem_asymptoticCone_iff]
    have hsmul : Tendsto (fun k ↦ t k • ((t k)⁻¹ • x k)) atTop
        (AffineSpace.asymptoticNhds ℝ E v) :=
      ht_top.atTop_smul_nhds_tendsto_asymptoticNhds hxt
    have hx_tend : Tendsto x atTop (AffineSpace.asymptoticNhds ℝ E v) :=
      hsmul.congr fun k ↦ smul_inv_smul₀ (ht_pos k).ne' (x k)
    exact hx_tend.frequently (Eventually.frequently (Eventually.of_forall hxK))

/-- Every unbounded subset `S` of a finite-dimensional real normed space admits a sequence
`x k ∈ S \ {0}` with `‖x k‖ → +∞` whose normalized directions `‖x k‖⁻¹ • x k` converge to a
unit vector `v ∈ asymptoticCone ℝ S`. -/
theorem exists_unit_asymptotic_dir_of_not_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : ¬ Bornology.IsBounded S) :
    ∃ (x : ℕ → E) (v : E),
      (∀ k, x k ∈ S) ∧ (∀ k, x k ≠ 0) ∧ Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
        v ∈ asymptoticCone ℝ S ∧ ‖v‖ = 1 ∧ Tendsto (fun k ↦ ‖x k‖⁻¹ • x k) atTop (𝓝 v) := by
  have hex : ∀ k : ℕ, ∃ y ∈ S, (k : ℝ) + 1 ≤ ‖y‖ := by
    intro k
    by_contra h
    push Not at h
    apply hS
    refine (isBounded_closedBall (x := (0 : E)) (r := (k : ℝ) + 1)).subset fun y hy ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    exact (h y hy).le
  choose y hyS hyNorm using hex
  let u : ℕ → E := fun k ↦ ‖y k‖⁻¹ • y k
  have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    have hpos : 0 < ‖y k‖ := lt_of_lt_of_le (by positivity) (hyNorm k)
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  obtain ⟨v, hv_sphere, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact hu_sphere
  let x : ℕ → E := fun k ↦ y (φ k)
  have hxS : ∀ k, x k ∈ S := fun k ↦ hyS (φ k)
  have hx_pos : ∀ k, 0 < ‖x k‖ := fun k ↦ lt_of_lt_of_le (by positivity) (hyNorm (φ k))
  have hx_ne : ∀ k, x k ≠ 0 := fun k ↦ norm_pos_iff.mp (hx_pos k)
  have hx_top : Tendsto (fun k ↦ ‖x k‖) atTop atTop := by
    have hle : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖x k‖ := fun k ↦ by
      have hkφ : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      linarith [hyNorm (φ k)]
    exact tendsto_atTop_mono hle (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_sphere
  have hv_cone : v ∈ asymptoticCone ℝ S :=
    mem_asymptoticCone_iff_exists_seq.mpr ⟨fun k ↦ ‖x k‖, x, hx_pos, hx_top, hxS, hφ_tend⟩
  exact ⟨x, v, hxS, hx_ne, hx_top, hv_cone, hv_norm, hφ_tend⟩

/-- In a finite-dimensional real normed space, a nonempty set `K` is bounded if and only if
`asymptoticCone ℝ K = {0}`. -/
theorem isBounded_iff_asymptoticCone_eq_singleton_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hKne : K.Nonempty) :
    Bornology.IsBounded K ↔ asymptoticCone ℝ K = {0} := by
  constructor
  · intro hKbdd
    refine Set.Subset.antisymm (fun v hv ↦ ?_)
      (Set.singleton_subset_iff.mpr (zero_mem_asymptoticCone.mpr hKne))
    rw [Set.mem_singleton_iff, ← norm_eq_zero]
    obtain ⟨t, x, ht_pos, ht_top, hxK, hxt⟩ := mem_asymptoticCone_iff_exists_seq.mp hv
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hKbdd
    have hnorm_tend : Tendsto (fun k ↦ ‖(t k)⁻¹ • x k‖) atTop (𝓝 ‖v‖) := hxt.norm
    have hzero_tend : Tendsto (fun k ↦ (t k)⁻¹ * max C 0) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp ht_top).mul_const (max C 0)
    have hle : ∀ k, ‖(t k)⁻¹ • x k‖ ≤ (t k)⁻¹ * max C 0 := fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos k))]
      exact mul_le_mul_of_nonneg_left ((hC (x k) (hxK k)).trans (le_max_left C 0))
        (inv_pos.mpr (ht_pos k)).le
    exact tendsto_nhds_unique hnorm_tend
      (squeeze_zero (fun _ ↦ norm_nonneg _) hle hzero_tend)
  · intro hasy
    by_contra hnot
    obtain ⟨_, v, _, _, _, hv_cone, hv_norm, _⟩ := exists_unit_asymptotic_dir_of_not_isBounded hnot
    rw [hasy, Set.mem_singleton_iff] at hv_cone
    rw [hv_cone, norm_zero] at hv_norm
    norm_num at hv_norm

end AsymptoticConeSeq

end Multiobjective

/-! ### Concrete witnesses and sharpness checks -/

namespace MvPolynomial

section Witnesses

/-- Concrete bivariate cubic polynomial witness:
`p = X 0 ^ 3 - X 0 ^ 2 * X 1 - C 3 * X 0 + C 2 * X 1 + C 1` has `p.totalDegree = 3` and
`recessionPoly p = X 0 ^ 3 - X 0 ^ 2 * X 1`. -/
theorem recessionPoly_bivariateCubic_witness :
    let p : MvPolynomial (Fin 2) ℝ :=
      X 0 ^ 3 - X 0 ^ 2 * X 1 - C 3 * X 0 + C 2 * X 1 + C 1
    p.totalDegree = 3 ∧ recessionPoly p = X 0 ^ 3 - X 0 ^ 2 * X 1 := by
  intro p
  let pLead : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 - X 0 ^ 2 * X 1
  let pTail : MvPolynomial (Fin 2) ℝ := -(C 3 * X 0) + C 2 * X 1 + C 1
  have hp_split : p = pLead + pTail := by
    dsimp [p, pLead, pTail]
    ring
  have hpLead_hom : pLead.IsHomogeneous 3 :=
    (isHomogeneous_X_pow (0 : Fin 2) 3).sub
      ((isHomogeneous_X_pow (0 : Fin 2) 2).mul (isHomogeneous_X ℝ 1))
  have hpLead_ne : pLead ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin 2) ℝ ↦ q.coeff (Finsupp.single 0 3)) h0
    have hcoeff1 : (X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 3) = 1 := by
      rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
    have hcoeff2 :
        (X (0 : Fin 2) ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 3) = 0 := by
      rw [X_pow_eq_monomial, ← pow_one (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ),
        X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial, ite_eq_right]
      intro heq
      have h1 := DFunLike.congr_fun heq (1 : Fin 2)
      simp at h1
    have hsub : pLead.coeff (Finsupp.single 0 3) =
        (X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 3) -
          (X (0 : Fin 2) ^ 2 * X 1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 3) := rfl
    rw [hsub, hcoeff1, hcoeff2, sub_zero] at hc
    change (1 : ℝ) = (0 : ℝ) at hc
    norm_num at hc
  have hpLead_deg : pLead.totalDegree = 3 := hpLead_hom.totalDegree hpLead_ne
  have hpLead_rec : recessionPoly pLead = pLead :=
    recessionPoly_eq_self_of_isHomogeneous hpLead_hom hpLead_ne
  have hpTail_deg : pTail.totalDegree < pLead.totalDegree := by
    rw [hpLead_deg]
    have h1 : (-(C 3 * X 0 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 1 := by
      rw [totalDegree_neg_eq]
      exact (totalDegree_mul _ _).trans (by simp)
    have h2 : (C 2 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    have h3 : (C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
    have hle : pTail.totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans
        (max_le ((totalDegree_add _ _).trans (max_le h1 h2)) h3)
    omega
  rw [hp_split, totalDegree_add_eq_left_of_lt hpTail_deg, hpLead_deg,
    recessionPoly_add_of_totalDegree_lt hpTail_deg, hpLead_rec]
  exact ⟨rfl, rfl⟩

/-- Concrete `BoundedDegreePoly` witness packaging the bivariate cubic in degree bound `3`,
verifying maximal-degree-locus membership and the Euclidean Euler identity on `recessionPoly`. -/
theorem boundedDegreePoly_bivariateCubic_witness :
    let p : MvPolynomial (Fin 2) ℝ :=
      X 0 ^ 3 - X 0 ^ 2 * X 1 - C 3 * X 0 + C 2 * X 1 + C 1
    ∃ q : BoundedDegreePoly (Fin 2) 3,
      q.toPoly = p ∧ q ∈ {r : BoundedDegreePoly (Fin 2) 3 | r.toPoly.totalDegree = 3} ∧
        inner ℝ (gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦
          eval (WithLp.ofLp y) (recessionPoly q.toPoly)) (WithLp.toLp 2 ![2, 1]))
          (WithLp.toLp 2 ![2, 1]) = 12 := by
  intro p
  have hw := recessionPoly_bivariateCubic_witness
  refine ⟨BoundedDegreePoly.ofPoly p hw.1.le, rfl, hw.1, ?_⟩
  rw [BoundedDegreePoly.toPoly_ofPoly, inner_gradient_eval_recessionPoly_self, hw.1, hw.2]
  simp only [map_sub, map_pow, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Witnesses

end MvPolynomial

namespace Multiobjective

section Witnesses

private lemma not_mem_asymptoticCone_neg_one_zero {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : ∀ x ∈ K, 0 ≤ x 0) :
    WithLp.toLp 2 ![(-1 : ℝ), 0] ∉ asymptoticCone ℝ K := by
  intro hmem
  rw [mem_asymptoticCone_iff_exists_seq] at hmem
  obtain ⟨t, x, ht_pos, _, hxK, hxt⟩ := hmem
  have h0 : Tendsto (fun k ↦ ((t k)⁻¹ • x k) 0) atTop (𝓝 (-1 : ℝ)) :=
    (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hxt
  have hnonneg : ∀ k, 0 ≤ ((t k)⁻¹ • x k) 0 := fun k ↦
    mul_nonneg (inv_pos.mpr (ht_pos k)).le (hK (x k) (hxK k))
  have hge0 : (0 : ℝ) ≤ -1 := ge_of_tendsto h0 (Eventually.of_forall hnonneg)
  linarith

/-- Concrete unbounded Lorentz cone witness on `EuclideanSpace ℝ (Fin 2)` exercising
`mem_asymptoticCone_iff_exists_seq` positively and negatively. -/
theorem asymptoticCone_lorentzCone_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 1| ≤ x 0}
    ¬ Bornology.IsBounded K ∧
      WithLp.toLp 2 ![1, 1] ∈ asymptoticCone ℝ K ∧
      WithLp.toLp 2 ![-1, 0] ∉ asymptoticCone ℝ K := by
  intro K
  refine ⟨?_, ?_, not_mem_asymptoticCone_neg_one_zero fun _ hx ↦ (abs_nonneg _).trans hx⟩
  · intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (max C 0 + 1)
    have hxK : x ∈ K := by
      simp only [K, Set.mem_ofPred_eq, x, PiLp.single_apply]
      norm_num
      exact le_max_right C 0 |>.trans (by linarith)
    have hnorm : ‖x‖ = max C 0 + 1 := by
      rw [← coe_nnNorm, PiLp.nnNorm_single]
      simp [Real.norm_eq_abs, abs_of_nonneg (by linarith [le_max_right C 0] : 0 ≤ max C 0 + 1)]
    have hle := hC x hxK
    rw [hnorm] at hle
    linarith [le_max_left C 0]
  · rw [mem_asymptoticCone_iff_exists_seq]
    refine ⟨fun k ↦ (k : ℝ) + 1, fun k ↦ ((k : ℝ) + 1) • WithLp.toLp 2 ![1, 1],
      fun k ↦ by positivity, ?_, fun k ↦ ?_, ?_⟩
    · exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    · simp only [K, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      exact (inv_smul_smul₀ (by positivity : ((k : ℝ) + 1) ≠ 0) _).symm

/-- Concrete closed wedge cone `K = {x | 0 ≤ x 0 ∧ x 0 ≤ x 1}` witness on
`EuclideanSpace ℝ (Fin 2)` showing `¬ Bornology.IsBounded K`, `(1, 2) ∈ asymptoticCone ℝ K`,
and `(-1, 0) ∉ asymptoticCone ℝ K`. -/
theorem asymptoticCone_wedgeCone_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1}
    ¬ Bornology.IsBounded K ∧
      WithLp.toLp 2 ![1, 2] ∈ asymptoticCone ℝ K ∧
      WithLp.toLp 2 ![-1, 0] ∉ asymptoticCone ℝ K := by
  intro K
  refine ⟨?_, ?_, not_mem_asymptoticCone_neg_one_zero fun _ hx ↦ hx.1⟩
  · intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (max C 0 + 1)
    have hxK : x ∈ K := by
      simp only [K, Set.mem_ofPred_eq, x, PiLp.single_apply]
      norm_num
      exact le_max_right C 0 |>.trans (by linarith)
    have hnorm : ‖x‖ = max C 0 + 1 := by
      rw [← coe_nnNorm, PiLp.nnNorm_single]
      simp [Real.norm_eq_abs, abs_of_nonneg (by linarith [le_max_right C 0] : 0 ≤ max C 0 + 1)]
    have hle := hC x hxK
    rw [hnorm] at hle
    linarith [le_max_left C 0]
  · rw [mem_asymptoticCone_iff_exists_seq]
    refine ⟨fun k ↦ (k : ℝ) + 1, fun k ↦ ((k : ℝ) + 1) • WithLp.toLp 2 ![1, 2],
      fun k ↦ by positivity, ?_, fun k ↦ ?_, ?_⟩
    · exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    · simp only [K, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      constructor <;> linarith
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      exact (inv_smul_smul₀ (by positivity : ((k : ℝ) + 1) ≠ 0) _).symm

/-- Concrete bounded closed-ball witness exercising
`isBounded_iff_asymptoticCone_eq_singleton_zero`. -/
theorem isBounded_asymptoticCone_closedBall_witness :
    asymptoticCone ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = {0} :=
  (isBounded_iff_asymptoticCone_eq_singleton_zero
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩).mp (Metric.isBounded_closedBall)

end Witnesses

end Multiobjective
