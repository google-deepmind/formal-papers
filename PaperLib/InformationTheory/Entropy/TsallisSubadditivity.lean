/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Tsallis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Product Tsallis Entropy, Multipartite Subadditivity, and Integral Jensen Inequality

Product Shannon and Tsallis entropy formulas on finite product spaces (`finiteShannonEntropy_pi`,
`tsallisEntropy_pi`, `tsallisEntropy_pi_const`), bipartite and multipartite joint subadditivity
$H_q(\pi) \le \sum_i H_q(\pi_i)$ for $q \ge 1$ (`tsallisEntropy_pair_le_add`,
`tsallisEntropy_pi_marginal_le_sum`), an explicit counterexample at $q = 1/2$ demonstrating failure
of subadditivity for $0 < q < 1$ (`exists_tsallisEntropy_pair_gt_add_of_lt_one`), and the
Bochner-integral Jensen inequality for Markov kernels on probability spaces across all $q > 0$
(`integral_tsallisEntropy_le_tsallisEntropy_integral`). All results are proved under standard
Lean axioms.

## Main results

- `InformationTheory.finiteShannonEntropy_pi`, `InformationTheory.tsallisEntropy_pi`,
  `InformationTheory.tsallisEntropy_pi_const`: tensorization and product formulas for Shannon and
  Tsallis entropies on finite product distributions.
- `InformationTheory.tsallisEntropy_pair_le_add`,
  `InformationTheory.tsallisEntropy_pi_marginal_le_sum`,
  `InformationTheory.exists_tsallisEntropy_pair_gt_add_of_lt_one`: bipartite and multipartite
  joint subadditivity for $q \ge 1$ and counterexample for $0 < q < 1$.
- `InformationTheory.integral_tsallisEntropy_le_tsallisEntropy_integral`: Bochner-integral
  Jensen inequality for conditional probability kernels across all $q > 0$.

## References

- S. Furuichi, *Information theoretical properties of Tsallis entropies*,
  J. Math. Phys. 47 (2006), doi:10.1063/1.2165744.
- C. Tsallis, *Introduction to Nonextensive Statistical Mechanics: Approaching a Complex World*,
  Springer, New York, 2009, doi:10.1007/978-0-387-85359-8, ISBN 978-0-387-85358-1.
- G. J. Klir and M. J. Wierman, *Uncertainty-Based Information: Elements of Generalized Information
  Theory*, Physica-Verlag, Heidelberg, 1998.
* O. K. Kazemi, S. M. Taheri, *Entropy of spatial network with applications to non-extensive
  statistical mechanics*, arXiv:2502.13225 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### 1. Product Tsallis entropy and joint subadditivity for $q \ge 1$ -/

section ProductSubadditivity

private lemma prod_mul_log_prod {ι : Type*} [Fintype ι] {f : ι → ℝ} :
    (∏ i, f i) * Real.log (∏ i, f i) = ∑ i : ι, (∏ j, f j) * Real.log (f i) := by
  by_cases hzero : ∃ i₀ : ι, f i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hprod : ∏ i, f i = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
    simp [hprod]
  · push Not at hzero
    rw [Real.log_prod (s := Finset.univ) (f := f) (fun i _ ↦ hzero i), Finset.mul_sum]

/-- **Tensorization of finite Shannon entropy**: for any finite family of finite probability
distributions $(\nu_i)_{i \in \iota}$,
$H(\bigotimes_{i \in \iota} \nu_i) = \sum_{i \in \iota} H(\nu_i)$. -/
theorem finiteShannonEntropy_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    [instPi : Fintype (∀ i, X i)] {ν : ∀ i, X i → ℝ} (hν : ∀ i, IsProbDist (ν i)) :
    finiteShannonEntropy (fun x : ∀ i, X i ↦ ∏ i, ν i (x i)) =
      ∑ i : ι, finiteShannonEntropy (ν i) := by
  classical
  obtain rfl : instPi = Pi.instFintype := Subsingleton.elim _ _
  rw [finiteShannonEntropy_def]
  simp_rw [prod_mul_log_prod]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finiteShannonEntropy_def]
  congr 1
  have hsplit := sum_typeProfile_eq_sum_otherTypes i
    (fun x : ∀ j, X j ↦ (∏ j, ν j (x j)) * Real.log (ν i (x i)))
  rw [hsplit]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ xo : OtherTypes X i,
      (∏ j, ν j (extendProfile i a xo j)) * Real.log (ν i (extendProfile i a xo i)) =
        (ν i a * Real.log (ν i a)) * otherTypeDist ν i xo := fun xo ↦ by
    have hprod := prodTypeDist_extendProfile ν i a xo
    rw [prodTypeDist_apply] at hprod
    rw [hprod, extendProfile_self]
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_otherTypeDist hν i, mul_one]

/-- **Product Tsallis entropy formula**: for any finite family of finite probability distributions
$(\nu_i)_{i \in \iota}$ and any $q \in \mathbb{R}$,
$H_q(\bigotimes_{i \in \iota} \nu_i) = \sum_i H(\nu_i)$ for $q = 1$, and
$H_q(\bigotimes_{i \in \iota} \nu_i) =
\bigl(1 - \prod_{i \in \iota} (1 + (1 - q) H_q(\nu_i))\bigr) / (q - 1)$
for $q \ne 1$. For $q \le 0$, this holds under the real power convention $0^0 = 1$ and $0^q = 0$
for $q < 0$ (the standard domain of Tsallis entropy is $q > 0$). -/
theorem tsallisEntropy_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    [instPi : Fintype (∀ i, X i)] (q : ℝ) {ν : ∀ i, X i → ℝ} (hν : ∀ i, IsProbDist (ν i)) :
    tsallisEntropy q (fun x : ∀ i, X i ↦ ∏ i, ν i (x i)) =
      if q = 1 then ∑ i : ι, finiteShannonEntropy (ν i)
      else (1 - ∏ i : ι, (1 + (1 - q) * tsallisEntropy q (ν i))) / (q - 1) := by
  classical
  obtain rfl : instPi = Pi.instFintype := Subsingleton.elim _ _
  by_cases hq : q = 1
  · subst hq
    simp [finiteShannonEntropy_pi hν]
  · simp only [hq, ↓reduceIte, tsallisEntropy_of_ne_one hq]
    have hpow : ∑ x : ∀ i, X i, (∏ i, ν i (x i)) ^ q =
        ∏ i : ι, ∑ a : X i, (ν i a) ^ q := by
      have hrpow : ∀ x : ∀ i, X i, (∏ i, ν i (x i)) ^ q = ∏ i, (ν i (x i)) ^ q :=
        fun x ↦ (Real.finsetProd_rpow Finset.univ (fun i ↦ ν i (x i))
          (fun i _ ↦ (hν i).nonneg (x i)) q).symm
      simp_rw [hrpow]
      exact (Fintype.prod_sum fun i (a : X i) ↦ (ν i a) ^ q).symm
    rw [hpow]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hq1]
    ring

/-- **Homogeneous product Tsallis entropy formula**: for an i.i.d. product $\nu^{\otimes \iota}$,
$H_q(\nu^{\otimes \iota}) = |\iota| H(\nu)$ for $q = 1$, and
$H_q(\nu^{\otimes \iota}) = \bigl(1 - (1 + (1 - q) H_q(\nu))^{|\iota|}\bigr) / (q - 1)$
for $q \ne 1$. For $q \le 0$, this holds under the real power convention $0^0 = 1$ and $0^q = 0$
for $q < 0$ (the standard domain of Tsallis entropy is $q > 0$). -/
theorem tsallisEntropy_pi_const {ι X : Type*} [Fintype ι] [Fintype X] [Fintype (ι → X)]
    (q : ℝ) {ν : X → ℝ} (hν : IsProbDist ν) :
    tsallisEntropy q (fun x : ι → X ↦ ∏ i, ν (x i)) =
      if q = 1 then (Fintype.card ι : ℝ) * finiteShannonEntropy ν
      else (1 - (1 + (1 - q) * tsallisEntropy q ν) ^ Fintype.card ι) / (q - 1) := by
  rw [tsallisEntropy_pi q (fun _ : ι ↦ hν)]
  split_ifs <;> simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_const]

private lemma isProbDist_fst_marginal {X Y : Type*} [Fintype X] [Fintype Y]
    {π : X × Y → ℝ} (hπ : IsProbDist π) :
    IsProbDist (fun x ↦ ∑ y, π (x, y)) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ Finset.sum_nonneg fun y _ ↦ hπ.nonneg (x, y), ?_⟩
  rw [← Fintype.sum_prod_type]
  exact hπ.sum_eq_one

private lemma isProbDist_snd_marginal {X Y : Type*} [Fintype X] [Fintype Y]
    {π : X × Y → ℝ} (hπ : IsProbDist π) :
    IsProbDist (fun y ↦ ∑ x, π (x, y)) := by
  rw [isProbDist_iff, Finset.sum_comm]
  refine ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ hπ.nonneg (x, y), ?_⟩
  rw [← Fintype.sum_prod_type]
  exact hπ.sum_eq_one

private lemma finiteShannonEntropy_pair_le_add {X Y : Type*} [Fintype X] [Fintype Y]
    {π : X × Y → ℝ} (hπ : IsProbDist π) :
    finiteShannonEntropy π ≤
      finiteShannonEntropy (fun x ↦ ∑ y, π (x, y)) +
        finiteShannonEntropy (fun y ↦ ∑ x, π (x, y)) := by
  set πX : X → ℝ := fun x ↦ ∑ y, π (x, y)
  set πY : Y → ℝ := fun y ↦ ∑ x, π (x, y)
  have hπX : IsProbDist πX := isProbDist_fst_marginal hπ
  have hπY : IsProbDist πY := isProbDist_snd_marginal hπ
  have hpt : ∀ x y, π (x, y) - πX x * πY y ≤
      π (x, y) * Real.log (π (x, y)) - π (x, y) * Real.log (πX x) -
        π (x, y) * Real.log (πY y) := by
    intro x y
    by_cases hx0 : πX x = 0
    · have hxy0 : π (x, y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hπ.nonneg (x, y')).mp hx0 y (Finset.mem_univ y)
      simp [hx0, hxy0]
    by_cases hy0 : πY y = 0
    · have hxy0 : π (x, y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ hπ.nonneg (x', y)).mp hy0 x (Finset.mem_univ x)
      simp [hy0, hxy0]
    have hxpos : 0 < πX x := lt_of_le_of_ne (hπX.nonneg x) (Ne.symm hx0)
    have hypos : 0 < πY y := lt_of_le_of_ne (hπY.nonneg y) (Ne.symm hy0)
    have hrpos : 0 < πX x * πY y := mul_pos hxpos hypos
    have hlog := Real.self_sub_one_le_mul_log (div_nonneg (hπ.nonneg (x, y)) hrpos.le)
    have hmul := mul_le_mul_of_nonneg_right hlog hrpos.le
    rw [sub_mul, div_mul_cancel₀ _ hrpos.ne', one_mul, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hrpos.ne'] at hmul
    by_cases hxy0 : π (x, y) = 0
    · simp [hxy0, hrpos.le]
    · rw [Real.log_div hxy0 hrpos.ne', Real.log_mul hx0 hy0] at hmul
      linarith
  have hsum_pt : (∑ x : X, ∑ y : Y, (π (x, y) - πX x * πY y)) ≤
      ∑ x : X, ∑ y : Y, (π (x, y) * Real.log (π (x, y)) - π (x, y) * Real.log (πX x) -
        π (x, y) * Real.log (πY y)) :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
  have hlhs : ∑ x : X, ∑ y : Y, (π (x, y) - πX x * πY y) = 0 := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hπY.sum_eq_one, mul_one, hπX.sum_eq_one]
    rw [← Fintype.sum_prod_type (f := fun p : X × Y ↦ π p), hπ.sum_eq_one, sub_self]
  have hrhs : ∑ x : X, ∑ y : Y, (π (x, y) * Real.log (π (x, y)) - π (x, y) * Real.log (πX x) -
      π (x, y) * Real.log (πY y)) =
      -finiteShannonEntropy π + finiteShannonEntropy πX + finiteShannonEntropy πY := by
    simp_rw [Finset.sum_sub_distrib]
    have s1 : ∑ x : X, ∑ y : Y, π (x, y) * Real.log (π (x, y)) = -finiteShannonEntropy π := by
      rw [finiteShannonEntropy_def,
        ← Fintype.sum_prod_type (f := fun p : X × Y ↦ π p * Real.log (π p))]
      ring
    have s2 : ∑ x : X, ∑ y : Y, π (x, y) * Real.log (πX x) = -finiteShannonEntropy πX := by
      rw [finiteShannonEntropy_def, neg_neg]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_mul]
    have s3 : ∑ x : X, ∑ y : Y, π (x, y) * Real.log (πY y) = -finiteShannonEntropy πY := by
      rw [finiteShannonEntropy_def, neg_neg, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul]
    rw [s1, s2, s3]
    ring
  linarith

/-- **Subadditivity of binary joint Tsallis entropy for $q \ge 1$**: for every $q \ge 1$ and every
joint finite probability distribution $\pi$ on $X \times Y$,
$H_q(\pi) \le H_q(\pi_X) + H_q(\pi_Y)$. -/
theorem tsallisEntropy_pair_le_add {X Y : Type*} [Fintype X] [Fintype Y] {q : ℝ} (hq : 1 ≤ q)
    {π : X × Y → ℝ} (hπ : IsProbDist π) :
    tsallisEntropy q π ≤
      tsallisEntropy q (fun x ↦ ∑ y, π (x, y)) +
        tsallisEntropy q (fun y ↦ ∑ x, π (x, y)) := by
  rcases hq.eq_or_lt with rfl | hgt
  · simp only [tsallisEntropy_one]
    exact finiteShannonEntropy_pair_le_add hπ
  -- Step 1: Construct conditional distributions `p(y | x)` and bound each x-row.
  set πX : X → ℝ := fun x ↦ ∑ y, π (x, y)
  set πY : Y → ℝ := fun y ↦ ∑ x, π (x, y)
  have hπX : IsProbDist πX := isProbDist_fst_marginal hπ
  let cond : X → Y → ℝ := fun x y ↦ if πX x = 0 then 0 else π (x, y) / πX x
  have hcond_nonneg : ∀ x y, 0 ≤ cond x y := fun x y ↦ by
    dsimp only [cond]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hπ.nonneg (x, y)) (hπX.nonneg x)
  have hmul_cond : ∀ x y, πX x * cond x y = π (x, y) := fun x y ↦ by
    dsimp only [cond]
    split_ifs with hx0
    · have hxy0 : π (x, y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hπ.nonneg (x, y')).mp hx0 y (Finset.mem_univ y)
      simp [hx0, hxy0]
    · exact mul_div_cancel₀ _ hx0
  have hrow : ∀ x : X, πX x ^ q - ∑ y : Y, π (x, y) ^ q ≤
      πX x - ∑ y : Y, πX x * (cond x y) ^ q := fun x ↦ by
    by_cases hx0 : πX x = 0
    · have hxy0 : ∀ y : Y, π (x, y) = 0 := fun y ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hπ.nonneg (x, y')).mp hx0 y (Finset.mem_univ y)
      simp [hx0, hxy0, Real.zero_rpow (by linarith : q ≠ 0)]
    · have hcond_sum : ∑ y : Y, cond x y = 1 := by
        have h1 : ∀ y : Y, cond x y = π (x, y) / πX x :=
          fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx0
        simp_rw [h1, ← Finset.sum_div]
        exact div_self hx0
      have hcond_rpow_le : ∑ y : Y, (cond x y) ^ q ≤ 1 := by
        rw [← hcond_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have hle1 : cond x y ≤ 1 := by
          rw [← hcond_sum]
          exact Finset.single_le_sum (fun y' _ ↦ hcond_nonneg x y') (Finset.mem_univ y)
        exact Real.rpow_le_self_of_le_one (hcond_nonneg x y) hle1 hgt.le
      have hπX_rpow_le : πX x ^ q ≤ πX x :=
        Real.rpow_le_self_of_le_one (hπX.nonneg x) (hπX.le_one x) hgt.le
      have hmul := mul_le_mul_of_nonneg_right hπX_rpow_le (sub_nonneg.mpr hcond_rpow_le)
      have hprod_eq : ∑ y : Y, πX x ^ q * (cond x y) ^ q = ∑ y : Y, π (x, y) ^ q := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Real.mul_rpow (hπX.nonneg x) (hcond_nonneg x y), hmul_cond]
      rw [mul_sub, mul_one, Finset.mul_sum, hprod_eq, mul_sub, mul_one, Finset.mul_sum] at hmul
      exact hmul
  -- Step 2: Sum row bounds and apply Jensen's inequality to `t ↦ t ^ q` along `πX`.
  have hsum_rows : ∑ x : X, πX x ^ q - ∑ x : X, ∑ y : Y, π (x, y) ^ q ≤
      1 - ∑ y : Y, ∑ x : X, πX x * (cond x y) ^ q := by
    have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hrow x
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hπX.sum_eq_one] at hs
    conv_rhs at hs => rhs; rw [Finset.sum_comm]
    exact hs
  have hjensen : ∑ y : Y, πY y ^ q ≤ ∑ y : Y, ∑ x : X, πX x * (cond x y) ^ q := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hj := (convexOn_rpow hgt.le).map_sum_le (t := Finset.univ)
      (w := πX) (p := fun x ↦ cond x y) (fun x _ ↦ hπX.nonneg x) hπX.sum_eq_one
      (fun x _ ↦ hcond_nonneg x y)
    have hsum_c : ∑ x : X, πX x • cond x y = πY y := by
      simp_rw [smul_eq_mul, hmul_cond]
      rfl
    rw [hsum_c] at hj
    simpa only [smul_eq_mul] using hj
  -- Step 3: Combine inequalities and divide by `q - 1 > 0`.
  rw [tsallisEntropy_of_ne_one hgt.ne', tsallisEntropy_of_ne_one hgt.ne',
    tsallisEntropy_of_ne_one hgt.ne', Fintype.sum_prod_type]
  have hnum : 1 - ∑ x : X, ∑ y : Y, π (x, y) ^ q ≤
      (1 - ∑ x : X, πX x ^ q) + (1 - ∑ y : Y, πY y ^ q) := by
    linarith
  rw [← add_div]
  exact div_le_div_of_nonneg_right hnum (sub_pos.mpr hgt).le

private def splitInsertSubsetEquiv {ι : Type*} [DecidableEq ι] (X : ι → Type*) (i : ι)
    (s : Finset ι) (his : i ∉ s) :
    (∀ j : {j : ι // j ∈ insert i s}, X j.val) ≃ X i × (∀ j : {j : ι // j ∈ s}, X j.val) where
  toFun u := (u ⟨i, Finset.mem_insert_self i s⟩, fun j ↦ u ⟨j.val, Finset.mem_insert_of_mem
      j.property⟩)
  invFun p j :=
    if hji : j.val = i then cast (congrArg X hji.symm) p.1
    else p.2 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left hji⟩
  left_inv u := by
    ext ⟨j1, hj1⟩
    dsimp only
    split_ifs with hji
    · subst hji; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, v⟩
    refine Prod.ext ?_ (funext fun ⟨j1, hj1⟩ ↦ ?_)
    · simp
    · have hne : j1 ≠ i := ne_of_mem_of_not_mem hj1 his
      simp [hne]

private def splitComplInsertEquiv {ι : Type*} [DecidableEq ι] (X : ι → Type*) (i : ι)
    (s : Finset ι) (his : i ∉ s) :
    (∀ j : {j : ι // j ∉ s}, X j.val) ≃
      X i × (∀ j : {j : ι // j ∉ insert i s}, X j.val) where
  toFun w := (w ⟨i, his⟩, fun j ↦ w ⟨j.val, fun h ↦ j.property (Finset.mem_insert_of_mem h)⟩)
  invFun p j :=
    if hji : j.val = i then cast (congrArg X hji.symm) p.1
    else p.2 ⟨j.val, fun h ↦ (Finset.mem_insert.mp h).elim hji j.property⟩
  left_inv w := by
    ext ⟨j1, hj1⟩
    dsimp only
    split_ifs with hji
    · subst hji; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, w'⟩
    refine Prod.ext ?_ (funext fun ⟨j1, hj1⟩ ↦ ?_)
    · simp
    · have hne : j1 ≠ i := fun h ↦ hj1 (h ▸ Finset.mem_insert_self i s)
      simp [hne]

private lemma piEquivPiSubtypeProd_symm_insert {ι : Type*} [DecidableEq ι] (X : ι → Type*)
    (i : ι) (s : Finset ι) (his : i ∉ s) (a : X i) (v : ∀ j : {j : ι // j ∈ s}, X j.val)
    (w' : ∀ j : {j : ι // j ∉ insert i s}, X j.val) :
    (Equiv.piEquivPiSubtypeProd (fun j ↦ j ∈ insert i s) X).symm
        ((splitInsertSubsetEquiv X i s his).symm (a, v), w') =
      (Equiv.piEquivPiSubtypeProd (fun j ↦ j ∈ s) X).symm
        (v, (splitComplInsertEquiv X i s his).symm (a, w')) := by
  ext k
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply, splitInsertSubsetEquiv, splitComplInsertEquiv,
    Equiv.coe_fn_symm_mk]
  by_cases hki : k = i
  · subst hki
    simp [his]
  · by_cases hks : k ∈ s
    · simp [hki, hks]
    · simp [hki, hks]

private lemma sum_otherTypes_eq_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (π : (∀ j, X j) → ℝ) (i : ι) (a : X i)
    [DecidablePred (fun x : ∀ j, X j ↦ x i = a)] :
    (∑ w : OtherTypes X i, π (extendProfile i a w)) =
      ∑ x ∈ Finset.univ.filter (fun x : ∀ j, X j ↦ x i = a), π x := by
  let S := Finset.univ.filter (fun x : ∀ j, X j ↦ x i = a)
  let e : OtherTypes X i ≃ S :=
    { toFun := fun w ↦
        ⟨extendProfile i a w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendProfile_self i a w⟩⟩
      invFun := fun x ↦ restrictOther i x.val
      left_inv := fun w ↦ restrictOther_extendProfile i a w
      right_inv := fun x ↦ Subtype.ext (by
        have hx : x.val i = a := (Finset.mem_filter.mp x.property).2
        conv_rhs => rw [← extendProfile_restrictOther_self i x.val, hx]) }
  rw [← Finset.sum_coe_sort S π]
  exact Fintype.sum_equiv e _ (fun x : S ↦ π x.val) (fun _ ↦ rfl)

/-- **Multipartite Tsallis entropy subadditivity for $q \ge 1$**: for every finite family of finite
types $(X_i)_{i \in \iota}$, every $q \ge 1$, and every joint probability distribution $\pi$ on
$\prod_{i \in \iota} X_i$,
$H_q(\pi) \le \sum_{i \in \iota} H_q(\pi_i)$. -/
theorem tsallisEntropy_pi_marginal_le_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [instPi : Fintype (∀ i, X i)]
    {q : ℝ} (hq : 1 ≤ q) {π : (∀ i, X i) → ℝ} (hπ : IsProbDist π) :
    tsallisEntropy q π ≤
      ∑ i : ι, tsallisEntropy q
        (fun a : X i ↦ ∑ x ∈ Finset.univ.filter (fun x : ∀ j, X j ↦ x i = a), π x) := by
  classical
  obtain rfl : instPi = Pi.instFintype := Subsingleton.elim _ _
  -- Step 1: Define subset marginals `marg s` and verify each is a probability distribution.
  let marg : ∀ s : Finset ι, (∀ i : {i : ι // i ∈ s}, X i.val) → ℝ := fun s u ↦
    ∑ w : (∀ j : {j : ι // j ∉ s}, X j.val),
      π ((Equiv.piEquivPiSubtypeProd (fun j ↦ j ∈ s) X).symm (u, w))
  have hmarg_prob : ∀ s : Finset ι, IsProbDist (marg s) := fun s ↦ by
    rw [isProbDist_iff]
    refine ⟨fun u ↦ Finset.sum_nonneg fun w _ ↦ hπ.nonneg _, ?_⟩
    rw [← Fintype.sum_prod_type
      (f := fun p : (∀ i : {i : ι // i ∈ s}, X i.val) × (∀ j : {j : ι // j ∉ s}, X j.val) ↦
        π ((Equiv.piEquivPiSubtypeProd (fun j ↦ j ∈ s) X).symm p))]
    exact ((Equiv.piEquivPiSubtypeProd (fun j ↦ j ∈ s) X).symm.sum_comp π).trans hπ.sum_eq_one
  -- Step 2: Prove subadditivity `H_q(marg s) ≤ ∑ i ∈ s, H_q(π_i)` by Finset induction.
  have hind : ∀ s : Finset ι, tsallisEntropy q (marg s) ≤
      ∑ i ∈ s, tsallisEntropy q (fun a : X i ↦ ∑ w : OtherTypes X i, π (extendProfile i a w)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      have hempty : IsEmpty {i : ι // i ∈ (∅ : Finset ι)} :=
        ⟨fun i ↦ Finset.notMem_empty i.val i.property⟩
      have hcard : Fintype.card (∀ i : {i : ι // i ∈ (∅ : Finset ι)}, X i.val) = 1 :=
        Fintype.card_unique
      rcases hq.eq_or_lt with rfl | hgt
      · rw [tsallisEntropy_one]
        have hle := finiteShannonEntropy_le_log_card (hmarg_prob ∅)
        rwa [hcard, Nat.cast_one, Real.log_one] at hle
      · have hle := tsallisEntropy_le_uniform_of_one_lt hgt (hmarg_prob ∅)
        rwa [hcard, Nat.cast_one, Real.one_rpow, sub_self, zero_div] at hle
    | insert i s his ih =>
      rw [Finset.sum_insert his]
      let e := splitInsertSubsetEquiv X i s his
      let eCompl := splitComplInsertEquiv X i s his
      have hcomp : tsallisEntropy q (marg (insert i s)) =
          tsallisEntropy q ((marg (insert i s)) ∘ e.symm) :=
        (tsallisEntropy_comp_equiv q e.symm (marg (insert i s))).symm
      have hpair := tsallisEntropy_pair_le_add hq ((hmarg_prob (insert i s)).comp_equiv e.symm)
      have hfst : (fun a : X i ↦
          ∑ v : (∀ j : {j : ι // j ∈ s}, X j.val), (marg (insert i s) ∘ e.symm) (a, v)) =
          fun a : X i ↦ ∑ w : OtherTypes X i, π (extendProfile i a w) := by
        ext a
        dsimp only [Function.comp_apply, marg, e, eCompl]
        simp_rw [piEquivPiSubtypeProd_symm_insert X i s his]
        rw [← Fintype.sum_prod_type
          (f := fun p : (∀ j : {j : ι // j ∈ s}, X j.val) ×
              (∀ j : {j : ι // j ∉ insert i s}, X j.val) ↦
            π ((Equiv.piEquivPiSubtypeProd (fun j ↦ j ∈ s) X).symm
              (p.1, (splitComplInsertEquiv X i s his).symm (a, p.2))))]
        let ePair :
            ((∀ j : {j : ι // j ∈ s}, X j.val) × (∀ j : {j : ι // j ∉ insert i s}, X j.val)) ≃
              OtherTypes X i :=
          { toFun := fun p j ↦
              if hjs : j.val ∈ s then p.1 ⟨j.val, hjs⟩
              else p.2 ⟨j.val, fun h ↦ (Finset.mem_insert.mp h).elim j.property hjs⟩
            invFun := fun w ↦
              (fun j ↦ w ⟨j.val, ne_of_mem_of_not_mem j.property his⟩,
               fun j ↦ w ⟨j.val, fun h ↦ j.property (Finset.mem_insert.mpr (Or.inl h))⟩)
            left_inv := fun p ↦ by
              rcases p with ⟨v, w'⟩
              refine Prod.ext (funext fun ⟨j1, hj1⟩ ↦ ?_) (funext fun ⟨j1, hj1⟩ ↦ ?_)
              · simp [hj1]
              · have hjs : j1 ∉ s := fun h ↦ hj1 (Finset.mem_insert_of_mem h)
                simp [hjs]
            right_inv := fun w ↦ by
              ext ⟨j1, hj1⟩
              dsimp only
              split_ifs <;> rfl }
        refine Fintype.sum_equiv ePair _ (fun w ↦ π (extendProfile i a w)) fun p ↦ ?_
        congr 1
        ext k
        by_cases hki : k = i
        · subst hki
          simp [splitComplInsertEquiv, his]
        · by_cases hks : k ∈ s
          · simp [splitComplInsertEquiv, ePair, hki, hks]
          · simp [splitComplInsertEquiv, ePair, hki, hks]
      have hsnd : (fun v : (∀ j : {j : ι // j ∈ s}, X j.val) ↦
          ∑ a : X i, (marg (insert i s) ∘ e.symm) (a, v)) = marg s := by
        ext v
        dsimp only [Function.comp_apply, marg, e, eCompl]
        simp_rw [piEquivPiSubtypeProd_symm_insert X i s his]
        rw [← Fintype.sum_prod_type
          (f := fun p : X i × (∀ j : {j : ι // j ∉ insert i s}, X j.val) ↦
            π ((Equiv.piEquivPiSubtypeProd (fun j ↦ j ∈ s) X).symm
              (v, (splitComplInsertEquiv X i s his).symm p)))]
        exact eCompl.symm.sum_comp fun w ↦
          π ((Equiv.piEquivPiSubtypeProd (fun j ↦ j ∈ s) X).symm (v, w))
      rw [hfst, hsnd] at hpair
      rw [hcomp]
      linarith [hpair, ih]
  -- Step 3: Specialize `s = Finset.univ` and rewrite coordinate marginals via `Finset.filter`.
  let eUniv : (∀ j : {j : ι // j ∈ (Finset.univ : Finset ι)}, X j.val) ≃ (∀ j : ι, X j) :=
    { toFun := fun u j ↦ u ⟨j, Finset.mem_univ j⟩
      invFun := fun x j ↦ x j.val
      left_inv := fun u ↦ by ext ⟨j, hj⟩; rfl
      right_inv := fun x ↦ by ext j; rfl }
  have hpi_eq : π = marg Finset.univ ∘ eUniv.symm := by
    ext x
    dsimp only [Function.comp_apply, marg, eUniv]
    have hempty : IsEmpty {j : ι // j ∉ (Finset.univ : Finset ι)} :=
      ⟨fun j ↦ j.property (Finset.mem_univ j.val)⟩
    rw [Fintype.sum_unique]
    congr 1
    ext k
    simp
  have huniv := hind Finset.univ
  have hsum_eq :
      (∑ i : ι, tsallisEntropy q (fun a : X i ↦ ∑ w : OtherTypes X i, π (extendProfile i a w))) =
      ∑ i : ι, tsallisEntropy q
        (fun a : X i ↦ ∑ x ∈ Finset.univ.filter (fun x : ∀ j, X j ↦ x i = a), π x) := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (tsallisEntropy q) (funext fun a ↦ ?_)
    exact sum_otherTypes_eq_filter π i a
  conv_lhs => rw [hpi_eq, tsallisEntropy_comp_equiv]
  exact huniv.trans_eq hsum_eq

/-- **Failure of subadditivity for $0 < q < 1$**: at $q = 1/2$ and the uniform distribution on
`Fin 2 × Fin 2`, $H_{1/2}(\pi_X) + H_{1/2}(\pi_Y) = 4(\sqrt{2} - 1) < 2 = H_{1/2}(\pi)$. -/
theorem exists_tsallisEntropy_pair_gt_add_of_lt_one :
    ∃ (q : ℝ), 0 < q ∧ q < 1 ∧ ∃ (π : Fin 2 × Fin 2 → ℝ), IsProbDist π ∧
      tsallisEntropy q (fun x ↦ ∑ y, π (x, y)) + tsallisEntropy q (fun y ↦ ∑ x, π (x, y)) <
        tsallisEntropy q π := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun _ : Fin 2 × Fin 2 ↦ (1 / 4 : ℝ), ?_, ?_⟩
  · rw [isProbDist_iff, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
    exact ⟨fun _ ↦ by norm_num, by norm_num⟩
  · have hj : tsallisEntropy (1 / 2) (fun _ : Fin 2 × Fin 2 ↦ (1 / 4 : ℝ)) = 2 := by
      rw [tsallisEntropy_of_ne_one (by norm_num), Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have hq4 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hq4]
      norm_num
    have hm1 : (fun _ : Fin 2 ↦ ∑ _ : Fin 2, (1 / 4 : ℝ)) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
      ext _; rw [Fin.sum_univ_two]; norm_num
    have hm_val : tsallisEntropy (1 / 2) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
        2 * (Real.sqrt 2 - 1) := by
      rw [tsallisEntropy_of_ne_one (by norm_num), Fin.sum_univ_two, one_div,
        Real.inv_rpow (by norm_num)]
      have hsq2 : (2 : ℝ) ^ (2⁻¹ : ℝ) = Real.sqrt 2 := by
        rw [← one_div, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [hsq2]
      field_simp [hne]
      linarith [hsq]
    rw [hj, hm1, hm_val]
    have hlt : 2 * Real.sqrt 2 < 3 := by
      have hsq_lt : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith

end ProductSubadditivity

/-! ### 2. Bochner-integral Jensen inequality for $q > 0$ -/

section IntegralJensen

private lemma integrable_coord_of_ae_isProbDist {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype X]
    {κ : Ω → X → ℝ} (hmeas : Measurable κ) (hprob : ∀ᵐ ω ∂P, IsProbDist (κ ω)) (x : X) :
    Integrable (fun ω ↦ κ ω x) P := by
  refine Integrable.of_bound ((measurable_pi_apply x).comp hmeas).aestronglyMeasurable 1 ?_
  filter_upwards [hprob] with ω hω
  rw [Real.norm_of_nonneg (hω.nonneg x)]
  exact hω.le_one x

private lemma integrable_coord_rpow_of_ae_isProbDist {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype X] {q : ℝ} (hq : 0 < q)
    {κ : Ω → X → ℝ} (hmeas : Measurable κ) (hprob : ∀ᵐ ω ∂P, IsProbDist (κ ω)) (x : X) :
    Integrable (fun ω ↦ (κ ω x) ^ q) P := by
  have hm : Measurable (fun ω ↦ (κ ω x) ^ q) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hq.le).measurable.comp
      ((measurable_pi_apply x).comp hmeas)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hprob] with ω hω
  have hnonneg : 0 ≤ (κ ω x) ^ q := Real.rpow_nonneg (hω.nonneg x) q
  rw [Real.norm_of_nonneg hnonneg]
  simpa using Real.rpow_le_rpow (hω.nonneg x) (hω.le_one x) hq.le

private lemma integrable_coord_mul_log_of_ae_isProbDist {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype X]
    {κ : Ω → X → ℝ} (hmeas : Measurable κ) (hprob : ∀ᵐ ω ∂P, IsProbDist (κ ω)) (x : X) :
    Integrable (fun ω ↦ κ ω x * Real.log (κ ω x)) P := by
  have hm : Measurable (fun ω ↦ κ ω x * Real.log (κ ω x)) :=
    Real.continuous_mul_log.measurable.comp ((measurable_pi_apply x).comp hmeas)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hprob] with ω hω
  have heq : κ ω x * Real.log (κ ω x) = -Real.negMulLog (κ ω x) := by
    rw [Real.negMulLog_def]; ring
  rw [heq, norm_neg, Real.norm_of_nonneg (Real.negMulLog_nonneg (hω.nonneg x) (hω.le_one x))]
  linarith [Real.negMulLog_le_one_sub_self (hω.nonneg x), hω.nonneg x]

/-- **Bochner-integral Jensen inequality for Tsallis entropy**: for every probability space
$(\Omega, P)$, finite type $X$, order $q > 0$, and measurable kernel
$\kappa : \Omega \to (X \to \mathbb{R})$ taking values in probability distributions $P$-almost
everywhere,
$\int_\Omega H_q(\kappa(\omega))\,dP(\omega) \le
H_q\bigl(x \mapsto \int_\Omega \kappa(\omega, x)\,dP(\omega)\bigr)$. -/
theorem integral_tsallisEntropy_le_tsallisEntropy_integral
    {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype X] {q : ℝ} (hq : 0 < q) {κ : Ω → X → ℝ}
    (hmeas : Measurable κ) (hprob : ∀ᵐ ω ∂P, IsProbDist (κ ω)) :
    ∫ ω, tsallisEntropy q (κ ω) ∂P ≤ tsallisEntropy q (fun x ↦ ∫ ω, κ ω x ∂P) := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · have hint_rpow : ∀ x : X, Integrable (fun ω ↦ (κ ω x) ^ q) P :=
      integrable_coord_rpow_of_ae_isProbDist hq hmeas hprob
    have hj_coord : ∀ x : X, ∫ ω, (κ ω x) ^ q ∂P ≤ (∫ ω, κ ω x ∂P) ^ q := fun x ↦ by
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ -(t ^ q)) :=
        (Real.strictConcaveOn_rpow hq hlt).concaveOn.neg
      have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ q)) (Set.Ici (0 : ℝ)) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hq.le).neg.continuousOn
      have hj := hconv.map_integral_le hcont isClosed_Ici
        (hprob.mono fun ω hω ↦ hω.nonneg x)
        (integrable_coord_of_ae_isProbDist hmeas hprob x)
        (hint_rpow x).neg
      change -(∫ ω, κ ω x ∂P) ^ q ≤ ∫ ω, -(κ ω x) ^ q ∂P at hj
      rw [integral_neg] at hj
      linarith
    have hsum_le : ∫ ω, (∑ x : X, (κ ω x) ^ q) ∂P ≤ ∑ x : X, (∫ ω, κ ω x ∂P) ^ q := by
      rw [integral_finsetSum Finset.univ fun x _ ↦ hint_rpow x]
      exact Finset.sum_le_sum fun x _ ↦ hj_coord x
    have hrew : ∀ ν : X → ℝ, tsallisEntropy q ν = ((∑ x : X, (ν x) ^ q) - 1) / (1 - q) :=
      fun ν ↦ by
        rw [tsallisEntropy_of_ne_one hlt.ne]
        have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hlt.ne.symm
        have h2 : q - 1 ≠ 0 := sub_ne_zero.mpr hlt.ne
        field_simp [h1, h2]; ring
    simp_rw [hrew]
    rw [integral_div, integral_sub (integrable_finsetSum Finset.univ fun x _ ↦ hint_rpow x)
      (integrable_const (1 : ℝ)), integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hsum_le 1) (sub_pos.mpr hlt).le
  · have hint_log : ∀ x : X, Integrable (fun ω ↦ κ ω x * Real.log (κ ω x)) P :=
      integrable_coord_mul_log_of_ae_isProbDist hmeas hprob
    have hj_coord : ∀ x : X,
        (∫ ω, κ ω x ∂P) * Real.log (∫ ω, κ ω x ∂P) ≤ ∫ ω, κ ω x * Real.log (κ ω x) ∂P :=
      fun x ↦ Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
        isClosed_Ici (hprob.mono fun ω hω ↦ hω.nonneg x)
        (integrable_coord_of_ae_isProbDist hmeas hprob x) (hint_log x)
    simp_rw [tsallisEntropy_one, finiteShannonEntropy_def]
    rw [integral_neg, integral_finsetSum Finset.univ fun x _ ↦ hint_log x, neg_le_neg_iff]
    exact Finset.sum_le_sum fun x _ ↦ hj_coord x
  · have hint_rpow : ∀ x : X, Integrable (fun ω ↦ (κ ω x) ^ q) P :=
      integrable_coord_rpow_of_ae_isProbDist hq hmeas hprob
    have hj_coord : ∀ x : X, (∫ ω, κ ω x ∂P) ^ q ≤ ∫ ω, (κ ω x) ^ q ∂P := fun x ↦ by
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Ici (0 : ℝ)) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hq.le).continuousOn
      exact (convexOn_rpow hgt.le).map_integral_le hcont isClosed_Ici
        (hprob.mono fun ω hω ↦ hω.nonneg x)
        (integrable_coord_of_ae_isProbDist hmeas hprob x) (hint_rpow x)
    have hsum_le : ∑ x : X, (∫ ω, κ ω x ∂P) ^ q ≤ ∫ ω, (∑ x : X, (κ ω x) ^ q) ∂P := by
      rw [integral_finsetSum Finset.univ fun x _ ↦ hint_rpow x]
      exact Finset.sum_le_sum fun x _ ↦ hj_coord x
    simp_rw [tsallisEntropy_of_ne_one hgt.ne']
    rw [integral_div, integral_sub (integrable_const (1 : ℝ))
      (integrable_finsetSum Finset.univ fun x _ ↦ hint_rpow x),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact div_le_div_of_nonneg_right (sub_le_sub_left hsum_le 1) (sub_pos.mpr hgt).le

end IntegralJensen

end InformationTheory
