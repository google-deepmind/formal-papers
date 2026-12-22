/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DifferenceEquation.DiscreteHardy.Basic
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.MeanInequalities

/-!
# Discrete Poisson Kernel and Discrete Hardy Spaces on $\mathbb{Z}^n$

Foundational infrastructure (under standard Lean axioms) for real-variable discrete Hardy spaces
$H^p(\mathbb{Z}^n)$ ($0 < p \le 1$) on the integer lattice $\mathbb{Z}^n$ (`Fin n → ℤ`),
following Boza and Carro:

1. **Euclidean lattice norm and inverse-power summability**: `MeasureTheory.latticeToEuclid`
   and `MeasureTheory.latticeNorm`, together with triangle, coordinate, and norm bounds and
   convergence of $\sum_{k \in \mathbb{Z}^n \setminus \{0\}} |k|^{-(n + \varepsilon)}$ for every
   $\varepsilon > 0$ (`MeasureTheory.tsum_inv_latticeNorm_rpow_lt_top`).
2. **Discrete Poisson kernel and maximal operator**: dimensional normalization constant
   `MeasureTheory.discretePoissonConst`, Poisson kernel `MeasureTheory.discretePoissonKernel` with
   the uniform $\ell^1(\mathbb{Z}^n)$ bound `MeasureTheory.exists_tsum_discretePoissonKernel_le`,
   convolution `MeasureTheory.discretePoissonConv`, and radial maximal function
   `MeasureTheory.discretePoissonMaximalENorm`.
3. **Discrete Hardy spaces $H^p(\mathbb{Z}^n)$**: extended quasinorm
   `MeasureTheory.discreteHardyEQuasinorm`, membership predicate `MeasureTheory.MemDiscreteHardy`,
   embeddings $H^p(\mathbb{Z}^n) \hookrightarrow \ell^p(\mathbb{Z}^n)
   \hookrightarrow \ell^r(\mathbb{Z}^n)$ ($0 < p \le r$), convergence transfer lemmas, and scaling
   equivalence under arbitrary positive normalization constants.
4. **Witnesses (under standard Lean axioms)**: failure of $\delta_0 \in H^p(\mathbb{Z}^n)$ for all
   $n \ge 1$ and
   $0 < p \le 1$ (`MeasureTheory.not_memDiscreteHardy_single`), and the $n = 0$ degenerate case
   (`MeasureTheory.memDiscreteHardy_zero_dim_single`).

## Main declarations

* `MeasureTheory.latticeToEuclid`, `MeasureTheory.latticeNorm`, `MeasureTheory.latticeNorm_def`,
  `MeasureTheory.one_le_latticeNorm_of_ne_zero`, `MeasureTheory.latticeNorm_add_le`,
  `MeasureTheory.tsum_inv_latticeNorm_rpow_lt_top`, `MeasureTheory.summable_inv_latticeNorm_rpow`.
* `MeasureTheory.discretePoissonConst`, `MeasureTheory.discretePoissonConst_pos`,
  `MeasureTheory.discretePoissonKernel`, `MeasureTheory.discretePoissonKernel_def`,
  `MeasureTheory.exists_tsum_discretePoissonKernel_le`, `MeasureTheory.discretePoissonConv`,
  `MeasureTheory.discretePoissonConv_def`, `MeasureTheory.discretePoissonMaximalENorm`,
  `MeasureTheory.discretePoissonMaximal`.
* `MeasureTheory.discreteHardyEQuasinorm`, `MeasureTheory.discreteHardyEQuasinorm_def`,
  `MeasureTheory.MemDiscreteHardy`, `MeasureTheory.memDiscreteHardy_def`,
  `MeasureTheory.eLpNorm_ofReal_count_eq_tsum`, `MeasureTheory.eLpNorm_top_count_eq_iSup`,
  `MeasureTheory.eLpNorm_le_of_le_discreteHardyEQuasinorm`,
  `MeasureTheory.tendsto_eLpNorm_of_tendsto_discreteHardyEQuasinorm`,
  `MeasureTheory.tendsto_apply_of_tendsto_discreteHardyEQuasinorm`,
  `MeasureTheory.discreteHardyEQuasinorm_pos_const_equiv`.
* `MeasureTheory.not_memDiscreteHardy_single`, `MeasureTheory.memDiscreteHardy_zero_dim_single`.

## References

* Pablo Rocha, *A note about the discrete Riesz potential on $\mathbb{Z}^n$*, arXiv:2407.15262
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace MeasureTheory

/-! ### 1. Euclidean Lattice Norm and Inverse-Power Series -/

section LatticeGeometry

/-- Canonical embedding of `Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
def latticeToEuclid {n : ℕ} (j : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun l ↦ (j l : ℝ))

/-- Unfolding formula for `latticeToEuclid`. -/
theorem latticeToEuclid_def {n : ℕ} (j : Fin n → ℤ) :
    latticeToEuclid j = WithLp.toLp 2 (fun l ↦ (j l : ℝ)) := rfl

@[simp, grind =] theorem latticeToEuclid_apply {n : ℕ} (j : Fin n → ℤ) (l : Fin n) :
    (latticeToEuclid j).ofLp l = (j l : ℝ) := rfl

@[simp, grind =] theorem latticeToEuclid_zero {n : ℕ} : latticeToEuclid (0 : Fin n → ℤ) = 0 := by
  ext l; simp

@[simp] theorem latticeToEuclid_neg {n : ℕ} (j : Fin n → ℤ) :
    latticeToEuclid (-j) = -latticeToEuclid j := by ext l; simp

@[simp] theorem latticeToEuclid_add {n : ℕ} (i j : Fin n → ℤ) :
    latticeToEuclid (i + j) = latticeToEuclid i + latticeToEuclid j := by ext l; simp

@[simp] theorem latticeToEuclid_sub {n : ℕ} (i j : Fin n → ℤ) :
    latticeToEuclid (i - j) = latticeToEuclid i - latticeToEuclid j := by ext l; simp

/-- Euclidean norm `√(∑ l, (j l)^2)` on the integer lattice `Fin n → ℤ`. -/
noncomputable def latticeNorm {n : ℕ} (j : Fin n → ℤ) : ℝ :=
  √(PaperLib.Lattice.latticeNormSq j : ℝ)

/-- Unfolding formula for `latticeNorm`. -/
theorem latticeNorm_def {n : ℕ} (j : Fin n → ℤ) :
    latticeNorm j = √(PaperLib.Lattice.latticeNormSq j : ℝ) := rfl

/-- Identification of `latticeNorm j` with the norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem latticeNorm_eq_norm_latticeToEuclid {n : ℕ} (j : Fin n → ℤ) :
    latticeNorm j = ‖latticeToEuclid j‖ := by
  rw [latticeNorm_def, PaperLib.Lattice.cast_latticeNormSq]
  have hsq : ‖latticeToEuclid j‖ ^ 2 = ∑ l : Fin n, (j l : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [Real.norm_eq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem latticeNorm_nonneg {n : ℕ} (j : Fin n → ℤ) : 0 ≤ latticeNorm j := Real.sqrt_nonneg _

@[simp] theorem latticeNorm_zero {n : ℕ} : latticeNorm (0 : Fin n → ℤ) = 0 := by
  simp [latticeNorm_def]

@[simp] theorem latticeNorm_neg {n : ℕ} (j : Fin n → ℤ) : latticeNorm (-j) = latticeNorm j := by
  simp [latticeNorm_def]

@[simp]
theorem latticeNorm_eq_zero_iff {n : ℕ} {j : Fin n → ℤ} : latticeNorm j = 0 ↔ j = 0 := by
  rw [latticeNorm_eq_norm_latticeToEuclid, norm_eq_zero]
  refine ⟨fun h ↦ funext fun l ↦ ?_, fun h ↦ by subst h; simp⟩
  have hl : (j l : ℝ) = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp l) h
  exact Int.cast_eq_zero.mp hl

theorem latticeNorm_pos_iff {n : ℕ} {j : Fin n → ℤ} : 0 < latticeNorm j ↔ j ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun ⟨_, hne⟩ ↦ latticeNorm_eq_zero_iff.not.mp hne,
    fun h ↦ ⟨latticeNorm_nonneg j, latticeNorm_eq_zero_iff.not.mpr h⟩⟩

/-- The squared Euclidean lattice norm equals `(latticeNorm j) ^ 2`. -/
theorem latticeNorm_sq {n : ℕ} (j : Fin n → ℤ) :
    latticeNorm j ^ 2 = (PaperLib.Lattice.latticeNormSq j : ℝ) := by
  rw [latticeNorm_def, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Any nonzero lattice vector has Euclidean norm at least `1`. -/
theorem one_le_latticeNorm_of_ne_zero {n : ℕ} {j : Fin n → ℤ} (hj : j ≠ 0) :
    1 ≤ latticeNorm j := by
  rw [latticeNorm_def]
  have h1 : (1 : ℝ) ≤ (PaperLib.Lattice.latticeNormSq j : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (PaperLib.Lattice.latticeNormSq_pos_iff.mpr hj)
  simpa using Real.sqrt_le_sqrt h1

/-- Triangle inequality for `latticeNorm`. -/
theorem latticeNorm_add_le {n : ℕ} (i j : Fin n → ℤ) :
    latticeNorm (i + j) ≤ latticeNorm i + latticeNorm j := by
  simp only [latticeNorm_eq_norm_latticeToEuclid, latticeToEuclid_add]
  exact norm_add_le _ _

/-- Reverse triangle inequality in the subtraction form `latticeNorm (i - j)`. -/
theorem latticeNorm_sub_le {n : ℕ} (i j : Fin n → ℤ) :
    latticeNorm (i - j) ≤ latticeNorm i + latticeNorm j := by
  rw [sub_eq_add_neg, ← latticeNorm_neg j]
  exact latticeNorm_add_le i (-j)

/-- Every coordinate magnitude is bounded by `latticeNorm j`. -/
theorem abs_coord_le_latticeNorm {n : ℕ} (j : Fin n → ℤ) (l : Fin n) :
    |(j l : ℝ)| ≤ latticeNorm j := by
  rw [latticeNorm_eq_norm_latticeToEuclid]
  simpa using PiLp.norm_apply_le (latticeToEuclid j) l

/-- Sum of coordinate absolute values is at most `n * latticeNorm j`. -/
theorem sum_abs_coord_le_mul_latticeNorm {n : ℕ} (j : Fin n → ℤ) :
    ∑ l : Fin n, |(j l : ℝ)| ≤ (n : ℝ) * latticeNorm j := by
  calc
    ∑ l : Fin n, |(j l : ℝ)| ≤ ∑ _l : Fin n, latticeNorm j :=
      Finset.sum_le_sum fun l _ ↦ abs_coord_le_latticeNorm j l
    _ = (n : ℝ) * latticeNorm j := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The Euclidean norm is bounded by `√n * max_l |j_l|`. -/
theorem latticeNorm_le_sqrt_mul_of_forall_abs_le {n : ℕ} {j : Fin n → ℤ} {M : ℝ}
    (hM : 0 ≤ M) (hj : ∀ l : Fin n, |(j l : ℝ)| ≤ M) :
    latticeNorm j ≤ √(n : ℝ) * M := by
  rw [latticeNorm_def, ← Real.sqrt_sq hM, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  rw [PaperLib.Lattice.cast_latticeNormSq]
  calc
    ∑ l : Fin n, (j l : ℝ) ^ 2 ≤ ∑ _l : Fin n, M ^ 2 := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [← sq_abs (j l : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hj l) 2
    _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private def finConsEquiv (n : ℕ) : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨a, b⟩ ↦ by simp
  right_inv f := Fin.cons_self_tail f

private lemma tsum_prod_fin_ennreal (n : ℕ) (g : ℤ → ℝ≥0∞) :
    (∑' k : Fin n → ℤ, ∏ l : Fin n, g (k l)) = (∑' z : ℤ, g z) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [← (finConsEquiv m).tsum_eq, tsum_prod']
    have hcons : ∀ p : ℤ × (Fin m → ℤ),
        (∏ l : Fin (m + 1), g (finConsEquiv m p l)) = g p.1 * ∏ l : Fin m, g (p.2 l) :=
      fun p ↦ by simp [finConsEquiv, Fin.prod_univ_succ]
    simp_rw [hcons, ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, pow_succ']

private lemma sum_biUnion_pair_le {h : ℤ → ℝ≥0∞} (S : Finset ℕ) :
    ∑ z ∈ S.biUnion (fun m : ℕ ↦ ({(m : ℤ), -(m : ℤ)} : Finset ℤ)), h z ≤
      ∑ m ∈ S, ∑ z ∈ ({(m : ℤ), -(m : ℤ)} : Finset ℤ), h z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m S hm ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hm]
    have hunion :
        ∀ A B : Finset ℤ, ∑ z ∈ A ∪ B, h z ≤ ∑ z ∈ A, h z + ∑ z ∈ B, h z := fun A B ↦
      le_self_add.trans_eq (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := h))
    exact (hunion _ _).trans (add_le_add le_rfl ih)

private lemma tsum_int_le_two_mul_nat {h : ℤ → ℝ≥0∞} (heven : ∀ z : ℤ, h (-z) = h z) :
    ∑' z : ℤ, h z ≤ 2 * ∑' m : ℕ, h m := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  let S : Finset ℕ := s.image Int.natAbs
  have hsub : s ⊆ S.biUnion fun m : ℕ ↦ ({(m : ℤ), -(m : ℤ)} : Finset ℤ) := by
    intro z hz
    refine Finset.mem_biUnion.mpr ⟨z.natAbs, Finset.mem_image_of_mem _ hz, ?_⟩
    rcases Int.natAbs_eq z with hpos | hneg
    · rw [← hpos]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      rw [Finset.mem_singleton]
      exact hneg
  calc
    ∑ z ∈ s, h z ≤ ∑ z ∈ S.biUnion (fun m : ℕ ↦ ({(m : ℤ), -(m : ℤ)} : Finset ℤ)), h z :=
      Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ m ∈ S, ∑ z ∈ ({(m : ℤ), -(m : ℤ)} : Finset ℤ), h z :=
      sum_biUnion_pair_le S
    _ ≤ ∑ m ∈ S, (h m + h (-m)) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      by_cases hm : (m : ℤ) = -(m : ℤ)
      · rw [← hm, Finset.pair_eq_singleton, Finset.sum_singleton]
        exact le_self_add
      · rw [Finset.sum_pair hm]
    _ = 2 * ∑ m ∈ S, h m := by
      simp_rw [heven, ← two_mul, Finset.mul_sum]
    _ ≤ 2 * ∑' m : ℕ, h m :=
      mul_le_mul_of_nonneg_left (sum_le_tsum S) (by positivity)

/-- For every `ε > 0`, the extended sum `∑_{k ∈ ℤ^n \ {0}} |k|^{-(n + ε)}` is finite. -/
theorem tsum_inv_latticeNorm_rpow_lt_top (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∑' k : Fin n → ℤ,
        (if k = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (latticeNorm k ^ (-(n + ε : ℝ)))) <
      ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [tsum_fintype, Finset.sum_eq_zero fun k _ ↦ by simp [Subsingleton.elim k 0]]
    exact ENNReal.zero_lt_top
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let p1 : ℝ := 1 + ε / (n : ℝ)
  have hp1 : 1 < p1 := lt_add_of_pos_right 1 (div_pos hε hn_pos)
  have hp1_nonneg : 0 ≤ p1 := zero_le_one.trans hp1.le
  let g : ℤ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((max (1 : ℝ) (|(z : ℝ)| ^ p1))⁻¹)
  have hpoint :
      ∀ k : Fin n → ℤ,
        (if k = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (latticeNorm k ^ (-(n + ε : ℝ)))) ≤
          ENNReal.ofReal ((n : ℝ) ^ (n + ε)) * ∏ l : Fin n, g (k l) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    simp only [hk, ↓reduceIte]
    have hnorm_pos : 0 < latticeNorm k := latticeNorm_pos_iff.mpr hk
    have hk_ne : ∃ l₀ : Fin n, k l₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext h)
    obtain ⟨l₀, hl₀⟩ := hk_ne
    let S : ℝ := ∑ l : Fin n, |(k l : ℝ)|
    have hS1 : 1 ≤ S := by
      have h1l : (1 : ℝ) ≤ |(k l₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hl₀
      exact h1l.trans (Finset.single_le_sum (f := fun l : Fin n ↦ |(k l : ℝ)|)
        (fun l _ ↦ abs_nonneg _) (Finset.mem_univ l₀))
    have hS_le : S ≤ (n : ℝ) * latticeNorm k := sum_abs_coord_le_mul_latticeNorm k
    have hfac : ∀ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) ≤ S ^ p1 := fun l ↦ by
      refine max_le (Real.one_le_rpow hS1 hp1_nonneg) ?_
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp1_nonneg
      exact Finset.single_le_sum (f := fun j : Fin n ↦ |(k j : ℝ)|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ l)
    have hprod_pos : 0 < ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) :=
      Finset.prod_pos fun l _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hprod_le :
        ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) ≤
          (n : ℝ) ^ (n + ε) * latticeNorm k ^ (n + ε) := by
      calc
        ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) ≤ ∏ _l : Fin n, S ^ p1 := by
          gcongr with l
          exact hfac l
        _ = (S ^ p1) ^ n := by simp [Finset.prod_const]
        _ = S ^ (p1 * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hS1)]
        _ = S ^ (n + ε) := by
          congr 1
          dsimp only [p1]
          field_simp [hn_pos.ne']
        _ ≤ ((n : ℝ) * latticeNorm k) ^ (n + ε) :=
          Real.rpow_le_rpow (zero_le_one.trans hS1) hS_le (by positivity)
        _ = (n : ℝ) ^ (n + ε) * latticeNorm k ^ (n + ε) :=
          Real.mul_rpow hn_pos.le hnorm_pos.le
    have hinv_le :
        latticeNorm k ^ (-(n + ε : ℝ)) ≤
          (n : ℝ) ^ (n + ε) * ∏ l : Fin n, (max (1 : ℝ) (|(k l : ℝ)| ^ p1))⁻¹ := by
      rw [Real.rpow_neg hnorm_pos.le, Finset.prod_inv_distrib]
      have hdiv :
          (n : ℝ) ^ (-(n + ε : ℝ)) * ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) ≤
            latticeNorm k ^ (n + ε) := by
        rw [Real.rpow_neg hn_pos.le]
        calc
          ((n : ℝ) ^ (n + ε))⁻¹ * ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1)
              ≤ ((n : ℝ) ^ (n + ε))⁻¹ * ((n : ℝ) ^ (n + ε) * latticeNorm k ^ (n + ε)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = latticeNorm k ^ (n + ε) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', one_mul]
      have hpos_lhs :
          0 < (n : ℝ) ^ (-(n + ε : ℝ)) * ∏ l : Fin n, max (1 : ℝ) (|(k l : ℝ)| ^ p1) :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) hprod_pos
      have hinv := inv_anti₀ hpos_lhs hdiv
      rwa [mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg] at hinv
    refine (ENNReal.ofReal_le_ofReal hinv_le).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg fun l _ ↦ inv_nonneg.mpr (le_max_of_le_left zero_le_one)]
  have hg_lt_top : ∑' z : ℤ, g z < ⊤ := by
    have heven : ∀ z : ℤ, g (-z) = g z := fun z ↦ by simp [g]
    have hnat_summ : Summable fun m : ℕ ↦ (max (1 : ℝ) ((m : ℝ) ^ p1))⁻¹ := by
      let f0 : ℕ → ℝ := fun m ↦ if m = 0 then 1 else 0
      have hf0 : Summable f0 := summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun m hm ↦ by
        rw [Finset.mem_singleton] at hm
        simp [f0, hm]
      refine Summable.of_nonneg_of_le
        (fun m ↦ inv_nonneg.mpr (le_max_of_le_left zero_le_one)) (fun m ↦ ?_)
        ((Real.summable_nat_rpow_inv.mpr hp1).add hf0)
      by_cases hm : m = 0
      · subst hm
        simp [f0, Real.zero_rpow (zero_lt_one.trans hp1).ne']
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
        have hpow : (1 : ℝ) ≤ (m : ℝ) ^ p1 := Real.one_le_rpow hm1 hp1_nonneg
        simp only [hm, ↓reduceIte, max_eq_right hpow, f0, add_zero, le_rfl]
    have hnat_eq :
        (∑' m : ℕ, g m) = ENNReal.ofReal (∑' m : ℕ, (max (1 : ℝ) ((m : ℝ) ^ p1))⁻¹) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ inv_nonneg.mpr (le_max_of_le_left zero_le_one)) hnat_summ]
      exact tsum_congr fun m ↦ by simp [g]
    have hnat_lt : ∑' m : ℕ, g m < ⊤ := hnat_eq ▸ ENNReal.ofReal_lt_top
    exact (tsum_int_le_two_mul_nat heven).trans_lt (ENNReal.mul_lt_top (by simp) hnat_lt)
  have hprod_lt : ∑' k : Fin n → ℤ, ∏ l : Fin n, g (k l) < ⊤ := by
    rw [tsum_prod_fin_ennreal]
    exact ENNReal.pow_lt_top hg_lt_top
  calc
    ∑' k : Fin n → ℤ,
        (if k = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (latticeNorm k ^ (-(n + ε : ℝ))))
      ≤ ∑' k : Fin n → ℤ, ENNReal.ofReal ((n : ℝ) ^ (n + ε)) * ∏ l : Fin n, g (k l) :=
      tsum_le_tsum hpoint
    _ = ENNReal.ofReal ((n : ℝ) ^ (n + ε)) * ∑' k : Fin n → ℤ, ∏ l : Fin n, g (k l) :=
      ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hprod_lt

/-- Real-valued summability of `k ↦ |k|^{-(n + ε)}` over `ℤ^n \ {0}` for every `ε > 0`. -/
theorem summable_inv_latticeNorm_rpow (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable fun k : Fin n → ℤ ↦
      if k = 0 then (0 : ℝ) else latticeNorm k ^ (-(n + ε : ℝ)) := by
  have hnonneg : ∀ k : Fin n → ℤ,
      0 ≤ (if k = 0 then (0 : ℝ) else latticeNorm k ^ (-(n + ε : ℝ))) := fun k ↦ by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (latticeNorm_nonneg _) _
  have hlt := tsum_inv_latticeNorm_rpow_lt_top n hε
  refine summable_of_sum_le (c := (∑' k : Fin n → ℤ,
      if k = 0 then (0 : ℝ≥0∞)
      else ENNReal.ofReal (latticeNorm k ^ (-(n + ε : ℝ)))).toReal)
    hnonneg fun s ↦ ?_
  have hsum_le :
      ENNReal.ofReal (∑ k ∈ s, if k = 0 then (0 : ℝ) else latticeNorm k ^ (-(n + ε : ℝ))) ≤
        ∑' k : Fin n → ℤ,
          (if k = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (latticeNorm k ^ (-(n + ε : ℝ)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnonneg k]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le (sum_le_tsum s)
    split_ifs <;> simp
  have htr := ENNReal.toReal_mono hlt.ne hsum_le
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ hnonneg k)] at htr

end LatticeGeometry

/-! ### 2. Discrete Poisson Kernel and Convolution -/

section DiscretePoisson

/-- Dimensional normalization constant `Γ((n + 1) / 2) / π^((n + 1) / 2)` for the discrete
Poisson kernel on `ℤ^n`. -/
noncomputable def discretePoissonConst (n : ℕ) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)

/-- Unfolding formula for `discretePoissonConst`. -/
theorem discretePoissonConst_def (n : ℕ) :
    discretePoissonConst n =
      Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) := rfl

/-- Positivity of `discretePoissonConst n` for all `n : ℕ`. -/
theorem discretePoissonConst_pos (n : ℕ) : 0 < discretePoissonConst n := by
  rw [discretePoissonConst_def]
  have hexp : 0 < ((n : ℝ) + 1) / 2 := by positivity
  exact div_pos (Real.Gamma_pos_of_pos hexp) (Real.rpow_pos_of_pos Real.pi_pos _)

/-- Discrete Poisson kernel with explicit scalar normalization `c`:
`P_{t,c}^d(j) = c * t / (t^2 + |j|^2)^((n + 1)/2)` for `j ≠ 0` and `0` at `j = 0`. -/
noncomputable def discretePoissonKernelWith (n : ℕ) (c t : ℝ) (j : Fin n → ℤ) : ℝ :=
  if j = 0 then 0
  else c * (t / (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2))

/-- Canonical discrete Poisson kernel `P_t^d` on `ℤ^n` with normalization `discretePoissonConst n`.
-/
noncomputable def discretePoissonKernel (n : ℕ) (t : ℝ) (j : Fin n → ℤ) : ℝ :=
  discretePoissonKernelWith n (discretePoissonConst n) t j

/-- Unfolding formula for `discretePoissonKernelWith`. -/
theorem discretePoissonKernelWith_def (n : ℕ) (c t : ℝ) (j : Fin n → ℤ) :
    discretePoissonKernelWith n c t j =
      if j = 0 then 0
      else c * (t / (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2)) := rfl

/-- Unfolding formula for `discretePoissonKernel`. -/
theorem discretePoissonKernel_def (n : ℕ) (t : ℝ) (j : Fin n → ℤ) :
    discretePoissonKernel n t j =
      if j = 0 then 0
      else discretePoissonConst n * (t / (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2)) :=
  rfl

@[simp] theorem discretePoissonKernelWith_zero (n : ℕ) (c t : ℝ) :
    discretePoissonKernelWith n c t 0 = 0 := by simp [discretePoissonKernelWith_def]

@[simp] theorem discretePoissonKernel_zero (n : ℕ) (t : ℝ) : discretePoissonKernel n t 0 = 0 :=
  discretePoissonKernelWith_zero n (discretePoissonConst n) t

@[simp] theorem discretePoissonKernelWith_neg (n : ℕ) (c t : ℝ) (j : Fin n → ℤ) :
    discretePoissonKernelWith n c t (-j) = discretePoissonKernelWith n c t j := by
  simp [discretePoissonKernelWith_def, neg_eq_zero]

@[simp] theorem discretePoissonKernel_neg (n : ℕ) (t : ℝ) (j : Fin n → ℤ) :
    discretePoissonKernel n t (-j) = discretePoissonKernel n t j :=
  discretePoissonKernelWith_neg n (discretePoissonConst n) t j

/-- Nonnegativity of `discretePoissonKernelWith` for `c ≥ 0` and `t ≥ 0`. -/
theorem discretePoissonKernelWith_nonneg (n : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (j : Fin n → ℤ) : 0 ≤ discretePoissonKernelWith n c t j := by
  rw [discretePoissonKernelWith_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Nonnegativity of `discretePoissonKernel` for `t ≥ 0`. -/
theorem discretePoissonKernel_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (j : Fin n → ℤ) :
    0 ≤ discretePoissonKernel n t j :=
  discretePoissonKernelWith_nonneg n (discretePoissonConst_pos n).le ht j

/-- Pointwise comparison with the inverse power `|j|^{-(n + 1)}` for `c ≥ 0`, `t ≥ 0`, and
`j ≠ 0`. -/
theorem discretePoissonKernelWith_le_mul_inv_rpow (n : ℕ) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    {j : Fin n → ℤ} (hj : j ≠ 0) :
    discretePoissonKernelWith n c t j ≤ c * t * latticeNorm j ^ (-(n + 1 : ℝ)) := by
  simp only [discretePoissonKernelWith_def, hj, ↓reduceIte]
  have hnorm_pos : 0 < latticeNorm j := latticeNorm_pos_iff.mpr hj
  have hsq_le : latticeNorm j ^ 2 ≤ t ^ 2 + latticeNorm j ^ 2 := le_add_of_nonneg_left (sq_nonneg t)
  have hpow_le :
      latticeNorm j ^ (n + 1 : ℝ) ≤ (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) := by
    have hpow2 :
        (latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) ≤
          (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hsq_le (by positivity)
    conv_lhs at hpow2 =>
      rw [← Real.rpow_natCast (latticeNorm j) 2, ← Real.rpow_mul hnorm_pos.le,
        show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 by norm_num; ring]
    exact hpow2
  have hdiv :
      t / (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) ≤
        t * latticeNorm j ^ (-(n + 1 : ℝ)) := by
    rw [Real.rpow_neg hnorm_pos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left ht (Real.rpow_pos_of_pos hnorm_pos _) hpow_le
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hdiv hc

/-- Uniform pointwise bound `P_{t,c}^d(j) ≤ c / 2` for `c ≥ 0`, `t : ℝ`, and all `j : Fin n → ℤ`.
-/
theorem discretePoissonKernelWith_le_half (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ)
    (j : Fin n → ℤ) : discretePoissonKernelWith n c t j ≤ c / 2 := by
  rw [discretePoissonKernelWith_def]
  split_ifs with hj
  · exact div_nonneg hc (by norm_num)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (hj (Subsingleton.elim j 0))
    have hnorm1 : (1 : ℝ) ≤ latticeNorm j := one_le_latticeNorm_of_ne_zero hj
    have hsq1 : 1 ≤ t ^ 2 + latticeNorm j ^ 2 := by nlinarith
    have hexp1 : (1 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpow : t ^ 2 + 1 ≤ (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) := by
      calc
        t ^ 2 + 1 ≤ t ^ 2 + latticeNorm j ^ 2 := by nlinarith
        _ = (t ^ 2 + latticeNorm j ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hsq1 hexp1
    have ht2 : 2 * t ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (t - 1)]
    have hfrac : t / (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      nlinarith
    calc
      c * (t / (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2)) ≤ c * (1 / 2) :=
        mul_le_mul_of_nonneg_left hfrac hc
      _ = c / 2 := by ring

/-- Uniform pointwise bound `P_t^d(j) ≤ C_n / 2` for all `t : ℝ` and `j : Fin n → ℤ`. -/
theorem discretePoissonKernel_le_half (n : ℕ) (t : ℝ) (j : Fin n → ℤ) :
    discretePoissonKernel n t j ≤ discretePoissonConst n / 2 :=
  discretePoissonKernelWith_le_half n (discretePoissonConst_pos n).le t j

/-- Summability of `discretePoissonKernelWith n c t` for `t ≥ 0`. -/
theorem summable_discretePoissonKernelWith (n : ℕ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (discretePoissonKernelWith n c t) := by
  have h1 : Summable fun j : Fin n → ℤ ↦
      if j = 0 then (0 : ℝ) else |c| * t * latticeNorm j ^ (-(n + 1 : ℝ)) := by
    have hs := (summable_inv_latticeNorm_rpow n zero_lt_one).mul_left (|c| * t)
    refine hs.congr fun j ↦ ?_
    by_cases hj : j = 0 <;> simp [hj, mul_assoc]
  refine Summable.of_norm_bounded h1 fun j ↦ ?_
  rw [Real.norm_eq_abs, discretePoissonKernelWith_def]
  split_ifs with hj
  · simp
  · rw [abs_mul, abs_of_nonneg (div_nonneg ht (Real.rpow_nonneg (by positivity) _))]
    have hle := discretePoissonKernelWith_le_mul_inv_rpow n (abs_nonneg c) ht hj
    simp only [discretePoissonKernelWith_def, hj, ↓reduceIte] at hle
    exact hle

/-- Summability of `discretePoissonKernel n t` for `t ≥ 0`. -/
theorem summable_discretePoissonKernel (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (discretePoissonKernel n t) :=
  summable_discretePoissonKernelWith n (discretePoissonConst n) ht

private lemma latticeNorm_gt_of_notMem_symmCube {n : ℕ} {M : ℕ} {j : Fin n → ℤ}
    (hj : j ∉ discreteSymmCube (0 : Fin n → ℤ) M) :
    (M : ℝ) < latticeNorm j := by
  rw [mem_discreteSymmCube_iff_abs] at hj
  push Not at hj
  obtain ⟨l, hl⟩ := hj
  simp only [Pi.zero_apply, sub_zero] at hl
  have hlR : (M : ℝ) < |(j l : ℝ)| := by exact_mod_cast hl
  exact hlR.trans_le (abs_coord_le_latticeNorm j l)

private lemma exists_shell_of_notMem_symmCube {n M : ℕ} (hM : 1 ≤ M) {j : Fin n → ℤ}
    (hj : j ∉ discreteSymmCube (0 : Fin n → ℤ) M) :
    ∃ r : ℕ, j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) ∧
      j ∉ discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M) := by
  let kMax : ℕ := Finset.univ.sup fun l : Fin n ↦ (j l).natAbs
  have hkMax : M < kMax := by
    rw [mem_discreteSymmCube_iff_abs] at hj
    push Not at hj
    obtain ⟨l, hl⟩ := hj
    simp only [Pi.zero_apply, sub_zero] at hl
    have hl' : M < (j l).natAbs := by
      zify
      exact hl
    exact hl'.trans_le (Finset.le_sup (f := fun i : Fin n ↦ (j i).natAbs) (Finset.mem_univ l))
  have hex : ∃ R : ℕ, kMax ≤ 2 ^ R * M := by
    refine ⟨kMax, ?_⟩
    have hpow : kMax ≤ 2 ^ kMax := Nat.lt_pow_self (by omega : 1 < 2) |>.le
    exact hpow.trans (Nat.le_mul_of_pos_right _ (by omega))
  let r0 : ℕ := Nat.find hex
  have hr0_spec : kMax ≤ 2 ^ r0 * M := Nat.find_spec hex
  have hr0_pos : 1 ≤ r0 := by
    by_contra h0
    have hr0_zero : r0 = 0 := by omega
    rw [hr0_zero, pow_zero, one_mul] at hr0_spec
    omega
  refine ⟨r0 - 1, ?_, ?_⟩
  · have heq : r0 - 1 + 1 = r0 := by omega
    rw [heq, mem_discreteSymmCube_iff_abs]
    intro l
    have hl : (j l).natAbs ≤ kMax :=
      Finset.le_sup (f := fun i : Fin n ↦ (j i).natAbs) (Finset.mem_univ l)
    have hle : (j l).natAbs ≤ 2 ^ r0 * M := hl.trans hr0_spec
    simp only [Pi.zero_apply, sub_zero]
    have hle' : ((j l).natAbs : ℤ) ≤ ((2 ^ r0 * M : ℕ) : ℤ) := by exact_mod_cast hle
    rwa [Int.natCast_natAbs] at hle'
  · have hnot : ¬ kMax ≤ 2 ^ (r0 - 1) * M := Nat.find_min hex (by omega)
    rw [mem_discreteSymmCube_iff_abs]
    by_contra hall
    apply hnot
    refine Finset.sup_le fun l _ ↦ ?_
    have hl := hall l
    simp only [Pi.zero_apply, sub_zero] at hl
    zify
    exact hl

private lemma sum_union_le_real {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    {f : α → ℝ} (hf : ∀ a ∈ s₁ ∩ s₂, 0 ≤ f a) :
    ∑ a ∈ s₁ ∪ s₂, f a ≤ ∑ a ∈ s₁, f a + ∑ a ∈ s₂, f a := by
  linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f), Finset.sum_nonneg hf]

private lemma sum_biUnion_le_real {α β : Type*} [DecidableEq α] (t : Finset β)
    (g : β → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ t.biUnion g, f a ≤ ∑ b ∈ t, ∑ a ∈ g b, f a := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    exact (sum_union_le_real _ _ fun a _ ↦ hf a).trans (add_le_add le_rfl ih)

/-- Uniform `ℓ¹(ℤ^n)` bound for the discrete Poisson kernel `P_t^d` over all `t > 0`. -/
theorem exists_tsum_discretePoissonKernel_le (n : ℕ) :
    ∃ K > 0, ∀ t : ℝ, 0 < t → ∑' j : Fin n → ℤ, discretePoissonKernel n t j ≤ K := by
  let S0 : ℝ := ∑' j : Fin n → ℤ,
    if j = 0 then (0 : ℝ) else discretePoissonConst n * latticeNorm j ^ (-(n + 1 : ℝ))
  have hS0_summ : Summable fun j : Fin n → ℤ ↦
      if j = 0 then (0 : ℝ) else discretePoissonConst n * latticeNorm j ^ (-(n + 1 : ℝ)) := by
    have hs := (summable_inv_latticeNorm_rpow n zero_lt_one).mul_left (discretePoissonConst n)
    refine hs.congr fun j ↦ ?_
    by_cases hj : j = 0 <;> simp [hj]
  have hS0_nonneg : 0 ≤ S0 := tsum_nonneg fun j ↦ by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (discretePoissonConst_pos n).le (Real.rpow_nonneg (latticeNorm_nonneg _) _)
  let K : ℝ := max S0 (discretePoissonConst n * ((3 : ℝ) ^ n + 4 * (5 : ℝ) ^ n)) + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have hle : ∑' j : Fin n → ℤ, discretePoissonKernel n t j ≤ S0 := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_discretePoissonKernel n ht.le) hS0_summ
      by_cases hj : j = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        have hp := discretePoissonKernelWith_le_mul_inv_rpow n
          (discretePoissonConst_pos n).le ht.le hj
        calc
          discretePoissonKernel n t j
            ≤ discretePoissonConst n * t * latticeNorm j ^ (-(n + 1 : ℝ)) := hp
          _ ≤ discretePoissonConst n * 1 * latticeNorm j ^ (-(n + 1 : ℝ)) := by
            gcongr
            · exact Real.rpow_nonneg (latticeNorm_nonneg j) _
            · exact (discretePoissonConst_pos n).le
          _ = discretePoissonConst n * latticeNorm j ^ (-(n + 1 : ℝ)) := by ring
    exact hle.trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one))
  · have ht_gt1 : 1 < t := lt_of_not_ge ht1
    let M : ℕ := Nat.floor t
    have hM_pos : 1 ≤ M := Nat.floor_pos.mpr ht_gt1.le
    have hM_le : (M : ℝ) ≤ t := Nat.floor_le ht.le
    have ht_lt_M1 : t < (M : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht_le_twoM : t ≤ 2 * (M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      linarith
    have hinner :
        ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) M, discretePoissonKernel n t j ≤
          discretePoissonConst n * (3 : ℝ) ^ n := by
      have hterm : ∀ j ∈ discreteSymmCube (0 : Fin n → ℤ) M,
          discretePoissonKernel n t j ≤ discretePoissonConst n * t ^ (-(n : ℝ)) := by
        intro j _
        rw [discretePoissonKernel_def]
        split_ifs with hj
        · exact mul_nonneg (discretePoissonConst_pos n).le (Real.rpow_nonneg ht.le _)
        · have hsq : t ^ 2 ≤ t ^ 2 + latticeNorm j ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
          have hpow : t ^ (n + 1 : ℝ) ≤ (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) := by
            have h1 := Real.rpow_le_rpow (sq_nonneg t) hsq (by positivity : 0 ≤ ((n : ℝ) + 1) / 2)
            conv_lhs at h1 =>
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
                show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 by norm_num; ring]
            exact h1
          have hdiv :
              t / (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) ≤ t ^ (-(n : ℝ)) := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
            calc
              t = t ^ (-(n : ℝ)) * t ^ ((n : ℝ) + 1) := by
                rw [← Real.rpow_add ht, show -(n : ℝ) + ((n : ℝ) + 1) = 1 by ring, Real.rpow_one]
              _ ≤ t ^ (-(n : ℝ)) * (t ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) :=
                mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht.le _)
          exact mul_le_mul_of_nonneg_left hdiv (discretePoissonConst_pos n).le
      calc
        ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) M, discretePoissonKernel n t j
          ≤ ∑ _j ∈ discreteSymmCube (0 : Fin n → ℤ) M,
              discretePoissonConst n * t ^ (-(n : ℝ)) := Finset.sum_le_sum hterm
        _ = ((2 * M + 1 : ℕ) : ℝ) ^ n * (discretePoissonConst n * t ^ (-(n : ℝ))) := by
          simp [card_discreteSymmCube]
        _ ≤ (3 * t) ^ n * (discretePoissonConst n * t ^ (-(n : ℝ))) := by
          gcongr
          · exact mul_nonneg (discretePoissonConst_pos n).le (Real.rpow_nonneg ht.le _)
          · have h3M : (2 * M + 1 : ℕ) ≤ 3 * M := by omega
            have h3M_R : ((2 * M + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast h3M
            linarith
        _ = discretePoissonConst n * (3 : ℝ) ^ n := by
          rw [mul_pow]
          simp only [← Real.rpow_natCast t n]
          have htn : t ^ (n : ℝ) * t ^ (-(n : ℝ)) = 1 := by
            rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
          linear_combination (discretePoissonConst n * (3 : ℝ) ^ n) * htn
    have hshell : ∀ r : ℕ,
        ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
              discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M),
            discretePoissonKernel n t j ≤
          discretePoissonConst n * 2 * (5 : ℝ) ^ n * (1 / 2 : ℝ) ^ r := by
      intro r
      let Rnat : ℕ := 2 ^ r * M
      have hR_pos : 0 < Rnat := Nat.mul_pos (pow_pos (by omega) r) hM_pos
      have hterm : ∀ j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
            discreteSymmCube (0 : Fin n → ℤ) Rnat,
          discretePoissonKernel n t j ≤
            discretePoissonConst n * t * (Rnat : ℝ) ^ (-(n + 1 : ℝ)) := by
        intro j hj
        have hjnot : j ∉ discreteSymmCube (0 : Fin n → ℤ) Rnat := (Finset.mem_sdiff.mp hj).2
        have hlt_norm : (Rnat : ℝ) < latticeNorm j := latticeNorm_gt_of_notMem_symmCube hjnot
        have hjne : j ≠ 0 := by
          intro hj0
          subst hj0
          exact hjnot (self_mem_discreteSymmCube 0 Rnat)
        have hp := discretePoissonKernelWith_le_mul_inv_rpow n
          (discretePoissonConst_pos n).le ht.le hjne
        have hpow :
            latticeNorm j ^ (-(n + 1 : ℝ)) ≤ (Rnat : ℝ) ^ (-(n + 1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hR_pos) hlt_norm.le
            (by linarith : -(n + 1 : ℝ) ≤ 0)
        calc
          discretePoissonKernel n t j
            ≤ discretePoissonConst n * t * latticeNorm j ^ (-(n + 1 : ℝ)) := hp
          _ ≤ discretePoissonConst n * t * (Rnat : ℝ) ^ (-(n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (discretePoissonConst_pos n).le ht.le)
      have hcard_le :
          ((discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
              discreteSymmCube (0 : Fin n → ℤ) Rnat).card : ℝ) ≤
            (5 : ℝ) ^ n * (Rnat : ℝ) ^ n := by
        have hsub_le :
            (discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                discreteSymmCube (0 : Fin n → ℤ) Rnat).card ≤
              (2 * (2 ^ (r + 1) * M) + 1) ^ n :=
          (Finset.card_le_card Finset.sdiff_subset).trans (by simp [card_discreteSymmCube])
        have hlin : 2 * (2 ^ (r + 1) * M) + 1 ≤ 5 * Rnat := by
          have : 2 ^ (r + 1) * M = 2 * Rnat := by
            dsimp only [Rnat]; rw [pow_succ']; ring
          omega
        calc
          ((discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                discreteSymmCube (0 : Fin n → ℤ) Rnat).card : ℝ)
            ≤ ((2 * (2 ^ (r + 1) * M) + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast hsub_le
          _ ≤ (5 * (Rnat : ℝ)) ^ n := by
            gcongr
            exact_mod_cast hlin
          _ = (5 : ℝ) ^ n * (Rnat : ℝ) ^ n := mul_pow _ _ _
      calc
        ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
              discreteSymmCube (0 : Fin n → ℤ) Rnat, discretePoissonKernel n t j
          ≤ ∑ _j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                discreteSymmCube (0 : Fin n → ℤ) Rnat,
              discretePoissonConst n * t * (Rnat : ℝ) ^ (-(n + 1 : ℝ)) := Finset.sum_le_sum hterm
        _ = ((discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                discreteSymmCube (0 : Fin n → ℤ) Rnat).card : ℝ) *
              (discretePoissonConst n * t * (Rnat : ℝ) ^ (-(n + 1 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((5 : ℝ) ^ n * (Rnat : ℝ) ^ n) *
              (discretePoissonConst n * t * (Rnat : ℝ) ^ (-(n + 1 : ℝ))) := by
          gcongr
          exact mul_nonneg (mul_nonneg (discretePoissonConst_pos n).le ht.le)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = discretePoissonConst n * (t / (M : ℝ)) * (5 : ℝ) ^ n * (1 / 2 : ℝ) ^ r := by
          have hR_posR : (0 : ℝ) < (Rnat : ℝ) := by exact_mod_cast hR_pos
          have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
          have hpow_simp :
              (Rnat : ℝ) ^ n * (Rnat : ℝ) ^ (-(n + 1 : ℝ)) = ((M : ℝ) * (2 : ℝ) ^ r)⁻¹ := by
            rw [← Real.rpow_natCast (Rnat : ℝ) n, ← Real.rpow_add hR_posR,
              show (n : ℝ) + -(n + 1 : ℝ) = -1 by ring, Real.rpow_neg_one]
            simp [Rnat, mul_comm]
          rw [mul_assoc ((5 : ℝ) ^ n), mul_left_comm ((Rnat : ℝ) ^ n), hpow_simp,
            show ((M : ℝ) * (2 : ℝ) ^ r)⁻¹ = (M : ℝ)⁻¹ * (1 / 2 : ℝ) ^ r by
              rw [mul_inv, one_div, inv_pow]]
          ring
        _ ≤ discretePoissonConst n * 2 * (5 : ℝ) ^ n * (1 / 2 : ℝ) ^ r := by
          have hdiv2 : t / (M : ℝ) ≤ 2 := (div_le_iff₀ (by positivity : (0 : ℝ) < M)).mpr ht_le_twoM
          gcongr
          exact discretePoissonConst_pos n |>.le
    have hfin : ∀ s : Finset (Fin n → ℤ),
        ∑ j ∈ s, discretePoissonKernel n t j ≤
          discretePoissonConst n * ((3 : ℝ) ^ n + 4 * (5 : ℝ) ^ n) := by
      intro s
      have hs_shells : ∀ j ∈ s, ∃ R : ℕ,
          j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ R * M) := fun j _ ↦ by
        by_cases hj : j ∈ discreteSymmCube (0 : Fin n → ℤ) M
        · exact ⟨0, by simpa using hj⟩
        · obtain ⟨r, hr, _⟩ := exists_shell_of_notMem_symmCube hM_pos hj
          exact ⟨r + 1, hr⟩
      choose Rfun hRfun using hs_shells
      let Rmax : ℕ := s.attach.sup fun j ↦ Rfun j.val j.property
      have hcov : s ⊆ discreteSymmCube (0 : Fin n → ℤ) M ∪
          (Finset.range Rmax).biUnion (fun r ↦
            discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
              discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M)) := by
        intro j hj
        by_cases hjM : j ∈ discreteSymmCube (0 : Fin n → ℤ) M
        · exact Finset.mem_union_left _ hjM
        · obtain ⟨r, hr1, hr0⟩ := exists_shell_of_notMem_symmCube hM_pos hjM
          refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨r, ?_, Finset.mem_sdiff.mpr ⟨hr1, hr0⟩⟩)
          rw [Finset.mem_range]
          have hRj : Rfun j hj ≤ Rmax :=
            Finset.le_sup (f := fun x : ↥s ↦ Rfun x.val x.property) (Finset.mem_attach s ⟨j, hj⟩)
          by_contra hge
          have hle : Rmax ≤ r := Nat.le_of_not_lt hge
          have hmono : discreteSymmCube (0 : Fin n → ℤ) (2 ^ (Rfun j hj) * M) ⊆
              discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M) :=
            discreteSymmCube_mono 0 (Nat.mul_le_mul_right M
              (Nat.pow_le_pow_right (by omega) (hRj.trans hle)))
          exact hr0 (hmono (hRfun j hj))
      have hsum_shells :
          ∑ j ∈ s, discretePoissonKernel n t j ≤
            ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) M, discretePoissonKernel n t j +
              ∑ r ∈ Finset.range Rmax,
                ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                    discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M),
                  discretePoissonKernel n t j := by
        calc
          ∑ j ∈ s, discretePoissonKernel n t j
            ≤ ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) M ∪
                (Finset.range Rmax).biUnion (fun r ↦
                  discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                    discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M)),
                discretePoissonKernel n t j :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              fun _ _ _ ↦ discretePoissonKernel_nonneg n ht.le _
          _ ≤ ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) M, discretePoissonKernel n t j +
                ∑ j ∈ (Finset.range Rmax).biUnion (fun r ↦
                  discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                    discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M)),
                  discretePoissonKernel n t j :=
            sum_union_le_real _ _ fun _ _ ↦ discretePoissonKernel_nonneg n ht.le _
          _ ≤ ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) M, discretePoissonKernel n t j +
                ∑ r ∈ Finset.range Rmax,
                  ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                      discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M),
                    discretePoissonKernel n t j := by
            gcongr
            exact sum_biUnion_le_real _ _ fun _ ↦ discretePoissonKernel_nonneg n ht.le _
      have hgeom : ∑ r ∈ Finset.range Rmax, (1 / 2 : ℝ) ^ r ≤ 2 := by
        have hs := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) Rmax
        rw [hs, show ((1 / 2 : ℝ) ^ Rmax - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ Rmax) by ring]
        have hp : 0 ≤ (1 / 2 : ℝ) ^ Rmax := by positivity
        linarith
      have htail :
          ∑ r ∈ Finset.range Rmax,
              ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                  discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M),
                discretePoissonKernel n t j ≤
            discretePoissonConst n * 4 * (5 : ℝ) ^ n := by
        calc
          ∑ r ∈ Finset.range Rmax,
              ∑ j ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * M) \
                  discreteSymmCube (0 : Fin n → ℤ) (2 ^ r * M),
                discretePoissonKernel n t j
            ≤ ∑ r ∈ Finset.range Rmax,
                discretePoissonConst n * 2 * (5 : ℝ) ^ n * (1 / 2 : ℝ) ^ r :=
            Finset.sum_le_sum fun r _ ↦ hshell r
          _ = discretePoissonConst n * 2 * (5 : ℝ) ^ n *
                ∑ r ∈ Finset.range Rmax, (1 / 2 : ℝ) ^ r := by rw [Finset.mul_sum]
          _ ≤ discretePoissonConst n * 2 * (5 : ℝ) ^ n * 2 := by
            gcongr
            exact mul_nonneg (mul_nonneg (discretePoissonConst_pos n).le (by norm_num))
              (by positivity)
          _ = discretePoissonConst n * 4 * (5 : ℝ) ^ n := by ring
      calc
        ∑ j ∈ s, discretePoissonKernel n t j
          ≤ discretePoissonConst n * (3 : ℝ) ^ n + discretePoissonConst n * 4 * (5 : ℝ) ^ n :=
          hsum_shells.trans (add_le_add hinner htail)
        _ = discretePoissonConst n * ((3 : ℝ) ^ n + 4 * (5 : ℝ) ^ n) := by ring
    have htsum := Real.tsum_le_of_sum_le (fun _ ↦ discretePoissonKernel_nonneg n ht.le _) hfin
    exact htsum.trans (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one))

/-- Convolution `(P_{t,c}^d *_{ℤ^n} b)(j)` of a sequence `b : (Fin n → ℤ) → ℂ` with the
scaled discrete Poisson kernel. -/
noncomputable def discretePoissonConvWith {n : ℕ} (c : ℝ) (b : (Fin n → ℤ) → ℂ) (t : ℝ)
    (j : Fin n → ℤ) : ℂ :=
  ∑' k : Fin n → ℤ, (discretePoissonKernelWith n c t (j - k) : ℂ) * b k

/-- Convolution `(P_t^d *_{ℤ^n} b)(j)` of a sequence `b : (Fin n → ℤ) → ℂ` with the
canonical discrete Poisson kernel on `ℤ^n`. -/
noncomputable def discretePoissonConv {n : ℕ} (b : (Fin n → ℤ) → ℂ) (t : ℝ) (j : Fin n → ℤ) :
    ℂ :=
  discretePoissonConvWith (discretePoissonConst n) b t j

/-- Unfolding formula for `discretePoissonConvWith`. -/
theorem discretePoissonConvWith_def {n : ℕ} (c : ℝ) (b : (Fin n → ℤ) → ℂ) (t : ℝ)
    (j : Fin n → ℤ) :
    discretePoissonConvWith c b t j =
      ∑' k : Fin n → ℤ, (discretePoissonKernelWith n c t (j - k) : ℂ) * b k := rfl

/-- Unfolding formula for `discretePoissonConv`. -/
theorem discretePoissonConv_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (t : ℝ) (j : Fin n → ℤ) :
    discretePoissonConv b t j =
      ∑' k : Fin n → ℤ, (discretePoissonKernel n t (j - k) : ℂ) * b k := rfl

@[simp]
theorem discretePoissonConvWith_zero {n : ℕ} (c : ℝ) (t : ℝ) (j : Fin n → ℤ) :
    discretePoissonConvWith c (0 : (Fin n → ℤ) → ℂ) t j = 0 := by
  simp [discretePoissonConvWith_def]

@[simp]
theorem discretePoissonConv_zero {n : ℕ} (t : ℝ) (j : Fin n → ℤ) :
    discretePoissonConv (0 : (Fin n → ℤ) → ℂ) t j = 0 :=
  discretePoissonConvWith_zero (discretePoissonConst n) t j

theorem discretePoissonConvWith_pos_const {n : ℕ} (c : ℝ) (b : (Fin n → ℤ) → ℂ) (t : ℝ)
    (j : Fin n → ℤ) :
    discretePoissonConvWith c b t j =
      ((c / discretePoissonConst n : ℝ) : ℂ) * discretePoissonConv b t j := by
  rw [discretePoissonConvWith_def, discretePoissonConv_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hC : discretePoissonConst n ≠ 0 := (discretePoissonConst_pos n).ne'
  rw [discretePoissonKernel_def, discretePoissonKernelWith_def]
  split_ifs
  · simp
  · push_cast
    field_simp [hC]

/-- Summability of the Poisson convolution series whenever `b ∈ ℓ¹(ℤ^n)`. -/
theorem summable_discretePoissonConvWith_of_summable_norm {n : ℕ} (c : ℝ) {b : (Fin n → ℤ) → ℂ}
    (hb : Summable fun k ↦ ‖b k‖) {t : ℝ} (ht : 0 ≤ t) (j : Fin n → ℤ) :
    Summable fun k : Fin n → ℤ ↦ (discretePoissonKernelWith n c t (j - k) : ℂ) * b k := by
  refine Summable.of_norm_bounded (hb.mul_left (|c| / 2)) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hker : |discretePoissonKernelWith n c t (j - k)| ≤ |c| / 2 := by
    have h1 := discretePoissonKernelWith_le_half n (abs_nonneg c) t (j - k)
    rw [discretePoissonKernelWith_def] at h1 ⊢
    split_ifs with hjk
    · simpa using div_nonneg (abs_nonneg c) (by norm_num : (0 : ℝ) ≤ 2)
    · simp only [hjk, ↓reduceIte] at h1
      rw [abs_mul, abs_of_nonneg (div_nonneg ht (Real.rpow_nonneg (by positivity) _))]
      exact h1
  exact mul_le_mul_of_nonneg_right hker (norm_nonneg _)

/-- Additivity of `discretePoissonConvWith` for `ℓ¹` sequences. -/
theorem discretePoissonConvWith_add {n : ℕ} (c : ℝ) {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (hb₁ : Summable fun k ↦ ‖b₁ k‖) (hb₂ : Summable fun k ↦ ‖b₂ k‖)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin n → ℤ) :
    discretePoissonConvWith c (b₁ + b₂) t j =
      discretePoissonConvWith c b₁ t j + discretePoissonConvWith c b₂ t j := by
  simp only [discretePoissonConvWith_def, Pi.add_apply, mul_add]
  exact Summable.tsum_add
    (summable_discretePoissonConvWith_of_summable_norm c hb₁ ht j)
    (summable_discretePoissonConvWith_of_summable_norm c hb₂ ht j)

/-- Additivity of `discretePoissonConv` for `ℓ¹` sequences. -/
theorem discretePoissonConv_add {n : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (hb₁ : Summable fun k ↦ ‖b₁ k‖) (hb₂ : Summable fun k ↦ ‖b₂ k‖)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin n → ℤ) :
    discretePoissonConv (b₁ + b₂) t j =
      discretePoissonConv b₁ t j + discretePoissonConv b₂ t j :=
  discretePoissonConvWith_add (discretePoissonConst n) hb₁ hb₂ ht j

/-- Scalar homogeneity of `discretePoissonConvWith`. -/
theorem discretePoissonConvWith_smul {n : ℕ} (c : ℝ) (a : ℂ) (b : (Fin n → ℤ) → ℂ)
    (t : ℝ) (j : Fin n → ℤ) :
    discretePoissonConvWith c (a • b) t j = a * discretePoissonConvWith c b t j := by
  simp only [discretePoissonConvWith_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a,
    tsum_mul_left]

/-- Convolution of a Kronecker delta at `0` recovers the discrete Poisson kernel. -/
theorem discretePoissonConv_single {n : ℕ} (t : ℝ) (j : Fin n → ℤ) :
    discretePoissonConv (fun k : Fin n → ℤ ↦ if k = 0 then (1 : ℂ) else 0) t j =
      (discretePoissonKernel n t j : ℂ) := by
  rw [discretePoissonConv_def]
  rw [tsum_eq_single (0 : Fin n → ℤ) fun k hk ↦ by simp [hk]]
  simp

end DiscretePoisson

/-! ### 3. Discrete Poisson Maximal Operator and `H^p(ℤ^n)` -/

section DiscreteHardySpaceDef

/-- Extended radial discrete Poisson maximal function
`j ↦ sup_{t > 0} |P_{t,c}^d * b(j)|` with values in `ℝ≥0∞`. -/
noncomputable def discretePoissonMaximalENormWith {n : ℕ} (c : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // 0 < t}, ‖discretePoissonConvWith c b t.val j‖ₑ

/-- Canonical extended radial discrete Poisson maximal function `j ↦ sup_{t > 0} |P_t^d * b(j)|`.
-/
noncomputable def discretePoissonMaximalENorm {n : ℕ} (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    ℝ≥0∞ :=
  discretePoissonMaximalENormWith (discretePoissonConst n) b j

/-- Real-valued discrete Poisson maximal function `(discretePoissonMaximalENorm b j).toReal`. -/
noncomputable def discretePoissonMaximal {n : ℕ} (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) : ℝ :=
  (discretePoissonMaximalENorm b j).toReal

/-- Unfolding formula for `discretePoissonMaximalENormWith`. -/
theorem discretePoissonMaximalENormWith_def {n : ℕ} (c : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discretePoissonMaximalENormWith c b j =
      ⨆ t : {t : ℝ // 0 < t}, ‖discretePoissonConvWith c b t.val j‖ₑ := rfl

/-- Unfolding formula for `discretePoissonMaximalENorm`. -/
theorem discretePoissonMaximalENorm_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discretePoissonMaximalENorm b j =
      ⨆ t : {t : ℝ // 0 < t}, ‖discretePoissonConv b t.val j‖ₑ := rfl

/-- Unfolding formula for `discretePoissonMaximal`. -/
theorem discretePoissonMaximal_def {n : ℕ} (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discretePoissonMaximal b j = (discretePoissonMaximalENorm b j).toReal := rfl

@[simp]
theorem discretePoissonMaximalENormWith_zero {n : ℕ} (c : ℝ) (j : Fin n → ℤ) :
    discretePoissonMaximalENormWith c (0 : (Fin n → ℤ) → ℂ) j = 0 := by
  simp [discretePoissonMaximalENormWith_def]

@[simp]
theorem discretePoissonMaximalENorm_zero {n : ℕ} (j : Fin n → ℤ) :
    discretePoissonMaximalENorm (0 : (Fin n → ℤ) → ℂ) j = 0 :=
  discretePoissonMaximalENormWith_zero (discretePoissonConst n) j

@[simp]
theorem discretePoissonMaximal_zero {n : ℕ} (j : Fin n → ℤ) :
    discretePoissonMaximal (0 : (Fin n → ℤ) → ℂ) j = 0 := by
  simp [discretePoissonMaximal_def]

theorem discretePoissonMaximalENormWith_smul {n : ℕ} (c : ℝ) (a : ℂ)
    (b : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    discretePoissonMaximalENormWith c (a • b) j =
      ‖a‖ₑ * discretePoissonMaximalENormWith c b j := by
  simp only [discretePoissonMaximalENormWith_def, discretePoissonConvWith_smul, eNorm_mul,
    ENNReal.mul_iSup]

theorem discretePoissonMaximalENorm_smul {n : ℕ} (a : ℂ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discretePoissonMaximalENorm (a • b) j = ‖a‖ₑ * discretePoissonMaximalENorm b j :=
  discretePoissonMaximalENormWith_smul (discretePoissonConst n) a b j

theorem discretePoissonMaximalENormWith_pos_const {n : ℕ} (c : ℝ) (b : (Fin n → ℤ) → ℂ)
    (j : Fin n → ℤ) :
    discretePoissonMaximalENormWith c b j =
      ENNReal.ofReal |c / discretePoissonConst n| * discretePoissonMaximalENorm b j := by
  simp only [discretePoissonMaximalENormWith_def, discretePoissonMaximalENorm_def,
    discretePoissonConvWith_pos_const, eNorm_mul, ENNReal.mul_iSup]
  rw [← ofReal_norm ((c / discretePoissonConst n : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs]

theorem discretePoissonMaximalENorm_add_le {n : ℕ} {b₁ b₂ : (Fin n → ℤ) → ℂ}
    (hb₁ : Summable fun k ↦ ‖b₁ k‖) (hb₂ : Summable fun k ↦ ‖b₂ k‖) (j : Fin n → ℤ) :
    discretePoissonMaximalENorm (b₁ + b₂) j ≤
      discretePoissonMaximalENorm b₁ j + discretePoissonMaximalENorm b₂ j := by
  refine iSup_le fun t ↦ ?_
  change ‖discretePoissonConv (b₁ + b₂) t.val j‖ₑ ≤ _
  rw [discretePoissonConv_add hb₁ hb₂ t.property.le j]
  exact (eNorm_add_le _ _).trans (add_le_add (le_iSup (fun s : {t : ℝ // 0 < t} ↦
    ‖discretePoissonConv b₁ s.val j‖ₑ) t) (le_iSup (fun s : {t : ℝ // 0 < t} ↦
    ‖discretePoissonConv b₂ s.val j‖ₑ) t))

/-- Extended discrete Hardy quasinorm with scaled Poisson kernel:
`‖b‖_{ℓ^p(ℤ^n)} + ‖sup_{t>0} |P_{t,c}^d * b|‖_{ℓ^p(ℤ^n)}`. -/
noncomputable def discreteHardyEQuasinormWith {n : ℕ} (c p : ℝ) (b : (Fin n → ℤ) → ℂ) :
    ℝ≥0∞ :=
  eLpNorm b (ENNReal.ofReal p) Measure.count +
    eLpNorm (discretePoissonMaximalENormWith c b) (ENNReal.ofReal p) Measure.count

/-- Canonical extended discrete Hardy quasinorm on `ℤ^n`:
`‖b‖_{H^p(ℤ^n)} := ‖b‖_{ℓ^p(ℤ^n)} + ‖sup_{t>0} |P_t^d * b|‖_{ℓ^p(ℤ^n)}`. -/
noncomputable def discreteHardyEQuasinorm {n : ℕ} (p : ℝ) (b : (Fin n → ℤ) → ℂ) : ℝ≥0∞ :=
  discreteHardyEQuasinormWith (discretePoissonConst n) p b

/-- Membership predicate `b ∈ H^p(ℤ^n)`: `0 < p` and finite extended Hardy quasinorm. -/
def MemDiscreteHardy {n : ℕ} (p : ℝ) (b : (Fin n → ℤ) → ℂ) : Prop :=
  0 < p ∧ discreteHardyEQuasinorm p b < ⊤

/-- Unfolding formula for `discreteHardyEQuasinormWith`. -/
theorem discreteHardyEQuasinormWith_def {n : ℕ} (c p : ℝ) (b : (Fin n → ℤ) → ℂ) :
    discreteHardyEQuasinormWith c p b =
      eLpNorm b (ENNReal.ofReal p) Measure.count +
        eLpNorm (discretePoissonMaximalENormWith c b) (ENNReal.ofReal p) Measure.count := rfl

/-- Unfolding formula for `discreteHardyEQuasinorm`. -/
theorem discreteHardyEQuasinorm_def {n : ℕ} (p : ℝ) (b : (Fin n → ℤ) → ℂ) :
    discreteHardyEQuasinorm p b =
      eLpNorm b (ENNReal.ofReal p) Measure.count +
        eLpNorm (discretePoissonMaximalENorm b) (ENNReal.ofReal p) Measure.count := rfl

/-- Unfolding equivalence for `MemDiscreteHardy`. -/
theorem memDiscreteHardy_def {n : ℕ} {p : ℝ} {b : (Fin n → ℤ) → ℂ} :
    MemDiscreteHardy p b ↔ 0 < p ∧ discreteHardyEQuasinorm p b < ⊤ := Iff.rfl

@[simp]
theorem discreteHardyEQuasinorm_zero {n : ℕ} (p : ℝ) :
    discreteHardyEQuasinorm p (0 : (Fin n → ℤ) → ℂ) = 0 := by
  have hmax : discretePoissonMaximalENorm (0 : (Fin n → ℤ) → ℂ) = 0 :=
    funext discretePoissonMaximalENorm_zero
  simp [discreteHardyEQuasinorm_def, hmax]

theorem memDiscreteHardy_zero {n : ℕ} {p : ℝ} (hp : 0 < p) :
    MemDiscreteHardy p (0 : (Fin n → ℤ) → ℂ) := by
  simp [memDiscreteHardy_def, hp]

/-- Evaluation of `eLpNorm f (ENNReal.ofReal p) Measure.count` as an `ℝ≥0∞` series for `0 < p`.
-/
theorem eLpNorm_ofReal_count_eq_tsum {ι ε : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [TopologicalSpace ε] [MeasurableSpace ε] [BorelSpace ε]
    [TopologicalSpace.PseudoMetrizableSpace ε] [SecondCountableTopology ε] [ENorm ε]
    {p : ℝ} (hp : 0 < p) (f : ι → ε) :
    eLpNorm f (ENNReal.ofReal p) Measure.count = (∑' i : ι, ‖f i‖ₑ ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top
    (measurable_of_countable f).aestronglyMeasurable]
  simp [hp.le, lintegral_count]

/-- Evaluation of `eLpNorm f ⊤ Measure.count` as `⨆ i, ‖f i‖ₑ`. -/
theorem eLpNorm_top_count_eq_iSup {ι ε : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [TopologicalSpace ε] [MeasurableSpace ε] [BorelSpace ε]
    [TopologicalSpace.PseudoMetrizableSpace ε] [SecondCountableTopology ε] [ENorm ε]
    (f : ι → ε) :
    eLpNorm f ⊤ Measure.count = ⨆ i : ι, ‖f i‖ₑ := by
  rw [eLpNorm_exponent_top (measurable_of_countable f).aestronglyMeasurable,
    eLpNormEssSup_eq_iSup (fun _ ↦ by simp)]

theorem discreteHardyEQuasinorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) (a : ℂ)
    (b : (Fin n → ℤ) → ℂ) :
    discreteHardyEQuasinorm p (a • b) = ‖a‖ₑ * discreteHardyEQuasinorm p b := by
  rw [discreteHardyEQuasinorm_def, discreteHardyEQuasinorm_def,
    eLpNorm_const_smul a b (ENNReal.ofReal p) Measure.count,
    eLpNorm_ofReal_count_eq_tsum hp, eLpNorm_ofReal_count_eq_tsum hp,
    eLpNorm_ofReal_count_eq_tsum hp]
  have htsum :
      (∑' j : Fin n → ℤ, ‖discretePoissonMaximalENorm (a • b) j‖ₑ ^ p) ^ (1 / p) =
        ‖a‖ₑ * (∑' j : Fin n → ℤ, ‖discretePoissonMaximalENorm b j‖ₑ ^ p) ^ (1 / p) := by
    simp_rw [eNorm_eq_self, discretePoissonMaximalENorm_smul,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  rw [htsum, mul_add]

/-- Two-sided scaling equivalence of `discreteHardyEQuasinormWith c` for any positive
normalization constant `c > 0`. -/
theorem discreteHardyEQuasinorm_pos_const_equiv {n : ℕ} {c p : ℝ} (hc : 0 < c) (hp : 0 < p)
    (b : (Fin n → ℤ) → ℂ) :
    ENNReal.ofReal (min 1 (c / discretePoissonConst n)) * discreteHardyEQuasinorm p b ≤
        discreteHardyEQuasinormWith c p b ∧
      discreteHardyEQuasinormWith c p b ≤
        ENNReal.ofReal (max 1 (c / discretePoissonConst n)) * discreteHardyEQuasinorm p b := by
  set r : ℝ := c / discretePoissonConst n
  have hr_pos : 0 < r := div_pos hc (discretePoissonConst_pos n)
  have hmax :
      eLpNorm (discretePoissonMaximalENormWith c b) (ENNReal.ofReal p) Measure.count =
        ENNReal.ofReal r *
          eLpNorm (discretePoissonMaximalENorm b) (ENNReal.ofReal p) Measure.count := by
    rw [eLpNorm_ofReal_count_eq_tsum hp, eLpNorm_ofReal_count_eq_tsum hp]
    have hconst : ∀ j : Fin n → ℤ,
        discretePoissonMaximalENormWith c b j =
          ENNReal.ofReal r * discretePoissonMaximalENorm b j :=
      fun j ↦ by
        rw [discretePoissonMaximalENormWith_pos_const, show c / discretePoissonConst n = r from rfl,
          abs_of_pos hr_pos]
    simp_rw [eNorm_eq_self, hconst, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  rw [discreteHardyEQuasinormWith_def, discreteHardyEQuasinorm_def, hmax]
  constructor
  · rw [mul_add]
    refine add_le_add
      (mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.mpr (min_le_left _ _))) ?_
    gcongr
    exact min_le_right _ _
  · rw [mul_add]
    refine add_le_add
      (le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.mpr (le_max_left _ _))) ?_
    gcongr
    exact le_max_right _ _

/-- The `ℓ^p(ℤ^n)` extended norm is bounded above by `discreteHardyEQuasinorm p b`. -/
theorem eLpNorm_le_discreteHardyEQuasinorm {n : ℕ} (p : ℝ) (b : (Fin n → ℤ) → ℂ) :
    eLpNorm b (ENNReal.ofReal p) Measure.count ≤ discreteHardyEQuasinorm p b :=
  le_self_add

/-- Continuous embedding `H^p(ℤ^n) ↪ ℓ^r(ℤ^n)` for `0 < p ≤ r`. -/
theorem eLpNorm_le_of_le_discreteHardyEQuasinorm {n : ℕ} {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r)
    (b : (Fin n → ℤ) → ℂ) :
    eLpNorm b (ENNReal.ofReal r) Measure.count ≤ discreteHardyEQuasinorm p b := by
  rw [eLpNorm_ofReal_count_eq_tsum (hp.trans_le hpr)]
  exact (ENNReal.Lq_le_Lp_tsum (fun i ↦ ‖b i‖ₑ) hp hpr).trans_eq
    (eLpNorm_ofReal_count_eq_tsum hp b).symm |>.trans (eLpNorm_le_discreteHardyEQuasinorm p b)

/-- Continuous embedding `H^p(ℤ^n) ↪ ℓ^∞(ℤ^n)` for `0 < p`. -/
theorem eLpNorm_top_le_discreteHardyEQuasinorm {n : ℕ} {p : ℝ} (hp : 0 < p)
    (b : (Fin n → ℤ) → ℂ) :
    eLpNorm b ⊤ Measure.count ≤ discreteHardyEQuasinorm p b := by
  rw [eLpNorm_top_count_eq_iSup]
  refine (iSup_le fun i ↦ ?_).trans (eLpNorm_le_discreteHardyEQuasinorm p b)
  rw [eLpNorm_ofReal_count_eq_tsum hp]
  conv_lhs =>
    rw [← ENNReal.rpow_one ‖b i‖ₑ, ← mul_one_div_cancel hp.ne', ENNReal.rpow_mul]
  exact ENNReal.rpow_le_rpow (le_tsum (fun k ↦ ‖b k‖ₑ ^ p) i) (one_div_nonneg.mpr hp.le)

/-- Convergence in `H^p(ℤ^n)` implies convergence in `ℓ^r(ℤ^n)` for every `r ≥ p > 0`. -/
theorem tendsto_eLpNorm_of_tendsto_discreteHardyEQuasinorm {n : ℕ} {p r : ℝ} (hp : 0 < p)
    (hpr : p ≤ r) {b : (Fin n → ℤ) → ℂ} {f : ℕ → (Fin n → ℤ) → ℂ}
    (hf : Filter.Tendsto (fun N ↦ discreteHardyEQuasinorm p (b - f N)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun N ↦ eLpNorm (b - f N) (ENNReal.ofReal r) Measure.count) Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ ↦ bot_le)
    fun N ↦ eLpNorm_le_of_le_discreteHardyEQuasinorm hp hpr (b - f N)

/-- Convergence in `H^p(ℤ^n)` implies pointwise convergence at every lattice point `j : Fin n → ℤ`.
-/
theorem tendsto_apply_of_tendsto_discreteHardyEQuasinorm {n : ℕ} {p : ℝ} (hp : 0 < p)
    {b : (Fin n → ℤ) → ℂ} {f : ℕ → (Fin n → ℤ) → ℂ}
    (hf : Filter.Tendsto (fun N ↦ discreteHardyEQuasinorm p (b - f N)) Filter.atTop (𝓝 0))
    (j : Fin n → ℤ) :
    Filter.Tendsto (fun N ↦ f N j) Filter.atTop (𝓝 (b j)) := by
  have hnorm : Filter.Tendsto (fun N ↦ ‖b j - f N j‖ₑ) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ ↦ bot_le) ?_
    intro N
    have h1 : ‖(b - f N) j‖ₑ ≤ eLpNorm (b - f N) ⊤ Measure.count := by
      rw [eLpNorm_top_count_eq_iSup]
      exact le_iSup (fun i ↦ ‖(b - f N) i‖ₑ) j
    exact h1.trans (eLpNorm_top_le_discreteHardyEQuasinorm hp (b - f N))
  have hreal : Filter.Tendsto (fun N ↦ ‖b j - f N j‖) Filter.atTop (𝓝 0) := by
    have htr := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hnorm
    simpa [Function.comp_def] using htr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [norm_sub_rev] using hreal

/-- Every element of `H^p(ℤ^n)` (`0 < p ≤ 1`) is `ℓ¹`-summable. -/
theorem summable_norm_of_memDiscreteHardy {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {b : (Fin n → ℤ) → ℂ} (hb : MemDiscreteHardy p b) :
    Summable fun k : Fin n → ℤ ↦ ‖b k‖ := by
  have hl1 : eLpNorm b (ENNReal.ofReal 1) Measure.count < ⊤ :=
    (eLpNorm_le_of_le_discreteHardyEQuasinorm hp₀ hp₁ b).trans_lt hb.2
  rw [eLpNorm_ofReal_count_eq_tsum zero_lt_one] at hl1
  simp only [div_one, ENNReal.rpow_one] at hl1
  refine summable_of_sum_le (c := (∑' k : Fin n → ℤ, ‖b k‖ₑ).toReal)
    (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  have hsum : ENNReal.ofReal (∑ k ∈ s, ‖b k‖) ≤ ∑' k : Fin n → ℤ, ‖b k‖ₑ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    exact (Finset.sum_congr rfl fun k _ ↦ ofReal_norm (b k)).trans_le (sum_le_tsum s)
  have htr := ENNReal.toReal_mono hl1.ne hsum
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at htr

end DiscreteHardySpaceDef

/-! ### 4. Witnesses (under standard Lean axioms) for `δ₀` in `n ≥ 1` vs `n = 0` -/

section PointMassWitnesses

private def dyadicBlockFinset (n m : ℕ) (hn : 1 ≤ n) : Finset (Fin n → ℤ) :=
  let i0 : Fin n := ⟨0, hn⟩
  Fintype.piFinset fun l : Fin n ↦
    if l = i0 then Finset.Ico ((2 ^ m : ℕ) : ℤ) ((2 ^ (m + 1) : ℕ) : ℤ)
    else Finset.Ico (0 : ℤ) ((2 ^ m : ℕ) : ℤ)

private lemma card_dyadicBlockFinset (n m : ℕ) (hn : 1 ≤ n) :
    (dyadicBlockFinset n m hn).card = 2 ^ (m * n) := by
  rw [dyadicBlockFinset, Fintype.card_piFinset]
  have hcard : ∀ l : Fin n,
      (if l = (⟨0, hn⟩ : Fin n)
        then Finset.Ico ((2 ^ m : ℕ) : ℤ) ((2 ^ (m + 1) : ℕ) : ℤ)
        else Finset.Ico (0 : ℤ) ((2 ^ m : ℕ) : ℤ)).card = 2 ^ m := fun l ↦ by
    split_ifs <;> rw [Int.card_Ico]
    · have h2 : ((2 ^ (m + 1) : ℕ) : ℤ) - ((2 ^ m : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) := by
        push_cast [pow_succ']
        ring
      rw [h2, Int.toNat_natCast]
    · rw [sub_zero, Int.toNat_natCast]
  simp_rw [hcard]
  rw [Finset.prod_const, Finset.card_fin, ← pow_mul]

private lemma dyadicBlockFinset_disjoint (n : ℕ) (hn : 1 ≤ n) :
    Pairwise (fun m₁ m₂ ↦ Disjoint (dyadicBlockFinset n m₁ hn) (dyadicBlockFinset n m₂ hn)) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂
  · exact (this n hn hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [dyadicBlockFinset, Fintype.mem_piFinset] at hj1 hj2
  have h1 := hj1 ⟨0, hn⟩
  have h2 := hj2 ⟨0, hn⟩
  simp only [↓reduceIte, Finset.mem_Ico] at h1 h2
  have hpow : ((2 ^ (m₁ + 1) : ℕ) : ℤ) ≤ ((2 ^ m₂ : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hlt
  omega

private lemma latticeNorm_le_of_mem_dyadicBlock (n m : ℕ) (hn : 1 ≤ n) {j : Fin n → ℤ}
    (hj : j ∈ dyadicBlockFinset n m hn) :
    latticeNorm j ≤ √(n : ℝ) * (2 : ℝ) ^ (m + 1) := by
  refine latticeNorm_le_sqrt_mul_of_forall_abs_le (by positivity) fun l ↦ ?_
  rw [dyadicBlockFinset, Fintype.mem_piFinset] at hj
  have hl := hj l
  split_ifs at hl with h0
  · rw [Finset.mem_Ico] at hl
    have hpow : (0 : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) := by positivity
    have hl' : |(j l : ℝ)| ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast abs_le.mpr ⟨by linarith, hl.2.le⟩
    simpa using hl'
  · rw [Finset.mem_Ico] at hl
    have hp1 : ((2 ^ m : ℕ) : ℤ) ≤ ((2 ^ (m + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
    have hl' : |(j l : ℝ)| ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast abs_le.mpr ⟨by linarith, by linarith⟩
    simpa using hl'

private lemma ne_zero_of_mem_dyadicBlock (n m : ℕ) (hn : 1 ≤ n) {j : Fin n → ℤ}
    (hj : j ∈ dyadicBlockFinset n m hn) : j ≠ 0 := by
  rw [dyadicBlockFinset, Fintype.mem_piFinset] at hj
  have h0 := hj ⟨0, hn⟩
  simp only [↓reduceIte, Finset.mem_Ico] at h0
  have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
  intro heq
  have : (0 : ℤ) = j ⟨0, hn⟩ := by simp [heq]
  omega

/-- Witness (under standard Lean axioms) (`n ≥ 1`, `0 < p ≤ 1`): the point mass `δ₀` does not belong
  to
`H^p(ℤ^n)`, since `P_t^d * δ₀ = P_t^d` gives `sup_{t > 0} |(P_t^d * δ₀)(j)| ≳ |j|^{-n} ∉ ℓ^p`.
-/
theorem not_memDiscreteHardy_single {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ¬ MemDiscreteHardy p (fun j : Fin n → ℤ ↦ if j = 0 then (1 : ℂ) else 0) := by
  intro hb
  let delta0 : (Fin n → ℤ) → ℂ := fun j ↦ if j = 0 then 1 else 0
  have hinf : eLpNorm (discretePoissonMaximalENorm delta0) (ENNReal.ofReal p) Measure.count < ⊤ :=
    (le_add_self : eLpNorm (discretePoissonMaximalENorm delta0) (ENNReal.ofReal p) Measure.count ≤
      discreteHardyEQuasinorm p delta0).trans_lt hb.2
  rw [eLpNorm_ofReal_count_eq_tsum hp₀] at hinf
  simp_rw [eNorm_eq_self] at hinf
  have htsum_lt : ∑' j : Fin n → ℤ, discretePoissonMaximalENorm delta0 j ^ p < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp₀)] at hinf
    exact lt_irrefl ⊤ hinf
  let c0 : ℝ := discretePoissonConst n / (2 : ℝ) ^ (((n : ℝ) + 1) / 2)
  have hc0_pos : 0 < c0 := div_pos (discretePoissonConst_pos n) (by positivity)
  let cBlock : ℝ := (c0 / (2 * √(n : ℝ)) ^ n) ^ p
  have hcBlock_pos : 0 < cBlock := by positivity
  have hpoint : ∀ {j : Fin n → ℤ}, j ≠ 0 →
      ENNReal.ofReal (c0 * latticeNorm j ^ (-(n : ℝ))) ≤ discretePoissonMaximalENorm delta0 j := by
    intro j hj
    have hnorm_pos : 0 < latticeNorm j := latticeNorm_pos_iff.mpr hj
    refine le_trans ?_ (le_iSup (fun t : {t : ℝ // 0 < t} ↦
      ‖discretePoissonConv delta0 t.val j‖ₑ) ⟨latticeNorm j, hnorm_pos⟩)
    rw [discretePoissonConv_single, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (discretePoissonKernel_nonneg n hnorm_pos.le j),
      discretePoissonKernel_def]
    simp only [hj, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hsq2 :
        (latticeNorm j ^ 2 + latticeNorm j ^ 2) ^ (((n : ℝ) + 1) / 2) =
          (2 : ℝ) ^ (((n : ℝ) + 1) / 2) * latticeNorm j ^ ((n : ℝ) + 1) := by
      rw [← two_mul, Real.mul_rpow (by norm_num) (sq_nonneg _)]
      conv_lhs =>
        arg 2
        rw [← Real.rpow_natCast (latticeNorm j) 2, ← Real.rpow_mul hnorm_pos.le,
          show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 by norm_num; ring]
    have hnorm_div :
        latticeNorm j / latticeNorm j ^ ((n : ℝ) + 1) = latticeNorm j ^ (-(n : ℝ)) := by
      rw [Real.rpow_add_one hnorm_pos.ne', div_eq_mul_inv, mul_inv,
        mul_comm _ (latticeNorm j)⁻¹, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul,
        Real.rpow_neg hnorm_pos.le]
    rw [hsq2, ← div_div, div_right_comm (latticeNorm j) ((2 : ℝ) ^ (((n : ℝ) + 1) / 2))
      (latticeNorm j ^ ((n : ℝ) + 1)), hnorm_div]
    simp only [c0]
    ring
  have hblock_lb : ∀ m : ℕ, ENNReal.ofReal cBlock ≤
      ∑ j ∈ dyadicBlockFinset n m hn, discretePoissonMaximalENorm delta0 j ^ p := by
    intro m
    have hterm : ∀ j ∈ dyadicBlockFinset n m hn,
        ENNReal.ofReal (cBlock * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ))) ≤
          discretePoissonMaximalENorm delta0 j ^ p := by
      intro j hj
      have hjne : j ≠ 0 := ne_zero_of_mem_dyadicBlock n m hn hj
      have hnorm_pos : 0 < latticeNorm j := latticeNorm_pos_iff.mpr hjne
      have hle := latticeNorm_le_of_mem_dyadicBlock n m hn hj
      have hpow_le : (2 * √(n : ℝ) * (2 : ℝ) ^ m) ^ (-(n : ℝ)) ≤ latticeNorm j ^ (-(n : ℝ)) := by
        refine Real.rpow_le_rpow_of_nonpos hnorm_pos ?_ (neg_nonpos.mpr (Nat.cast_nonneg n))
        calc
          latticeNorm j ≤ √(n : ℝ) * (2 : ℝ) ^ (m + 1) := hle
          _ = 2 * √(n : ℝ) * (2 : ℝ) ^ m := by rw [pow_succ']; ring
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have h2m_rpow : ((2 : ℝ) ^ m) ^ (-(n : ℝ)) ≤ ((2 : ℝ) ^ m) ^ (-(n : ℝ) * p) := by
        refine Real.rpow_le_rpow_of_exponent_le h2m_ge1 ?_
        have hnp : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hreal_lb :
          cBlock * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ)) ≤
            (c0 * latticeNorm j ^ (-(n : ℝ))) ^ p := by
        calc
          cBlock * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ))
            = (c0 / (2 * √(n : ℝ)) ^ n) ^ p * ((2 : ℝ) ^ m) ^ (-(n : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
              simp [cBlock, mul_comm]
          _ ≤ (c0 / (2 * √(n : ℝ)) ^ n) ^ p * ((2 : ℝ) ^ m) ^ (-(n : ℝ) * p) :=
            mul_le_mul_of_nonneg_left h2m_rpow (Real.rpow_nonneg (by positivity) _)
          _ = (c0 * (2 * √(n : ℝ) * (2 : ℝ) ^ m) ^ (-(n : ℝ))) ^ p := by
              rw [Real.div_rpow hc0_pos.le (by positivity),
                ← Real.rpow_natCast (2 * √(n : ℝ)) n, ← Real.rpow_mul (by positivity),
                div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_mul,
                Real.mul_rpow hc0_pos.le (Real.rpow_nonneg (by positivity) _),
                ← Real.rpow_mul (by positivity),
                Real.mul_rpow (by positivity) (pow_nonneg (by norm_num) m), mul_assoc,
                ← neg_mul]
          _ ≤ (c0 * latticeNorm j ^ (-(n : ℝ))) ^ p := by
              gcongr
      calc
        ENNReal.ofReal (cBlock * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ)))
          ≤ ENNReal.ofReal ((c0 * latticeNorm j ^ (-(n : ℝ))) ^ p) :=
          ENNReal.ofReal_le_ofReal hreal_lb
        _ = (ENNReal.ofReal (c0 * latticeNorm j ^ (-(n : ℝ)))) ^ p :=
          (ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg hc0_pos.le (Real.rpow_nonneg (latticeNorm_nonneg _) _)) hp₀.le).symm
        _ ≤ discretePoissonMaximalENorm delta0 j ^ p :=
          ENNReal.rpow_le_rpow (hpoint hjne) hp₀.le
    calc
      ENNReal.ofReal cBlock
        = ENNReal.ofReal ((2 ^ (m * n) : ℕ) * (cBlock * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ)))) := by
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (m * n),
            mul_left_comm, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
      _ = ((dyadicBlockFinset n m hn).card : ℝ≥0∞) *
            ENNReal.ofReal (cBlock * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ))) := by
          rw [card_dyadicBlockFinset, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ = ∑ _j ∈ dyadicBlockFinset n m hn,
            ENNReal.ofReal (cBlock * (2 : ℝ) ^ (-((m * n : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ dyadicBlockFinset n m hn, discretePoissonMaximalENorm delta0 j ^ p :=
          Finset.sum_le_sum hterm
  have hK_bound : ∀ K : ℕ, (K : ℝ≥0∞) * ENNReal.ofReal cBlock ≤
      ∑' j : Fin n → ℤ, discretePoissonMaximalENorm delta0 j ^ p := fun K ↦ by
    calc
      (K : ℝ≥0∞) * ENNReal.ofReal cBlock
        = ∑ _m ∈ Finset.range K, ENNReal.ofReal cBlock := by simp [nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range K,
            ∑ j ∈ dyadicBlockFinset n m hn, discretePoissonMaximalENorm delta0 j ^ p :=
          Finset.sum_le_sum fun m _ ↦ hblock_lb m
      _ = ∑ j ∈ (Finset.range K).biUnion (fun m ↦ dyadicBlockFinset n m hn),
            discretePoissonMaximalENorm delta0 j ^ p := by
          rw [Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ dyadicBlockFinset_disjoint n hn hne]
      _ ≤ ∑' j : Fin n → ℤ, discretePoissonMaximalENorm delta0 j ^ p :=
          sum_le_tsum _
  have htr_bound : ∀ K : ℕ, (K : ℝ) * cBlock ≤
      (∑' j : Fin n → ℤ, discretePoissonMaximalENorm delta0 j ^ p).toReal := fun K ↦ by
    have htr := ENNReal.toReal_mono htsum_lt.ne (hK_bound K)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcBlock_pos.le] using htr
  obtain ⟨K, hK⟩ := exists_nat_gt
    ((∑' j : Fin n → ℤ, discretePoissonMaximalENorm delta0 j ^ p).toReal / cBlock)
  have hlt := (div_lt_iff₀ hcBlock_pos).mp hK
  exact hlt.not_ge (htr_bound K)

/-- Under standard Lean axioms base witness (`n = 0`): in dimension `0`, `P_t^d = 0` identically so
  the point
mass `δ₀` belongs to `H^p(ℤ^0)` for every `p > 0`. -/
theorem memDiscreteHardy_zero_dim_single {p : ℝ} (hp : 0 < p) :
    MemDiscreteHardy p (fun _ : Fin 0 → ℤ ↦ (1 : ℂ)) := by
  refine ⟨hp, ?_⟩
  let b : (Fin 0 → ℤ) → ℂ := fun _ ↦ 1
  have hb_lp : eLpNorm b (ENNReal.ofReal p) Measure.count = 1 := by
    rw [eLpNorm_ofReal_count_eq_tsum hp]
    simp [b, tsum_fintype]
  have hmax_zero : discretePoissonMaximalENorm b = 0 := by
    ext j
    rw [discretePoissonMaximalENorm_def, Pi.zero_apply, ENNReal.iSup_eq_zero]
    intro t
    rw [discretePoissonConv_def, tsum_fintype, Finset.sum_eq_zero]
    · simp
    · intro k _
      rw [Subsingleton.elim (j - k) 0, discretePoissonKernel_zero]
      simp
  rw [discreteHardyEQuasinorm_def, hb_lp, hmax_zero, eLpNorm_zero]
  simp

end PointMassWitnesses

end MeasureTheory
