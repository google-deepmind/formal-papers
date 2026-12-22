/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.Approximation.SimplexBernstein.PeriodicModulus
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Intrinsic Univariate Jackson Polynomial Operator on `[-1, 1]`

Constructs an explicit `ℝ`-linear polynomial approximation operator `Polynomial.unitJacksonOp r m`
on `C(Set.Icc (-1 : ℝ) 1, ℝ)` for `r ≥ 1` without requiring any smooth extension outside
`[-1, 1]`. Subtracting the degree-`≤ r - 1` Lagrange interpolant at `r` interior/left-half nodes
`Polynomial.unitNodes r` creates `r` zeros in `[-1, 1]`, allowing Rolle's theorem and the mean
value theorem to bound all derivatives of order `0 ≤ k ≤ r` by `2 ^ (r - k) * ‖g^(r)‖_{∞, [-1, 1]}`.
Composing with `Real.cos` yields a globally `C^r`, `2π`-periodic function to which the generalized
Jackson singular integral `AddCircle.genJacksonOp` and Chebyshev polynomial extraction apply,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Polynomial.unitNodes`: `r` strictly increasing interpolation nodes in `[-1, 1]`.
* `Polynomial.evalOnUnitIcc`: restriction of `Polynomial ℝ` to `C(Set.Icc (-1 : ℝ) 1, ℝ)`.
* `Polynomial.abs_coeff_le_of_natDegree_le_of_eval_Icc_le`: Markov-type coefficient bound via
  Lagrange interpolation at `m + 1` nodes in `[-1, 1]`.
* `Polynomial.unitLagrangeOp`: `ℝ`-linear Lagrange interpolation operator of degree `≤ r - 1`.
* `Polynomial.unitChebJacksonOp`: `ℝ`-linear Chebyshev-Jackson remainder operator of degree `≤ m`.
* `Polynomial.unitJacksonOp`: full `ℝ`-linear operator `unitLagrangeOp r + unitChebJacksonOp r m`,
  with uniform operator norm bound (`Polynomial.exists_unitJacksonOp_op_bound`) and intrinsic
  `C^r([-1, 1])` rate `O(m ^ (-r))` (`Polynomial.exists_unitJacksonOp_error_bound`).
* `Polynomial.exists_poly_approx_Icc_of_contDiffOn`: intrinsic univariate Jackson theorem on any
  nondegenerate compact interval `[a, b]`.

## References

* Gilles Bareilles, Johannes Aspman, Jiri Nemecek, Jakub Marecek, *Piecewise Polynomial
  Regression of Tame Functions via Integer Programming*, arXiv:2311.13544 (2023) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Finset Real Topology

namespace Polynomial

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### 1. Interpolation Nodes and Bounded-Degree Coefficient Recovery -/

/-- Canonical strictly increasing interpolation nodes `-1 + k / r ∈ [-1, 1]` for `k : Fin r`. -/
def unitNodes (r : ℕ) (k : Fin r) : ℝ := -1 + (k : ℝ) / (r : ℝ)

/-- Definitional equation for `Polynomial.unitNodes`. -/
theorem unitNodes_def (r : ℕ) :
    unitNodes r = fun k : Fin r ↦ -1 + (k : ℝ) / (r : ℝ) := by rfl

/-- Pointwise evaluation formula for `Polynomial.unitNodes`. -/
@[simp, grind =] theorem unitNodes_apply (r : ℕ) (k : Fin r) :
    unitNodes r k = -1 + (k : ℝ) / (r : ℝ) := by rfl

/-- Every node `unitNodes r k` lies in `[-1, 1]`. -/
theorem unitNodes_mem_Icc (r : ℕ) (k : Fin r) :
    unitNodes r k ∈ Set.Icc (-1 : ℝ) 1 := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hk_lt : (k : ℝ) < r := by exact_mod_cast k.isLt
  have hdiv_nonneg : 0 ≤ (k : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg k.val) hr_pos.le
  have hdiv_le : (k : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hk_lt.le
  dsimp only [unitNodes]
  exact ⟨by linarith, by linarith⟩

/-- `unitNodes r` is strictly increasing on `Fin r`. -/
theorem strictMono_unitNodes (r : ℕ) : StrictMono (unitNodes r) := by
  intro i j hij
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  dsimp only [unitNodes]
  linarith [div_lt_div_of_pos_right hij' hr_pos]

/-- `unitNodes r` is injective on `Finset.univ`. -/
theorem injOn_unitNodes (r : ℕ) :
    Set.InjOn (unitNodes r) (Finset.univ : Finset (Fin r)) :=
  (strictMono_unitNodes r).injective.injOn

/-- Restriction of a real polynomial to a continuous function on `[-1, 1]`. -/
def evalOnUnitIcc : Polynomial ℝ →ₗ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun p := (⟨fun t ↦ p.eval t.val, p.continuous.comp continuous_subtypeVal⟩ :
    C(Set.Icc (-1 : ℝ) 1, ℝ))
  map_add' p q := by ext t; simp
  map_smul' c p := by ext t; simp

/-- Definitional equation for `Polynomial.evalOnUnitIcc`. -/
theorem evalOnUnitIcc_def :
    evalOnUnitIcc =
      (⟨⟨fun p ↦ (⟨fun t ↦ p.eval t.val, p.continuous.comp continuous_subtypeVal⟩ :
          C(Set.Icc (-1 : ℝ) 1, ℝ)), fun _ _ ↦ by ext; simp⟩,
        fun _ _ ↦ by ext; simp⟩ :
        Polynomial ℝ →ₗ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)) := by rfl

/-- Pointwise evaluation of `Polynomial.evalOnUnitIcc`. -/
@[simp, grind =] theorem evalOnUnitIcc_apply (p : Polynomial ℝ) (t : Set.Icc (-1 : ℝ) 1) :
    evalOnUnitIcc p t = p.eval t.val := by rfl

/-- Any polynomial of natural degree at most `m` bounded in absolute value by `M` on `[-1, 1]`
has every coefficient bounded by `C * M` for a constant `C > 0` depending only on `m`. -/
theorem abs_coeff_le_of_natDegree_le_of_eval_Icc_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Polynomial ℝ), p.natDegree ≤ m → ∀ M : ℝ,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ M) → ∀ k : ℕ, |p.coeff k| ≤ C * M := by
  let B : Fin (m + 1) → Polynomial ℝ :=
    fun j ↦ Lagrange.basis (Finset.univ : Finset (Fin (m + 1))) (unitNodes (m + 1)) j
  let C0 : ℝ := ∑ j : Fin (m + 1), ∑ i ∈ Finset.range (m + 1), |(B j).coeff i|
  refine ⟨C0 + 1, by positivity, fun p hp M hM k ↦ ?_⟩
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num))
  by_cases hk : k ≤ m
  · have hdeg_lt : p.degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp)).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
    have hinterp :=
      Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (m + 1))))
        (v := unitNodes (m + 1)) (injOn_unitNodes (m + 1)) hdeg_lt
    have hcoeff : p.coeff k =
        ∑ j : Fin (m + 1), p.eval (unitNodes (m + 1) j) * (B j).coeff k := by
      conv_lhs => rw [hinterp]
      rw [Lagrange.interpolate_apply, ← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    rw [hcoeff]
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun j : Fin (m + 1) ↦
        M * ∑ i ∈ Finset.range (m + 1), |(B j).coeff i|) fun j _ ↦ ?_).trans ?_
    · rw [abs_mul]
      exact mul_le_mul (hM _ (unitNodes_mem_Icc (m + 1) j))
        (Finset.single_le_sum (f := fun i ↦ |(B j).coeff i|)
          (fun _ _ ↦ abs_nonneg _) hmem)
        (abs_nonneg _) hM_nn
    · rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C0]; linarith) hM_nn
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (Nat.lt_of_not_le hk)),
      abs_zero]
    positivity

/-! ### 2. Linear Lagrange Interpolation on `[-1, 1]` and Rolle/MVT Derivative Bounds -/

/-- The `ℝ`-linear Lagrange interpolation operator at the `r` nodes `unitNodes r` on `[-1, 1]`.
-/
def unitLagrangeOp (r : ℕ) : C(Set.Icc (-1 : ℝ) 1, ℝ) →ₗ[ℝ] Polynomial ℝ where
  toFun g := Lagrange.interpolate Finset.univ (unitNodes r)
    fun k ↦ g ⟨unitNodes r k, unitNodes_mem_Icc r k⟩
  map_add' g₁ g₂ := by
    change Lagrange.interpolate Finset.univ (unitNodes r)
      ((fun k ↦ g₁ ⟨unitNodes r k, unitNodes_mem_Icc r k⟩) +
        (fun k ↦ g₂ ⟨unitNodes r k, unitNodes_mem_Icc r k⟩)) = _
    exact map_add (Lagrange.interpolate Finset.univ (unitNodes r)) _ _
  map_smul' c g := by
    change Lagrange.interpolate Finset.univ (unitNodes r)
      (c • fun k ↦ g ⟨unitNodes r k, unitNodes_mem_Icc r k⟩) = _
    exact map_smul (Lagrange.interpolate Finset.univ (unitNodes r)) _ _

/-- Definitional formula for `Polynomial.unitLagrangeOp`. -/
theorem unitLagrangeOp_def (r : ℕ) (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    unitLagrangeOp r g = Lagrange.interpolate Finset.univ (unitNodes r)
      fun k ↦ g ⟨unitNodes r k, unitNodes_mem_Icc r k⟩ := by rfl

/-- Pointwise evaluation formula for `Polynomial.unitLagrangeOp`. -/
theorem unitLagrangeOp_apply (r : ℕ) (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) (t : ℝ) :
    (unitLagrangeOp r g).eval t = ∑ k : Fin r, g ⟨unitNodes r k, unitNodes_mem_Icc r k⟩ *
      (Lagrange.basis (Finset.univ : Finset (Fin r)) (unitNodes r) k).eval t := by
  rw [unitLagrangeOp_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]

/-- Degree bound `(unitLagrangeOp r g).natDegree ≤ r - 1` for `1 ≤ r`. -/
theorem natDegree_unitLagrangeOp_le {r : ℕ} (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (unitLagrangeOp r g).natDegree ≤ r - 1 := by
  rw [unitLagrangeOp_def]
  have hdeg := Lagrange.degree_interpolate_le
    (fun k ↦ g ⟨unitNodes r k, unitNodes_mem_Icc r k⟩) (injOn_unitNodes r)
  rw [Finset.card_univ, Fintype.card_fin] at hdeg
  exact Polynomial.natDegree_le_of_degree_le hdeg

/-- `unitLagrangeOp r g` interpolates `g` at every node `unitNodes r k`. -/
theorem eval_unitLagrangeOp_unitNodes (r : ℕ) (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) (k : Fin r) :
    (unitLagrangeOp r g).eval (unitNodes r k) = g ⟨unitNodes r k, unitNodes_mem_Icc r k⟩ := by
  rw [unitLagrangeOp_def]
  exact Lagrange.eval_interpolate_at_node _ (injOn_unitNodes r) (Finset.mem_univ k)

/-- Uniform Lebesgue-constant operator bound for `unitLagrangeOp r` on `[-1, 1]`. -/
theorem exists_unitLagrangeOp_bound (r : ℕ) :
    ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) (t : ℝ),
      t ∈ Set.Icc (-1 : ℝ) 1 → |(unitLagrangeOp r g).eval t| ≤ Λ₀ * ‖g‖ := by
  let B : Fin r → C(Set.Icc (-1 : ℝ) 1, ℝ) := fun k ↦
    evalOnUnitIcc (Lagrange.basis (Finset.univ : Finset (Fin r)) (unitNodes r) k)
  let Λ₀ : ℝ := (∑ k : Fin r, ‖B k‖) + 1
  refine ⟨Λ₀, by positivity, fun g t ht ↦ ?_⟩
  rw [unitLagrangeOp_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun k : Fin r ↦ ‖g‖ * ‖B k‖) fun k _ ↦ ?_).trans ?_
  · rw [abs_mul]
    have h1 : |g ⟨unitNodes r k, unitNodes_mem_Icc r k⟩| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨unitNodes r k, unitNodes_mem_Icc r k⟩
    have h2 : |(Lagrange.basis Finset.univ (unitNodes r) k).eval t| ≤ ‖B k‖ := by
      simpa only [B, evalOnUnitIcc_apply, Real.norm_eq_abs] using (B k).norm_coe_le_norm ⟨t, ht⟩
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg g)
  · rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (by dsimp only [Λ₀]; linarith) (norm_nonneg g)

private lemma contDiff_poly_eval (p : Polynomial ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun s ↦ p.eval s) := by
  have heq : (fun s : ℝ ↦ p.eval s) =
      fun s ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * s ^ i := by
    ext s; exact Polynomial.eval_eq_sum_range (p := p) s
  rw [heq]
  exact ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_id.pow _)

private lemma iteratedDerivWithin_poly_eq_zero {r : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree < r) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    iteratedDerivWithin r (fun s ↦ p.eval s) (Set.Icc (-1 : ℝ) 1) t = 0 := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hp_cd : ContDiff ℝ r (fun s : ℝ ↦ p.eval s) := contDiff_poly_eval p r
  have heq : (fun s : ℝ ↦ p.eval s) = ∑ i ∈ Finset.range (p.natDegree + 1),
      fun s : ℝ ↦ p.coeff i * s ^ i := by
    ext s; simp only [Finset.sum_apply]; exact Polynomial.eval_eq_sum_range (p := p) s
  rw [iteratedDerivWithin_eq_iteratedDeriv huniq hp_cd.contDiffAt ht, heq,
    iteratedDeriv_sum fun i _ ↦ (contDiff_const.mul (contDiff_id.pow i)).contDiffAt]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hir : i < r := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hir,
    Nat.cast_zero, zero_mul, mul_zero]

private lemma rolle_iteratedDerivWithin_zeros {r : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ r g (Set.Icc (-1 : ℝ) 1)) :
    let gC : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      ⟨fun t ↦ g t.val, hg.continuousOn.comp_continuous continuous_subtypeVal fun t ↦ t.property⟩
    let h : ℝ → ℝ := fun t ↦ g t - (unitLagrangeOp r gC).eval t
    ∀ k : ℕ, k < r → ∃ z : Fin (r - k) → ℝ, StrictMono z ∧
      (∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ i, iteratedDerivWithin k h (Set.Icc (-1 : ℝ) 1) (z i) = 0) := by
  intro gC h
  have hI : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hp_cd : ContDiffOn ℝ r (fun s : ℝ ↦ (unitLagrangeOp r gC).eval s)
      (Set.Icc (-1 : ℝ) 1) := (contDiff_poly_eval _ r).contDiffOn
  have hh_cd : ContDiffOn ℝ r h (Set.Icc (-1 : ℝ) 1) := hg.sub hp_cd
  intro k hk
  induction k with
  | zero =>
    refine ⟨unitNodes r, strictMono_unitNodes r, unitNodes_mem_Icc r, fun i ↦ ?_⟩
    simp only [iteratedDerivWithin_zero, h]
    rw [eval_unitLagrangeOp_unitNodes]
    exact sub_self _
  | succ k ih =>
    obtain ⟨z, hz_mono, hz_mem, hz_zero⟩ := ih (Nat.lt_of_succ_lt hk)
    have hcont : ContinuousOn (iteratedDerivWithin k h (Set.Icc (-1 : ℝ) 1))
        (Set.Icc (-1 : ℝ) 1) :=
      hh_cd.continuousOn_iteratedDerivWithin (by exact_mod_cast (Nat.lt_of_succ_lt hk).le) hI
    have hstep : ∀ i : Fin (r - (k + 1)), ∃ w : ℝ,
        w ∈ Set.Ioo (z ⟨i.val, by omega⟩) (z ⟨i.val + 1, by omega⟩) ∧
        iteratedDerivWithin (k + 1) h (Set.Icc (-1 : ℝ) 1) w = 0 := by
      intro i
      let a₀ := z ⟨i.val, by omega⟩
      let b₀ := z ⟨i.val + 1, by omega⟩
      have hab : a₀ < b₀ := hz_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
      have hsub : Set.Icc a₀ b₀ ⊆ Set.Icc (-1 : ℝ) 1 :=
        Set.Icc_subset_Icc (hz_mem _).1 (hz_mem _).2
      refine exists_hasDerivAt_eq_zero hab (hcont.mono hsub)
        ((hz_zero _).trans (hz_zero _).symm) fun y hy ↦ ?_
      have hyI : y ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (hz_mem _).1 hy.1, lt_of_lt_of_le hy.2 (hz_mem _).2⟩
      rw [iteratedDerivWithin_succ]
      have hd := hh_cd.hasDerivAt_iteratedDerivWithin
        (by exact_mod_cast Nat.lt_of_succ_lt hk : (k : WithTop ℕ∞) < r) (Icc_mem_nhds hyI.1 hyI.2)
      rw [iteratedDerivWithin_succ] at hd
      exact hd
    choose w hw_mem hw_zero using hstep
    refine ⟨w, fun i j hij ↦ ?_, fun i ↦ ?_, hw_zero⟩
    · have hi1_le : (⟨i.val + 1, by omega⟩ : Fin (r - k)) ≤ ⟨j.val, by omega⟩ :=
        Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij)
      exact lt_trans (hw_mem i).2 ((hz_mono.monotone hi1_le).trans_lt (hw_mem j).1)
    · exact Set.Icc_subset_Icc (hz_mem _).1 (hz_mem _).2 (Set.Ioo_subset_Icc_self (hw_mem i))

private lemma abs_iteratedDerivWithin_sub_unitLagrangeOp_le {r : ℕ} (hr : 1 ≤ r) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ r g (Set.Icc (-1 : ℝ) 1)) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDerivWithin r g (Set.Icc (-1 : ℝ) 1) t| ≤ B) :
    let gC : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      ⟨fun t ↦ g t.val, hg.continuousOn.comp_continuous continuous_subtypeVal fun t ↦ t.property⟩
    let h : ℝ → ℝ := fun t ↦ g t - (unitLagrangeOp r gC).eval t
    ∀ j : ℕ, j ≤ r → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin (r - j) h (Set.Icc (-1 : ℝ) 1) t| ≤ (2 : ℝ) ^ j * B := by
  intro gC h
  have hI : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hp_cd : ContDiffOn ℝ r (fun s : ℝ ↦ (unitLagrangeOp r gC).eval s)
      (Set.Icc (-1 : ℝ) 1) := (contDiff_poly_eval _ r).contDiffOn
  have hh_cd : ContDiffOn ℝ r h (Set.Icc (-1 : ℝ) 1) := hg.sub hp_cd
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by norm_num))
  intro j hj
  induction j with
  | zero =>
    intro t ht
    rw [Nat.sub_zero, pow_zero, one_mul, show h = g - fun s ↦ (unitLagrangeOp r gC).eval s by rfl,
      iteratedDerivWithin_sub ht hI (hg t ht) (hp_cd t ht),
      iteratedDerivWithin_poly_eq_zero (Nat.lt_of_le_of_lt (natDegree_unitLagrangeOp_le gC)
        (Nat.sub_lt hr zero_lt_one)) ht, sub_zero]
    exact hB t ht
  | succ j ih =>
    intro t ht
    have hk_lt : r - (j + 1) < r := by omega
    obtain ⟨z, -, hz_mem, hz_zero⟩ := rolle_iteratedDerivWithin_zeros hg (r - (j + 1)) hk_lt
    let ξ : ℝ := z ⟨0, by omega⟩
    have hξ_mem : ξ ∈ Set.Icc (-1 : ℝ) 1 := hz_mem ⟨0, by omega⟩
    have hξ_zero : iteratedDerivWithin (r - (j + 1)) h (Set.Icc (-1 : ℝ) 1) ξ = 0 :=
      hz_zero ⟨0, by omega⟩
    let φ : ℝ → ℝ := iteratedDerivWithin (r - (j + 1)) h (Set.Icc (-1 : ℝ) 1)
    have hcont : ContinuousOn φ (Set.Icc (-1 : ℝ) 1) :=
      hh_cd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk_lt.le) hI
    have hderiv_at : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt φ (iteratedDerivWithin (r - j) h (Set.Icc (-1 : ℝ) 1) y) y := fun y hy ↦ by
      have hy_nhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
      rw [show r - j = (r - (j + 1)) + 1 by omega]
      exact hh_cd.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hk_lt) hy_nhds
    have hdiff_mvt : ∀ a₀ b₀ : ℝ, a₀ ∈ Set.Icc (-1 : ℝ) 1 → b₀ ∈ Set.Icc (-1 : ℝ) 1 → a₀ < b₀ →
        |φ b₀ - φ a₀| ≤ (2 : ℝ) ^ j * B * (b₀ - a₀) := by
      intro a₀ b₀ ha₀ hb₀ hab
      have hsub : Set.Icc a₀ b₀ ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc ha₀.1 hb₀.2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
        (iteratedDerivWithin (r - j) h (Set.Icc (-1 : ℝ) 1)) hab (hcont.mono hsub)
        fun y hy ↦ hderiv_at y ⟨lt_of_le_of_lt ha₀.1 hy.1, lt_of_lt_of_le hy.2 hb₀.2⟩
      have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self hc)
      have hne : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [show φ b₀ - φ a₀ =
          iteratedDerivWithin (r - j) h (Set.Icc (-1 : ℝ) 1) c * (b₀ - a₀) by
        rw [hslope]; field_simp [hne]]
      rw [abs_mul, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right (ih (by omega) c hc_mem) (sub_pos.mpr hab).le
    have hφ_le : |φ t| ≤ (2 : ℝ) ^ j * B * |t - ξ| := by
      rcases lt_trichotomy ξ t with hlt | heq | hgt
      · simpa only [φ, hξ_zero, sub_zero, abs_of_pos (sub_pos.mpr hlt)] using
          hdiff_mvt ξ t hξ_mem ht hlt
      · subst heq; simp only [φ, hξ_zero, abs_zero]; positivity
      · have := hdiff_mvt t ξ ht hξ_mem hgt
        rw [show φ ξ - φ t = -φ t by dsimp only [φ]; rw [hξ_zero, zero_sub], abs_neg,
          show ξ - t = |t - ξ| by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]] at this
        exact this
    have hdist : |t - ξ| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1, hξ_mem.2],
      by linarith [ht.2, hξ_mem.1]⟩
    refine hφ_le.trans ?_
    calc (2 : ℝ) ^ j * B * |t - ξ| ≤ (2 : ℝ) ^ j * B * 2 :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (2 : ℝ) ^ (j + 1) * B := by rw [pow_succ]; ring

/-! ### 3. Cosine Pullback Derivative Bound and Periodic Modulus -/

private lemma dense_cos_mem_Ioo :
    Dense {θ : ℝ | Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1} := by
  rw [Metric.dense_iff]
  intro θ₀ ε hε
  by_cases h0 : Real.cos θ₀ ∈ Set.Ioo (-1 : ℝ) 1
  · exact ⟨θ₀, mem_ball_self hε, h0⟩
  · have hcos_mem : Real.cos θ₀ ∈ Set.Icc (-1 : ℝ) 1 := Real.cos_mem_Icc θ₀
    have hcos_sq : Real.cos θ₀ ^ 2 = 1 := by
      rcases eq_or_lt_of_le hcos_mem.1 with hneg | hgt1
      · rw [← hneg]; ring
      · rcases eq_or_lt_of_le hcos_mem.2 with hpos | hlt1
        · rw [hpos]; ring
        · exact absurd ⟨hgt1, hlt1⟩ h0
    have hsin_zero : Real.sin θ₀ = 0 := by
      have h1 : Real.sin θ₀ ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq θ₀, hcos_sq]
      exact sq_eq_zero_iff.mp h1
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    have hδ_le_one : δ ≤ 1 := min_le_right _ _
    have hδ_lt_pi2 : δ < Real.pi / 2 := lt_of_le_of_lt hδ_le_one (by linarith [Real.pi_gt_three])
    have hcos_δ_pos : 0 < Real.cos δ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ_lt_pi2⟩
    have hcos_δ_lt_one : Real.cos δ < 1 := by
      have h_ne : Real.cos δ ≠ 1 := by
        intro h1
        have hlt : Real.cos δ < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩ hδ_pos
        rw [Real.cos_zero, h1] at hlt
        exact lt_irrefl 1 hlt
      exact lt_of_le_of_ne (Real.cos_le_one δ) h_ne
    have hcos_add : Real.cos (θ₀ + δ) = Real.cos θ₀ * Real.cos δ := by
      rw [Real.cos_add, hsin_zero, zero_mul, sub_zero]
    have habs : |Real.cos (θ₀ + δ)| < 1 := by
      rw [hcos_add, abs_mul, abs_of_pos hcos_δ_pos,
        show |Real.cos θ₀| = 1 by rw [← Real.sqrt_sq_eq_abs, hcos_sq, Real.sqrt_one], one_mul]
      exact hcos_δ_lt_one
    refine ⟨θ₀ + δ, ?_, abs_lt.mp habs⟩
    rw [mem_ball_iff_norm, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

private lemma abs_iteratedDeriv_comp_cos_le :
    ∀ (n : ℕ) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ (Set.Icc (-1 : ℝ) 1)) {M : ℝ},
      0 ≤ M → (∀ k ≤ n, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |iteratedDerivWithin k φ (Set.Icc (-1 : ℝ) 1) x| ≤ M) →
      ContDiff ℝ n (fun θ ↦ φ (Real.cos θ)) ∧
        ∀ θ : ℝ, |iteratedDeriv n (fun θ ↦ φ (Real.cos θ)) θ| ≤ (2 : ℝ) ^ (n * n) * M
  | 0, φ, hφ, M, _, hM => by
    have hcd : ContDiff ℝ 0 (fun θ ↦ φ (Real.cos θ)) :=
      contDiffOn_univ.mp (hφ.comp (Real.contDiff_cos.of_le le_top).contDiffOn
        fun θ _ ↦ Real.cos_mem_Icc θ)
    refine ⟨hcd, fun θ ↦ ?_⟩
    rw [iteratedDeriv_zero, Nat.zero_mul, pow_zero, one_mul]
    simpa only [iteratedDerivWithin_zero] using hM 0 le_rfl (Real.cos θ) (Real.cos_mem_Icc θ)
  | n + 1, φ, hφ, M, hM_nn, hM => by
    have hcd : ContDiff ℝ (n + 1 : ℕ) (fun θ ↦ φ (Real.cos θ)) :=
      contDiffOn_univ.mp (hφ.comp (Real.contDiff_cos.of_le le_top).contDiffOn
        fun θ _ ↦ Real.cos_mem_Icc θ)
    refine ⟨hcd, fun θ ↦ ?_⟩
    have hI : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    let ψ : ℝ → ℝ := derivWithin φ (Set.Icc (-1 : ℝ) 1)
    have hψ_cd : ContDiffOn ℝ n ψ (Set.Icc (-1 : ℝ) 1) :=
      hφ.derivWithin hI (by norm_cast)
    have hψ_bd : ∀ k ≤ n, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |iteratedDerivWithin k ψ (Set.Icc (-1 : ℝ) 1) x| ≤ M := by
      intro k hk x hx
      simpa only [ψ, iteratedDerivWithin_succ'] using hM (k + 1) (Nat.succ_le_succ hk) x hx
    have hψ_cos_cd : ContDiff ℝ n (fun t ↦ ψ (Real.cos t)) :=
      (abs_iteratedDeriv_comp_cos_le n hψ_cd hM_nn hψ_bd).1
    have hderiv_on_dense : ∀ t ∈ {t : ℝ | Real.cos t ∈ Set.Ioo (-1 : ℝ) 1},
        deriv (fun s ↦ φ (Real.cos s)) t = ψ (Real.cos t) * (-Real.sin t) := by
      intro t ht
      have hnhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (Real.cos t) := Icc_mem_nhds ht.1 ht.2
      have hdiff_φ : DifferentiableWithinAt ℝ φ (Set.Icc (-1 : ℝ) 1) (Real.cos t) :=
        (hφ.differentiableOn (by simp)) (Real.cos t) (Real.cos_mem_Icc t)
      have hhas_φ : HasDerivAt φ (ψ (Real.cos t)) (Real.cos t) :=
        hdiff_φ.hasDerivWithinAt.hasDerivAt hnhds
      exact (hhas_φ.comp t (Real.hasDerivAt_cos t)).deriv
    have hcont_lhs : Continuous (deriv (fun s ↦ φ (Real.cos s))) := by
      have h1 : ContDiff ℝ 1 (fun s ↦ φ (Real.cos s)) :=
        hcd.of_le (by exact_mod_cast Nat.le_add_left 1 n)
      exact h1.continuous_deriv le_rfl
    have hcont_rhs : Continuous (fun t ↦ ψ (Real.cos t) * (-Real.sin t)) :=
      hψ_cos_cd.continuous.mul Real.continuous_sin.neg
    have hderiv_eq : deriv (fun s ↦ φ (Real.cos s)) = fun t ↦ ψ (Real.cos t) * (-Real.sin t) :=
      hcont_lhs.ext_on dense_cos_mem_Ioo hcont_rhs hderiv_on_dense
    rw [iteratedDeriv_succ', hderiv_eq,
      show (fun t ↦ ψ (Real.cos t) * -Real.sin t) =
        (fun t ↦ ψ (Real.cos t)) * (fun t ↦ -Real.sin t) from rfl,
      iteratedDeriv_mul hψ_cos_cd.contDiffAt Real.contDiff_sin.neg.contDiffAt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun i ↦ (n.choose i : ℝ) * ((2 : ℝ) ^ (n * n) * M))
      fun i hi ↦ ?_).trans ?_
    · have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hψ_i := (abs_iteratedDeriv_comp_cos_le i (hψ_cd.of_le (by exact_mod_cast hin)) hM_nn
        fun k hk x hx ↦ hψ_bd k (hk.trans hin) x hx).2 θ
      have hpow_le : (2 : ℝ) ^ (i * i) ≤ (2 : ℝ) ^ (n * n) :=
        pow_le_pow_right₀ one_le_two (Nat.mul_le_mul hin hin)
      have hsin : |iteratedDeriv (n - i) (fun t ↦ -Real.sin t) θ| ≤ 1 := by
        rw [iteratedDeriv_fun_neg, abs_neg]
        exact Real.abs_iteratedDeriv_sin_le_one (n - i) θ
      rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (hψ_i.trans
        (mul_le_mul_of_nonneg_right hpow_le hM_nn)) hsin (abs_nonneg _) (by positivity))
        (Nat.cast_nonneg (n.choose i))).trans_eq ?_
      ring
    · rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      have hpow_sum : (2 : ℝ) ^ n * (2 : ℝ) ^ (n * n) ≤ (2 : ℝ) ^ ((n + 1) * (n + 1)) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ one_le_two (by nlinarith)
      calc (2 : ℝ) ^ n * ((2 : ℝ) ^ (n * n) * M)
          = ((2 : ℝ) ^ n * (2 : ℝ) ^ (n * n)) * M := by ring
        _ ≤ (2 : ℝ) ^ ((n + 1) * (n + 1)) * M := mul_le_mul_of_nonneg_right hpow_sum hM_nn

private lemma iterDiff_liftPeriodic_eq_diff_iteratedDeriv {T : ℝ} (r : ℕ) (step : ℝ) :
    ∀ {g : ℝ → ℝ} (hper : Function.Periodic g T) (hg : ContDiff ℝ r g) (y : ℝ),
      ∃ ξ : ℝ, AddCircle.iterDiff (r + 1) step
        (AddCircle.liftPeriodic (T := T) (fun s ↦ (g s : ℂ))
          (hper.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg.continuous))
        (y : AddCircle T) =
        (((-step) ^ r * (iteratedDeriv r g ξ - iteratedDeriv r g (ξ + step)) : ℝ) : ℂ) := by
  induction r with
  | zero =>
    intro g hper hg y; refine ⟨y, ?_⟩
    rw [AddCircle.iterDiff_succ, AddCircle.iterDiff_zero, AddCircle.iterDiff_zero,
      ← AddCircle.coe_add, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]
    simp
  | succ k ih =>
    intro g hper hg y
    set f := AddCircle.liftPeriodic (T := T) (fun s ↦ (g s : ℂ))
      (hper.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg.continuous)
    have hg_diff : Differentiable ℝ g := hg.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
    have hg' : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
    set f' := AddCircle.liftPeriodic (T := T) (fun s ↦ ((deriv g s : ℝ) : ℂ))
      (hper.deriv.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hg'.continuous)
    set φ : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range (k + 2),
      (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) * g (u + (i : ℝ) * step)
    have hf_eq (u : ℝ) : AddCircle.iterDiff (k + 1) step f (u : AddCircle T) = (φ u : ℂ) := by
      dsimp only [φ]; rw [AddCircle.iterDiff_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← AddCircle.coe_add]; dsimp only [f]; rw [AddCircle.liftPeriodic_coe]; push_cast; ring
    have hφ_diff : Differentiable ℝ φ := Differentiable.fun_sum fun _ _ ↦
      (hg_diff.comp (differentiable_id.add (differentiable_const _))).const_mul _
    have hφ_deriv (u : ℝ) :
        ((deriv φ u : ℝ) : ℂ) = AddCircle.iterDiff (k + 1) step f' (u : AddCircle T) := by
      have hd_sum : deriv φ u = ∑ i ∈ Finset.range (k + 2),
          (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) * deriv g (u + (i : ℝ) * step) := by
        have hhd : HasDerivAt φ (∑ i ∈ Finset.range (k + 2),
            (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) * deriv g (u + (i : ℝ) * step)) u :=
          HasDerivAt.fun_sum fun i _ ↦ (by
            simpa only [mul_one, Function.comp_def, id_eq] using
              (hg_diff (u + (i : ℝ) * step)).hasDerivAt.comp u
                ((hasDerivAt_id u).add_const _) :
            HasDerivAt (fun x : ℝ ↦ g (x + (i : ℝ) * step)) _ u).const_mul _
        exact hhd.deriv
      rw [hd_sum, Complex.ofReal_sum, AddCircle.iterDiff_def]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← AddCircle.coe_add]; dsimp only [f']; rw [AddCircle.liftPeriodic_coe]; push_cast; ring
    rcases eq_or_ne step 0 with rfl | hh_ne
    · exact ⟨y, by rw [AddCircle.iterDiff_zero_step (by omega), neg_zero,
        zero_pow (Nat.succ_ne_zero k), zero_mul, Complex.ofReal_zero]⟩
    · have hmvt : ∃ c : ℝ, φ y - φ (y + step) = (-step) * deriv φ c := by
        rcases lt_or_gt_of_ne hh_ne with hh_neg | hh_pos
        · obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope φ (by linarith : y + step < y)
            hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
          exact ⟨c, by rw [hcd]; field_simp [hh_ne]; ring⟩
        · obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope φ (by linarith : y < y + step)
            hφ_diff.continuous.continuousOn hφ_diff.differentiableOn
          exact ⟨c, by rw [hcd]; field_simp [hh_ne]; ring⟩
      obtain ⟨c, hc⟩ := hmvt; obtain ⟨ξ, hξ⟩ := ih hper.deriv hg' c
      refine ⟨ξ, ?_⟩
      rw [AddCircle.iterDiff_succ, ← AddCircle.coe_add, hf_eq y, hf_eq (y + step),
        ← Complex.ofReal_sub, hc, Complex.ofReal_mul, hφ_deriv c, hξ, ← Complex.ofReal_mul,
        ← iteratedDeriv_succ' (n := k), pow_succ']
      congr 1; ring

private lemma smoothModulus_liftPeriodic_le_of_iteratedDeriv_le {r : ℕ} (hr : 1 ≤ r) {φ : ℝ → ℝ}
    (hper : Function.Periodic φ (2 * Real.pi)) (hφ : ContDiff ℝ r φ) {M : ℝ}
    (hM_nn : 0 ≤ M) (hM : ∀ θ : ℝ, |iteratedDeriv r φ θ| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    AddCircle.smoothModulus r
      (AddCircle.liftPeriodic (T := 2 * Real.pi) (fun s ↦ (φ s : ℂ))
        (hper.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hφ.continuous)) t ≤
      t ^ r * M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  refine AddCircle.smoothModulus_le (k + 1) _ t fun step x hstep ↦ ?_
  rw [max_eq_right ht] at hstep
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨ξ, hξ⟩ := iterDiff_liftPeriodic_eq_diff_iteratedDeriv k step hper
    (hφ.of_le (by exact_mod_cast Nat.le_succ k)) y
  change ‖AddCircle.iterDiff (k + 1) step _ (y : AddCircle (2 * Real.pi))‖ ≤ _
  rw [hξ, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg]
  have hk_diff : Differentiable ℝ (iteratedDeriv k φ) :=
    hφ.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
  have hdiff_le : |iteratedDeriv k φ ξ - iteratedDeriv k φ (ξ + step)| ≤ |step| * M := by
    rcases lt_trichotomy step 0 with hneg | rfl | hpos
    · obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope (iteratedDeriv k φ)
        (by linarith : ξ + step < ξ) hk_diff.continuous.continuousOn hk_diff.differentiableOn
      have hce : iteratedDeriv k φ ξ - iteratedDeriv k φ (ξ + step) =
          (-step) * iteratedDeriv (k + 1) φ c := by
        rw [iteratedDeriv_succ, hcd]; field_simp [hneg.ne]; ring
      rw [hce, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (hM c) (abs_nonneg step)
    · simp only [add_zero, sub_self, abs_zero, zero_mul, le_rfl]
    · obtain ⟨c, -, hcd⟩ := exists_deriv_eq_slope (iteratedDeriv k φ)
        (by linarith : ξ < ξ + step) hk_diff.continuous.continuousOn hk_diff.differentiableOn
      have hce : iteratedDeriv k φ ξ - iteratedDeriv k φ (ξ + step) =
          (-step) * iteratedDeriv (k + 1) φ c := by
        rw [iteratedDeriv_succ, hcd]; field_simp [hpos.ne']; ring
      rw [hce, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (hM c) (abs_nonneg step)
  have hstep_le : |step| * M ≤ t * M := mul_le_mul_of_nonneg_right hstep hM_nn
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg step) hstep k) (hdiff_le.trans hstep_le)
    (abs_nonneg _) (pow_nonneg ht k)).trans_eq ?_
  rw [pow_succ]; ring

/-! ### 4. Chebyshev-Jackson Linear Operator `unitJacksonOp` -/

private def cosLift : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨Real.cos_periodic.lift, continuous_coinduced_dom.mpr Real.continuous_cos⟩

private lemma cosLift_coe (θ : ℝ) : cosLift (θ : AddCircle (2 * Real.pi)) = Real.cos θ := rfl

private lemma cosLift_mem_Icc (u : AddCircle (2 * Real.pi)) :
    cosLift u ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  exact Real.cos_mem_Icc θ

private lemma cosLift_neg (u : AddCircle (2 * Real.pi)) : cosLift (-u) = cosLift u := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  change cosLift (-(θ : AddCircle (2 * Real.pi))) = cosLift (θ : AddCircle (2 * Real.pi))
  rw [← AddCircle.coe_neg, cosLift_coe, cosLift_coe, Real.cos_neg]

private def chebLift : C(Set.Icc (-1 : ℝ) 1, ℝ) →ₗ[ℝ] C(AddCircle (2 * Real.pi), ℂ) where
  toFun h := ⟨fun u ↦ (h ⟨cosLift u, cosLift_mem_Icc u⟩ : ℂ),
    Complex.continuous_ofReal.comp
      (h.continuous.comp (Continuous.subtype_mk cosLift.continuous _))⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma chebLift_apply (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (u : AddCircle (2 * Real.pi)) :
    chebLift h u = (h ⟨cosLift u, cosLift_mem_Icc u⟩ : ℂ) := rfl

private lemma chebLift_even (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (u : AddCircle (2 * Real.pi)) :
    chebLift h (-u) = chebLift h u := by
  simp only [chebLift_apply, cosLift_neg]

private lemma chebLift_im (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) (u : AddCircle (2 * Real.pi)) :
    (chebLift h u).im = 0 := Complex.ofReal_im _

private lemma norm_chebLift_le (h : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ‖chebLift h‖ ≤ ‖h‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg h)]
  intro u
  rw [chebLift_apply, Complex.norm_real]
  exact h.norm_coe_le_norm _

private def genJacksonLinear (m r p : ℕ) :
    C(AddCircle (2 * Real.pi), ℂ) →ₗ[ℝ] C(AddCircle (2 * Real.pi), ℂ) where
  toFun f := AddCircle.genJacksonOp (T := 2 * Real.pi) m r p f
  map_add' f₁ f₂ := by
    ext x
    simp only [add_apply, AddCircle.genJacksonOp_apply]
    rw [← integral_add
      ((by fun_prop : Continuous fun u ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((by fun_prop : Continuous fun u ↦ _).integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c f := by
    ext x
    simp only [RingHom.id_apply, smul_apply, Complex.real_smul,
      AddCircle.genJacksonOp_apply]
    rw [← Complex.real_smul, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [Complex.real_smul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

private def chebExtract (N : ℕ) : C(AddCircle (2 * Real.pi), ℂ) →ₗ[ℝ] Polynomial ℝ where
  toFun Q := ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    Polynomial.C (AddCircle.fourierCoeff (T := 2 * Real.pi) (⇑Q) k).re * Polynomial.Chebyshev.T ℝ k
  map_add' Q₁ Q₂ := by
    simp only [FunLike.coe_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hadd := congr_fun (AddCircle.fourierCoeff_add (T := 2 * Real.pi)
      (Q₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (Q₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))) k
    change Polynomial.C (AddCircle.fourierCoeff (⇑Q₁ + ⇑Q₂) k).re * _ = _
    rw [hadd, Pi.add_apply, Complex.add_re, map_add, add_mul]
  map_smul' c Q := by
    simp only [RingHom.id_apply, FunLike.coe_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsm : ((c • ⇑Q) : AddCircle (2 * Real.pi) → ℂ) = (c : ℂ) • ⇑Q := by
      ext u; simp [Complex.real_smul]
    change Polynomial.C (AddCircle.fourierCoeff (T := 2 * Real.pi) (c • ⇑Q) k).re * _ = _
    rw [hsm, AddCircle.fourierCoeff_const_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, map_mul, mul_assoc, ← Polynomial.smul_eq_C_mul]

private lemma natDegree_chebExtract_le (N : ℕ) (Q : C(AddCircle (2 * Real.pi), ℂ)) :
    (chebExtract N Q).natDegree ≤ N := by
  change (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    Polynomial.C (AddCircle.fourierCoeff (T := 2 * Real.pi) (⇑Q) k).re *
      Polynomial.Chebyshev.T ℝ k).natDegree ≤ N
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.Chebyshev.natDegree_T]
  rw [Finset.mem_Icc] at hk
  omega

private lemma eval_chebExtract_cos {N : ℕ} {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) (heven : ∀ u, Q (-u) = Q u) (θ : ℝ) :
    (chebExtract N Q).eval (Real.cos θ) = (Q (θ : AddCircle (2 * Real.pi))).re := by
  set b := AddCircle.trigPolyBasis (T := 2 * Real.pi) N
  set c := b.repr ⟨Q, hQ⟩
  have hsum : Q = ∑ k : Finset.Icc (-(N : ℤ)) N, c k • AddCircle.fourier (T :=
      2 * Real.pi) k.val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, AddCircle.coe_trigPolyBasis, b, c]
      using congrArg Subtype.val (b.sum_repr ⟨Q, hQ⟩).symm
  have hrhs : (Q (θ : AddCircle (2 * Real.pi))).re = ∑ k : Finset.Icc (-(N : ℤ)) N,
      (AddCircle.fourierCoeff (T := 2 * Real.pi) Q k.val).re *
        (Polynomial.Chebyshev.T ℝ k.val).eval (Real.cos θ) := by
    conv_lhs => rw [show Q (θ : AddCircle (2 * Real.pi)) = ((1 / 2 : ℝ) : ℂ) *
      (Q (θ : AddCircle (2 * Real.pi)) + Q (-(θ : AddCircle (2 * Real.pi)))) by
      rw [heven]; push_cast; ring, ← AddCircle.coe_neg, hsum]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum,
      Polynomial.Chebyshev.T_real_cos]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hck : AddCircle.fourierCoeff (T := 2 * Real.pi) (⇑Q) k.val = c k :=
      (AddCircle.trigPolyBasis_repr_apply (T := 2 * Real.pi) N ⟨Q, hQ⟩ k).symm
    rw [hck, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
    set z : ℂ := ((k.val : ℝ) * θ : ℂ)
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (θ : ℂ) / (2 * Real.pi : ℝ) =
          z * Complex.I by
        dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * ((-θ : ℝ) : ℂ) / (2 * Real.pi : ℝ) =
          -(z * Complex.I) by
        dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show c k * Complex.exp (z * Complex.I) + c k * Complex.exp (-(z * Complex.I)) =
          c k * (2 * Complex.cos z) by rw [Complex.cos]; field_simp,
      show Complex.cos z = (Real.cos ((k.val : ℝ) * θ) : ℂ) by
        rw [Complex.ofReal_cos]; congr 1; dsimp only [z]; push_cast; rfl,
      show (((1 / 2 : ℝ) : ℂ) * (c k * (2 * (Real.cos ((k.val : ℝ) * θ) : ℂ)))) =
          c k * (Real.cos ((k.val : ℝ) * θ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  change (∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    Polynomial.C (AddCircle.fourierCoeff (T := 2 * Real.pi) (⇑Q) k).re *
      Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) = _
  rw [Polynomial.eval_finsetSum, ← Finset.sum_attach, hrhs]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]

/-- The `ℝ`-linear Chebyshev-Jackson remainder polynomial operator on `C(Set.Icc (-1 : ℝ) 1, ℝ)`,
using generalized Jackson order `r`, Fejér power `p = r + 1`, and frequency `k = m / (r + 1) + 1`
when `r + 1 ≤ m` (and `0` when `m < r + 1`). -/
def unitChebJacksonOp (r m : ℕ) : C(Set.Icc (-1 : ℝ) 1, ℝ) →ₗ[ℝ] Polynomial ℝ :=
  if m < r + 1 then 0
  else (chebExtract ((r + 1) * (m / (r + 1)))).comp
    ((genJacksonLinear (m / (r + 1) + 1) r (r + 1)).comp
      (chebLift.comp (LinearMap.id - evalOnUnitIcc.comp (unitLagrangeOp r))))

/-- Degree bound `(unitChebJacksonOp r m g).natDegree ≤ m`. -/
theorem natDegree_unitChebJacksonOp_le (r m : ℕ) (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (unitChebJacksonOp r m g).natDegree ≤ m := by
  dsimp only [unitChebJacksonOp]
  split_ifs with hm
  · simp
  · refine (natDegree_chebExtract_le _ _).trans ?_
    exact Nat.mul_div_le m (r + 1)

/-- The intrinsic univariate `ℝ`-linear Jackson polynomial operator
`unitJacksonOp r m := unitLagrangeOp r + unitChebJacksonOp r m` on `C(Set.Icc (-1 : ℝ) 1, ℝ)`. -/
def unitJacksonOp (r m : ℕ) : C(Set.Icc (-1 : ℝ) 1, ℝ) →ₗ[ℝ] Polynomial ℝ :=
  unitLagrangeOp r + unitChebJacksonOp r m

/-- Definitional formula for `Polynomial.unitJacksonOp`. -/
theorem unitJacksonOp_def (r m : ℕ) :
    unitJacksonOp r m = unitLagrangeOp r + unitChebJacksonOp r m := by rfl

/-- Degree bound `(unitJacksonOp r m g).natDegree ≤ m` whenever `r - 1 ≤ m`. -/
theorem natDegree_unitJacksonOp_le {r m : ℕ} (hm : r - 1 ≤ m)
    (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (unitJacksonOp r m g).natDegree ≤ m := by
  rw [unitJacksonOp_def, LinearMap.add_apply]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((natDegree_unitLagrangeOp_le g).trans hm) (natDegree_unitChebJacksonOp_le r m g))

/-- Uniform operator-norm bound `1 ≤ Λ` (independent of `m` and `g`) for `unitJacksonOp r m` on
`[-1, 1]`. -/
theorem exists_unitJacksonOp_op_bound (r : ℕ) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (m : ℕ) (g : C(Set.Icc (-1 : ℝ) 1, ℝ)) (t : ℝ),
      t ∈ Set.Icc (-1 : ℝ) 1 → |(unitJacksonOp r m g).eval t| ≤ Λ * ‖g‖ := by
  obtain ⟨Λ₀, hΛ₀_pos, hΛ₀⟩ := exists_unitLagrangeOp_bound r
  let Λ : ℝ := Λ₀ + (2 : ℝ) ^ r * (1 + Λ₀) + 1
  have hΛ_ge : 1 ≤ Λ := by
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ r * (1 + Λ₀) := by positivity
    dsimp only [Λ]; linarith
  refine ⟨Λ, hΛ_ge, fun m g t ht ↦ ?_⟩
  rw [unitJacksonOp_def, LinearMap.add_apply, Polynomial.eval_add]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(unitLagrangeOp r g).eval t| ≤ Λ₀ * ‖g‖ := hΛ₀ g t ht
  have h2 : |(unitChebJacksonOp r m g).eval t| ≤ (2 : ℝ) ^ r * (1 + Λ₀) * ‖g‖ := by
    dsimp only [unitChebJacksonOp]
    split_ifs with hm
    · simp only [LinearMap.zero_apply, Polynomial.eval_zero, abs_zero]
      positivity
    · set hC : C(Set.Icc (-1 : ℝ) 1, ℝ) := g - evalOnUnitIcc (unitLagrangeOp r g)
      have hhC_norm : ‖hC‖ ≤ (1 + Λ₀) * ‖g‖ := by
        rw [ContinuousMap.norm_le _ (by positivity)]
        intro s
        change |g s - (unitLagrangeOp r g).eval s.val| ≤ (1 + Λ₀) * ‖g‖
        refine (abs_sub _ _).trans ?_
        have hs1 : |g s| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm s
        have hs2 : |(unitLagrangeOp r g).eval s.val| ≤ Λ₀ * ‖g‖ := hΛ₀ g s.val s.property
        linarith
      set k := m / (r + 1) + 1
      have hk_ge : 1 ≤ k := Nat.le_add_left 1 _
      set Q := AddCircle.genJacksonOp (T := 2 * Real.pi) k r (r + 1) (chebLift hC)
      have hQ_mem : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) ((r + 1) * (m / (r + 1))) := by
        simpa [k] using AddCircle.genJacksonOp_mem_trigPolySubspace hk_ge r (r + 1) (chebLift hC)
      have hQ_even : ∀ u, Q (-u) = Q u :=
        fun u ↦ AddCircle.genJacksonOp_even k r (r + 1) (chebLift_even hC) u
      let θ : ℝ := Real.arccos t
      have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
      change |(chebExtract ((r + 1) * (m / (r + 1))) Q).eval t| ≤ _
      rw [← hcos, eval_chebExtract_cos hQ_mem hQ_even θ]
      refine (Complex.abs_re_le_norm _).trans ((Q.norm_coe_le_norm _).trans ?_)
      refine (AddCircle.norm_genJacksonOp_le hk_ge r (r + 1) (chebLift hC)).trans ?_
      exact mul_le_mul_of_nonneg_left ((norm_chebLift_le hC).trans hhC_norm) (by positivity)
        |>.trans_eq (by ring)
  calc |(unitLagrangeOp r g).eval t| + |(unitChebJacksonOp r m g).eval t|
      ≤ Λ₀ * ‖g‖ + (2 : ℝ) ^ r * (1 + Λ₀) * ‖g‖ := add_le_add h1 h2
    _ ≤ Λ * ‖g‖ := by
        have hgn : 0 ≤ ‖g‖ := norm_nonneg g
        dsimp only [Λ]; nlinarith

/-- Intrinsic univariate Jackson error bound on `[-1, 1]`: for `1 ≤ r`, there exists `K > 0`
(depending only on `r`) such that for every `1 ≤ m`, every `C^r([-1, 1])` function `g` with
`‖g^(r)‖_{∞, [-1, 1]} ≤ B` satisfies `|g t - (unitJacksonOp r m g_C).eval t| ≤ K * m ^ (-r) * B`
for all `t ∈ [-1, 1]`. -/
theorem exists_unitJacksonOp_error_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (g : ℝ → ℝ)
      (hg : ContDiffOn ℝ r g (Set.Icc (-1 : ℝ) 1)) (B : ℝ),
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDerivWithin r g (Set.Icc (-1 : ℝ) 1) t| ≤ B) →
      ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |g t - (unitJacksonOp r m
          ⟨fun s ↦ g s.val, hg.continuousOn.comp_continuous continuous_subtypeVal
            fun s ↦ s.property⟩).eval t| ≤ K * (m : ℝ) ^ (-(r : ℝ)) * B := by
  let p : ℕ := r + 1
  let K₁ : ℝ := (2 * (r : ℝ)) ^ r
  let K₂ : ℝ := (2 : ℝ) ^ r * (1 + 2 * (Real.pi ^ 2 / 4) ^ p) *
    (2 * Real.pi * (p : ℝ)) ^ r * (2 : ℝ) ^ (r * r) * (2 : ℝ) ^ r
  let K : ℝ := max K₁ K₂ + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun m hm g hg B hB t ht ↦ ?_⟩
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by norm_num))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let gC : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun s ↦ g s.val, hg.continuousOn.comp_continuous continuous_subtypeVal fun s ↦ s.property⟩
  let h : ℝ → ℝ := fun s ↦ g s - (unitLagrangeOp r gC).eval s
  have hp_cd : ContDiffOn ℝ r (fun s : ℝ ↦ (unitLagrangeOp r gC).eval s)
      (Set.Icc (-1 : ℝ) 1) := (contDiff_poly_eval _ r).contDiffOn
  have hh_cd : ContDiffOn ℝ r h (Set.Icc (-1 : ℝ) 1) := hg.sub hp_cd
  have hh_deriv_bd : ∀ k ≤ r, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin k h (Set.Icc (-1 : ℝ) 1) x| ≤ (2 : ℝ) ^ r * B := by
    intro k hk x hx
    have h1 := abs_iteratedDerivWithin_sub_unitLagrangeOp_le hr hg hB (r - k) (by omega) x hx
    rw [show r - (r - k) = k by omega] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.sub_le r k)) hB_nn)
  rw [unitJacksonOp_def, LinearMap.add_apply, Polynomial.eval_add,
    show g t - ((unitLagrangeOp r gC).eval t + (unitChebJacksonOp r m gC).eval t) =
      h t - (unitChebJacksonOp r m gC).eval t by dsimp only [h]; ring]
  by_cases hm_lt : m < r + 1
  · rw [show unitChebJacksonOp r m gC = 0 by dsimp only [unitChebJacksonOp]; simp [hm_lt],
      Polynomial.eval_zero, sub_zero]
    have h0 : |h t| ≤ (2 : ℝ) ^ r * B := by
      simpa only [iteratedDerivWithin_zero] using hh_deriv_bd 0 (Nat.zero_le r) t ht
    have hm_le_r : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hm_lt
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have h1 : (2 : ℝ) ^ r ≤ K₁ * (m : ℝ) ^ (-(r : ℝ)) := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hm_pos r)]
      dsimp only [K₁]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hm_le_r r) (by positivity)
    calc |h t| ≤ (2 : ℝ) ^ r * B := h0
      _ ≤ (K₁ * (m : ℝ) ^ (-(r : ℝ))) * B := mul_le_mul_of_nonneg_right h1 hB_nn
      _ ≤ K * (m : ℝ) ^ (-(r : ℝ)) * B := by
          gcongr; exact (le_max_left K₁ K₂).trans (by dsimp only [K]; linarith)
  · have hm_ge : p ≤ m := Nat.le_of_not_lt hm_lt
    have hp_pos : 0 < p := Nat.succ_pos r
    have hp_ge : r + 2 ≤ 2 * p := by dsimp only [p]; omega
    let hC : C(Set.Icc (-1 : ℝ) 1, ℝ) := gC - evalOnUnitIcc (unitLagrangeOp r gC)
    have hhC_eq (s : Set.Icc (-1 : ℝ) 1) : hC s = h s.val := rfl
    have hH_cos := abs_iteratedDeriv_comp_cos_le r hh_cd (by positivity) hh_deriv_bd
    let H : ℝ → ℝ := fun θ ↦ h (Real.cos θ)
    have hH_per : Function.Periodic H (2 * Real.pi) := fun θ ↦ by
      dsimp only [H]; rw [Real.cos_add_two_pi]
    let HL := AddCircle.liftPeriodic (T := 2 * Real.pi) (fun s ↦ (H s : ℂ))
      (hH_per.comp fun z : ℝ ↦ (z : ℂ)) (Complex.continuous_ofReal.comp hH_cos.1.continuous)
    have hHL_eq : chebLift hC = HL := by
      ext u
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
      change ((h (cosLift (θ : AddCircle (2 * Real.pi))) : ℝ) : ℂ) =
        HL (θ : AddCircle (2 * Real.pi))
      rw [cosLift_coe]
      dsimp only [HL]
      rw [AddCircle.liftPeriodic_coe]
    let k : ℕ := m / p + 1
    have hk_ge : 1 ≤ k := Nat.le_add_left 1 _
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_ge
    let Q := AddCircle.genJacksonOp (T := 2 * Real.pi) k r p (chebLift hC)
    have hQ_mem : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) (p * (m / p)) := by
      simpa [k, p] using AddCircle.genJacksonOp_mem_trigPolySubspace hk_ge r p (chebLift hC)
    have hQ_even : ∀ u, Q (-u) = Q u :=
      fun u ↦ AddCircle.genJacksonOp_even k r p (chebLift_even hC) u
    have hmod_le : AddCircle.smoothModulus r (chebLift hC) (2 * Real.pi / (k : ℝ)) ≤
        (2 * Real.pi / (k : ℝ)) ^ r * ((2 : ℝ) ^ (r * r) * ((2 : ℝ) ^ r * B)) := by
      rw [hHL_eq]
      exact smoothModulus_liftPeriodic_le_of_iteratedDeriv_le hr hH_per hH_cos.1 (by positivity)
        hH_cos.2 (by positivity)
    have hscale : 2 * Real.pi / (k : ℝ) ≤ (2 * Real.pi * (p : ℝ)) / (m : ℝ) := by
      rw [div_le_div_iff₀ hk_pos hm_pos]
      have h_mul_le : (m : ℝ) ≤ (p : ℝ) * (k : ℝ) := by
        exact_mod_cast (Nat.lt_mul_div_succ m hp_pos).le
      nlinarith [Real.pi_pos]
    let θ : ℝ := Real.arccos t
    have hcos : Real.cos θ = t := Real.cos_arccos ht.1 ht.2
    have hcheb_eq : (unitChebJacksonOp r m gC).eval t = (Q (θ : AddCircle (2 * Real.pi))).re := by
      dsimp only [unitChebJacksonOp]
      rw [ite_eq_right hm_lt]
      change (chebExtract (p * (m / p)) Q).eval t = _
      rw [← hcos, eval_chebExtract_cos hQ_mem hQ_even θ]
    have hval_eq : (⟨cosLift (θ : AddCircle (2 * Real.pi)),
        cosLift_mem_Icc (θ : AddCircle (2 * Real.pi))⟩ : Set.Icc (-1 : ℝ) 1) = ⟨t, ht⟩ :=
      Subtype.ext ((cosLift_coe θ).trans hcos)
    rw [hcheb_eq, show h t = (chebLift hC (θ : AddCircle (2 * Real.pi))).re by
      rw [chebLift_apply, hval_eq, hhC_eq, Complex.ofReal_re], ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hnorm := ((chebLift hC - Q).norm_coe_le_norm (θ : AddCircle (2 * Real.pi))).trans
      (AddCircle.norm_sub_genJacksonOp_le hk_ge hp_ge (chebLift hC))
    refine hnorm.trans ?_
    have hpow_step : (2 * Real.pi / (k : ℝ)) ^ r ≤
        (2 * Real.pi * (p : ℝ)) ^ r * (m : ℝ) ^ (-(r : ℝ)) := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hscale r
    calc (2 : ℝ) ^ r * (1 + 2 * (Real.pi ^ 2 / 4) ^ p) *
          AddCircle.smoothModulus r (chebLift hC) (2 * Real.pi / (k : ℝ))
        ≤ (2 : ℝ) ^ r * (1 + 2 * (Real.pi ^ 2 / 4) ^ p) *
            ((2 * Real.pi / (k : ℝ)) ^ r * ((2 : ℝ) ^ (r * r) * ((2 : ℝ) ^ r * B))) :=
          mul_le_mul_of_nonneg_left hmod_le (by positivity)
      _ ≤ (2 : ℝ) ^ r * (1 + 2 * (Real.pi ^ 2 / 4) ^ p) *
            (((2 * Real.pi * (p : ℝ)) ^ r * (m : ℝ) ^ (-(r : ℝ))) *
              ((2 : ℝ) ^ (r * r) * ((2 : ℝ) ^ r * B))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_step (by positivity)) (by positivity)
      _ = K₂ * (m : ℝ) ^ (-(r : ℝ)) * B := by dsimp only [K₂]; ring
      _ ≤ K * (m : ℝ) ^ (-(r : ℝ)) * B := by
          gcongr; exact (le_max_right K₁ K₂).trans (by dsimp only [K]; linarith)

/-- **Intrinsic Univariate Jackson Theorem on `[a, b]`**: for any `a < b` and `r ≥ 1`, there exists
`C > 0` (depending only on `a, b, r`) such that every `f` with `ContDiffOn ℝ r f (Set.Icc a b)` and
every `m ≥ max 1 (r - 1)` admits `p : Polynomial ℝ` of degree `≤ m` satisfying
`|f x - p.eval x| ≤ C * m ^ (-r) * B` on `[a, b]` whenever `|iteratedDerivWithin r f [a, b]| ≤ B`.
-/
theorem exists_poly_approx_Icc_of_contDiffOn {a b : ℝ} (hab : a < b) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), ContDiffOn ℝ r f (Set.Icc a b) → ∀ (B : ℝ),
      (∀ x ∈ Set.Icc a b, |iteratedDerivWithin r f (Set.Icc a b) x| ≤ B) →
      ∀ m : ℕ, 1 ≤ m → r - 1 ≤ m → ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧
        ∀ x ∈ Set.Icc a b, |f x - p.eval x| ≤ C * (m : ℝ) ^ (-(r : ℝ)) * B := by
  obtain ⟨K, hK_pos, hK⟩ := exists_unitJacksonOp_error_bound hr
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let α : ℝ := (b - a) / 2
  let β : ℝ := (a + b) / 2
  have hα_pos : 0 < α := half_pos hba_pos
  have hα_ne : α ≠ 0 := hα_pos.ne'
  refine ⟨K * α ^ r, by positivity, fun f hf B hB m hm1 hmr ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ f (β + α * t)
  have hmaps : Set.MapsTo (fun t : ℝ ↦ β + α * t) (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) := by
    intro t ht
    exact ⟨by dsimp only [α, β]; nlinarith [ht.1, ht.2, hba_pos],
      by dsimp only [α, β]; nlinarith [ht.1, ht.2, hba_pos]⟩
  have hg_cd : ContDiffOn ℝ r g (Set.Icc (-1 : ℝ) 1) :=
    hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hmaps
  have hderiv_g : ∀ k ≤ r, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      iteratedDerivWithin k g (Set.Icc (-1 : ℝ) 1) t =
        α ^ k * iteratedDerivWithin k f (Set.Icc a b) (β + α * t) := by
    intro k hk
    induction k with
    | zero => intro t _; simp [g]
    | succ k ih =>
      intro t ht
      have huniq_I : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
      have huniq_ab : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
      have heq : Set.EqOn (iteratedDerivWithin k g (Set.Icc (-1 : ℝ) 1))
          (fun s ↦ α ^ k * iteratedDerivWithin k f (Set.Icc a b) (β + α * s))
          (Set.Icc (-1 : ℝ) 1) := fun s hs ↦ ih (Nat.le_of_lt hk) s hs
      rw [iteratedDerivWithin_succ, derivWithin_congr heq (heq ht)]
      have hdiff_fk : DifferentiableWithinAt ℝ (iteratedDerivWithin k f (Set.Icc a b))
          (Set.Icc a b) (β + α * t) :=
        hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) huniq_ab _ (hmaps ht)
      have hline : HasDerivWithinAt (fun s : ℝ ↦ β + α * s) α (Set.Icc (-1 : ℝ) 1) t := by
        simpa using ((hasDerivWithinAt_id t (Set.Icc (-1 : ℝ) 1)).const_mul α).const_add β
      have hcomp :=
        (hdiff_fk.hasFDerivWithinAt.comp_hasDerivWithinAt t hline hmaps).const_mul (α ^ k)
      have hdw : HasDerivWithinAt
          (fun s : ℝ ↦ α ^ k * iteratedDerivWithin k f (Set.Icc a b) (β + α * s))
          (α ^ (k + 1) * iteratedDerivWithin (k + 1) f (Set.Icc a b) (β + α * t))
          (Set.Icc (-1 : ℝ) 1) t := by
        refine hcomp.congr_deriv ?_
        have hfderiv_eq : (fderivWithin ℝ (iteratedDerivWithin k f (Set.Icc a b))
            (Set.Icc a b) (β + α * t)) α =
            α * derivWithin (iteratedDerivWithin k f (Set.Icc a b)) (Set.Icc a b) (β + α * t) := by
          conv_lhs => arg 2; rw [show α = α • (1 : ℝ) from by simp]
          rw [ContinuousLinearMap.map_smul, smul_eq_mul]
          rfl
        rw [hfderiv_eq, ← iteratedDerivWithin_succ, pow_succ]; ring
      exact hdw.derivWithin (huniq_I t ht)
  have hg_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |iteratedDerivWithin r g (Set.Icc (-1 : ℝ) 1) t| ≤ α ^ r * B := by
    intro t ht
    rw [hderiv_g r le_rfl t ht, abs_mul, abs_of_pos (pow_pos hα_pos r)]
    exact mul_le_mul_of_nonneg_left (hB _ (hmaps ht)) (pow_nonneg hα_pos.le r)
  let gC : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun s ↦ g s.val, hg_cd.continuousOn.comp_continuous continuous_subtypeVal fun s ↦ s.property⟩
  let q : Polynomial ℝ := unitJacksonOp r m gC
  let L : Polynomial ℝ := Polynomial.C α⁻¹ * (Polynomial.X - Polynomial.C β)
  have hL_deg : L.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp
  refine ⟨q.comp L, (Polynomial.natDegree_comp_le).trans ?_, fun x hx ↦ ?_⟩
  · exact (Nat.mul_le_mul_right _ (natDegree_unitJacksonOp_le hmr gC)).trans
      ((Nat.mul_le_mul_left _ hL_deg).trans_eq (mul_one m))
  · let t : ℝ := (x - β) / α
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp only [t, α, β] at *
      rw [Set.mem_Icc, le_div_iff₀ hα_pos, div_le_iff₀ hα_pos]
      constructor <;> nlinarith [hx.1, hx.2, hba_pos]
    have hxt : β + α * t = x := by dsimp only [t]; field_simp [hα_ne]; ring
    have hLt : L.eval x = t := by
      dsimp only [L, t]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      ring
    rw [Polynomial.eval_comp, hLt, show f x = g t by dsimp only [g]; rw [hxt]]
    exact (hK m hm1 g hg_cd (α ^ r * B) hg_bd t ht_mem).trans_eq (by ring)

end Polynomial
