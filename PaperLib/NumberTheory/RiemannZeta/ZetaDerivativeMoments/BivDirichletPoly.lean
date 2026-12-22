/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Bivariate Dirichlet Polynomial Algebra and Steinhaus Bridge

This module builds the bivariate Dirichlet polynomial representation (`IsBivPoly`) bridging
time-domain Dirichlet polynomials `∑_{u,v} d(u,v) u^{-i t} v^{i t}` to Steinhaus polytorus
evaluations `∑_{u,v} d(u,v) χ_u(x) conj(χ_v(x))`, closed under constants, real cosine sums,
degree widening, scalar multiplication, addition, multiplication, natural powers, truncated
exponentials `truncExpReal`, and finite products.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.bivEval`, `PaperLib.ZetaDerivativeMoments.bivSteinhaus`,
  `PaperLib.ZetaDerivativeMoments.IsBivPoly`: bivariate Dirichlet polynomial representation.
* `PaperLib.ZetaDerivativeMoments.kirilaSteinhausSum`: Steinhaus polytorus counterpart of
  `RiemannZeta.DerivativeMoments.kirilaDirichletSum`.
* `PaperLib.ZetaDerivativeMoments.IsBivPoly.kirilaDirichletSum`: bivariate degree representation
  of each Kirila dyadic block sum.

## References

* S. Kirila (2020), "An upper bound for discrete moments of the derivative of the Riemann
  zeta-function", *Mathematika* 66(2), 475–497, Section 5.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Real
open scoped ComplexConjugate Topology

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 1: Bivariate Dirichlet Polynomial Algebra -/

/-- Time-domain evaluation of a bivariate Dirichlet polynomial of degrees `(U, V)`. -/
noncomputable def bivEval (U V : ℕ) (d : ℕ → ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
    d u v * (u : ℂ) ^ (-(t : ℂ) * I) * (v : ℂ) ^ ((t : ℂ) * I)

/-- Steinhaus polytorus evaluation of a bivariate Dirichlet polynomial of degrees `(U, V)`. -/
noncomputable def bivSteinhaus (U V : ℕ) (d : ℕ → ℕ → ℂ) (x : ℕ → Circle) : ℂ :=
  ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
    d u v * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
      star (SteinhausMultiplicative.steinhausChar v x : ℂ)

/-- Definitional unfolding of `bivEval`. -/
theorem bivEval_def (U V : ℕ) (d : ℕ → ℕ → ℂ) (t : ℝ) :
    bivEval U V d t =
      ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
        d u v * (u : ℂ) ^ (-(t : ℂ) * I) * (v : ℂ) ^ ((t : ℂ) * I) := by
  rfl

/-- Definitional unfolding of `bivSteinhaus`. -/
theorem bivSteinhaus_def (U V : ℕ) (d : ℕ → ℕ → ℂ) (x : ℕ → Circle) :
    bivSteinhaus U V d x =
      ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
        d u v * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ) := by
  rfl

/-- Evaluating a bivariate Dirichlet polynomial with `U = 0` yields `0`. -/
@[simp]
theorem bivEval_zero_left (V : ℕ) (d : ℕ → ℕ → ℂ) (t : ℝ) : bivEval 0 V d t = 0 := by
  simp [bivEval]

/-- Evaluating a bivariate Dirichlet polynomial with `V = 0` yields `0`. -/
@[simp]
theorem bivEval_zero_right (U : ℕ) (d : ℕ → ℕ → ℂ) (t : ℝ) : bivEval U 0 d t = 0 := by
  simp [bivEval]

/-- Steinhaus evaluation of a bivariate Dirichlet polynomial with `U = 0` yields `0`. -/
@[simp]
theorem bivSteinhaus_zero_left (V : ℕ) (d : ℕ → ℕ → ℂ) (x : ℕ → Circle) :
    bivSteinhaus 0 V d x = 0 := by
  simp [bivSteinhaus]

/-- Steinhaus evaluation of a bivariate Dirichlet polynomial with `V = 0` yields `0`. -/
@[simp]
theorem bivSteinhaus_zero_right (U : ℕ) (d : ℕ → ℕ → ℂ) (x : ℕ → Circle) :
    bivSteinhaus U 0 d x = 0 := by
  simp [bivSteinhaus]

/-- Predicate asserting that the real-valued time function `f : ℝ → ℝ` and Steinhaus random
variable `F : (ℕ → Circle) → ℝ` are simultaneously represented by a bivariate Dirichlet polynomial
of degrees `(U, V)` with `1 ≤ U` and `1 ≤ V`. -/
def IsBivPoly (U V : ℕ) (f : ℝ → ℝ) (F : (ℕ → Circle) → ℝ) : Prop :=
  1 ≤ U ∧ 1 ≤ V ∧
  ∃ d : ℕ → ℕ → ℂ,
    (∀ t : ℝ, (f t : ℂ) = bivEval U V d t) ∧
    (∀ x : ℕ → Circle, (F x : ℂ) = bivSteinhaus U V d x)

/-- Definitional characterization of `IsBivPoly`. -/
theorem isBivPoly_iff {U V : ℕ} {f : ℝ → ℝ} {F : (ℕ → Circle) → ℝ} :
    IsBivPoly U V f F ↔
      1 ≤ U ∧ 1 ≤ V ∧
      ∃ d : ℕ → ℕ → ℂ,
        (∀ t : ℝ, (f t : ℂ) = bivEval U V d t) ∧
        (∀ x : ℕ → Circle, (F x : ℂ) = bivSteinhaus U V d x) := by
  rfl

/-- Steinhaus polytorus counterpart of `RiemannZeta.DerivativeMoments.kirilaDirichletSum`. -/
noncomputable def kirilaSteinhausSum (Y : ℝ) (l j : ℕ) (T : ℝ) (x : ℕ → Circle) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha (l - 1) T⌋₊
      ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha l T⌋₊,
    (RiemannZeta.DerivativeMoments.kirilaWeight Y j T n / Real.sqrt n) *
      (SteinhausMultiplicative.steinhausChar n x : ℂ).re

/-- Definitional unfolding of `kirilaSteinhausSum`. -/
theorem kirilaSteinhausSum_def (Y : ℝ) (l j : ℕ) (T : ℝ) (x : ℕ → Circle) :
    kirilaSteinhausSum Y l j T x =
      ∑ n ∈ Finset.Ioc ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha (l - 1) T⌋₊
          ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha l T⌋₊,
        (RiemannZeta.DerivativeMoments.kirilaWeight Y j T n / Real.sqrt n) *
          (SteinhausMultiplicative.steinhausChar n x : ℂ).re := by
  rfl

private lemma cos_log_eq_half_cpow {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ((Real.cos (t * Real.log n) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) + (1 / 2 : ℂ) * (n : ℂ) ^ ((t : ℂ) * I) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (n : ℂ) ^ (-(t : ℂ) * I) = Complex.exp (-((t * Real.log n : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le]
    congr 1; push_cast; ring
  have h2 : (n : ℂ) ^ ((t : ℂ) * I) = Complex.exp (((t * Real.log n : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le]
    congr 1; push_cast; ring
  rw [h1, h2, Complex.ofReal_cos, Complex.cos]
  have hneg : -((t * Real.log n : ℝ) : ℂ) * I = -(((t * Real.log n : ℝ) : ℂ) * I) := by ring
  rw [hneg]; ring

private lemma re_eq_half_add_star (z : ℂ) :
    ((z.re : ℝ) : ℂ) = (1 / 2 : ℂ) * z + (1 / 2 : ℂ) * star z := by
  rw [Complex.star_def, ← mul_add, Complex.add_conj]; push_cast; ring

/-- Constants have bivariate degree `(1, 1)`. -/
theorem IsBivPoly.const (c : ℝ) :
    IsBivPoly 1 1 (fun _ ↦ c) (fun _ ↦ c) := by
  refine ⟨le_rfl, le_rfl, fun _ _ ↦ (c : ℂ), fun t ↦ ?_, fun x ↦ ?_⟩
  · simp [bivEval]
  · simp [bivSteinhaus]

/-- Any real cosine Dirichlet sum over `S ⊆ Icc 1 B` (`1 ≤ B`) has bivariate degree `(B, B)`. -/
theorem IsBivPoly.cosSum {B : ℕ} (hB : 1 ≤ B) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 B)
    (a : ℕ → ℝ) :
    IsBivPoly B B
      (fun t ↦ ∑ n ∈ S, a n * Real.cos (t * Real.log n))
      (fun x ↦ ∑ n ∈ S, a n * (SteinhausMultiplicative.steinhausChar n x : ℂ).re) := by
  classical
  let d : ℕ → ℕ → ℂ := fun u v ↦
    (if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) else 0) +
    (if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) else 0)
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨le_rfl, hB⟩
  refine ⟨hB, hB, d, fun t ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [bivEval, d]
    have hsplit : (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
        ((if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) else 0) +
         (if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) else 0)) *
          (u : ℂ) ^ (-(t : ℂ) * I) * (v : ℂ) ^ ((t : ℂ) * I)) =
        (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
          (if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) * (u : ℂ) ^ (-(t : ℂ) * I) *
            (v : ℂ) ^ ((t : ℂ) * I) else 0)) +
        (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
          (if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) * (u : ℂ) ^ (-(t : ℂ) * I) *
            (v : ℂ) ^ ((t : ℂ) * I) else 0)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        split_ifs <;> ring
    rw [hsplit]
    have hA : (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
        (if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) * (u : ℂ) ^ (-(t : ℂ) * I) *
          (v : ℂ) ^ ((t : ℂ) * I) else 0)) =
        ∑ u ∈ S, ((a u : ℂ) / 2) * (u : ℂ) ^ (-(t : ℂ) * I) := by
      have hinner : ∀ u ∈ Finset.Icc 1 B,
          (∑ v ∈ Finset.Icc 1 B,
            if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) * (u : ℂ) ^ (-(t : ℂ) * I) *
              (v : ℂ) ^ ((t : ℂ) * I) else 0) =
          if u ∈ S then ((a u : ℂ) / 2) * (u : ℂ) ^ (-(t : ℂ) * I) else 0 := fun u _ ↦ by
        by_cases hu : u ∈ S
        · simp only [hu, true_and]
          rw [Finset.sum_ite_eq' (Finset.Icc 1 B) (1 : ℕ)]
          simp [h1_mem]
        · simp [hu]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
    have hB_sum : (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
        (if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) * (u : ℂ) ^ (-(t : ℂ) * I) *
          (v : ℂ) ^ ((t : ℂ) * I) else 0)) =
        ∑ v ∈ S, ((a v : ℂ) / 2) * (v : ℂ) ^ ((t : ℂ) * I) := by
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ Finset.Icc 1 B,
          (∑ u ∈ Finset.Icc 1 B,
            if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) * (u : ℂ) ^ (-(t : ℂ) * I) *
              (v : ℂ) ^ ((t : ℂ) * I) else 0) =
          if v ∈ S then ((a v : ℂ) / 2) * (v : ℂ) ^ ((t : ℂ) * I) else 0 := fun v _ ↦ by
        by_cases hv : v ∈ S
        · simp only [hv, and_true]
          rw [Finset.sum_ite_eq' (Finset.Icc 1 B) (1 : ℕ)]
          simp [h1_mem]
        · simp [hv]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
    rw [hA, hB_sum, ← Finset.sum_add_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hS hn)).1
    rw [Complex.ofReal_mul, cos_log_eq_half_cpow hn1 t]; ring
  · dsimp only [bivSteinhaus, d]
    have hsplit : (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
        ((if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) else 0) +
         (if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) else 0)) *
          (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ)) =
        (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
          (if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) *
            (SteinhausMultiplicative.steinhausChar u x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar v x : ℂ) else 0)) +
        (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
          (if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) *
            (SteinhausMultiplicative.steinhausChar u x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar v x : ℂ) else 0)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        split_ifs <;> ring
    rw [hsplit]
    have hA : (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
        (if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) *
          (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ) else 0)) =
        ∑ u ∈ S, ((a u : ℂ) / 2) * (SteinhausMultiplicative.steinhausChar u x : ℂ) := by
      have hinner : ∀ u ∈ Finset.Icc 1 B,
          (∑ v ∈ Finset.Icc 1 B,
            if u ∈ S ∧ v = 1 then ((a u : ℂ) / 2) *
              (SteinhausMultiplicative.steinhausChar u x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar v x : ℂ) else 0) =
          if u ∈ S then ((a u : ℂ) / 2) *
            (SteinhausMultiplicative.steinhausChar u x : ℂ) else 0 := fun u _ ↦ by
        by_cases hu : u ∈ S
        · simp only [hu, true_and]
          rw [Finset.sum_ite_eq' (Finset.Icc 1 B) (1 : ℕ)]
          simp [h1_mem, SteinhausMultiplicative.steinhausChar_one]
        · simp [hu]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
    have hB_sum : (∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc 1 B,
        (if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) *
          (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ) else 0)) =
        ∑ v ∈ S, ((a v : ℂ) / 2) * star (SteinhausMultiplicative.steinhausChar v x : ℂ) := by
      rw [Finset.sum_comm]
      have hinner : ∀ v ∈ Finset.Icc 1 B,
          (∑ u ∈ Finset.Icc 1 B,
            if u = 1 ∧ v ∈ S then ((a v : ℂ) / 2) *
              (SteinhausMultiplicative.steinhausChar u x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar v x : ℂ) else 0) =
          if v ∈ S then ((a v : ℂ) / 2) *
            star (SteinhausMultiplicative.steinhausChar v x : ℂ) else 0 := fun v _ ↦ by
        by_cases hv : v ∈ S
        · simp only [hv, and_true]
          rw [Finset.sum_ite_eq' (Finset.Icc 1 B) (1 : ℕ)]
          simp [h1_mem, SteinhausMultiplicative.steinhausChar_one]
        · simp [hv]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
    rw [hA, hB_sum, ← Finset.sum_add_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.ofReal_mul, re_eq_half_add_star]; ring

/-- Bivariate degree widening. -/
theorem IsBivPoly.mono {U V U' V' : ℕ} {f : ℝ → ℝ} {F : (ℕ → Circle) → ℝ}
    (h : IsBivPoly U V f F) (hU : U ≤ U') (hV : V ≤ V') :
    IsBivPoly U' V' f F := by
  classical
  obtain ⟨hU1, hV1, d, hf, hF⟩ := h
  let d' : ℕ → ℕ → ℂ := fun u v ↦ if u ≤ U ∧ v ≤ V then d u v else 0
  refine ⟨hU1.trans hU, hV1.trans hV, d', fun t ↦ ?_, fun x ↦ ?_⟩
  · rw [hf t]; dsimp only [bivEval, d']
    have hsubU : Finset.Icc 1 U ⊆ Finset.Icc 1 U' := Finset.Icc_subset_Icc_right hU
    have hsubV : Finset.Icc 1 V ⊆ Finset.Icc 1 V' := Finset.Icc_subset_Icc_right hV
    symm
    calc ∑ u ∈ Finset.Icc 1 U', ∑ v ∈ Finset.Icc 1 V',
          (if u ≤ U ∧ v ≤ V then d u v else 0) * (u : ℂ) ^ (-(t : ℂ) * I) *
            (v : ℂ) ^ ((t : ℂ) * I)
        = ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V',
            (if u ≤ U ∧ v ≤ V then d u v else 0) * (u : ℂ) ^ (-(t : ℂ) * I) *
              (v : ℂ) ^ ((t : ℂ) * I) := by
          refine (Finset.sum_subset hsubU fun u hu hnu ↦ ?_).symm
          have hgt : ¬ u ≤ U := fun hle ↦ hnu (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, hle⟩)
          exact Finset.sum_eq_zero fun v _ ↦ by simp [hgt]
      _ = ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
            d u v * (u : ℂ) ^ (-(t : ℂ) * I) * (v : ℂ) ^ ((t : ℂ) * I) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huU : u ≤ U := (Finset.mem_Icc.mp hu).2
          rw [← Finset.sum_subset hsubV]
          · refine Finset.sum_congr rfl fun v hv ↦ by simp [huU, (Finset.mem_Icc.mp hv).2]
          · intro v hv hnv
            have hgt : ¬ v ≤ V := fun hle ↦
              hnv (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, hle⟩)
            simp [hgt]
  · rw [hF x]; dsimp only [bivSteinhaus, d']
    have hsubU : Finset.Icc 1 U ⊆ Finset.Icc 1 U' := Finset.Icc_subset_Icc_right hU
    have hsubV : Finset.Icc 1 V ⊆ Finset.Icc 1 V' := Finset.Icc_subset_Icc_right hV
    symm
    calc ∑ u ∈ Finset.Icc 1 U', ∑ v ∈ Finset.Icc 1 V',
          (if u ≤ U ∧ v ≤ V then d u v else 0) *
            (SteinhausMultiplicative.steinhausChar u x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar v x : ℂ)
        = ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V',
            (if u ≤ U ∧ v ≤ V then d u v else 0) *
              (SteinhausMultiplicative.steinhausChar u x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar v x : ℂ) := by
          refine (Finset.sum_subset hsubU fun u hu hnu ↦ ?_).symm
          have hgt : ¬ u ≤ U := fun hle ↦ hnu (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, hle⟩)
          exact Finset.sum_eq_zero fun v _ ↦ by simp [hgt]
      _ = ∑ u ∈ Finset.Icc 1 U, ∑ v ∈ Finset.Icc 1 V,
            d u v * (SteinhausMultiplicative.steinhausChar u x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar v x : ℂ) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huU : u ≤ U := (Finset.mem_Icc.mp hu).2
          rw [← Finset.sum_subset hsubV]
          · refine Finset.sum_congr rfl fun v hv ↦ by simp [huU, (Finset.mem_Icc.mp hv).2]
          · intro v hv hnv
            have hgt : ¬ v ≤ V := fun hle ↦
              hnv (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1, hle⟩)
            simp [hgt]

/-- Scalar multiplication preserves bivariate degree. -/
theorem IsBivPoly.smul {U V : ℕ} {f : ℝ → ℝ} {F : (ℕ → Circle) → ℝ}
    (c : ℝ) (h : IsBivPoly U V f F) :
    IsBivPoly U V (fun t ↦ c * f t) (fun x ↦ c * F x) := by
  obtain ⟨hU, hV, d, hf, hF⟩ := h
  refine ⟨hU, hV, fun u v ↦ (c : ℂ) * d u v, fun t ↦ ?_, fun x ↦ ?_⟩
  · rw [Complex.ofReal_mul, hf t]
    simp only [bivEval, Finset.mul_sum, mul_assoc]
  · rw [Complex.ofReal_mul, hF x]
    simp only [bivSteinhaus, Finset.mul_sum, mul_assoc]

/-- Addition of two bivariate polynomials has degree `(max U₁ U₂, max V₁ V₂)`. -/
theorem IsBivPoly.add {U₁ V₁ U₂ V₂ : ℕ} {f₁ f₂ : ℝ → ℝ} {F₁ F₂ : (ℕ → Circle) → ℝ}
    (h₁ : IsBivPoly U₁ V₁ f₁ F₁) (h₂ : IsBivPoly U₂ V₂ f₂ F₂) :
    IsBivPoly (max U₁ U₂) (max V₁ V₂) (fun t ↦ f₁ t + f₂ t) (fun x ↦ F₁ x + F₂ x) := by
  obtain ⟨hU, hV, d₁, hf₁, hF₁⟩ := h₁.mono (le_max_left U₁ U₂) (le_max_left V₁ V₂)
  obtain ⟨_, _, d₂, hf₂, hF₂⟩ := h₂.mono (le_max_right U₁ U₂) (le_max_right V₁ V₂)
  refine ⟨hU, hV, fun u v ↦ d₁ u v + d₂ u v, fun t ↦ ?_, fun x ↦ ?_⟩
  · rw [Complex.ofReal_add, hf₁ t, hf₂ t]
    simp only [bivEval, add_mul, Finset.sum_add_distrib]
  · rw [Complex.ofReal_add, hF₁ x, hF₂ x]
    simp only [bivSteinhaus, add_mul, Finset.sum_add_distrib]

/-- Product of two bivariate polynomials has degree `(U₁ * U₂, V₁ * V₂)`. -/
theorem IsBivPoly.mul {U₁ V₁ U₂ V₂ : ℕ} {f₁ f₂ : ℝ → ℝ} {F₁ F₂ : (ℕ → Circle) → ℝ}
    (h₁ : IsBivPoly U₁ V₁ f₁ F₁) (h₂ : IsBivPoly U₂ V₂ f₂ F₂) :
    IsBivPoly (U₁ * U₂) (V₁ * V₂) (fun t ↦ f₁ t * f₂ t) (fun x ↦ F₁ x * F₂ x) := by
  classical
  obtain ⟨hU₁, hV₁, d₁, hf₁, hF₁⟩ := h₁
  obtain ⟨hU₂, hV₂, d₂, hf₂, hF₂⟩ := h₂
  let P_u := Finset.Icc 1 U₁ ×ˢ Finset.Icc 1 U₂
  let P_v := Finset.Icc 1 V₁ ×ˢ Finset.Icc 1 V₂
  let d : ℕ → ℕ → ℂ := fun u v ↦
    ∑ p ∈ P_u.filter (fun p ↦ p.1 * p.2 = u),
      ∑ q ∈ P_v.filter (fun q ↦ q.1 * q.2 = v), d₁ p.1 q.1 * d₂ p.2 q.2
  have hmaps_u : ∀ p ∈ P_u, p.1 * p.2 ∈ Finset.Icc 1 (U₁ * U₂) := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hp1
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hp2
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1a h2a, Nat.mul_le_mul h1b h2b⟩
  have hmaps_v : ∀ q ∈ P_v, q.1 * q.2 ∈ Finset.Icc 1 (V₁ * V₂) := fun q hq ↦ by
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hq1
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hq2
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h1a h2a, Nat.mul_le_mul h1b h2b⟩
  refine ⟨Nat.mul_pos hU₁ hU₂, Nat.mul_pos hV₁ hV₂, d, fun t ↦ ?_, fun x ↦ ?_⟩
  · rw [Complex.ofReal_mul, hf₁ t, hf₂ t]
    dsimp only [bivEval, d]
    have hfib : (∑ u ∈ Finset.Icc 1 (U₁ * U₂), ∑ v ∈ Finset.Icc 1 (V₁ * V₂),
        (∑ p ∈ P_u.filter (fun p ↦ p.1 * p.2 = u),
          ∑ q ∈ P_v.filter (fun q ↦ q.1 * q.2 = v), d₁ p.1 q.1 * d₂ p.2 q.2) *
          (u : ℂ) ^ (-(t : ℂ) * I) * (v : ℂ) ^ ((t : ℂ) * I)) =
        ∑ p ∈ P_u, ∑ q ∈ P_v,
          d₁ p.1 q.1 * d₂ p.2 q.2 *
            ((p.1 * p.2 : ℕ) : ℂ) ^ (-(t : ℂ) * I) * ((q.1 * q.2 : ℕ) : ℂ) ^ ((t : ℂ) * I) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_u]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner : ∀ p ∈ P_u.filter (fun p ↦ p.1 * p.2 = u),
          (∑ q ∈ P_v, d₁ p.1 q.1 * d₂ p.2 q.2 *
            ((p.1 * p.2 : ℕ) : ℂ) ^ (-(t : ℂ) * I) * ((q.1 * q.2 : ℕ) : ℂ) ^ ((t : ℂ) * I)) =
          ∑ v ∈ Finset.Icc 1 (V₁ * V₂),
            (∑ q ∈ P_v.filter (fun q ↦ q.1 * q.2 = v), d₁ p.1 q.1 * d₂ p.2 q.2) *
              (u : ℂ) ^ (-(t : ℂ) * I) * (v : ℂ) ^ ((t : ℂ) * I) := fun p hp ↦ by
        have hpu : p.1 * p.2 = u := (Finset.mem_filter.mp hp).2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_v]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq ↦ by rw [hpu, (Finset.mem_filter.mp hq).2]
      rw [Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_mul, Finset.sum_mul]]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl hinner).symm |>.trans Finset.sum_comm
    rw [hfib]
    simp_rw [P_u, P_v, Finset.sum_product, Nat.cast_mul, Complex.natCast_mul_cpow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_mul]
    trans ∑ v₁ ∈ Finset.Icc 1 V₁, ∑ u₂ ∈ Finset.Icc 1 U₂, ∑ v₂ ∈ Finset.Icc 1 V₂,
        d₁ u₁ v₁ * d₂ u₂ v₂ * ((u₁ : ℂ) ^ (-(t : ℂ) * I) * (u₂ : ℂ) ^ (-(t : ℂ) * I)) *
          ((v₁ : ℂ) ^ ((t : ℂ) * I) * (v₂ : ℂ) ^ ((t : ℂ) * I))
    · refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v₂ _ ↦ by ring
    · exact Finset.sum_comm
  · rw [Complex.ofReal_mul, hF₁ x, hF₂ x]
    dsimp only [bivSteinhaus, d]
    have hfib : (∑ u ∈ Finset.Icc 1 (U₁ * U₂), ∑ v ∈ Finset.Icc 1 (V₁ * V₂),
        (∑ p ∈ P_u.filter (fun p ↦ p.1 * p.2 = u),
          ∑ q ∈ P_v.filter (fun q ↦ q.1 * q.2 = v), d₁ p.1 q.1 * d₂ p.2 q.2) *
          (SteinhausMultiplicative.steinhausChar u x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar v x : ℂ)) =
        ∑ p ∈ P_u, ∑ q ∈ P_v,
          d₁ p.1 q.1 * d₂ p.2 q.2 *
            (SteinhausMultiplicative.steinhausChar (p.1 * p.2) x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar (q.1 * q.2) x : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_u]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner : ∀ p ∈ P_u.filter (fun p ↦ p.1 * p.2 = u),
          (∑ q ∈ P_v, d₁ p.1 q.1 * d₂ p.2 q.2 *
            (SteinhausMultiplicative.steinhausChar (p.1 * p.2) x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar (q.1 * q.2) x : ℂ)) =
          ∑ v ∈ Finset.Icc 1 (V₁ * V₂),
            (∑ q ∈ P_v.filter (fun q ↦ q.1 * q.2 = v), d₁ p.1 q.1 * d₂ p.2 q.2) *
              (SteinhausMultiplicative.steinhausChar u x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar v x : ℂ) := fun p hp ↦ by
        have hpu : p.1 * p.2 = u := (Finset.mem_filter.mp hp).2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_v]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q hq ↦ by rw [hpu, (Finset.mem_filter.mp hq).2]
      rw [Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_mul, Finset.sum_mul]]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl hinner).symm |>.trans Finset.sum_comm
    rw [hfib]
    have hmul_char : ∀ p ∈ P_u, ∀ q ∈ P_v,
        (SteinhausMultiplicative.steinhausChar (p.1 * p.2) x : ℂ) =
          (SteinhausMultiplicative.steinhausChar p.1 x : ℂ) *
          (SteinhausMultiplicative.steinhausChar p.2 x : ℂ) ∧
        star (SteinhausMultiplicative.steinhausChar (q.1 * q.2) x : ℂ) =
          star (SteinhausMultiplicative.steinhausChar q.1 x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar q.2 x : ℂ) := fun p hp q hq ↦ by
      have hp1 : p.1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1; omega
      have hp2 : p.2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1; omega
      have hq1 : q.1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).1).1; omega
      have hq2 : q.2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).1; omega
      refine ⟨?_, ?_⟩
      · rw [SteinhausMultiplicative.steinhausChar_mul hp1 hp2, PontryaginDual.mul_apply,
          Circle.coe_mul]
      · rw [SteinhausMultiplicative.steinhausChar_mul hq1 hq2, PontryaginDual.mul_apply,
          Circle.coe_mul, star_mul']
    have hrew : (∑ p ∈ P_u, ∑ q ∈ P_v,
        d₁ p.1 q.1 * d₂ p.2 q.2 *
          (SteinhausMultiplicative.steinhausChar (p.1 * p.2) x : ℂ) *
          star (SteinhausMultiplicative.steinhausChar (q.1 * q.2) x : ℂ)) =
        ∑ p ∈ P_u, ∑ q ∈ P_v,
          d₁ p.1 q.1 * d₂ p.2 q.2 *
            ((SteinhausMultiplicative.steinhausChar p.1 x : ℂ) *
              (SteinhausMultiplicative.steinhausChar p.2 x : ℂ)) *
            (star (SteinhausMultiplicative.steinhausChar q.1 x : ℂ) *
              star (SteinhausMultiplicative.steinhausChar q.2 x : ℂ)) :=
      Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ by
        rw [(hmul_char p hp q hq).1, (hmul_char p hp q hq).2]
    rw [hrew]
    simp_rw [P_u, P_v, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_mul]
    trans ∑ v₁ ∈ Finset.Icc 1 V₁, ∑ u₂ ∈ Finset.Icc 1 U₂, ∑ v₂ ∈ Finset.Icc 1 V₂,
        d₁ u₁ v₁ * d₂ u₂ v₂ *
          ((SteinhausMultiplicative.steinhausChar u₁ x : ℂ) *
            (SteinhausMultiplicative.steinhausChar u₂ x : ℂ)) *
          (star (SteinhausMultiplicative.steinhausChar v₁ x : ℂ) *
            star (SteinhausMultiplicative.steinhausChar v₂ x : ℂ))
    · refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v₂ _ ↦ by ring
    · exact Finset.sum_comm

/-- Natural powers of a bivariate polynomial of degree `(U, V)` have degree `(U ^ r, V ^ r)`. -/
theorem IsBivPoly.pow {U V : ℕ} {f : ℝ → ℝ} {F : (ℕ → Circle) → ℝ}
    (h : IsBivPoly U V f F) (r : ℕ) :
    IsBivPoly (U ^ r) (V ^ r) (fun t ↦ (f t) ^ r) (fun x ↦ (F x) ^ r) := by
  induction r with
  | zero => simpa using IsBivPoly.const 1
  | succ m ih =>
    simpa [pow_succ] using ih.mul h

/-- Truncated exponential `truncExpReal r (c * f)` of a bivariate polynomial has degree
`(U ^ r, V ^ r)`. -/
theorem IsBivPoly.truncExp {U V : ℕ} {f : ℝ → ℝ} {F : (ℕ → Circle) → ℝ}
    (h : IsBivPoly U V f F) (r : ℕ) (c : ℝ) :
    IsBivPoly (U ^ r) (V ^ r)
      (fun t ↦ RiemannZeta.DerivativeMoments.truncExpReal r (c * f t))
      (fun x ↦ RiemannZeta.DerivativeMoments.truncExpReal r (c * F x)) := by
  have ⟨hU, hV, _, _, _⟩ := h
  have hsum : ∀ n : ℕ,
      IsBivPoly (U ^ n) (V ^ n)
        (fun t ↦ ∑ m ∈ Finset.range (n + 1), (c * f t) ^ m / (m.factorial : ℝ))
        (fun x ↦ ∑ m ∈ Finset.range (n + 1), (c * F x) ^ m / (m.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      simpa using IsBivPoly.const 1
    | succ m ih =>
      have hterm : IsBivPoly (U ^ (m + 1)) (V ^ (m + 1))
          (fun t ↦ (c * f t) ^ (m + 1) / ((m + 1).factorial : ℝ))
          (fun x ↦ (c * F x) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        simpa [div_eq_inv_mul, mul_pow, mul_assoc] using
          (h.pow (m + 1)).smul (((m + 1).factorial : ℝ)⁻¹ * c ^ (m + 1))
      have hadd := ih.add hterm
      have hmaxU : max (U ^ m) (U ^ (m + 1)) = U ^ (m + 1) :=
        max_eq_right (Nat.pow_le_pow_right hU (Nat.le_succ m))
      have hmaxV : max (V ^ m) (V ^ (m + 1)) = V ^ (m + 1) :=
        max_eq_right (Nat.pow_le_pow_right hV (Nat.le_succ m))
      rw [hmaxU, hmaxV] at hadd
      simpa [Finset.sum_range_succ] using hadd
  simpa [RiemannZeta.DerivativeMoments.truncExpReal_def] using hsum r

/-- Finite product of bivariate polynomials. -/
theorem IsBivPoly.finsetProd {ι : Type*} (I : Finset ι)
    (U V : ι → ℕ) (f : ι → ℝ → ℝ) (F : ι → (ℕ → Circle) → ℝ)
    (h : ∀ i ∈ I, IsBivPoly (U i) (V i) (f i) (F i)) :
    IsBivPoly (∏ i ∈ I, U i) (∏ i ∈ I, V i)
      (fun t ↦ ∏ i ∈ I, f i t) (fun x ↦ ∏ i ∈ I, F i x) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using IsBivPoly.const 1
  | @insert a s has ih =>
    have ha := h a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert has] using ha.mul hs

/-- Every Kirila dyadic block sum `kirilaDirichletSum Y l j T` is a bivariate Dirichlet
polynomial paired with `kirilaSteinhausSum Y l j T`. -/
theorem IsBivPoly.kirilaDirichletSum (Y : ℝ) (l j : ℕ) {T : ℝ} (hT : 1 < T) :
    IsBivPoly ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha l T⌋₊
      ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha l T⌋₊
      (RiemannZeta.DerivativeMoments.kirilaDirichletSum Y l j T)
      (kirilaSteinhausSum Y l j T) := by
  set B := ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha l T⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by
    exact_mod_cast Real.one_le_rpow hT.le (RiemannZeta.DerivativeMoments.kirilaAlpha_nonneg l T))
  have hA1 : 1 ≤ ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha (l - 1) T⌋₊ := Nat.le_floor (by
    exact_mod_cast Real.one_le_rpow hT.le
      (RiemannZeta.DerivativeMoments.kirilaAlpha_nonneg (l - 1) T))
  have hsub : Finset.Ioc ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha (l - 1) T⌋₊ B ⊆
      Finset.Icc 1 B := fun n hn ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hcos := IsBivPoly.cosSum hB1 hsub
    (fun n ↦ RiemannZeta.DerivativeMoments.kirilaWeight Y j T n / Real.sqrt n)
  have hf_eq : (fun t ↦ ∑ n ∈
      Finset.Ioc ⌊T ^ RiemannZeta.DerivativeMoments.kirilaAlpha (l - 1) T⌋₊ B,
        (RiemannZeta.DerivativeMoments.kirilaWeight Y j T n / Real.sqrt n) *
          Real.cos (t * Real.log n)) =
      RiemannZeta.DerivativeMoments.kirilaDirichletSum Y l j T := by
    ext t; exact (RiemannZeta.DerivativeMoments.kirilaDirichletSum_eq_sum_cos Y l j hT t).symm
  rw [hf_eq] at hcos
  exact hcos

end PaperLib.ZetaDerivativeMoments
