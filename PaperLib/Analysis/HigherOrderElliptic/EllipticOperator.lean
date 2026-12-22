/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.ComplexSobolevCalculus

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Higher-Order Elliptic Symbols, Dirichlet Realizations, and Local Integration by Parts

This module develops the symbol calculus, bounded `L^p` operator realizations, Dirichlet realization
domains, and compactly supported `C^{|α|}` local weak integration by parts for higher-order linear
differential operators of order `2m` on open subsets of `EuclideanSpace ℝ (Fin N)`. Everything is
proved unconditionally under standard Lean axioms.

## Main declarations

* `HigherOrderElliptic.monomialSymbol`,
  `HigherOrderElliptic.sum_multinomial_monomialSymbol_two_smul`,
  `HigherOrderElliptic.principalSymbol`, `HigherOrderElliptic.IsStronglyEllipticOn`:
  multi-index monomial symbols `ξ^α`, the multinomial norm-power identity for `‖ξ‖^{2k}`, the
  top-order principal symbol, and strong ellipticity on subsets of `ℝ^N`.
* `HigherOrderElliptic.dirichletDomainSubmodule`, `HigherOrderElliptic.ellipticOpLpL`,
  `HigherOrderElliptic.coeFn_ellipticOpLpL_ae`, `HigherOrderElliptic.ellipticOpLpL_cutoff_ae_eq`:
  the closed subspace `W^{2m, p}(U) ∩ W^{m, p}_0(U)` of zero Dirichlet trace up to order `m - 1`,
  the bounded `L^p` differential operator realization with `L^∞` coefficients, and its smooth-cutoff
  commutator expansion.
* `HigherOrderElliptic.integral_contDiff_mul_coordMultiDeriv_compactSupport`,
  `HigherOrderElliptic.integral_localWeakMultiDeriv_mul_contDiffOn_compactSupport`:
  classical and local weak integration by parts against compactly supported `C^{|α|}` functions via
  Meyers–Serrin smooth approximation.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Multi-Index Monomials, Principal Symbol, and Strong Ellipticity -/

section PrincipalSymbol

/-- Multi-index monomial symbol `ξ^α = ∏ i, (ξ i) ^ (α i)` on `EuclideanSpace ℝ (Fin N)`. -/
def monomialSymbol {N : ℕ} (α : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, (ξ i) ^ (α i)

theorem monomialSymbol_def {N : ℕ} (α : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) :
    monomialSymbol α ξ = ∏ i : Fin N, (ξ i) ^ (α i) := by rfl

@[simp]
theorem monomialSymbol_zero {N : ℕ} (ξ : EuclideanSpace ℝ (Fin N)) :
    monomialSymbol (0 : MultiIndex N) ξ = 1 := by
  simp [monomialSymbol_def]

theorem monomialSymbol_add {N : ℕ} (α β : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) :
    monomialSymbol (α + β) ξ = monomialSymbol α ξ * monomialSymbol β ξ := by
  simp only [monomialSymbol_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomialSymbol_smul {N : ℕ} (α : MultiIndex N) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) :
    monomialSymbol α (t • ξ) = t ^ MultiIndex.degree α * monomialSymbol α ξ := by
  simp only [monomialSymbol_def, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, MultiIndex.degree_def]

theorem abs_monomialSymbol_le {N : ℕ} (α : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) :
    |monomialSymbol α ξ| ≤ ‖ξ‖ ^ MultiIndex.degree α := by
  rw [monomialSymbol_def, Finset.abs_prod]
  calc ∏ i : Fin N, |(ξ i) ^ (α i)|
      = ∏ i : Fin N, |ξ i| ^ (α i) := Finset.prod_congr rfl fun i _ ↦ abs_pow (ξ i) (α i)
    _ ≤ ∏ i : Fin N, ‖ξ‖ ^ (α i) := by
        gcongr with i
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    _ = ‖ξ‖ ^ MultiIndex.degree α := by
        rw [Finset.prod_pow_eq_pow_sum, MultiIndex.degree_def]

private lemma piAntidiag_univ_eq_multiIndicesEq (N k : ℕ) :
    Finset.univ.piAntidiag k = multiIndicesEq N k := by
  ext α
  simp [Finset.mem_piAntidiag, mem_multiIndicesEq, MultiIndex.degree_def]

private lemma multinomial_univ_eq_factorial_div {N k : ℕ} {α : MultiIndex N}
    (hα : α ∈ multiIndicesEq N k) :
    Nat.multinomial Finset.univ α = Nat.factorial k / ∏ i : Fin N, Nat.factorial (α i) := by
  have hsum : ∑ i : Fin N, α i = k := by
    rw [← MultiIndex.degree_def, mem_multiIndicesEq.1 hα]
  have hspec := Nat.multinomial_spec Finset.univ α
  rw [hsum] at hspec
  have hpos : 0 < ∏ i : Fin N, Nat.factorial (α i) :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)
  exact Nat.eq_div_of_mul_eq_right hpos.ne' hspec

/-- Multinomial expansion of `‖ξ‖ ^ (2 * k)` into nonnegative even multi-index monomials. -/
theorem sum_multinomial_monomialSymbol_two_smul {N : ℕ} (k : ℕ) (ξ : EuclideanSpace ℝ (Fin N)) :
    ∑ α ∈ multiIndicesEq N k,
        ((Nat.factorial k / ∏ i : Fin N, Nat.factorial (α i) : ℕ) : ℝ) *
          monomialSymbol (2 • α) ξ =
      ‖ξ‖ ^ (2 * k) := by
  have hnorm_sq : ∑ i : Fin N, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin N))
    (fun i : Fin N ↦ (ξ i) ^ 2) k
  rw [hnorm_sq, ← pow_mul, piAntidiag_univ_eq_multiIndicesEq] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [multinomial_univ_eq_factorial_div hα, monomialSymbol_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, pow_mul]

/-- Top-order principal symbol `∑_{|α| = 2m} a_α(x) ξ^α` of a differential operator of order
`2m`. -/
def principalSymbol {N : ℕ} (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∑ α ∈ multiIndicesEq N (2 * m), a α x * (monomialSymbol α ξ : ℂ)

theorem principalSymbol_def {N : ℕ} (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin N)) :
    principalSymbol m a x ξ =
      ∑ α ∈ multiIndicesEq N (2 * m), a α x * (monomialSymbol α ξ : ℂ) := by rfl

theorem principalSymbol_smul_right {N : ℕ} (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    principalSymbol m a x (t • ξ) = (t : ℂ) ^ (2 * m) * principalSymbol m a x ξ := by
  rw [principalSymbol_def, principalSymbol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [monomialSymbol_smul, mem_multiIndicesEq.1 hα]
  push_cast
  ring

theorem norm_principalSymbol_le {N : ℕ} (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) (x ξ : EuclideanSpace ℝ (Fin N)) :
    ‖principalSymbol m a x ξ‖ ≤
      (∑ α ∈ multiIndicesEq N (2 * m), ‖a α x‖) * ‖ξ‖ ^ (2 * m) := by
  rw [principalSymbol_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa [mem_multiIndicesEq.1 hα] using abs_monomialSymbol_le α ξ

/-- Uniform strong ellipticity of order `2m` on a set `S ⊆ ℝ^N`: there exists `λ > 0` such that
`Re (principalSymbol m a x ξ) ≥ λ ‖ξ‖^{2m}` for all `x ∈ S` and `ξ ∈ ℝ^N`. -/
def IsStronglyEllipticOn {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ S, ∀ ξ : EuclideanSpace ℝ (Fin N),
    lam * ‖ξ‖ ^ (2 * m) ≤ (principalSymbol m a x ξ).re

theorem isStronglyEllipticOn_def {N : ℕ} (S : Set (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    IsStronglyEllipticOn S m a ↔
      ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ S, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam * ‖ξ‖ ^ (2 * m) ≤ (principalSymbol m a x ξ).re := by rfl

theorem IsStronglyEllipticOn.mono {N : ℕ} {S T : Set (EuclideanSpace ℝ (Fin N))} {m : ℕ}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (h : IsStronglyEllipticOn T m a) (hST : S ⊆ T) :
    IsStronglyEllipticOn S m a := by
  obtain ⟨lam, hlam, hbound⟩ := h
  exact ⟨lam, hlam, fun x hx ↦ hbound x (hST hx)⟩

/-- Canonical non-vacuity witness: the constant-coefficient iterated-Laplacian symbol of order
`2m` has principal symbol `‖ξ‖^{2m}` and is uniformly strongly elliptic on `Set.univ`. -/
theorem exists_isStronglyEllipticOn_univ (N m : ℕ) :
    ∃ a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ,
      IsStronglyEllipticOn Set.univ m a ∧
        ∀ x ξ : EuclideanSpace ℝ (Fin N),
          principalSymbol m a x ξ = ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) := by
  classical
  let a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ := fun α _ ↦
    ∑ β ∈ (multiIndicesEq N m).filter (fun β ↦ 2 • β = α),
      ((Nat.factorial m / ∏ i : Fin N, Nat.factorial (β i) : ℕ) : ℂ)
  have hsym : ∀ x ξ : EuclideanSpace ℝ (Fin N),
      principalSymbol m a x ξ = ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) := fun x ξ ↦ by
    rw [principalSymbol_def]
    have hmap : ∀ β ∈ multiIndicesEq N m, 2 • β ∈ multiIndicesEq N (2 * m) := fun β hβ ↦ by
      rw [mem_multiIndicesEq] at hβ ⊢
      simp [MultiIndex.degree_def, Finset.mul_sum, ← hβ]
    let term : MultiIndex N → ℂ := fun β ↦
      ((Nat.factorial m / ∏ i : Fin N, Nat.factorial (β i) : ℕ) : ℂ) *
        (monomialSymbol (2 • β) ξ : ℂ)
    have hinner : ∀ α ∈ multiIndicesEq N (2 * m),
        a α x * (monomialSymbol α ξ : ℂ) =
          ∑ β ∈ (multiIndicesEq N m).filter (fun β ↦ 2 • β = α), term β := fun α _ ↦ by
      simp only [a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [← (Finset.mem_filter.1 hβ).2]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
    · have hbij : ((multiIndicesEq N (2 * m)).biUnion
          fun α ↦ (multiIndicesEq N m).filter (fun β ↦ 2 • β = α)) = multiIndicesEq N m := by
        ext β
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hβ, _⟩ ↦ hβ, fun hβ ↦ ⟨2 • β, hmap β hβ, hβ, rfl⟩⟩
      rw [hbij]
      simpa [term] using congrArg (Complex.ofReal : ℝ → ℂ)
        (sum_multinomial_monomialSymbol_two_smul m ξ)
    · intro α₁ _ α₂ _ hne
      exact Finset.disjoint_left.2 fun β hβ₁ hβ₂ ↦
        hne ((Finset.mem_filter.1 hβ₁).2.symm.trans (Finset.mem_filter.1 hβ₂).2)
  refine ⟨a, ⟨1, one_pos, fun x _ ξ ↦ ?_⟩, hsym⟩
  rw [hsym x ξ, Complex.ofReal_re, one_mul]

end PrincipalSymbol

/-! ### 2. Dirichlet Realization Domain and Bounded `L^p` Differential Operator -/

section DirichletAndOperator

section DirichletDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Closed `ℂ`-linear subspace `W^{2m, p}(U, μ; ℂ) ∩ W^{m, p}_0(U, μ; ℂ)` consisting of elements
of `ComplexWkp μ U p (2 * m)` with vanishing Dirichlet trace of order `m`. -/
def dirichletDomainSubmodule (μ : Measure E) [μ.IsAddHaarMeasure] (U : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    ClosedSubmodule ℂ (ComplexWkp μ U p (2 * m)) where
  carrier := {u : ComplexWkp μ U p (2 * m) |
    HasZeroDirichletTraceM m (Nat.le_mul_of_pos_left m two_pos) u}
  zero_mem' := hasZeroDirichletTraceM_zero m (Nat.le_mul_of_pos_left m two_pos)
  add_mem' := hasZeroDirichletTraceM_add m (Nat.le_mul_of_pos_left m two_pos)
  smul_mem' := fun c _ hu ↦
    hasZeroDirichletTraceM_smul m (Nat.le_mul_of_pos_left m two_pos) c hu
  isClosed' := isClosed_hasZeroDirichletTraceM m (Nat.le_mul_of_pos_left m two_pos)

@[simp, grind =]
theorem mem_dirichletDomainSubmodule_iff {μ : Measure E} [μ.IsAddHaarMeasure] {U : Opens E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} {u : ComplexWkp μ U p (2 * m)} :
    u ∈ dirichletDomainSubmodule μ U p m ↔
      HasZeroDirichletTraceM m (Nat.le_mul_of_pos_left m two_pos) u := by rfl

theorem ofComplexTestFunction_mem_dirichletDomainSubmodule {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (φ : 𝓓(U, ℂ)) :
    ComplexWkp.ofComplexTestFunction (μ := μ) (Ω := U) (p := p) (2 * m) φ ∈
      dirichletDomainSubmodule μ U p m :=
  hasZeroDirichletTraceM_of_mem_complexWkp0Submodule m (Nat.le_mul_of_pos_left m two_pos)
    (ofComplexTestFunction_mem_complexWkp0Submodule (2 * m) φ)

end DirichletDomain

section EllipticOperator

variable {N : ℕ}

private lemma coeFn_sum_lp {ι : Type*} {μ : Measure (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → Lp ℂ p μ) :
    (∑ i ∈ s, F i : Lp ℂ p μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (F i : EuclideanSpace ℝ (Fin N) → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Lp.coeFn_zero ℂ p μ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

/-- Bounded `ℂ`-linear differential operator
`L u = (-1)^m ∑_{|α| ≤ 2m} a_α D^α u : W^{2m, p}(U; ℂ) →L[ℂ] L^p(U; ℂ)` with `L^∞(U)`
coefficients. -/
def ellipticOpLpL (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) :
    ComplexWkp volume U p (2 * m) →L[ℂ]
      Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
  (-1 : ℂ) ^ m • ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
    (((ContinuousLinearMap.mul ℂ ℂ).holderL
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) ⊤ p p
        ((ha α.val (mem_multiIndicesLe.1 α.property)).toLp (a α.val))).comp
      (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property)))

theorem coeFn_ellipticOpLpL_ae (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (u : ComplexWkp volume U p (2 * m)) :
    (ellipticOpLpL U p m a ha u : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u x := by
  let ν := volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))
  let B := ContinuousLinearMap.mul ℂ ℂ
  let term : {α // α ∈ multiIndicesLe N (2 * m)} → Lp ℂ p ν := fun α ↦
    B.holder p ((ha α.val (mem_multiIndicesLe.1 α.property)).toLp (a α.val))
      (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u)
  have happly : ellipticOpLpL U p m a ha u =
      (-1 : ℂ) ^ m • ∑ α ∈ (multiIndicesLe N (2 * m)).attach, term α := by
    simp [ellipticOpLpL, sum_apply, term, B, ν]
  have hterms : ∀ᵐ x ∂ν, ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
      (term α : EuclideanSpace ℝ (Fin N) → ℂ) x =
        a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u x := by
    refine ae_all_iff.2 fun α ↦ ?_
    filter_upwards [B.coeFn_holder (r :=
        p) ((ha α.val (mem_multiIndicesLe.1 α.property)).toLp (a α.val))
        (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u),
      (ha α.val (mem_multiIndicesLe.1 α.property)).coeFn_toLp] with x h1 h2
    simpa [term, B, h2] using h1
  rw [happly]
  filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ m)
      (∑ α ∈ (multiIndicesLe N (2 * m)).attach, term α),
    coeFn_sum_lp (multiIndicesLe N (2 * m)).attach term, hterms] with x hsmul hsum ht
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hsum]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦ ht α

/-- Smooth-cutoff commutator expansion for `ellipticOpLpL`: multiplying `u` by a smooth function
`η` splits `L(η u)` into `η (L u)` plus lower-order Leibniz derivative terms of order `< 2m` in
`u`. -/
theorem ellipticOpLpL_cutoff_ae_eq (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ (∞ : ℕ∞ω) η)
    {u v : ComplexWkp volume U p (2 * m)}
    (hv : (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x) :
    (ellipticOpLpL U p m a ha v : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (η x : ℂ) * ellipticOpLpL U p m a ha u x +
        (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          a α.val x * ∑ β ∈ (MultiIndex.iicFinset α.val).erase α.val,
            (α.val.choose β : ℂ) * ((coordMultiDeriv (α.val - β) η x : ℝ) : ℂ) *
              if hβ : MultiIndex.degree β ≤ 2 * m then
                (weakMultiDeriv β hβ u : EuclideanSpace ℝ (Fin N) → ℂ) x
              else 0 := by
  have hsplit : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))),
      ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
      (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) v : EuclideanSpace ℝ (Fin N) → ℂ) x =
        (η x : ℂ) *
          (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u : EuclideanSpace ℝ (Fin N) →
              ℂ) x +
          ∑ β ∈ (MultiIndex.iicFinset α.val).erase α.val,
            (α.val.choose β : ℂ) * ((coordMultiDeriv (α.val - β) η x : ℝ) : ℂ) *
              if hβ : MultiIndex.degree β ≤ 2 * m then
                (weakMultiDeriv β hβ u : EuclideanSpace ℝ (Fin N) → ℂ) x
              else 0 :=
    ae_all_iff.2 fun α ↦
      weakMultiDeriv_cutoff_split_ae_eq hη hv α.val (mem_multiIndicesLe.1 α.property)
  filter_upwards [coeFn_ellipticOpLpL_ae U p m a ha v, coeFn_ellipticOpLpL_ae U p m a ha u,
    hsplit] with x hv_op hu_op hsp
  rw [hv_op, hu_op]
  have hsum :
      ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) v x =
        (η x : ℂ) * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
            a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) u x +
          ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
            a α.val x * ∑ β ∈ (MultiIndex.iicFinset α.val).erase α.val,
              (α.val.choose β : ℂ) * ((coordMultiDeriv (α.val - β) η x : ℝ) : ℂ) *
                if hβ : MultiIndex.degree β ≤ 2 * m then
                  (weakMultiDeriv β hβ u : EuclideanSpace ℝ (Fin N) → ℂ) x
                else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hsp α]
    ring
  rw [hsum]
  ring

end EllipticOperator

end DirichletAndOperator

/-! ### 3. Integration by Parts Against Compactly Supported `C^{|α|}` Functions -/

section CompactSupportIBP

variable {N : ℕ}

private lemma tsupport_coordinateDeriv_subset (l : List (Fin N))
    (ψ : EuclideanSpace ℝ (Fin N) → ℂ) :
    tsupport (TauCeti.coordinateDeriv l ψ) ⊆ tsupport ψ := by
  induction l with
  | nil => simp [TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    have hcons : TauCeti.coordinateDeriv (j :: js) ψ =
        fun x ↦ fderiv ℝ (TauCeti.coordinateDeriv js ψ) x (EuclideanSpace.single j 1) :=
      funext (TauCeti.coordinateDeriv_cons j js ψ)
    rw [hcons]
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans ih

private lemma tsupport_coordMultiDeriv_subset (α : MultiIndex N)
    (ψ : EuclideanSpace ℝ (Fin N) → ℂ) :
    tsupport (coordMultiDeriv α ψ) ⊆ tsupport ψ :=
  tsupport_coordinateDeriv_subset (multiIndexCoordList α) ψ

private lemma integrable_mul_of_continuousOn_compactSupport
    {U : Opens (EuclideanSpace ℝ (Fin N))} {g ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hg : ContinuousOn g U) (hψ : Continuous ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ U) :
    Integrable (fun x ↦ g x * ψ x) volume := by
  have hcont : Continuous (fun x ↦ g x * ψ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin N)))
    · exact (hg.continuousAt (U.isOpen.mem_nhds hx)).mul hψ.continuousAt
    · have h0 : (fun y ↦ g y * ψ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (hψ_sub hm)] with y hy
        simp [hy]
      exact continuousAt_const.congr h0.symm
  have hcpt : HasCompactSupport (fun x ↦ g x * ψ x) :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx ↦
      subset_tsupport ψ fun h0 ↦ hx (by simp [h0])
  exact hcont.integrable_of_hasCompactSupport hcpt

private lemma integral_mul_fderiv_eq_neg_of_contDiffOn_one
    {U : Opens (EuclideanSpace ℝ (Fin N))} {g ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hg : ContDiffOn ℝ 1 g U) (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ U) (v : EuclideanSpace ℝ (Fin N)) :
    ∫ x, g x * fderiv ℝ ψ x v = -∫ x, fderiv ℝ g x v * ψ x := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hg_cont : ContinuousOn g U := hg.continuousOn
  have hg'_cont : ContinuousOn (fun x ↦ fderiv ℝ g x v) U :=
    (hg.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const
  have hdψ_cont : Continuous (fun x ↦ fderiv ℝ ψ x v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψ_sub : tsupport (fun x ↦ fderiv ℝ ψ x v) ⊆ tsupport ψ :=
    tsupport_fderiv_apply_subset ℝ v
  have hdψ_supp : HasCompactSupport (fun x ↦ fderiv ℝ ψ x v) :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact
      ((subset_tsupport _).trans hdψ_sub)
  have h1 : Integrable (fun x ↦ B (fderiv ℝ g x v) (ψ x)) volume :=
    integrable_mul_of_continuousOn_compactSupport hg'_cont hψ.continuous hψ_supp hψ_sub
  have h2 : Integrable (fun x ↦ B (g x) (fderiv ℝ ψ x v)) volume :=
    integrable_mul_of_continuousOn_compactSupport hg_cont hdψ_cont hdψ_supp
      (hdψ_sub.trans hψ_sub)
  have h3 : Integrable (fun x ↦ B (g x) (ψ x)) volume :=
    integrable_mul_of_continuousOn_compactSupport hg_cont hψ.continuous hψ_supp hψ_sub
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (f := g) (f' := fun x ↦ fderiv ℝ g x v)
    (g := ψ) (g' := fun x ↦ fderiv ℝ ψ x v) (v := v) (B := B) h1 h2 h3
    (fun x hx ↦ ((hg.differentiableOn one_ne_zero).differentiableAt
      (U.isOpen.mem_nhds (hψ_sub hx))).hasFDerivAt.hasLineDerivAt v)
    (fun x _ ↦ ((hψ.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v)
  simpa [B] using key

private lemma contDiffOn_coordinateDeriv_of_le_local {m k : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ContDiffOn ℝ (m : ℕ) f U) (l : List (Fin N)) (hl : k + l.length ≤ m) :
    ContDiffOn ℝ (k : ℕ) (TauCeti.coordinateDeriv l f) U := by
  induction l generalizing m k with
  | nil =>
    rw [TauCeti.coordinateDeriv_nil]
    exact hf.of_le (by norm_cast)
  | cons j js ih =>
    have hf' : ContDiffOn ℝ (k + 1 + js.length : ℕ) f U :=
      hf.of_le (by simp only [List.length_cons] at hl; norm_cast; omega)
    have hjs : ContDiffOn ℝ (k + 1 : ℕ) (TauCeti.coordinateDeriv js f) U :=
      ih hf' le_rfl
    have hcons : TauCeti.coordinateDeriv (j :: js) f =
        fun z ↦ fderiv ℝ (TauCeti.coordinateDeriv js f) z (EuclideanSpace.single j 1) :=
      funext (TauCeti.coordinateDeriv_cons j js f)
    rw [hcons]
    exact (hjs.fderiv_of_isOpen U.isOpen (m := k) (by norm_cast)).clm_apply contDiffOn_const

/-- Classical multi-index integration by parts for `f ∈ C^{|α|}(U; ℂ)` against a globally
`C^{|α|}` compactly supported function `ψ` with `tsupport ψ ⊆ U`. -/
theorem integral_contDiff_mul_coordMultiDeriv_compactSupport
    {U : Opens (EuclideanSpace ℝ (Fin N))} (α : MultiIndex N)
    {f ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ContDiffOn ℝ (MultiIndex.degree α) f U)
    (hψ : ContDiff ℝ (MultiIndex.degree α) ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ U) :
    ∫ x, coordMultiDeriv α f x * ψ x =
      (-1 : ℂ) ^ MultiIndex.degree α * ∫ x, f x * coordMultiDeriv α ψ x := by
  have aux : ∀ (l : List (Fin N)) {ψ : EuclideanSpace ℝ (Fin N) → ℂ},
      ContDiffOn ℝ l.length f U → ContDiff ℝ l.length ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x, f x * TauCeti.coordinateDeriv l ψ x =
        (-1 : ℂ) ^ l.length * ∫ x, TauCeti.coordinateDeriv l f x * ψ x := by
    intro l
    induction l with
    | nil => intro ψ _ _ _ _; simp [TauCeti.coordinateDeriv_nil]
    | cons j js ih =>
      intro ψ hf_l hψ_l hsupp hsub
      let dψ : EuclideanSpace ℝ (Fin N) → ℂ :=
        fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single j 1)
      have hcomm : TauCeti.coordinateDeriv (j :: js) ψ = TauCeti.coordinateDeriv js dψ := by
        funext x
        have h1 : TauCeti.coordinateDeriv [j] ψ = dψ :=
          funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
        rw [coordinateDeriv_perm_eq (List.perm_append_singleton j js).symm
            (hψ_l.contDiffAt.of_le (by simp)),
          TauCeti.coordinateDeriv_append, h1]
      have hdψ_diff : ContDiff ℝ (js.length : ℕ) dψ := by
        have hψ' : ContDiff ℝ (js.length + 1 : ℕ) ψ := by simpa using hψ_l
        exact (hψ'.fderiv_right (m := js.length) (by norm_cast)).clm_apply contDiff_const
      have hdψ_ts : tsupport dψ ⊆ tsupport ψ :=
        tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)
      have hdψ_supp : HasCompactSupport dψ :=
        HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
          ((subset_tsupport _).trans hdψ_ts)
      have hstep1 := ih (hf_l.of_le (by simp only [List.length_cons]; norm_cast; omega))
        hdψ_diff hdψ_supp (hdψ_ts.trans hsub)
      have hjs_diff : ContDiffOn ℝ 1 (TauCeti.coordinateDeriv js f) U :=
        contDiffOn_coordinateDeriv_of_le_local hf_l js (by simp [List.length_cons]; omega)
      have hψ_one : ContDiff ℝ 1 ψ :=
        hψ_l.of_le (by simp only [List.length_cons]; norm_cast; omega)
      have hstep2 := integral_mul_fderiv_eq_neg_of_contDiffOn_one hjs_diff hψ_one hsupp hsub
        (EuclideanSpace.single j 1)
      rw [hcomm, hstep1]
      change (-1 : ℂ) ^ js.length * ∫ x, TauCeti.coordinateDeriv js f x *
          fderiv ℝ ψ x (EuclideanSpace.single j 1) = _
      rw [hstep2]
      simp only [TauCeti.coordinateDeriv_cons, List.length_cons, pow_succ, mul_neg, neg_mul]
      ring
  have hmain := aux (multiIndexCoordList α)
    (by simpa [length_multiIndexCoordList] using hf)
    (by simpa [length_multiIndexCoordList] using hψ) hψ_supp hψ_sub
  rw [length_multiIndexCoordList, ← coordMultiDeriv_def, ← coordMultiDeriv_def] at hmain
  have hsq : ((-1 : ℂ) ^ MultiIndex.degree α) * ((-1 : ℂ) ^ MultiIndex.degree α) = 1 := by
    rw [← mul_pow]; simp
  rw [hmain, ← mul_assoc, hsq, one_mul]

private lemma contDiff_of_contDiffOn_tsupport_subset {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_diff : ContDiffOn ℝ d ψ Ω) (hψ_sub : tsupport ψ ⊆ Ω) :
    ContDiff ℝ d ψ := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))
  · exact hψ_diff.contDiffAt (Ω.isOpen.mem_nhds hx)
  · have h0 : ψ =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (hψ_sub hm)
    exact contDiffAt_const.congr_of_eventuallyEq h0

private lemma setIntegral_eq_integral_of_tsupport_subset
    {U : Opens (EuclideanSpace ℝ (Fin N))} (g : EuclideanSpace ℝ (Fin N) → ℂ)
    {ϕ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hϕ_sub : tsupport ϕ ⊆ (U : Set (EuclideanSpace ℝ (Fin N)))) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin N))), g x * ϕ x = ∫ x, g x * ϕ x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦ ?_
  have h0 : ϕ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (hϕ_sub hm)
  simp [h0]

private lemma tendsto_setIntegral_mul_of_tendsto_lp
    {U : Opens (EuclideanSpace ℝ (Fin N))}
    (hμU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ϕ : EuclideanSpace ℝ (Fin N) → ℂ} (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    {gn : ℕ → Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))}
    {g : Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))}
    (hlim : Tendsto gn atTop (𝓝 g)) :
    Tendsto (fun n ↦ ∫ x in (U : Set (EuclideanSpace ℝ (Fin N))), (gn n : _ → ℂ) x * ϕ x) atTop
      (𝓝 (∫ x in (U : Set (EuclideanSpace ℝ (Fin N))), (g : _ → ℂ) x * ϕ x)) := by
  let ν := volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hμU.lt_top⟩
  obtain ⟨C, hC⟩ := hϕ_cont.norm.bddAbove_range_of_hasCompactSupport hϕ_supp.norm
  let M : ℝ := max 0 C
  have hM0 : 0 ≤ M := le_max_left 0 C
  have hϕM : ∀ x, ‖ϕ x‖ ≤ M := fun x ↦ (hC ⟨x, rfl⟩).trans (le_max_right 0 C)
  have hint : ∀ h : Lp ℂ p ν, Integrable (fun x ↦ (h : _ → ℂ) x * ϕ x) ν := fun h ↦ by
    have hh1 : Integrable (h : _ → ℂ) ν :=
      ((Lp.memLp h).mono_exponent (Fact.out : 1 ≤ p)).integrable le_rfl
    have hmul : (fun x ↦ (h : _ → ℂ) x * ϕ x) = fun x ↦ ϕ x • (h : _ → ℂ) x :=
      funext fun x ↦ by rw [smul_eq_mul, mul_comm]
    rw [hmul]
    exact hh1.bdd_smul M hϕ_cont.aestronglyMeasurable (Eventually.of_forall hϕM)
  have hbound : ∀ h : Lp ℂ p ν,
      ‖∫ x, (h : _ → ℂ) x * ϕ x ∂ν‖ ≤
        (M * (ν Set.univ ^ (1 - 1 / p.toReal)).toReal) * ‖h‖ := fun h ↦ by
    have hh1 : Integrable (h : _ → ℂ) ν :=
      ((Lp.memLp h).mono_exponent (Fact.out : 1 ≤ p)).integrable le_rfl
    have hp1 : 1 ≤ p := Fact.out
    have hexp : 0 ≤ 1 - 1 / p.toReal := by
      have hdiv : 1 / p.toReal ≤ 1 := by
        by_cases hp0 : p.toReal = 0
        · simp [hp0]
        · have hp_pos : 0 < p.toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
          have h1le : 1 ≤ p.toReal := by
            by_cases htop : p = ⊤
            · subst htop; simp at hp0
            · simpa using ENNReal.toReal_mono htop hp1
          exact (div_le_one hp_pos).2 h1le
      linarith
    have hpt : ∀ x, ‖(h : _ → ℂ) x * ϕ x‖ ≤ M * ‖(h : _ → ℂ) x‖ := fun x ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hϕM x) (norm_nonneg _)
    calc ‖∫ x, (h : _ → ℂ) x * ϕ x ∂ν‖
        ≤ ∫ x, M * ‖(h : _ → ℂ) x‖ ∂ν :=
          norm_integral_le_of_norm_le (hh1.norm.const_mul M) (Eventually.of_forall hpt)
      _ = M * ∫ x, ‖(h : _ → ℂ) x‖ ∂ν := integral_const_mul M _
      _ ≤ M * ((ν Set.univ ^ (1 - 1 / p.toReal)).toReal * ‖h‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hM0
          rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable h),
            ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h), Lp.norm_def]
          have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 (Lp.aestronglyMeasurable h)
          rw [ENNReal.toReal_one, div_one, mul_comm] at hle
          have hfin : ν Set.univ ^ (1 - 1 / p.toReal) * eLpNorm h p ν ≠ ⊤ :=
            ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top ν Set.univ))
              (Lp.eLpNorm_ne_top h)
          exact (ENNReal.toReal_mono hfin hle).trans_eq (ENNReal.toReal_mul)
      _ = (M * (ν Set.univ ^ (1 - 1 / p.toReal)).toReal) * ‖h‖ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun n ↦ (M * (ν Set.univ ^ (1 - 1 / p.toReal)).toReal) * ‖gn n - g‖)
      atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hlim).const_mul
      (M * (ν Set.univ ^ (1 - 1 / p.toReal)).toReal)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  have hsub_ae : (fun x ↦ (gn n : _ → ℂ) x * ϕ x - (g : _ → ℂ) x * ϕ x) =ᵐ[ν]
      fun x ↦ ((gn n - g : Lp ℂ p ν) : _ → ℂ) x * ϕ x := by
    filter_upwards [Lp.coeFn_sub (gn n) g] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [← integral_sub (hint (gn n)) (hint g), integral_congr_ae hsub_ae]
  exact hbound (gn n - g)

/-- Local weak integration by parts for `u ∈ W^{k, p}_loc(Ω; ℂ)` (`1 ≤ p < ∞`) and `|α| ≤ k`
against any compactly supported `ψ ∈ C^{|α|}(Ω; ℂ)` with `tsupport ψ ⊆ Ω`. -/
theorem integral_localWeakMultiDeriv_mul_contDiffOn_compactSupport
    {k : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p k u)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k)
    {ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_diff : ContDiffOn ℝ (MultiIndex.degree α) ψ Ω)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    ∫ x, localWeakMultiDeriv α hα hu x * ψ x =
      (-1 : ℂ) ^ MultiIndex.degree α * ∫ x, u x * coordMultiDeriv α ψ x := by
  have hψ : ContDiff ℝ (MultiIndex.degree α) ψ :=
    contDiff_of_contDiffOn_tsupport_subset hψ_diff hψ_sub
  obtain ⟨χ, hχ, -, hKχ, hχ_cpt, hχ_sub⟩ :=
    hψ_supp.isCompact.exists_contDiff_cutoff Ω.isOpen hψ_sub
  let U : Opens (EuclideanSpace ℝ (Fin N)) :=
    ⟨{x | 0 < χ x}, isOpen_lt continuous_const hχ.continuous⟩
  have hψU : tsupport ψ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦ by
    have h1 : χ x = 1 := interior_subset (hKχ hx)
    change 0 < χ x
    linarith
  have hclU : closure (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ tsupport χ :=
    closure_minimal (fun x (hx : 0 < χ x) ↦ subset_tsupport χ hx.ne') (isClosed_tsupport χ)
  have hU : IsCompactlyContained U Ω :=
    ⟨hχ_cpt.isCompact.of_isClosed_subset isClosed_closure hclU, hclU.trans hχ_sub⟩
  have hμU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤ :=
    ((measure_mono (μ := volume) subset_closure).trans_lt hU.1.measure_lt_top).ne
  have hdψ_sub : tsupport (coordMultiDeriv α ψ) ⊆ (U : Set (EuclideanSpace ℝ (Fin N))) :=
    (tsupport_coordMultiDeriv_subset α ψ).trans hψU
  have hdψ_supp : HasCompactSupport (coordMultiDeriv α ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact
      ((subset_tsupport _).trans (tsupport_coordMultiDeriv_subset α ψ))
  have hdψ_cont : Continuous (coordMultiDeriv α ψ) :=
    continuous_iff_continuousAt.2 fun x ↦
      (contDiffAt_coordMultiDeriv (k := 0) α hψ.contDiffAt (by simp)).continuousAt
  obtain ⟨w, hw⟩ := hu U hU
  have hdw := localWeakMultiDeriv_ae_eq α hα hu hU w hw
  have hlhs_eq : ∫ x, localWeakMultiDeriv α hα hu x * ψ x =
      ∫ x in (U : Set _), (weakMultiDeriv α hα w : _ → ℂ) x * ψ x := by
    rw [← setIntegral_eq_integral_of_tsupport_subset _ hψU]
    exact integral_congr_ae (hdw.mono fun x hx ↦ by dsimp only; rw [hx])
  have hrhs_eq : ∫ x, u x * coordMultiDeriv α ψ x =
      ∫ x in (U : Set _), (ComplexWkp.toLp w : _ → ℂ) x * coordMultiDeriv α ψ x := by
    rw [← setIntegral_eq_integral_of_tsupport_subset _ hdψ_sub]
    exact integral_congr_ae (hw.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hlhs_eq, hrhs_eq]
  obtain ⟨vre, fre, hfre_diff, hfre_ae, hvre_lim⟩ :=
    TauCeti.Wkp.exists_contDiffOn_approximation hp_top k w.re
  obtain ⟨vim, fim, hfim_diff, hfim_ae, hvim_lim⟩ :=
    TauCeti.Wkp.exists_contDiffOn_approximation hp_top k w.im
  let wn : ℕ → ComplexWkp volume U p k := fun n ↦ ⟨vre n, vim n⟩
  let fn : ℕ → EuclideanSpace ℝ (Fin N) → ℂ :=
    fun n x ↦ (fre n x : ℂ) + Complex.I * (fim n x : ℂ)
  have hwn_lim : Tendsto wn atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n ↦ ‖vre n - w.re‖ + ‖vim n - w.im‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hvre_lim).add
        (tendsto_iff_norm_sub_tendsto_zero.1 hvim_lim)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    exact TauCeti.Complexification.norm_le_norm_re_add_norm_im (wn n - w)
  have hfn_diff : ∀ n, ContDiffOn ℝ k (fn n) U := fun n ↦ by
    have hre_c : ContDiffOn ℝ k (fun x ↦ (fre n x : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn ((hfre_diff n).of_le (by simp))
    have him_c : ContDiffOn ℝ k (fun x ↦ (fim n x : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn ((hfim_diff n).of_le (by simp))
    exact hre_c.add (contDiffOn_const.mul him_c)
  have hfn_ae : ∀ n, (ComplexWkp.toLp (wn n) : _ → ℂ) =ᵐ[volume.restrict (U : Set _)] fn n :=
    fun n ↦ by
      filter_upwards [ComplexWkp.toLp_ae_eq (wn n), hfre_ae n, hfim_ae n] with x h1 h2 h3
      rw [h1]
      dsimp only [wn, fn]
      rw [h2, h3]
  have hstep_n : ∀ n,
      ∫ x in (U : Set _), (weakMultiDeriv α hα (wn n) : _ → ℂ) x * ψ x =
        (-1 : ℂ) ^ MultiIndex.degree α *
          ∫ x in (U : Set _), (ComplexWkp.toLp (wn n) : _ → ℂ) x * coordMultiDeriv α ψ x :=
    fun n ↦ by
      have hd_ae := weakMultiDeriv_contDiff_compat α hα (wn n) (hfn_diff n) (hfn_ae n)
      have hl : ∫ x in (U : Set _), (weakMultiDeriv α hα (wn n) : _ → ℂ) x * ψ x =
          ∫ x, coordMultiDeriv α (fn n) x * ψ x :=
        (integral_congr_ae (hd_ae.mono fun x hx ↦ congrArg (· * ψ x) hx)).trans
          (setIntegral_eq_integral_of_tsupport_subset _ hψU)
      have hr : ∫ x in (U : Set _),
            (ComplexWkp.toLp (wn n) : _ → ℂ) x * coordMultiDeriv α ψ x =
          ∫ x, fn n x * coordMultiDeriv α ψ x :=
        (integral_congr_ae ((hfn_ae n).mono fun x hx ↦
            congrArg (· * coordMultiDeriv α ψ x) hx)).trans
          (setIntegral_eq_integral_of_tsupport_subset _ hdψ_sub)
      rw [hl, hr]
      exact integral_contDiff_mul_coordMultiDeriv_compactSupport α
        ((hfn_diff n).of_le (by norm_cast)) hψ hψ_supp hψU
  have hlim_l : Tendsto (fun n ↦ ∫ x in (U : Set _),
        (weakMultiDeriv α hα (wn n) : _ → ℂ) x * ψ x) atTop
      (𝓝 (∫ x in (U : Set _), (weakMultiDeriv α hα w : _ → ℂ) x * ψ x)) :=
    tendsto_setIntegral_mul_of_tendsto_lp hμU hψ.continuous hψ_supp
      (((weakMultiDeriv α hα).continuous.tendsto w).comp hwn_lim)
  have hlim_r : Tendsto (fun n ↦ (-1 : ℂ) ^ MultiIndex.degree α *
        ∫ x in (U : Set _), (ComplexWkp.toLp (wn n) : _ → ℂ) x * coordMultiDeriv α ψ x) atTop
      (𝓝 ((-1 : ℂ) ^ MultiIndex.degree α *
        ∫ x in (U : Set _), (ComplexWkp.toLp w : _ → ℂ) x * coordMultiDeriv α ψ x)) :=
    (tendsto_setIntegral_mul_of_tendsto_lp hμU hdψ_cont hdψ_supp
      ((ComplexWkp.toLp.continuous.tendsto w).comp hwn_lim)).const_mul _
  exact tendsto_nhds_unique hlim_l (by simpa only [← hstep_n] using hlim_r)

end CompactSupportIBP

end HigherOrderElliptic
