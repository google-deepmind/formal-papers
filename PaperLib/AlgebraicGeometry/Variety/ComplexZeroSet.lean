module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Zero Sets and Complements of Complex Multivariate Polynomials

This module establishes the measure-theoretic and topological smallness of zero sets of nonzero
complex multivariate polynomials `p : MvPolynomial σ ℂ`, together with the openness, empty
interior of the zero locus, and path-connectedness of their complements
`{x : σ → ℂ | MvPolynomial.eval x p ≠ 0}`:

1. Complex polynomial evaluation `fun x : σ → ℂ ↦ MvPolynomial.eval x p` is continuous everywhere on
   `σ → ℂ`, and over `[Fintype σ]` it is both `ℂ`-analytic and `ℝ`-analytic on `Set.univ`
   (`MvPolynomial.continuous_eval_complex`, `MvPolynomial.analyticOnNhd_eval_complex`,
   `MvPolynomial.analyticOnNhd_eval_real`).
2. For `[Fintype σ]` (both empty and nonempty `σ`) and `p ≠ 0`, the zero locus
   `{x : σ → ℂ | MvPolynomial.eval x p = 0}` has Lebesgue measure zero
   (`MvPolynomial.volume_setOf_eval_complex_eq_zero`) via Mityagin's Haar-measure zero-set theorem.
3. For any index type `σ` and `p ≠ 0`, `{x : σ → ℂ | MvPolynomial.eval x p = 0}` has empty
   interior (`MvPolynomial.interior_setOf_eval_eq_zero_eq_empty`), while its complement
   `{x : σ → ℂ | MvPolynomial.eval x p ≠ 0}` is open (`MvPolynomial.isOpen_setOf_eval_ne_zero`),
   dense (via `TauCeti`'s `MvPolynomial.dense_setOf_eval_ne_zero`), and path-connected
   (`MvPolynomial.isPathConnected_setOf_eval_ne_zero`).
4. A concrete `Fin 2` witness on `X 0 * X 1 - 1` verifies all conclusions simultaneously.

## Main declarations

* `MvPolynomial.continuous_eval_complex`: continuity of `fun x : σ → ℂ ↦ MvPolynomial.eval x p`.
* `MvPolynomial.analyticOnNhd_eval_complex`, `MvPolynomial.analyticOnNhd_eval_real`: complex and
  real analyticity of complex polynomial evaluation on `Set.univ` over `[Fintype σ]`.
* `MvPolynomial.volume_setOf_eval_complex_eq_zero`: Lebesgue nullity of `{x : σ → ℂ | eval x p = 0}`
  for `p ≠ 0` over `[Fintype σ]`.
* `MvPolynomial.isOpen_setOf_eval_ne_zero`, `MvPolynomial.interior_setOf_eval_eq_zero_eq_empty`:
  openness of the nonvanishing locus and empty interior of the zero locus for `p ≠ 0`.
* `MvPolynomial.isPathConnected_setOf_eval_ne_zero`: path-connectedness of
  `{x : σ → ℂ | MvPolynomial.eval x p ≠ 0}` for `p ≠ 0`.
* `MvPolynomial.complex_hyperbola_zero_set_witness`: concrete `Fin 2` witness for `X 0 * X 1 - 1`.

## References

* Antoine Legat, Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability
  -- Full Version*, arXiv:2110.00126 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Topology

namespace MvPolynomial

/-- Evaluating a complex multivariate polynomial `p : MvPolynomial σ ℂ` is continuous on `σ → ℂ`. -/
theorem continuous_eval_complex {σ : Type*} (p : MvPolynomial σ ℂ) :
    Continuous fun x : σ → ℂ ↦ eval x p :=
  MvPolynomial.continuous_eval p

/-- Over a finite index type `σ`, evaluating `p : MvPolynomial σ ℂ` is `ℂ`-analytic on
`Set.univ`. -/
theorem analyticOnNhd_eval_complex {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    AnalyticOnNhd ℂ (fun x : σ → ℂ ↦ eval x p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using analyticOnNhd_const
  | add p q ihp ihq =>
    intro x hx
    simpa only [map_add] using (ihp x hx).fun_add (ihq x hx)
  | mul_X p j ihp =>
    intro x hx
    have hX : AnalyticAt ℂ (fun y : σ → ℂ ↦ y j) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) j).analyticAt x
    simpa only [map_mul, eval_X] using (ihp x hx).fun_mul hX

/-- Over a finite index type `σ`, evaluating `p : MvPolynomial σ ℂ` is `ℝ`-analytic on
`Set.univ`. -/
theorem analyticOnNhd_eval_real {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    AnalyticOnNhd ℝ (fun x : σ → ℂ ↦ eval x p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using analyticOnNhd_const
  | add p q ihp ihq =>
    intro x hx
    simpa only [map_add] using (ihp x hx).fun_add (ihq x hx)
  | mul_X p j ihp =>
    intro x hx
    have hX : AnalyticAt ℝ (fun y : σ → ℂ ↦ y j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℂ) j).analyticAt x
    simpa only [map_mul, eval_X] using (ihp x hx).fun_mul hX

private lemma exists_eval_ne_zero {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    ∃ x : σ → ℂ, eval x p ≠ 0 := by
  by_contra! hzero
  exact hp (MvPolynomial.funext fun x ↦ by simpa using hzero x)

/-- For a finite index type `σ` and a nonzero complex polynomial `p : MvPolynomial σ ℂ`, the zero
set `{x : σ → ℂ | eval x p = 0}` has Lebesgue measure zero. -/
theorem volume_setOf_eval_complex_eq_zero {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ}
    (hp : p ≠ 0) : (volume : Measure (σ → ℂ)) {x | eval x p = 0} = 0 := by
  have : (volume : Measure (σ → ℂ)).IsAddHaarMeasure := {}
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hp
  have hzero := (analyticOnNhd_eval_real p).measure_setOf_eq_zero (μ := volume)
    isPreconnected_univ ⟨x₀, mem_univ x₀, hx₀⟩
  simpa only [mem_univ, true_and] using hzero

/-- The nonvanishing set `{x : σ → ℂ | eval x p ≠ 0}` of any complex multivariate polynomial is
open in `σ → ℂ`. -/
theorem isOpen_setOf_eval_ne_zero {σ : Type*} (p : MvPolynomial σ ℂ) :
    IsOpen {x : σ → ℂ | eval x p ≠ 0} :=
  isOpen_compl_singleton.preimage (continuous_eval_complex p)

private noncomputable def lineRestrictPoly {σ : Type*} (x y : σ → ℂ) (p : MvPolynomial σ ℂ) :
    Polynomial ℂ :=
  aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X) p

private lemma eval_lineRestrictPoly {σ : Type*} (x y : σ → ℂ) (p : MvPolynomial σ ℂ) (t : ℂ) :
    (lineRestrictPoly x y p).eval t = eval (fun i ↦ x i + t * (y i - x i)) p := by
  have hcomp := AlgHom.congr_fun
    (comp_aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X)
      (Polynomial.aeval t)) p
  simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hcomp
  rw [lineRestrictPoly, hcomp]
  congr 2
  ext i
  simp [mul_comm]

private lemma continuous_complexLine {σ : Type*} (x y : σ → ℂ) :
    Continuous fun t : ℂ ↦ fun i : σ ↦ x i + t * (y i - x i) :=
  continuous_pi fun _ ↦ continuous_const.add (continuous_id.mul continuous_const)

/-- The zero set `{x : σ → ℂ | eval x p = 0}` of a nonzero complex polynomial `p` has empty
interior. -/
theorem interior_setOf_eval_eq_zero_eq_empty {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    interior {x : σ → ℂ | eval x p = 0} = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x₀ hx₀ ↦ ?_
  obtain ⟨y, hy⟩ := exists_eval_ne_zero hp
  let L : ℂ → (σ → ℂ) := fun t i ↦ x₀ i + t * (y i - x₀ i)
  have hopen : IsOpen (L ⁻¹' interior {x : σ → ℂ | eval x p = 0}) :=
    isOpen_interior.preimage (continuous_complexLine x₀ y)
  have h0 : (0 : ℂ) ∈ L ⁻¹' interior {x : σ → ℂ | eval x p = 0} := by
    simpa [L] using hx₀
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let q := lineRestrictPoly x₀ y p
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q ?_
    have hinf : (Set.Ioo (0 : ℝ) r).Infinite := Set.Ioo_infinite hr
    refine (hinf.image (Complex.ofReal_injective.injOn)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    have htball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1] using ht.2
    have hmem : L (t : ℂ) ∈ {x : σ → ℂ | eval x p = 0} := interior_subset (hrsub htball)
    simpa [q, Polynomial.IsRoot, eval_lineRestrictPoly, L] using hmem
  have hq1 : q.eval 1 = 0 := by rw [hq0, Polynomial.eval_zero]
  rw [eval_lineRestrictPoly] at hq1
  exact hy (by simpa using hq1)

/-- The nonvanishing set `{x : σ → ℂ | eval x p ≠ 0}` of a nonzero complex polynomial `p` is
path-connected. -/
theorem isPathConnected_setOf_eval_ne_zero {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) :
    IsPathConnected {x : σ → ℂ | eval x p ≠ 0} := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hp
  refine ⟨x₀, hx₀, fun {y} hy ↦ ?_⟩
  let q := lineRestrictPoly x₀ y p
  have hq_ne : q ≠ 0 := by
    intro h0
    have hq0 : q.eval 0 = 0 := by rw [h0, Polynomial.eval_zero]
    rw [eval_lineRestrictPoly] at hq0
    exact hx₀ (by simpa using hq0)
  let rootsSet : Set ℂ := {t : ℂ | q.eval t = 0}
  have hctbl : rootsSet.Countable := (Polynomial.finite_setOfPred_isRoot hq_ne).countable
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hpc : IsPathConnected rootsSetᶜ := hctbl.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ rootsSetᶜ := by
    change q.eval 0 ≠ 0
    rw [eval_lineRestrictPoly]
    simpa using hx₀
  have h1 : (1 : ℂ) ∈ rootsSetᶜ := by
    change q.eval 1 ≠ 0
    rw [eval_lineRestrictPoly]
    simpa using hy
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 h0 1 h1
  let L : ℂ → (σ → ℂ) := fun t i ↦ x₀ i + t * (y i - x₀ i)
  refine ⟨(γ.map (continuous_complexLine x₀ y)).cast (by ext i; simp) (by ext i; simp),
    fun s ↦ ?_⟩
  have hγs := hγ s
  change q.eval (γ s) ≠ 0 at hγs
  rw [eval_lineRestrictPoly] at hγs
  simpa [L] using hγs

/-- Concrete `Fin 2` witness: the complex hyperbola polynomial `X 0 * X 1 - 1` is nonzero, its
zero set has Lebesgue measure zero and empty interior, and its complement is open, dense, and
path-connected while containing `0` (and its zero locus contains `![1, 1]`). -/
theorem complex_hyperbola_zero_set_witness :
    let p : MvPolynomial (Fin 2) ℂ := X 0 * X 1 - 1
    p ≠ 0 ∧
      (volume : Measure (Fin 2 → ℂ)) {x | eval x p = 0} = 0 ∧
      interior {x : Fin 2 → ℂ | eval x p = 0} = ∅ ∧
      IsOpen {x : Fin 2 → ℂ | eval x p ≠ 0} ∧
      Dense {x : Fin 2 → ℂ | eval x p ≠ 0} ∧
      IsPathConnected {x : Fin 2 → ℂ | eval x p ≠ 0} ∧
      eval ![1, 1] p = 0 ∧
      eval 0 p ≠ 0 := by
  intro p
  have hp : p ≠ 0 := by
    intro h0
    have hval := congrArg (eval (0 : Fin 2 → ℂ)) h0
    simp [p] at hval
  refine ⟨hp, volume_setOf_eval_complex_eq_zero hp, interior_setOf_eval_eq_zero_eq_empty hp,
    isOpen_setOf_eval_ne_zero p, dense_setOf_eval_ne_zero p hp,
    isPathConnected_setOf_eval_ne_zero hp, ?_, ?_⟩
  · simp [p]
  · simp [p]

end MvPolynomial
