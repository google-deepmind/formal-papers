module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousBezout

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Multiprojective Space, Regular Multihomogeneous Systems, and Vandermonde Start Systems

This module constructs the parameter space `MultiHomogSystem r d` of complex multihomogeneous
polynomial systems of multidegree `d : Fin R → Fin K → ℕ` on the product of complex projective
spaces `MultiProj r = ∏ l, ℙ^{r_l}(ℂ)`, develops standard affine charts and chart-independent
regularity of zeros, and constructs an explicit Vandermonde start system
`vandermondeStartSystem r d` whose zeros in `MultiProj r` are all regular and have exact
cardinality `multihomogBezoutBound r d`.

## Main definitions

* `PaperLib.AlgebraicGeometry.MultiHomogExp`: exponent multi-indices of fixed multidegree
  `w : Fin K → ℕ` in homogeneous variable groups of sizes `r l + 1`.
* `PaperLib.AlgebraicGeometry.MultiHomogSystem`: finite-dimensional complex vector space of
  multihomogeneous polynomial systems of multidegree `d : Fin R → Fin K → ℕ`.
* `PaperLib.AlgebraicGeometry.evalMultiHomogPoly`, `PaperLib.AlgebraicGeometry.evalMultiHomog`:
  evaluation of multihomogeneous polynomials and systems.
* `PaperLib.AlgebraicGeometry.UnitSphereProd`, `PaperLib.AlgebraicGeometry.NonzeroTuple`,
  `PaperLib.AlgebraicGeometry.MultiProj`: compact sphere product and multiprojective quotient
  `∏ l, ℙ^{r_l}(ℂ)`.
* `PaperLib.AlgebraicGeometry.chartLift`, `PaperLib.AlgebraicGeometry.chartPoint`,
  `PaperLib.AlgebraicGeometry.chartEval`: standard affine charts on `MultiProj r`.
* `PaperLib.AlgebraicGeometry.IsMultiProjZero`, `PaperLib.AlgebraicGeometry.IsRegularMultiProjZero`,
  `PaperLib.AlgebraicGeometry.RegularMultiHomogSystems`: zeros, regular zeros, and regular systems.
* `PaperLib.AlgebraicGeometry.vandermondeStartSystem`: explicit factorized start system with
  distinct positive integer evaluation nodes.

## Main results

* `PaperLib.AlgebraicGeometry.evalMultiHomogPoly_smul`: multihomogeneity scaling identity.
* `PaperLib.AlgebraicGeometry.surjective_fderiv_chartEval_iff_of_chartPoint_eq`: chart independence
  of Jacobian surjectivity at a multiprojective zero.
* `PaperLib.AlgebraicGeometry.vandermondeStartSystem_mem_regular`: the Vandermonde start system is
  regular whenever `R = ∑ l, r l`.
* `PaperLib.AlgebraicGeometry.ncard_multiProjZeroSet_vandermondeStartSystem`: the multiprojective
  zero set of `vandermondeStartSystem r d` is finite of exact cardinality
  `multihomogBezoutBound r d`.

## References

* A. Morgan and A. Sommese, *"A homotopy for solving general polynomial systems that respects
  m-homogeneous structures"*, Applied Mathematics and Computation **24**(2) (1987), 101–113,
  `doi:10.1016/0096-3003(87)90062-2`.
* A. J. Sommese and C. W. Wampler, *The Numerical Solution of Systems of Polynomials Arising in
  Engineering and Science*, World Scientific, 2005, Chapter 8.
* Karthik Sheshadri, *A short proof of a quadratic lower bound on the border determinantal
  complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human exposition*,
  arXiv:2606.11090 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace AlgebraicGeometry

open scoped Topology ContDiff

/-! ### 1. Multihomogeneous exponents, systems, and multiprojective space -/

section MultiprojectiveSpace

/-- A multihomogeneous exponent of multidegree `w : Fin K → ℕ` in homogeneous variable groups of
sizes `r l + 1`. -/
@[ext]
structure MultiHomogExp {K : ℕ} (r w : Fin K → ℕ) where
  /-- Coordinate exponent `exp l v` of variable `(l, v)` (bounded by `w l`). -/
  exp : ∀ l : Fin K, Fin (r l + 1) → Fin (w l + 1)
  /-- Total degree in each variable group `l` equals `w l`. -/
  sum_eq : ∀ l : Fin K, ∑ v : Fin (r l + 1), (exp l v : ℕ) = w l

instance {K : ℕ} {r w : Fin K → ℕ} : DecidableEq (MultiHomogExp r w) := fun a b ↦
  decidable_of_iff (a.exp = b.exp) (by cases a; cases b; simp)

instance {K : ℕ} (r w : Fin K → ℕ) : Fintype (MultiHomogExp r w) :=
  Fintype.ofEquiv
    {e : ∀ l : Fin K, Fin (r l + 1) → Fin (w l + 1) //
      ∀ l : Fin K, ∑ v : Fin (r l + 1), (e l v : ℕ) = w l}
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, he⟩
      invFun := fun e ↦ ⟨e.exp, e.sum_eq⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The finite-dimensional complex vector space of multihomogeneous polynomial systems of
multidegree `d : Fin R → Fin K → ℕ` in homogeneous variable groups of sizes `r l + 1`. -/
abbrev MultiHomogSystem {K R : ℕ} (r : Fin K → ℕ) (d : Fin R → Fin K → ℕ) : Type :=
  ∀ j : Fin R, MultiHomogExp r (d j) → ℂ

/-- Evaluation of a single multihomogeneous polynomial `g : MultiHomogExp r w → ℂ` at homogeneous
coordinates `z : ∀ l, Fin (r l + 1) → ℂ`. -/
def evalMultiHomogPoly {K : ℕ} {r w : Fin K → ℕ} (g : MultiHomogExp r w → ℂ)
    (z : ∀ l : Fin K, Fin (r l + 1) → ℂ) : ℂ :=
  ∑ e : MultiHomogExp r w, g e * ∏ l : Fin K, ∏ v : Fin (r l + 1), (z l v) ^ (e.exp l v : ℕ)

theorem evalMultiHomogPoly_eq_sum {K : ℕ} {r w : Fin K → ℕ} (g : MultiHomogExp r w → ℂ)
    (z : ∀ l : Fin K, Fin (r l + 1) → ℂ) :
    evalMultiHomogPoly g z =
      ∑ e : MultiHomogExp r w, g e * ∏ l : Fin K, ∏ v : Fin (r l + 1), (z l v) ^ (e.exp l v : ℕ) :=
  by unfold evalMultiHomogPoly; rfl

/-- Evaluation of a multihomogeneous system `G : MultiHomogSystem r d` at homogeneous
coordinates. -/
def evalMultiHomog {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (z : ∀ l : Fin K, Fin (r l + 1) → ℂ) (j : Fin R) : ℂ :=
  evalMultiHomogPoly (G j) z

theorem evalMultiHomog_eq {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (z : ∀ l : Fin K, Fin (r l + 1) → ℂ) (j : Fin R) :
    evalMultiHomog G z j = evalMultiHomogPoly (G j) z := by
  unfold evalMultiHomog; rfl

/-- Multihomogeneity scaling identity: scaling variable group `l` by `c l` multiplies
`evalMultiHomogPoly g z` by `∏ l, (c l) ^ (w l)`. -/
theorem evalMultiHomogPoly_smul {K : ℕ} {r w : Fin K → ℕ} (g : MultiHomogExp r w → ℂ)
    (c : Fin K → ℂ) (z : ∀ l : Fin K, Fin (r l + 1) → ℂ) :
    evalMultiHomogPoly g (fun l ↦ c l • z l) =
      (∏ l : Fin K, (c l) ^ (w l)) * evalMultiHomogPoly g z := by
  unfold evalMultiHomogPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hprod :
      (∏ l : Fin K, ∏ v : Fin (r l + 1), (c l * z l v) ^ (e.exp l v : ℕ)) =
        (∏ l : Fin K, (c l) ^ (w l)) *
          ∏ l : Fin K, ∏ v : Fin (r l + 1), (z l v) ^ (e.exp l v : ℕ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e.sum_eq l]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  ring

/-- Multihomogeneity scaling identity for a full system `G`. -/
theorem evalMultiHomog_smul {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (c : Fin K → ℂ) (z : ∀ l : Fin K, Fin (r l + 1) → ℂ) (j : Fin R) :
    evalMultiHomog G (fun l ↦ c l • z l) j =
      (∏ l : Fin K, (c l) ^ (d j l)) * evalMultiHomog G z j :=
  evalMultiHomogPoly_smul (G j) c z

/-- Product of unit spheres `∏ l, S(0, 1) ⊂ ∏ l, ℂ^{r_l + 1}` (automatically compact). -/
abbrev UnitSphereProd {K : ℕ} (r : Fin K → ℕ) : Type :=
  ∀ l : Fin K, Metric.sphere (0 : Fin (r l + 1) → ℂ) 1

/-- Product of punctured coordinate spaces `∏ l, (ℂ^{r_l + 1} \ {0})`. -/
abbrev NonzeroTuple {K : ℕ} (r : Fin K → ℕ) : Type :=
  ∀ l : Fin K, {w : Fin (r l + 1) → ℂ // w ≠ 0}

/-- Inclusion of `UnitSphereProd r` into `NonzeroTuple r`. -/
def sphereToNonzero {K : ℕ} {r : Fin K → ℕ} (u : UnitSphereProd r) : NonzeroTuple r :=
  fun l ↦ ⟨(u l).val, fun h0 ↦ by
    have hnorm : ‖(u l).val‖ = 1 := by
      rw [← dist_zero_right]
      exact Metric.mem_sphere.mp (u l).property
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm⟩

theorem sphereToNonzero_val {K : ℕ} {r : Fin K → ℕ} (u : UnitSphereProd r) (l : Fin K) :
    (sphereToNonzero u l).val = (u l).val := by
  unfold sphereToNonzero; rfl

/-- Projective scaling equivalence on `NonzeroTuple r`. -/
def multiProjSetoid {K : ℕ} (r : Fin K → ℕ) : Setoid (NonzeroTuple r) where
  r z₁ z₂ := ∀ l : Fin K, ∃ c : ℂ, c ≠ 0 ∧ (z₂ l).val = c • (z₁ l).val
  iseqv :=
    { refl := fun z l ↦ ⟨1, one_ne_zero, by simp⟩
      symm := fun h l ↦ by
        obtain ⟨c, hc, heq⟩ := h l
        exact ⟨c⁻¹, inv_ne_zero hc, by rw [heq, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
      trans := fun h₁₂ h₂₃ l ↦ by
        obtain ⟨c₁, hc₁, heq₁⟩ := h₁₂ l
        obtain ⟨c₂, hc₂, heq₂⟩ := h₂₃ l
        exact ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, by rw [heq₂, heq₁, mul_smul]⟩ }

/-- The complex multiprojective space `∏ l, ℙ^{r_l}(ℂ)` as the projective quotient of
`NonzeroTuple r`. -/
def MultiProj {K : ℕ} (r : Fin K → ℕ) : Type :=
  Quotient (multiProjSetoid r)

/-- Canonical quotient projection `NonzeroTuple r → MultiProj r`. -/
def toMultiProj {K : ℕ} {r : Fin K → ℕ} (z : NonzeroTuple r) : MultiProj r :=
  Quotient.mk (multiProjSetoid r) z

theorem toMultiProj_eq_iff {K : ℕ} {r : Fin K → ℕ} (z₁ z₂ : NonzeroTuple r) :
    toMultiProj z₁ = toMultiProj z₂ ↔
      ∀ l : Fin K, ∃ c : ℂ, c ≠ 0 ∧ (z₂ l).val = c • (z₁ l).val := by
  unfold toMultiProj
  exact Quotient.eq (r := multiProjSetoid r)

/-- Every point of `MultiProj r` admits a representative on the compact sphere product
`UnitSphereProd r`. -/
theorem exists_unitSphereProd_rep {K : ℕ} {r : Fin K → ℕ} (p : MultiProj r) :
    ∃ u : UnitSphereProd r, toMultiProj (sphereToNonzero u) = p := by
  induction p using Quotient.inductionOn with
  | h z =>
    let u : UnitSphereProd r := fun l ↦
      ⟨((‖(z l).val‖ : ℂ)⁻¹) • (z l).val, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr
              (z l).property)]⟩
    refine ⟨u, Quotient.sound fun l ↦ ?_⟩
    have hc : (‖(z l).val‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (z l).property)
    refine ⟨(‖(z l).val‖ : ℂ), hc, ?_⟩
    ext v
    simp [sphereToNonzero, u, mul_inv_cancel_left₀ hc]

/-- Predicate asserting that `p : MultiProj r` is a common zero of the multihomogeneous system
`G : MultiHomogSystem r d`. -/
def IsMultiProjZero {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (p : MultiProj r) : Prop :=
  Quotient.liftOn p (fun z ↦ ∀ j : Fin R, evalMultiHomog G (fun l ↦ (z l).val) j = 0)
    fun z₁ z₂ h ↦ propext <| by
      choose c hc heq using h
      have hfun : (fun l ↦ (z₂ l).val) = fun l ↦ c l • (z₁ l).val := funext heq
      rw [hfun]
      constructor <;> intro hz j
      · rw [evalMultiHomog_smul, hz j, mul_zero]
      · have h0 := hz j
        rw [evalMultiHomog_smul] at h0
        have hprod_ne : (∏ l : Fin K, (c l) ^ (d j l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero _ (hc l)
        exact (mul_eq_zero.mp h0).resolve_left hprod_ne

/-- Characterization of `IsMultiProjZero` on a representative `z : NonzeroTuple r`. -/
theorem isMultiProjZero_toMultiProj_iff {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (z : NonzeroTuple r) :
    IsMultiProjZero G (toMultiProj z) ↔ ∀ j : Fin R, evalMultiHomog G (fun l ↦ (z l).val) j = 0 :=
  Iff.rfl

/-- The multiprojective zero locus of `G : MultiHomogSystem r d`. -/
def multiProjZeroSet {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) : Set (MultiProj r) :=
  {p | IsMultiProjZero G p}

theorem mem_multiProjZeroSet_iff {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (p : MultiProj r) :
    p ∈ multiProjZeroSet G ↔ IsMultiProjZero G p := by
  unfold multiProjZeroSet; rfl

end MultiprojectiveSpace

/-! ### 2. Standard affine charts and chart-independent regularity -/

section ChartsAndRegularity

/-- Index selecting one nonvanishing coordinate in each projective factor `ℙ^{r_l}(ℂ)`. -/
abbrev MultiProjChart {K : ℕ} (r : Fin K → ℕ) : Type :=
  ∀ l : Fin K, Fin (r l + 1)

/-- Standard affine chart lift placing `1` at coordinate `idx l` in group `l` and inserting the
affine coordinates `x ⟨l, ·⟩` in the remaining positions. -/
def chartLift {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (l : Fin K) : Fin (r l + 1) → ℂ :=
  (idx l).insertNth (1 : ℂ) (fun v : Fin (r l) ↦ x ⟨l, v⟩)

@[simp]
theorem chartLift_apply_same {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (l : Fin K) :
    chartLift idx x l (idx l) = 1 :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℂ) (idx l) (1 : ℂ) (fun v : Fin (r l) ↦ x ⟨l, v⟩)

@[simp]
theorem chartLift_apply_succAbove {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (l : Fin K) (v : Fin (r l)) :
    chartLift idx x l ((idx l).succAbove v) = x ⟨l, v⟩ :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℂ) (idx l) (1 : ℂ) (fun w : Fin (r l) ↦ x ⟨l, w⟩) v

theorem chartLift_ne_zero {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (l : Fin K) :
    chartLift idx x l ≠ 0 := fun h0 ↦ by
  have h1 := congrFun h0 (idx l)
  rw [chartLift_apply_same] at h1
  exact one_ne_zero h1

/-- Nonzero-tuple version of `chartLift`. -/
def chartNonzero {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) : NonzeroTuple r :=
  fun l ↦ ⟨chartLift idx x l, chartLift_ne_zero idx x l⟩

theorem chartNonzero_val {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (l : Fin K) :
    (chartNonzero idx x l).val = chartLift idx x l := by
  unfold chartNonzero; rfl

/-- Multiprojective point represented by affine coordinates `x` in chart `idx`. -/
def chartPoint {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) : MultiProj r :=
  toMultiProj (chartNonzero idx x)

theorem chartPoint_eq_toMultiProj {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) :
    chartPoint idx x = toMultiProj (chartNonzero idx x) := by
  unfold chartPoint; rfl

/-- Each standard affine chart `chartPoint idx` is injective. -/
theorem chartPoint_injective {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r) :
    Function.Injective (chartPoint idx) := by
  intro x y hxy
  have heq := Quotient.exact hxy
  ext ⟨l, v⟩
  obtain ⟨c, _, hc⟩ := heq l
  have hc1 : c = 1 := by
    have h0 := congrFun hc (idx l)
    simpa [chartNonzero] using h0.symm
  subst hc1
  have hv := congrFun hc ((idx l).succAbove v)
  simpa [chartNonzero] using hv.symm

/-- Every point of `MultiProj r` lies in some standard affine chart. -/
theorem exists_chartPoint_eq {K : ℕ} {r : Fin K → ℕ} (p : MultiProj r) :
    ∃ (idx : MultiProjChart r) (x : (Σ l : Fin K, Fin (r l)) → ℂ), chartPoint idx x = p := by
  induction p using Quotient.inductionOn with
  | h z =>
    have hne : ∀ l : Fin K, ∃ i : Fin (r l + 1), (z l).val i ≠ 0 := fun l ↦ by
      by_contra hall
      push Not at hall
      exact (z l).property (funext hall)
    choose idx hidx using hne
    let x : (Σ l : Fin K, Fin (r l)) → ℂ :=
      fun ⟨l, v⟩ ↦ ((z l).val (idx l))⁻¹ * (z l).val ((idx l).succAbove v)
    refine ⟨idx, x, Quotient.sound fun l ↦ ?_⟩
    refine ⟨(z l).val (idx l), hidx l, ?_⟩
    ext i
    refine Fin.succAboveCases (idx l) ?_ ?_ i
    · simp [chartNonzero]
    · intro v
      simp [chartNonzero, x, mul_inv_cancel_left₀ (hidx l)]

/-- Evaluation of a multihomogeneous system `G` in affine chart `idx`. -/
def chartEval {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) : Fin R → ℂ :=
  evalMultiHomog G (chartLift idx x)

theorem chartEval_eq {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (idx : MultiProjChart r)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (j : Fin R) :
    chartEval G idx x j = evalMultiHomog G (chartLift idx x) j := by
  unfold chartEval; rfl

theorem isMultiProjZero_chartPoint_iff {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (idx : MultiProjChart r) (x : (Σ l : Fin K, Fin (r l)) → ℂ) :
    IsMultiProjZero G (chartPoint idx x) ↔ chartEval G idx x = 0 := by
  rw [chartPoint, isMultiProjZero_toMultiProj_iff, funext_iff]
  rfl

/-- `chartLift idx · l v` is complex `C^∞` in the affine coordinates. -/
theorem contDiff_chartLift_coord {K : ℕ} {r : Fin K → ℕ} (idx : MultiProjChart r)
    (l : Fin K) (i : Fin (r l + 1)) :
    ContDiff ℂ ∞ (fun x : (Σ m : Fin K, Fin (r m)) → ℂ ↦ chartLift idx x l i) := by
  refine Fin.succAboveCases (idx l) ?_ ?_ i
  · have hfn : (fun x : (Σ m : Fin K, Fin (r m)) → ℂ ↦ chartLift idx x l (idx l)) =
        fun _ ↦ 1 := funext fun x ↦ chartLift_apply_same idx x l
    rw [hfn]
    exact contDiff_const
  · intro v
    have hfn :
        (fun x : (Σ m : Fin K, Fin (r m)) → ℂ ↦ chartLift idx x l ((idx l).succAbove v)) =
          fun x ↦ x ⟨l, v⟩ := funext fun x ↦ chartLift_apply_succAbove idx x l v
    rw [hfn]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Σ m : Fin K, Fin (r m) ↦ ℂ)
      ⟨l, v⟩).contDiff

private lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ s, ContDiff ℂ ∞ (f i)) :
    ContDiff ℂ ∞ (fun y ↦ ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℂ))
  | insert a s ha ih =>
    have hfn : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Chart evaluation `chartEval G idx` is complex `C^∞`. -/
theorem contDiff_chartEval {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (idx : MultiProjChart r) :
    ContDiff ℂ ∞ (chartEval G idx) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  unfold chartEval evalMultiHomog evalMultiHomogPoly
  refine ContDiff.sum fun e _ ↦ contDiff_const.mul ?_
  refine contDiff_finset_prod Finset.univ _ fun l _ ↦
    contDiff_finset_prod Finset.univ _ fun i _ ↦ (contDiff_chartLift_coord idx l i).pow _

private lemma differentiableAt_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sigma_fin_ext {α : Type*} {n : α → ℕ} {x y : Σ a, Fin (n a)}
    (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨a, ⟨i, hi⟩⟩
  rcases y with ⟨b, ⟨j, hj⟩⟩
  dsimp at h1 h2
  subst h1
  subst h2
  rfl

/-- **Chart independence of Jacobian surjectivity at a zero**: if `chartPoint idx₁ x₁ =
chartPoint idx₂ x₂` and `chartEval G idx₁ x₁ = 0`, then `fderiv ℂ (chartEval G idx₁) x₁` is
surjective if and only if `fderiv ℂ (chartEval G idx₂) x₂` is surjective. -/
theorem surjective_fderiv_chartEval_iff_of_chartPoint_eq {K R : ℕ} {r : Fin K → ℕ}
    {d : Fin R → Fin K → ℕ} (G : MultiHomogSystem r d)
    {idx₁ idx₂ : MultiProjChart r} {x₁ x₂ : (Σ l : Fin K, Fin (r l)) → ℂ}
    (hpt : chartPoint idx₁ x₁ = chartPoint idx₂ x₂) (hzero : chartEval G idx₁ x₁ = 0) :
    Function.Surjective (fderiv ℂ (chartEval G idx₁) x₁) ↔
      Function.Surjective (fderiv ℂ (chartEval G idx₂) x₂) := by
  have himp : ∀ (i₁ i₂ : MultiProjChart r) (y₁ y₂ : (Σ l : Fin K, Fin (r l)) → ℂ),
      chartPoint i₁ y₁ = chartPoint i₂ y₂ → chartEval G i₁ y₁ = 0 →
      Function.Surjective (fderiv ℂ (chartEval G i₁) y₁) →
      Function.Surjective (fderiv ℂ (chartEval G i₂) y₂) := by
    intro i₁ i₂ y₁ y₂ hyeq hy0 hsurj
    have hrel := Quotient.exact hyeq
    choose c hc hceq using hrel
    have hcoord_ne : ∀ l : Fin K, chartLift i₁ y₁ l (i₂ l) ≠ 0 := fun l ↦ by
      have h := congrFun (hceq l) (i₂ l)
      simp only [chartNonzero, Pi.smul_apply, smul_eq_mul, chartLift_apply_same] at h
      intro h0
      rw [h0, mul_zero] at h
      exact one_ne_zero h
    have hy₂_eq : ∀ l v, y₂ ⟨l, v⟩ = (chartLift i₁ y₁ l (i₂ l))⁻¹ *
        chartLift i₁ y₁ l ((i₂ l).succAbove v) := fun l v ↦ by
      have h1 := congrFun (hceq l) (i₂ l)
      simp only [chartNonzero, Pi.smul_apply, smul_eq_mul, chartLift_apply_same] at h1
      have h2 := congrFun (hceq l) ((i₂ l).succAbove v)
      simp only [chartNonzero, Pi.smul_apply, smul_eq_mul, chartLift_apply_succAbove] at h2
      have hcinv : c l = (chartLift i₁ y₁ l (i₂ l))⁻¹ := by
        have := congrArg (· * (chartLift i₁ y₁ l (i₂ l))⁻¹) h1
        simpa [mul_assoc, mul_inv_cancel₀ (hcoord_ne l)] using this.symm
      rw [h2, hcinv]
    -- Define the local transition map `φ : y ↦ chart i₂ coords of chartLift i₁ y`.
    let φ : ((Σ l : Fin K, Fin (r l)) → ℂ) → ((Σ l : Fin K, Fin (r l)) → ℂ) :=
      fun y ⟨l, v⟩ ↦ (chartLift i₁ y l (i₂ l))⁻¹ * chartLift i₁ y l ((i₂ l).succAbove v)
    have hφy₁ : φ y₁ = y₂ := by
      ext ⟨l, v⟩
      exact (hy₂_eq l v).symm
    have hφ_diff : DifferentiableAt ℂ φ y₁ := by
      refine differentiableAt_pi.mpr fun ⟨l, v⟩ ↦ ?_
      exact (((contDiff_chartLift_coord i₁ l (i₂ l)).differentiable (by simp) y₁).inv
        (hcoord_ne l)).mul
        ((contDiff_chartLift_coord i₁ l ((i₂ l).succAbove v)).differentiable (by simp) y₁)
    -- On the open neighborhood `{y | ∀ l, chartLift i₁ y l (i₂ l) ≠ 0}`,
    -- `chartEval G i₁ y j = scale(y, j) * chartEval G i₂ (φ y) j`.
    let scale : ((Σ l : Fin K, Fin (r l)) → ℂ) → Fin R → ℂ :=
      fun y j ↦ ∏ l : Fin K, (chartLift i₁ y l (i₂ l)) ^ (d j l)
    have hscale_ne : ∀ j : Fin R, scale y₁ j ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ pow_ne_zero _ (hcoord_ne l)
    have hscale_diff : ∀ j : Fin R, DifferentiableAt ℂ (fun y ↦ scale y j) y₁ := fun j ↦
      differentiableAt_finset_prod Finset.univ
        (fun l y ↦ (chartLift i₁ y l (i₂ l)) ^ (d j l)) y₁ fun l _ ↦
          ((contDiff_chartLift_coord i₁ l (i₂ l)).pow _).differentiable (by simp) y₁
    have hopen : IsOpen {y : (Σ l : Fin K, Fin (r l)) → ℂ | ∀ l : Fin K,
        chartLift i₁ y l (i₂ l) ≠ 0} := by
      have : {y : (Σ l : Fin K, Fin (r l)) → ℂ | ∀ l : Fin K, chartLift i₁ y l (i₂ l) ≠ 0} =
          ⋂ l : Fin K, (fun y ↦ chartLift i₁ y l (i₂ l)) ⁻¹' {0}ᶜ := by
        ext y; simp
      rw [this]
      exact isOpen_iInter_of_finite fun l ↦
        isOpen_compl_singleton.preimage (contDiff_chartLift_coord i₁ l (i₂ l)).continuous
    have hev : ∀ j : Fin R,
        (fun y ↦ chartEval G i₁ y j) =ᶠ[𝓝 y₁] fun y ↦ scale y j * chartEval G i₂ (φ y) j := by
      intro j
      filter_upwards [hopen.mem_nhds hcoord_ne] with y hy
      have hlift_eq : chartLift i₁ y =
          fun l ↦ (chartLift i₁ y l (i₂ l)) • chartLift i₂ (φ y) l := by
        ext l k
        refine Fin.succAboveCases (i₂ l) ?_ ?_ k
        · simp
        · intro v
          simp [φ, mul_inv_cancel_left₀ (hy l)]
      change evalMultiHomog G (chartLift i₁ y) j = _
      rw [hlift_eq, evalMultiHomog_smul]
      rfl
    have hy₂_zero : chartEval G i₂ y₂ = 0 := by
      rw [← isMultiProjZero_chartPoint_iff, ← hyeq, isMultiProjZero_chartPoint_iff]
      exact hy0
    -- Differentiate the factored identity at `y₁`, where `chartEval G i₂ (φ y₁) = 0`.
    have hderiv_j : ∀ (j : Fin R) (v : (Σ l : Fin K, Fin (r l)) → ℂ),
        fderiv ℂ (chartEval G i₁) y₁ v j =
          scale y₁ j * fderiv ℂ (chartEval G i₂) y₂ (fderiv ℂ φ y₁ v) j := by
      intro j v
      have h1 : HasFDerivAt (fun y ↦ chartEval G i₁ y j)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
            (fderiv ℂ (chartEval G i₁) y₁)) y₁ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).hasFDerivAt.comp y₁
          ((contDiff_chartEval G i₁).differentiable (by simp) y₁).hasFDerivAt
      have h2 : HasFDerivAt (fun y ↦ chartEval G i₂ (φ y) j)
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
            (fderiv ℂ (chartEval G i₂) y₂)).comp (fderiv ℂ φ y₁)) y₁ := by
        have hce : HasFDerivAt (chartEval G i₂) (fderiv ℂ (chartEval G i₂) y₂) (φ y₁) := by
          rw [hφy₁]
          exact ((contDiff_chartEval G i₂).differentiable (by simp) y₂).hasFDerivAt
        have hcomp := hce.comp y₁ hφ_diff.hasFDerivAt
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).hasFDerivAt.comp
          y₁ hcomp
      have hmul := (hscale_diff j).hasFDerivAt.mul h2
      have hmul' : HasFDerivAt (fun y ↦ chartEval G i₁ y j)
          (scale y₁ j • (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
            (fderiv ℂ (chartEval G i₂) y₂)).comp (fderiv ℂ φ y₁))) y₁ := by
        have h0val : chartEval G i₂ (φ y₁) j = 0 := by rw [hφy₁, hy₂_zero]; rfl
        have hsimpl :
            scale y₁ j • (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
              (fderiv ℂ (chartEval G i₂) y₂)).comp (fderiv ℂ φ y₁)) +
            chartEval G i₂ (φ y₁) j • fderiv ℂ (fun y ↦ scale y j) y₁ =
            scale y₁ j • (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
              (fderiv ℂ (chartEval G i₂) y₂)).comp (fderiv ℂ φ y₁)) := by
          rw [h0val, zero_smul, add_zero]
        rw [← hsimpl]
        exact hmul.congr_of_eventuallyEq (hev j)
      have heq_f := h1.unique hmul'
      exact congrArg (fun L : ((Σ l : Fin K, Fin (r l)) → ℂ) →L[ℂ] ℂ ↦ L v) heq_f
    intro w
    obtain ⟨v, hv⟩ := hsurj (fun j ↦ scale y₁ j * w j)
    refine ⟨fderiv ℂ φ y₁ v, ?_⟩
    ext j
    have hvj := congrFun hv j
    rw [hderiv_j j v] at hvj
    exact mul_left_cancel₀ (hscale_ne j) hvj
  exact ⟨himp idx₁ idx₂ x₁ x₂ hpt hzero,
    himp idx₂ idx₁ x₂ x₁ hpt.symm ((isMultiProjZero_chartPoint_iff G idx₂ x₂).mp
      (hpt ▸ (isMultiProjZero_chartPoint_iff G idx₁ x₁).mpr hzero))⟩

/-- A multiprojective zero `p` of `G` is regular if the complex Jacobian of `chartEval G idx` is
surjective in every (equivalently, some) standard affine chart containing `p`. -/
def IsRegularMultiProjZero {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (p : MultiProj r) : Prop :=
  IsMultiProjZero G p ∧
    ∀ (idx : MultiProjChart r) (x : (Σ l : Fin K, Fin (r l)) → ℂ),
      chartPoint idx x = p → Function.Surjective (fderiv ℂ (chartEval G idx) x)

/-- To check `IsRegularMultiProjZero G (chartPoint idx x)`, it suffices to check `chartEval G idx x
= 0` and surjectivity of `fderiv ℂ (chartEval G idx) x` in that single chart. -/
theorem isRegularMultiProjZero_chartPoint_iff {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) (idx : MultiProjChart r) (x : (Σ l : Fin K, Fin (r l)) → ℂ) :
    IsRegularMultiProjZero G (chartPoint idx x) ↔
      chartEval G idx x = 0 ∧ Function.Surjective (fderiv ℂ (chartEval G idx) x) := by
  constructor
  · intro ⟨hz, hreg⟩
    exact ⟨(isMultiProjZero_chartPoint_iff G idx x).mp hz, hreg idx x rfl⟩
  · intro ⟨hz, hsurj⟩
    refine ⟨(isMultiProjZero_chartPoint_iff G idx x).mpr hz, fun idx' x' hpt ↦ ?_⟩
    exact (surjective_fderiv_chartEval_iff_of_chartPoint_eq G hpt.symm hz).mp hsurj

/-- The set of regular multihomogeneous systems: those for which every zero in `MultiProj r` is
regular. -/
def RegularMultiHomogSystems {K R : ℕ} (r : Fin K → ℕ) (d : Fin R → Fin K → ℕ) :
    Set (MultiHomogSystem r d) :=
  {G | ∀ p : MultiProj r, IsMultiProjZero G p → IsRegularMultiProjZero G p}

theorem mem_regularMultiHomogSystems_iff {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (G : MultiHomogSystem r d) :
    G ∈ RegularMultiHomogSystems r d ↔
      ∀ p : MultiProj r, IsMultiProjZero G p → IsRegularMultiProjZero G p := by
  unfold RegularMultiHomogSystems; rfl

end ChartsAndRegularity

/-! ### 3. Explicit Vandermonde start system and exact Bézout zero count -/

section VandermondeStartSystem

private def startNodeNat {K R : ℕ} (d : Fin R → Fin K → ℕ)
    (j : Fin R) (l : Fin K) (a : Fin (d j l)) : ℕ :=
  let D : ℕ := 1 + Finset.univ.sup fun j' : Fin R ↦ Finset.univ.sup fun l' : Fin K ↦ d j' l'
  1 + (j.val * (K + 1) + l.val) * D + a.val

private lemma startNodeNat_pos {K R : ℕ} (d : Fin R → Fin K → ℕ)
    (j : Fin R) (l : Fin K) (a : Fin (d j l)) :
    0 < startNodeNat d j l a := by
  simp only [startNodeNat]
  omega

private lemma startNodeNat_inj {K R : ℕ} (d : Fin R → Fin K → ℕ)
    {j₁ j₂ : Fin R} {l₁ l₂ : Fin K} {a₁ : Fin (d j₁ l₁)} {a₂ : Fin (d j₂ l₂)}
    (heq : startNodeNat d j₁ l₁ a₁ = startNodeNat d j₂ l₂ a₂) :
    j₁ = j₂ ∧ l₁ = l₂ ∧ a₁.val = a₂.val := by
  set D : ℕ := 1 + Finset.univ.sup fun j' : Fin R ↦ Finset.univ.sup fun l' : Fin K ↦ d j' l'
  have ha₁ : a₁.val < D := by
    have h1 : d j₁ l₁ ≤ Finset.univ.sup fun l' : Fin K ↦ d j₁ l' :=
      Finset.le_sup (f := fun l' : Fin K ↦ d j₁ l') (Finset.mem_univ l₁)
    have h2 : (Finset.univ.sup fun l' : Fin K ↦ d j₁ l') ≤
        Finset.univ.sup fun j' : Fin R ↦ Finset.univ.sup fun l' : Fin K ↦ d j' l' :=
      Finset.le_sup (f := fun j' : Fin R ↦ Finset.univ.sup fun l' : Fin K ↦ d j' l')
        (Finset.mem_univ j₁)
    have := a₁.isLt
    omega
  have ha₂ : a₂.val < D := by
    have h1 : d j₂ l₂ ≤ Finset.univ.sup fun l' : Fin K ↦ d j₂ l' :=
      Finset.le_sup (f := fun l' : Fin K ↦ d j₂ l') (Finset.mem_univ l₂)
    have h2 : (Finset.univ.sup fun l' : Fin K ↦ d j₂ l') ≤
        Finset.univ.sup fun j' : Fin R ↦ Finset.univ.sup fun l' : Fin K ↦ d j' l' :=
      Finset.le_sup (f := fun j' : Fin R ↦ Finset.univ.sup fun l' : Fin K ↦ d j' l')
        (Finset.mem_univ j₂)
    have := a₂.isLt
    omega
  have heq' : D * (j₁.val * (K + 1) + l₁.val) + a₁.val =
      D * (j₂.val * (K + 1) + l₂.val) + a₂.val := by
    simp only [startNodeNat] at heq
    have : 1 + (j₁.val * (K + 1) + l₁.val) * D + a₁.val =
        1 + (j₂.val * (K + 1) + l₂.val) * D + a₂.val := heq
    rw [mul_comm D, mul_comm D]
    omega
  have hdiv : j₁.val * (K + 1) + l₁.val = j₂.val * (K + 1) + l₂.val := by
    have h1 := congrArg (· / D) heq'
    have hD : 0 < D := by omega
    rw [Nat.mul_add_div hD, Nat.mul_add_div hD, Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂] at h1
    omega
  have ha_eq : a₁.val = a₂.val := by
    rw [hdiv] at heq'
    omega
  have hl₁ : l₁.val < K + 1 := Nat.lt_succ_of_lt l₁.isLt
  have hl₂ : l₂.val < K + 1 := Nat.lt_succ_of_lt l₂.isLt
  have hdiv' : (K + 1) * j₁.val + l₁.val = (K + 1) * j₂.val + l₂.val := by
    rw [mul_comm (K + 1), mul_comm (K + 1)]
    exact hdiv
  have hj_eq : j₁.val = j₂.val := by
    have h1 := congrArg (· / (K + 1)) hdiv'
    have hK : 0 < K + 1 := Nat.succ_pos K
    rw [Nat.mul_add_div hK, Nat.mul_add_div hK, Nat.div_eq_of_lt hl₁, Nat.div_eq_of_lt hl₂] at h1
    omega
  have hl_eq : l₁.val = l₂.val := by
    rw [hj_eq] at hdiv
    omega
  exact ⟨Fin.ext hj_eq, Fin.ext hl_eq, ha_eq⟩

private def startNode {K R : ℕ} (d : Fin R → Fin K → ℕ)
    (j : Fin R) (l : Fin K) (a : Fin (d j l)) : ℂ :=
  (startNodeNat d j l a : ℂ)

private lemma startNode_ne_zero {K R : ℕ} (d : Fin R → Fin K → ℕ)
    (j : Fin R) (l : Fin K) (a : Fin (d j l)) :
    startNode d j l a ≠ 0 :=
  Nat.cast_ne_zero.mpr (startNodeNat_pos d j l a).ne'

private lemma startNode_inj {K R : ℕ} (d : Fin R → Fin K → ℕ)
    {j₁ j₂ : Fin R} {l₁ l₂ : Fin K} {a₁ : Fin (d j₁ l₁)} {a₂ : Fin (d j₂ l₂)}
    (heq : startNode d j₁ l₁ a₁ = startNode d j₂ l₂ a₂) :
    j₁ = j₂ ∧ l₁ = l₂ ∧ a₁.val = a₂.val :=
  startNodeNat_inj d (Nat.cast_injective heq)

/-- Explicit Vandermonde multihomogeneous start system whose `j`-th equation evaluates to
`∏ l, ∏ a : Fin (d j l), ∑ v : Fin (r l + 1), (startNode d j l a)^v * z l v`. -/
def vandermondeStartSystem {K R : ℕ} (r : Fin K → ℕ) (d : Fin R → Fin K → ℕ) :
    MultiHomogSystem r d :=
  fun j e ↦
    ∏ l : Fin K,
      ∑ f : Fin (d j l) → Fin (r l + 1),
        if ∀ v : Fin (r l + 1),
            (Finset.univ.filter fun a : Fin (d j l) ↦ f a = v).card = (e.exp l v : ℕ) then
          ∏ a : Fin (d j l), (startNode d j l a) ^ (f a).val
        else 0

private lemma evalMultiHomog_vandermondeStartSystem {K R : ℕ} (r : Fin K → ℕ)
    (d : Fin R → Fin K → ℕ) (z : ∀ l : Fin K, Fin (r l + 1) → ℂ) (j : Fin R) :
    evalMultiHomog (vandermondeStartSystem r d) z j =
      ∏ l : Fin K, ∏ a : Fin (d j l),
        ∑ v : Fin (r l + 1), (startNode d j l a) ^ v.val * z l v := by
  classical
  -- First expand the RHS as a sum over `F : ∀ l, Fin (d j l) → Fin (r l + 1)`.
  have hrhs :
      (∏ l : Fin K, ∏ a : Fin (d j l),
          ∑ v : Fin (r l + 1), (startNode d j l a) ^ v.val * z l v) =
        ∏ l : Fin K, ∑ f : Fin (d j l) → Fin (r l + 1),
          (∏ a : Fin (d j l), (startNode d j l a) ^ (f a).val) *
            ∏ v : Fin (r l + 1),
              (z l v) ^ (Finset.univ.filter fun a : Fin (d j l) ↦ f a = v).card := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]]
    rw [Finset.prod_const]
  -- Group each group `l`'s sum by the histogram `hist f : {e_l // ∑ v, e_l v = d j l}`.
  let HistType (l : Fin K) :=
    {e : Fin (r l + 1) → Fin (d j l + 1) // ∑ v : Fin (r l + 1), (e v : ℕ) = d j l}
  let hist (l : Fin K) (f : Fin (d j l) → Fin (r l + 1)) : HistType l :=
    ⟨fun v ↦ ⟨(Finset.univ.filter fun a : Fin (d j l) ↦ f a = v).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩, by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      simpa using hpart.symm⟩
  have hgroup : ∀ l : Fin K,
      (∑ f : Fin (d j l) → Fin (r l + 1),
        (∏ a : Fin (d j l), (startNode d j l a) ^ (f a).val) *
          ∏ v : Fin (r l + 1),
            (z l v) ^ (Finset.univ.filter fun a : Fin (d j l) ↦ f a = v).card) =
        ∑ el : HistType l,
          (∑ f : Fin (d j l) → Fin (r l + 1),
            if ∀ v, (Finset.univ.filter fun a : Fin (d j l) ↦ f a = v).card = (el.val v : ℕ) then
              ∏ a : Fin (d j l), (startNode d j l a) ^ (f a).val
            else 0) *
          ∏ v : Fin (r l + 1), (z l v) ^ (el.val v : ℕ) := fun l ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := hist l) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun el _ ↦ ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hiff : hist l f = el ↔
        ∀ v, (Finset.univ.filter fun a : Fin (d j l) ↦ f a = v).card = (el.val v : ℕ) := by
      constructor
      · intro h v
        have hv := congrArg (fun x : HistType l ↦ (x.val v : ℕ)) h
        exact hv
      · intro h
        apply Subtype.ext
        ext v
        exact h v
    by_cases hf : hist l f = el
    · have hf' := hiff.mp hf
      simp [hf, hf']
    · have hf' : ¬∀ v, (Finset.univ.filter fun a : Fin (d j l) ↦ f a = v).card = (el.val v : ℕ) :=
        fun h ↦ hf (hiff.mpr h)
      simp [hf, hf']
  rw [hrhs]
  simp_rw [hgroup]
  rw [Fintype.prod_sum]
  let eEquiv : MultiHomogExp r (d j) ≃ (∀ l : Fin K, HistType l) :=
    { toFun := fun e l ↦ ⟨e.exp l, e.sum_eq l⟩
      invFun := fun f ↦ ⟨fun l ↦ (f l).val, fun l ↦ (f l).property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  unfold evalMultiHomog evalMultiHomogPoly vandermondeStartSystem
  rw [← Equiv.sum_comp eEquiv]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  rfl

private noncomputable def polyOfCoords {m : ℕ} (w : Fin (m + 1) → ℂ) : Polynomial ℂ :=
  ∑ v : Fin (m + 1), Polynomial.C (w v) * Polynomial.X ^ v.val

private lemma coeff_polyOfCoords {m : ℕ} (w : Fin (m + 1) → ℂ) (k : ℕ) :
    (polyOfCoords w).coeff k = if hk : k < m + 1 then w ⟨k, hk⟩ else 0 := by
  unfold polyOfCoords
  change Polynomial.lcoeff ℂ k (∑ v : Fin (m + 1), Polynomial.C (w v) * Polynomial.X ^ v.val) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hk : k < m + 1
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro v _ hvk
      have hne : k ≠ v.val := fun h ↦ hvk (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hne : k ≠ v.val := fun h ↦ hk (h ▸ v.isLt)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]

private lemma eval_polyOfCoords {m : ℕ} (w : Fin (m + 1) → ℂ) (t : ℂ) :
    (polyOfCoords w).eval t = ∑ v : Fin (m + 1), t ^ v.val * w v := by
  unfold polyOfCoords
  change Polynomial.evalRingHom t (∑ v : Fin (m + 1), Polynomial.C (w v) * Polynomial.X ^ v.val) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_comm]

private lemma polyOfCoords_ne_zero_iff {m : ℕ} (w : Fin (m + 1) → ℂ) :
    polyOfCoords w ≠ 0 ↔ w ≠ 0 := by
  constructor
  · intro hne hw
    apply hne
    rw [hw]
    ext k
    simp [coeff_polyOfCoords]
  · intro hw h0
    apply hw
    ext v
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff v.val) h0
    simpa [coeff_polyOfCoords, v.isLt] using hc

private lemma natDegree_polyOfCoords_le {m : ℕ} (w : Fin (m + 1) → ℂ) :
    (polyOfCoords w).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_polyOfCoords]
  have hnot : ¬k < m + 1 := by omega
  simp [hnot]

/-- Valid root assignments `(j ↦ (l_j, a_j))` partitioning the `R` equations into groups of exact
sizes `r l`. -/
abbrev ValidStartAssignment {K R : ℕ} (r : Fin K → ℕ) (d : Fin R → Fin K → ℕ) : Type :=
  {la : (j : Fin R) → Σ l : Fin K, Fin (d j l) //
    ∀ l₀ : Fin K, (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀).card = r l₀}

private lemma card_validStartAssignment_eq_bezout {K R : ℕ} (r : Fin K → ℕ)
    (d : Fin R → Fin K → ℕ) :
    Fintype.card (ValidStartAssignment r d) = multihomogBezoutBound r d := by
  classical
  rw [multihomogBezoutBound_eq_coeff_chowPoly, multihomogChowPoly_eq_prod]
  have hexp :
      (∏ j : Fin R, ∑ l : Fin K, MvPolynomial.C (d j l) * MvPolynomial.X l) =
        ∑ f : Fin R → Fin K,
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun l₀ ↦
              (Finset.univ.filter fun j : Fin R ↦ f j = l₀).card)
            (∏ j : Fin R, d j (f j)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun l₀ _ ↦ ?_
    change (∏ j ∈ Finset.univ.filter fun j : Fin R ↦ f j = l₀, MvPolynomial.X (f j)) =
      MvPolynomial.X l₀ ^ (Finset.univ.filter fun j : Fin R ↦ f j = l₀).card
    rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const]
  rw [hexp, MvPolynomial.coeff_sum]
  have hcoeff_eq :
      (∑ f : Fin R → Fin K,
        (MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun l₀ ↦
            (Finset.univ.filter fun j : Fin R ↦ f j = l₀).card)
          (∏ j : Fin R, d j (f j))).coeff (multihomogTargetExp r)) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin R → Fin K ↦
            ∀ l₀ : Fin K, (Finset.univ.filter fun j : Fin R ↦ f j = l₀).card = r l₀),
          ∏ j : Fin R, d j (f j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    have hiff :
        multihomogTargetExp r =
          (Finsupp.equivFunOnFinite.symm fun l₀ ↦
            (Finset.univ.filter fun j : Fin R ↦ f j = l₀).card) ↔
          ∀ l₀ : Fin K, (Finset.univ.filter fun j : Fin R ↦ f j = l₀).card = r l₀ := by
      constructor
      · intro h l₀
        have := congrArg (fun g : Fin K →₀ ℕ ↦ g l₀) h.symm
        simpa [multihomogTargetExp_apply] using this
      · intro h
        ext l₀
        simpa [multihomogTargetExp_apply] using (h l₀).symm
    simp only [hiff]
  rw [hcoeff_eq]
  -- Biject `ValidStartAssignment r d` with `Σ f ∈ valid_f, ∀ j, Fin (d j (f j))`.
  let ValidF := {f : Fin R → Fin K //
    ∀ l₀ : Fin K, (Finset.univ.filter fun j : Fin R ↦ f j = l₀).card = r l₀}
  let eAssign : ValidStartAssignment r d ≃ Σ f : ValidF, ∀ j : Fin R, Fin (d j (f.val j)) :=
    { toFun := fun ⟨la, hla⟩ ↦ ⟨⟨fun j ↦ (la j).1, hla⟩, fun j ↦ (la j).2⟩
      invFun := fun ⟨⟨f, hf⟩, a⟩ ↦ ⟨fun j ↦ ⟨f j, a j⟩, hf⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr eAssign, Fintype.card_sigma]
  simp_rw [Fintype.card_pi, Fintype.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter fun f : Fin R → Fin K ↦
    ∀ l₀ : Fin K, (Finset.univ.filter fun j : Fin R ↦ f j = l₀).card = r l₀)
    (by simp) (fun f ↦ ∏ j : Fin R, d j (f j))]

private noncomputable def startZeroCoords {K R : ℕ} {r : Fin K → ℕ} {d : Fin R → Fin K → ℕ}
    (la : ValidStartAssignment r d) : (Σ l : Fin K, Fin (r l)) → ℂ :=
  fun ⟨l, v⟩ ↦
    (∏ j ∈ Finset.univ.filter (fun j : Fin R ↦ (la.val j).1 = l),
      (1 - Polynomial.C (startNode d j (la.val j).1 (la.val j).2)⁻¹ * Polynomial.X)).coeff
          (v.val + 1)

private lemma polyOfCoords_chartLift_zero_startZeroCoords {K R : ℕ} {r : Fin K → ℕ}
    {d : Fin R → Fin K → ℕ} (la : ValidStartAssignment r d) (l : Fin K) :
    polyOfCoords (chartLift (fun _ ↦ 0) (startZeroCoords la) l) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin R ↦ (la.val j).1 = l),
        (1 - Polynomial.C (startNode d j (la.val j).1 (la.val j).2)⁻¹ * Polynomial.X) := by
  let S := Finset.univ.filter (fun j : Fin R ↦ (la.val j).1 = l)
  let Q : Polynomial ℂ :=
    ∏ j ∈ S, (1 - Polynomial.C (startNode d j (la.val j).1 (la.val j).2)⁻¹ * Polynomial.X)
  have hQ_deg : Q.natDegree ≤ r l := by
    have h1 : Q.natDegree ≤ ∑ j ∈ S,
        (1 - Polynomial.C (startNode d j (la.val j).1 (la.val j).2)⁻¹ * Polynomial.X).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∀ j ∈ S,
        (1 - Polynomial.C (startNode d j (la.val j).1 (la.val j).2)⁻¹ *
          Polynomial.X).natDegree ≤ 1 := by
      intro j _
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    calc
      Q.natDegree ≤ ∑ _j ∈ S, 1 := h1.trans (Finset.sum_le_sum h2)
      _ = S.card := by simp
      _ = r l := la.property l
  have hQ0 : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  ext k
  rw [coeff_polyOfCoords]
  by_cases hk : k < r l + 1
  · simp only [hk, ↓reduceDIte]
    cases k with
    | zero =>
      change chartLift (fun _ ↦ 0) (startZeroCoords la) l 0 = Q.coeff 0
      rw [chartLift_apply_same, hQ0]
    | succ k' =>
      have hk' : k' < r l := by omega
      have hsucc : (⟨k' + 1, hk⟩ : Fin (r l + 1)) = (0 : Fin (r l + 1)).succAbove ⟨k', hk'⟩ := by
        ext; simp [Fin.succAbove]
      rw [hsucc, chartLift_apply_succAbove]
      rfl
  · simp only [hk, ↓reduceDIte]
    symm
    change Q.coeff k = 0
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Regularity of the Vandermonde start system**: whenever `R = ∑ l, r l`, every zero of
`vandermondeStartSystem r d` in `MultiProj r` is regular. -/
theorem vandermondeStartSystem_mem_regular {K R : ℕ} (r : Fin K → ℕ) (d : Fin R → Fin K → ℕ)
    (hcard : R = ∑ l : Fin K, r l) :
    vandermondeStartSystem r d ∈ RegularMultiHomogSystems r d := by
  classical
  intro p hp
  -- Extract a representative `z : NonzeroTuple r` and show `p = chartPoint (fun _ ↦ 0) x`.
  obtain ⟨z, rfl⟩ : ∃ z : NonzeroTuple r, toMultiProj z = p :=
    Quotient.exists_rep p
  have hz : ∀ j : Fin R, evalMultiHomog (vandermondeStartSystem r d) (fun l ↦ (z l).val) j = 0 :=
    (isMultiProjZero_toMultiProj_iff _ z).mp hp
  -- For each equation `j`, some factor `(l j, a j)` vanishes.
  have hroot_j : ∀ j : Fin R, ∃ la : Σ l : Fin K, Fin (d j l),
      (polyOfCoords (z la.1).val).eval (startNode d j la.1 la.2) = 0 := fun j ↦ by
    have hj := hz j
    rw [evalMultiHomog_vandermondeStartSystem] at hj
    obtain ⟨l, _, hl⟩ := Finset.prod_eq_zero_iff.mp hj
    obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp hl
    exact ⟨⟨l, a⟩, by rw [eval_polyOfCoords]; exact ha⟩
  choose la hla using hroot_j
  -- Count roots per group `l₀`: each group has at most `r l₀` roots, summing to `R = ∑ l, r l`.
  have hle_group : ∀ l₀ : Fin K,
      (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀).card ≤ r l₀ := fun l₀ ↦ by
    let S := Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀
    let fnode : Fin R → ℂ := fun j ↦ startNode d j (la j).1 (la j).2
    have hinj : Set.InjOn fnode (S : Set (Fin R)) := by
      intro j₁ _ j₂ _ heq
      exact (startNode_inj d heq).1
    have hsub : S.image fnode ⊆ (polyOfCoords (z l₀).val).roots.toFinset := by
      intro w hw
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hw
      have hlj : (la j).1 = l₀ := (Finset.mem_filter.mp hjS).2
      have hne : polyOfCoords (z l₀).val ≠ 0 := (polyOfCoords_ne_zero_iff _).mpr (z l₀).property
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)
      rw [← hlj]
      exact hla j
    calc
      S.card = (S.image fnode).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (polyOfCoords (z l₀).val).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (polyOfCoords (z l₀).val).roots.card := Multiset.toFinset_card_le _
      _ ≤ (polyOfCoords (z l₀).val).natDegree := Polynomial.card_roots' _
      _ ≤ r l₀ := natDegree_polyOfCoords_le _
  have hsum_eq : ∑ l₀ : Fin K, (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀).card =
      ∑ l₀ : Fin K, r l₀ := by
    rw [← hcard]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin R ↦ (la j).1)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simpa using hpart.symm
  have heq_group : ∀ l₀ : Fin K,
      (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀).card = r l₀ := fun l₀ ↦ by
    by_contra hne
    have hlt : (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀).card < r l₀ :=
      lt_of_le_of_ne (hle_group l₀) hne
    have hsum_lt :
        ∑ l : Fin K, (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l).card <
          ∑ l : Fin K, r l :=
      Finset.sum_lt_sum (fun l _ ↦ hle_group l) ⟨l₀, Finset.mem_univ l₀, hlt⟩
    omega
  -- Consequently, for every `l₀`, `polyOfCoords (z l₀).1` is a nonzero scalar multiple of
  -- `polyOfCoords (chartLift (fun _ ↦ 0) (startZeroCoords ⟨la, heq_group⟩) l₀)`.
  let laV : ValidStartAssignment r d := ⟨la, heq_group⟩
  have hzero_eq : toMultiProj z = chartPoint (fun _ ↦ 0) (startZeroCoords laV) := by
    refine Quotient.sound fun l₀ ↦ ?_
    let S := Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀
    let P := polyOfCoords (z l₀).val
    let Q := polyOfCoords (chartLift (fun _ ↦ 0) (startZeroCoords laV) l₀)
    have hQ_eq : Q = ∏ j ∈ S,
        (1 - Polynomial.C (startNode d j (la j).1 (la j).2)⁻¹ * Polynomial.X) :=
      polyOfCoords_chartLift_zero_startZeroCoords laV l₀
    -- Show `Q ∣ P` since the factors of `Q` are pairwise coprime linear polynomials dividing `P`.
    let lin (j : Fin R) : Polynomial ℂ :=
      Polynomial.X - Polynomial.C (startNode d j (la j).1 (la j).2)
    have hprod_dvd : (∏ j ∈ S, lin j) ∣ P := by
      have hsub_ms : S.val.map (fun j : Fin R ↦ startNode d j (la j).1 (la j).2) ≤ P.roots := by
        rw [Multiset.le_iff_count]
        intro w
        have hnd : (S.val.map fun j : Fin R ↦ startNode d j (la j).1 (la j).2).Nodup := by
          rw [Multiset.nodup_map_iff_inj_on S.nodup]
          intro j₁ _ j₂ _ heq
          exact (startNode_inj d heq).1
        by_cases hw : w ∈ S.val.map (fun j : Fin R ↦ startNode d j (la j).1 (la j).2)
        · rw [Multiset.nodup_iff_count_eq_one.mp hnd w hw]
          obtain ⟨j, hjS, rfl⟩ := Multiset.mem_map.mp hw
          have hlj : (la j).1 = l₀ := (Finset.mem_filter.mp (Finset.mem_def.mpr hjS)).2
          have hPne : P ≠ 0 := (polyOfCoords_ne_zero_iff _).mpr (z l₀).property
          have hmem : startNode d j (la j).1 (la j).2 ∈ P.roots := by
            rw [Polynomial.mem_roots hPne]
            change (polyOfCoords (z l₀).val).eval (startNode d j (la j).1 (la j).2) = 0
            rw [← hlj]
            exact hla j
          exact Multiset.one_le_count_iff_mem.mpr hmem
        · rw [Multiset.count_eq_zero_of_notMem hw]
          exact Nat.zero_le _
      have hdvd1 : (S.val.map fun j : Fin R ↦ Polynomial.X -
          Polynomial.C (startNode d j (la j).1 (la j).2)).prod ∣ P := by
        have := Polynomial.prod_multiset_X_sub_C_dvd P
        refine dvd_trans ?_ this
        have hmap := Multiset.map_le_map (f := fun c : ℂ ↦ Polynomial.X - Polynomial.C c) hsub_ms
        rw [Multiset.map_map] at hmap
        exact Multiset.prod_dvd_prod_of_le hmap
      exact hdvd1
    obtain ⟨U, hPU⟩ := hprod_dvd
    have hPne : P ≠ 0 := (polyOfCoords_ne_zero_iff _).mpr (z l₀).property
    have hprod_monic : (∏ j ∈ S, lin j).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
    have hUne : U ≠ 0 := fun h0 ↦ hPne (by rw [hPU, h0, mul_zero])
    have hprod_deg : (∏ j ∈ S, lin j).natDegree = r l₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
      simp [lin, S, heq_group l₀]
    have hUdeg : U.natDegree = 0 := by
      have hdeg : P.natDegree ≤ r l₀ := natDegree_polyOfCoords_le (z l₀).val
      have hmul_deg : P.natDegree = (∏ j ∈ S, lin j).natDegree + U.natDegree := by
        rw [hPU, Polynomial.natDegree_mul hprod_monic.ne_zero hUne]
      omega
    have hUconst : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hUdeg
    have hU0_ne : U.coeff 0 ≠ 0 := fun h0 ↦ hUne (by rw [hUconst, h0, map_zero])
    -- Relate `∏ j ∈ S, lin j` to `Q`.
    have hQ_rel : Q = Polynomial.C (∏ j ∈ S, (-(startNode d j (la j).1 (la j).2)⁻¹)) *
        ∏ j ∈ S, lin j := by
      rw [hQ_eq, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne := startNode_ne_zero d j (la j).1 (la j).2
      simp only [lin, mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ hne, map_neg, map_one]
      ring
    let c₀ : ℂ := (U.coeff 0)⁻¹ * ∏ j ∈ S, (-(startNode d j (la j).1 (la j).2)⁻¹)
    have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero hU0_ne) <|
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        neg_ne_zero.mpr (inv_ne_zero (startNode_ne_zero _ _ _ _))
    have hQP : Q = Polynomial.C c₀ * P := by
      have hinv : Polynomial.C (U.coeff 0)⁻¹ * Polynomial.C (U.coeff 0) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hU0_ne, map_one]
      rw [hQ_rel, hPU, hUconst]
      simp only [c₀, map_mul]
      calc
        Polynomial.C (∏ j ∈ S, -(startNode d j (la j).1 (la j).2)⁻¹) * ∏ j ∈ S, lin j =
            Polynomial.C (∏ j ∈ S, -(startNode d j (la j).1 (la j).2)⁻¹) *
              (∏ j ∈ S, lin j) * (Polynomial.C (U.coeff 0)⁻¹ * Polynomial.C (U.coeff 0)) := by
          rw [hinv, mul_one]
        _ = Polynomial.C (U.coeff 0)⁻¹ *
              Polynomial.C (∏ j ∈ S, -(startNode d j (la j).1 (la j).2)⁻¹) *
              ((∏ j ∈ S, lin j) * Polynomial.C (U.coeff 0)) := by ring
    refine ⟨c₀, hc₀_ne, ?_⟩
    ext v
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff v.val) hQP
    simpa [P, Q, chartNonzero, coeff_polyOfCoords, v.isLt, Polynomial.coeff_C_mul] using hc
  -- Now prove regularity in the `0`-chart at `x := startZeroCoords laV`.
  rw [hzero_eq, isRegularMultiProjZero_chartPoint_iff]
  let x := startZeroCoords laV
  have hx_zero : chartEval (vandermondeStartSystem r d) (fun _ ↦ 0) x = 0 := by
    rw [← isMultiProjZero_chartPoint_iff, ← hzero_eq]
    exact hp
  refine ⟨hx_zero, ?_⟩
  -- Since domain and codomain both have complex dimension `R = ∑ l, r l`, it suffices to show
  -- injectivity of `fderiv ℂ (chartEval (vandermondeStartSystem r d) (fun _ ↦ 0)) x`.
  have hdim_eq :
      Module.finrank ℂ ((Σ l : Fin K, Fin (r l)) → ℂ) = Module.finrank ℂ (Fin R → ℂ) := by
    simp [Fintype.card_sigma, hcard]
  have hinj : Function.Injective
      (fderiv ℂ (chartEval (vandermondeStartSystem r d) (fun _ ↦ 0)) x) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    -- For each `l`, form `W_l(T) = ∑ v : Fin (r l), w ⟨l, v⟩ T^{v+1}`, which vanishes at `0`.
    let Wpoly (l : Fin K) : Polynomial ℂ :=
      ∑ v : Fin (r l), Polynomial.C (w ⟨l, v⟩) * Polynomial.X ^ (v.val + 1)
    -- Show `Wpoly (la j).1` vanishes at `startNode d j (la j).1 (la j).2` for every `j : Fin R`.
    have hW_root : ∀ j : Fin R,
        (Wpoly (la j).1).eval (startNode d j (la j).1 (la j).2) = 0 := by
      intro j
      -- Single factor `fac l a y = ∑ v, (startNode d j l a)^v * chartLift 0 y l v`.
      let fac (l : Fin K) (a : Fin (d j l)) (y : (Σ m : Fin K, Fin (r m)) → ℂ) : ℂ :=
        ∑ v : Fin (r l + 1), (startNode d j l a) ^ v.val * chartLift (fun _ ↦ 0) y l v
      have hfac_deriv : ∀ (l : Fin K) (a : Fin (d j l)),
          HasFDerivAt (fac l a)
            (∑ v : Fin (r l), (startNode d j l a) ^ (v.val + 1) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Σ m : Fin K, Fin (r m) ↦ ℂ)
                ⟨l, v⟩) x := fun l a ↦ by
        have hsplit : fac l a = fun y ↦
            1 + ∑ v : Fin (r l), (startNode d j l a) ^ (v.val + 1) * y ⟨l, v⟩ := by
          ext y
          unfold fac
          rw [Fin.sum_univ_succ, chartLift_apply_same, Fin.val_zero, pow_zero, one_mul]
          congr 1
        rw [hsplit]
        have hsum : HasFDerivAt
            (fun y : (Σ m : Fin K, Fin (r m)) → ℂ ↦
              ∑ v : Fin (r l), (startNode d j l a) ^ (v.val + 1) * y ⟨l, v⟩)
            (∑ v : Fin (r l), (startNode d j l a) ^ (v.val + 1) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Σ m : Fin K, Fin (r m) ↦ ℂ)
                ⟨l, v⟩) x := by
          refine HasFDerivAt.fun_sum fun v _ ↦ ?_
          exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Σ m : Fin K, Fin (r m) ↦ ℂ)
            ⟨l, v⟩).hasFDerivAt).const_mul _
        exact hsum.const_add (1 : ℂ)
      -- Write `chartEval ... y j = fac (la j).1 (la j).2 y * rest y` where `rest x ≠ 0`.
      let idxSet := Σ l : Fin K, Fin (d j l)
      let prodAll (y : (Σ m : Fin K, Fin (r m)) → ℂ) : ℂ :=
        ∏ s : idxSet, fac s.1 s.2 y
      have hchart_j : (fun y ↦ chartEval (vandermondeStartSystem r d) (fun _ ↦ 0) y j) =
          prodAll := by
        ext y
        change evalMultiHomog (vandermondeStartSystem r d) (chartLift (fun _ ↦ 0) y) j = _
        rw [evalMultiHomog_vandermondeStartSystem]
        exact (Fintype.prod_sigma (fun s : idxSet ↦ fac s.1 s.2 y)).symm
      let s₀ : idxSet := la j
      let rest (y : (Σ m : Fin K, Fin (r m)) → ℂ) : ℂ :=
        ∏ s ∈ Finset.univ.erase s₀, fac s.1 s.2 y
      have hsplit_prod : prodAll = fun y ↦ fac s₀.1 s₀.2 y * rest y := by
        ext y
        exact (Finset.mul_prod_erase Finset.univ (fun s : idxSet ↦ fac s.1 s.2 y)
          (Finset.mem_univ s₀)).symm
      have hfac_s₀_zero : fac s₀.1 s₀.2 x = 0 := by
        have h0 : fac s₀.1 s₀.2 x =
            (polyOfCoords (chartLift (fun _ ↦ 0) x s₀.1)).eval (startNode d j s₀.1 s₀.2) :=
          (eval_polyOfCoords _ _).symm
        rw [h0, polyOfCoords_chartLift_zero_startZeroCoords laV s₀.1, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩) ?_
        rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, inv_mul_cancel₀ (startNode_ne_zero d j (la j).1 (la j).2), sub_self]
      have hrest_ne : rest x ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
        have hs_ne : s ≠ s₀ := Finset.ne_of_mem_erase hs
        have h0 : fac s.1 s.2 x =
            (polyOfCoords (chartLift (fun _ ↦ 0) x s.1)).eval (startNode d j s.1 s.2) :=
          (eval_polyOfCoords _ _).symm
        rw [h0, polyOfCoords_chartLift_zero_startZeroCoords laV s.1, Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun j' hj' ↦ ?_
        intro hzero_fac
        have heq_node : startNode d j s.1 s.2 = startNode d j' (la j').1 (la j').2 := by
          have hne := startNode_ne_zero d j' (la j').1 (la j').2
          simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X] at hzero_fac
          have h1 : (startNode d j' (la j').1 (la j').2)⁻¹ * startNode d j s.1 s.2 = 1 := by
            linear_combination -hzero_fac
          have h2 := congrArg (startNode d j' (la j').1 (la j').2 * ·) h1
          simpa [mul_inv_cancel_left₀ hne] using h2
        obtain ⟨hjj', hll', haa'⟩ := startNode_inj d heq_node
        apply hs_ne
        subst hjj'
        exact sigma_fin_ext hll' haa'
      have hrest_diff : DifferentiableAt ℂ rest x :=
        differentiableAt_finset_prod (Finset.univ.erase s₀) (fun s y ↦ fac s.1 s.2 y) x
          fun s _ ↦ (hfac_deriv s.1 s.2).differentiableAt
      have hprod_deriv : HasFDerivAt prodAll
          (rest x • ∑ v : Fin (r s₀.1),
            (startNode d j s₀.1 s₀.2) ^ (v.val + 1) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Σ m : Fin K, Fin (r m) ↦ ℂ)
                ⟨s₀.1, v⟩) x := by
        rw [hsplit_prod]
        have hmul := (hfac_deriv s₀.1 s₀.2).fun_mul hrest_diff.hasFDerivAt
        simpa [hfac_s₀_zero] using hmul
      have hj_deriv : HasFDerivAt (fun y ↦ chartEval (vandermondeStartSystem r d) (fun _ ↦ 0) y j)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).comp
            (fderiv ℂ (chartEval (vandermondeStartSystem r d) (fun _ ↦ 0)) x)) x :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin R ↦ ℂ) j).hasFDerivAt.comp x
          ((contDiff_chartEval (vandermondeStartSystem r d) (fun _ ↦ 0)).differentiable
            (by simp) x).hasFDerivAt
      rw [hchart_j] at hj_deriv
      have heq_der := hj_deriv.unique hprod_deriv
      have hval := congrArg (fun L : ((Σ m : Fin K, Fin (r m)) → ℂ) →L[ℂ] ℂ ↦ L w) heq_der
      have hwj : fderiv ℂ (chartEval (vandermondeStartSystem r d) (fun _ ↦ 0)) x w j = 0 :=
        congrFun hw j
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hwj,
        smul_apply, sum_apply, smul_eq_mul] at hval
      have hsum0 :
          (∑ v : Fin (r s₀.1), (startNode d j s₀.1 s₀.2) ^ (v.val + 1) * w ⟨s₀.1, v⟩) = 0 :=
        (mul_eq_zero.mp hval.symm).resolve_left hrest_ne
      unfold Wpoly
      change Polynomial.evalRingHom (startNode d j (la j).1 (la j).2)
        (∑ v : Fin (r (la j).1), Polynomial.C (w ⟨(la j).1, v⟩) * Polynomial.X ^ (v.val + 1)) = 0
      rw [map_sum, ← hsum0]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
    -- For each `l₀`, `Wpoly l₀` has degree `≤ r l₀` and `r l₀ + 1` distinct roots, hence `= 0`.
    ext ⟨l₀, v₀⟩
    have hW_zero : Wpoly l₀ = 0 := by
      by_contra hWne
      let S := Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀
      let fnode : Fin R → ℂ := fun j ↦ startNode d j (la j).1 (la j).2
      have hinj : Set.InjOn fnode (S : Set (Fin R)) := fun j₁ _ j₂ _ heq ↦ (startNode_inj d heq).1
      have h0_not_mem : (0 : ℂ) ∉ S.image fnode := by
        intro hmem
        obtain ⟨j, _, hj0⟩ := Finset.mem_image.mp hmem
        exact startNode_ne_zero d j (la j).1 (la j).2 hj0
      have hsub : insert (0 : ℂ) (S.image fnode) ⊆ (Wpoly l₀).roots.toFinset := by
        intro t ht
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hWne).mpr ?_)
        rcases Finset.mem_insert.mp ht with rfl | htS
        · unfold Wpoly
          change Polynomial.evalRingHom (0 : ℂ)
            (∑ v : Fin (r l₀), Polynomial.C (w ⟨l₀, v⟩) * Polynomial.X ^ (v.val + 1)) = 0
          rw [map_sum]
          exact Finset.sum_eq_zero fun v _ ↦ by simp
        · obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp htS
          have hlj : (la j).1 = l₀ := (Finset.mem_filter.mp hjS).2
          rw [← hlj]
          exact hW_root j
      have hWdeg : (Wpoly l₀).natDegree ≤ r l₀ := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun v _ ↦ ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        exact v.isLt
      have hcard_roots : r l₀ + 1 ≤ (Wpoly l₀).natDegree := by
        calc
          r l₀ + 1 = S.card + 1 := by rw [heq_group l₀]
          _ = (S.image fnode).card + 1 := by rw [Finset.card_image_of_injOn hinj]
          _ = (insert (0 : ℂ) (S.image fnode)).card :=
              (Finset.card_insert_of_notMem h0_not_mem).symm
          _ ≤ (Wpoly l₀).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (Wpoly l₀).roots.card := Multiset.toFinset_card_le _
          _ ≤ (Wpoly l₀).natDegree := Polynomial.card_roots' _
      omega
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (v₀.val + 1)) hW_zero
    change Polynomial.lcoeff ℂ (v₀.val + 1)
        (∑ v : Fin (r l₀), Polynomial.C (w ⟨l₀, v⟩) * Polynomial.X ^ (v.val + 1)) = 0 at hcoeff
    rw [map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
    rw [Finset.sum_eq_single v₀] at hcoeff
    · simpa using hcoeff
    · intro v _ hvv₀
      have hne : v₀.val ≠ v.val := fun h ↦ hvv₀ (Fin.ext h.symm)
      simp [hne]
    · intro hv
      exact (hv (Finset.mem_univ v₀)).elim
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj

/-- **Exact Bézout count for the Vandermonde start system**: whenever `R = ∑ l, r l`, the
multiprojective zero locus of `vandermondeStartSystem r d` is finite and has exact cardinality
`multihomogBezoutBound r d`. -/
theorem ncard_multiProjZeroSet_vandermondeStartSystem {K R : ℕ} (r : Fin K → ℕ)
    (d : Fin R → Fin K → ℕ) (hcard : R = ∑ l : Fin K, r l) :
    (multiProjZeroSet (vandermondeStartSystem r d)).Finite ∧
      (multiProjZeroSet (vandermondeStartSystem r d)).ncard = multihomogBezoutBound r d := by
  classical
  let φ : ValidStartAssignment r d → MultiProj r :=
    fun la ↦ chartPoint (fun _ ↦ 0) (startZeroCoords la)
  have hφ_range : Set.range φ = multiProjZeroSet (vandermondeStartSystem r d) := by
    ext p
    constructor
    · rintro ⟨la, rfl⟩
      change IsMultiProjZero (vandermondeStartSystem r d)
        (chartPoint (fun _ ↦ 0) (startZeroCoords la))
      rw [isMultiProjZero_chartPoint_iff]
      ext j
      change evalMultiHomog (vandermondeStartSystem r d)
          (chartLift (fun _ ↦ 0) (startZeroCoords la)) j = 0
      rw [evalMultiHomog_vandermondeStartSystem]
      refine Finset.prod_eq_zero (Finset.mem_univ (la.val j).1) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (la.val j).2) ?_
      rw [← eval_polyOfCoords, polyOfCoords_chartLift_zero_startZeroCoords la (la.val j).1,
        Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩) ?_
      simp [inv_mul_cancel₀ (startNode_ne_zero d j (la.val j).1 (la.val j).2)]
    · intro hp
      obtain ⟨z, rfl⟩ := Quotient.exists_rep p
      have hz := (isMultiProjZero_toMultiProj_iff _ z).mp hp
      have hroot_j : ∀ j : Fin R, ∃ la : Σ l : Fin K, Fin (d j l),
          (polyOfCoords (z la.1).val).eval (startNode d j la.1 la.2) = 0 := fun j ↦ by
        have hj := hz j
        rw [evalMultiHomog_vandermondeStartSystem] at hj
        obtain ⟨l, _, hl⟩ := Finset.prod_eq_zero_iff.mp hj
        obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp hl
        exact ⟨⟨l, a⟩, by rw [eval_polyOfCoords]; exact ha⟩
      choose la hla using hroot_j
      have hle_group : ∀ l₀ : Fin K,
          (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀).card ≤ r l₀ := fun l₀ ↦ by
        let S := Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀
        let fnode : Fin R → ℂ := fun j ↦ startNode d j (la j).1 (la j).2
        have hinj : Set.InjOn fnode (S : Set (Fin R)) := fun j₁ _ j₂ _ heq ↦ (startNode_inj d heq).1
        have hsub : S.image fnode ⊆ (polyOfCoords (z l₀).val).roots.toFinset := by
          intro w hw
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hw
          have hlj : (la j).1 = l₀ := (Finset.mem_filter.mp hjS).2
          have hne : polyOfCoords (z l₀).val ≠ 0 := (polyOfCoords_ne_zero_iff _).mpr (z l₀).property
          refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_)
          rw [← hlj]
          exact hla j
        calc
          S.card = (S.image fnode).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (polyOfCoords (z l₀).val).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (polyOfCoords (z l₀).val).roots.card := Multiset.toFinset_card_le _
          _ ≤ (polyOfCoords (z l₀).val).natDegree := Polynomial.card_roots' _
          _ ≤ r l₀ := natDegree_polyOfCoords_le _
      have hsum_eq : ∑ l₀ : Fin K, (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀).card =
          ∑ l₀ : Fin K, r l₀ := by
        rw [← hcard]
        have hpart := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin R ↦ (la j).1)
          (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
        simpa using hpart.symm
      have heq_group : ∀ l₀ : Fin K,
          (Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀).card = r l₀ := fun l₀ ↦ by
        by_contra hne
        have hsum_lt := Finset.sum_lt_sum (fun l _ ↦ hle_group l)
          ⟨l₀, Finset.mem_univ l₀, lt_of_le_of_ne (hle_group l₀) hne⟩
        omega
      let laV : ValidStartAssignment r d := ⟨la, heq_group⟩
      refine ⟨laV, (Quotient.sound fun l₀ ↦ ?_).symm⟩
      let S := Finset.univ.filter fun j : Fin R ↦ (la j).1 = l₀
      let P := polyOfCoords (z l₀).val
      let Q := polyOfCoords (chartLift (fun _ ↦ 0) (startZeroCoords laV) l₀)
      have hQ_eq : Q = ∏ j ∈ S,
          (1 - Polynomial.C (startNode d j (la j).1 (la j).2)⁻¹ * Polynomial.X) :=
        polyOfCoords_chartLift_zero_startZeroCoords laV l₀
      let lin (j : Fin R) : Polynomial ℂ :=
        Polynomial.X - Polynomial.C (startNode d j (la j).1 (la j).2)
      have hprod_dvd : (∏ j ∈ S, lin j) ∣ P := by
        have hsub_ms : S.val.map (fun j : Fin R ↦ startNode d j (la j).1 (la j).2) ≤ P.roots := by
          rw [Multiset.le_iff_count]
          intro w
          have hnd : (S.val.map fun j : Fin R ↦ startNode d j (la j).1 (la j).2).Nodup := by
            rw [Multiset.nodup_map_iff_inj_on S.nodup]
            intro j₁ _ j₂ _ heq; exact (startNode_inj d heq).1
          by_cases hw : w ∈ S.val.map (fun j : Fin R ↦ startNode d j (la j).1 (la j).2)
          · rw [Multiset.nodup_iff_count_eq_one.mp hnd w hw]
            obtain ⟨j, hjS, rfl⟩ := Multiset.mem_map.mp hw
            have hlj : (la j).1 = l₀ := (Finset.mem_filter.mp (Finset.mem_def.mpr hjS)).2
            have hPne : P ≠ 0 := (polyOfCoords_ne_zero_iff _).mpr (z l₀).property
            refine Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hPne).mpr ?_)
            change (polyOfCoords (z l₀).val).eval (startNode d j (la j).1 (la j).2) = 0
            rw [← hlj]
            exact hla j
          · rw [Multiset.count_eq_zero_of_notMem hw]; exact Nat.zero_le _
        have := Polynomial.prod_multiset_X_sub_C_dvd P
        refine dvd_trans ?_ this
        have hmap := Multiset.map_le_map (f := fun c : ℂ ↦ Polynomial.X - Polynomial.C c) hsub_ms
        rw [Multiset.map_map] at hmap
        exact Multiset.prod_dvd_prod_of_le hmap
      obtain ⟨U, hPU⟩ := hprod_dvd
      have hPne : P ≠ 0 := (polyOfCoords_ne_zero_iff _).mpr (z l₀).property
      have hprod_monic : (∏ j ∈ S, lin j).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
      have hUne : U ≠ 0 := fun h0 ↦ hPne (by rw [hPU, h0, mul_zero])
      have hprod_deg : (∏ j ∈ S, lin j).natDegree = r l₀ := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
        simp [lin, S, heq_group l₀]
      have hUdeg : U.natDegree = 0 := by
        have hdeg : P.natDegree ≤ r l₀ := natDegree_polyOfCoords_le (z l₀).val
        have hmul_deg : P.natDegree = (∏ j ∈ S, lin j).natDegree + U.natDegree := by
          rw [hPU, Polynomial.natDegree_mul hprod_monic.ne_zero hUne]
        omega
      have hUconst : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hUdeg
      have hU0_ne : U.coeff 0 ≠ 0 := fun h0 ↦ hUne (by rw [hUconst, h0, map_zero])
      have hQ_rel : Q = Polynomial.C (∏ j ∈ S, (-(startNode d j (la j).1 (la j).2)⁻¹)) *
          ∏ j ∈ S, lin j := by
        rw [hQ_eq, map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hne := startNode_ne_zero d j (la j).1 (la j).2
        simp only [lin, mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ hne, map_neg, map_one]
        ring
      let c₀ : ℂ := (U.coeff 0)⁻¹ * ∏ j ∈ S, (-(startNode d j (la j).1 (la j).2)⁻¹)
      have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero hU0_ne) <|
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦
          neg_ne_zero.mpr (inv_ne_zero (startNode_ne_zero _ _ _ _))
      have hQP : Q = Polynomial.C c₀ * P := by
        have hinv : Polynomial.C (U.coeff 0)⁻¹ * Polynomial.C (U.coeff 0) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hU0_ne, map_one]
        rw [hQ_rel, hPU, hUconst]
        simp only [c₀, map_mul]
        calc
          Polynomial.C (∏ j ∈ S, -(startNode d j (la j).1 (la j).2)⁻¹) * ∏ j ∈ S, lin j =
              Polynomial.C (∏ j ∈ S, -(startNode d j (la j).1 (la j).2)⁻¹) *
                (∏ j ∈ S, lin j) * (Polynomial.C (U.coeff 0)⁻¹ * Polynomial.C (U.coeff 0)) := by
            rw [hinv, mul_one]
          _ = Polynomial.C (U.coeff 0)⁻¹ *
                Polynomial.C (∏ j ∈ S, -(startNode d j (la j).1 (la j).2)⁻¹) *
                ((∏ j ∈ S, lin j) * Polynomial.C (U.coeff 0)) := by ring
      refine ⟨c₀, hc₀_ne, ?_⟩
      ext v
      have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff v.val) hQP
      simpa [P, Q, chartNonzero, coeff_polyOfCoords, v.isLt, Polynomial.coeff_C_mul] using hc
  have hφ_inj : Function.Injective φ := by
    intro la₁ la₂ heq
    have hcoords : startZeroCoords la₁ = startZeroCoords la₂ := chartPoint_injective (fun _ ↦ 0) heq
    apply Subtype.ext
    funext j
    have hpoly_eq : ∀ l : Fin K,
        (∏ j' ∈ Finset.univ.filter (fun j' : Fin R ↦ (la₁.val j').1 = l),
          (1 - Polynomial.C (startNode d j' (la₁.val j').1 (la₁.val j').2)⁻¹ * Polynomial.X)) =
        ∏ j' ∈ Finset.univ.filter (fun j' : Fin R ↦ (la₂.val j').1 = l),
          (1 - Polynomial.C (startNode d j' (la₂.val j').1 (la₂.val j').2)⁻¹ * Polynomial.X) := by
      intro l
      rw [← polyOfCoords_chartLift_zero_startZeroCoords la₁ l,
        ← polyOfCoords_chartLift_zero_startZeroCoords la₂ l, hcoords]
    have hroot := congrArg (Polynomial.eval (startNode d j (la₁.val j).1 (la₁.val j).2))
      (hpoly_eq (la₁.val j).1)
    have hlhs :
        (∏ j' ∈ Finset.univ.filter (fun j' : Fin R ↦ (la₁.val j').1 = (la₁.val j).1),
          (1 - Polynomial.C (startNode d j' (la₁.val j').1 (la₁.val j').2)⁻¹ * Polynomial.X)).eval
          (startNode d j (la₁.val j).1 (la₁.val j).2) = 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩) ?_
      simp [inv_mul_cancel₀ (startNode_ne_zero d j (la₁.val j).1 (la₁.val j).2)]
    rw [hlhs, Polynomial.eval_prod] at hroot
    obtain ⟨j', hj'F, hj'0⟩ := Finset.prod_eq_zero_iff.mp hroot.symm
    have hne := startNode_ne_zero d j' (la₂.val j').1 (la₂.val j').2
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hj'0
    have h1 : (startNode d j' (la₂.val j').1 (la₂.val j').2)⁻¹ *
        startNode d j (la₁.val j).1 (la₁.val j).2 = 1 := by linear_combination -hj'0
    have h2 := congrArg (startNode d j' (la₂.val j').1 (la₂.val j').2 * ·) h1
    have hnode_eq : startNode d j (la₁.val j).1 (la₁.val j).2 =
        startNode d j' (la₂.val j').1 (la₂.val j').2 := by simpa [mul_inv_cancel_left₀ hne] using h2
    obtain ⟨hjj', hll', haa'⟩ := startNode_inj d hnode_eq
    subst hjj'
    exact sigma_fin_ext hll' haa'
  rw [← hφ_range]
  refine ⟨Set.finite_range φ, ?_⟩
  rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card,
    card_validStartAssignment_eq_bezout]

end VandermondeStartSystem

end AlgebraicGeometry

end PaperLib
