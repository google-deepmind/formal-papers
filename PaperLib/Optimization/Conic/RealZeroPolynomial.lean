/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.HyperbolicPolynomial
public import PaperLib.Optimization.Conic.Spectrahedron
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Bornology.Basic

import PaperLib.Analysis.Interlacing.Wagner
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Real-Zero Polynomials, Rigidly Convex Sets, and Determinantal Spectrahedra

Develops real-zero multivariate polynomials, smooth real-zero polynomials, rigidly convex sets,
degree-`d` homogenization bridges to Gårding hyperbolicity cones, and monic determinantal
representations of semidefinite spectrahedra under standard Lean axioms,

-: `MvPolynomial.rayPoly`,
  `MvPolynomial.IsRealZero`, `MvPolynomial.IsSmoothRealZero`, `MvPolynomial.rigidlyConvexSet`,
  `MvPolynomial.openRigidlyConvexSet`, `MvPolynomial.eval_derivative_rayPoly`,
  `MvPolynomial.hasGradientAt_eval_ofLp`, `MvPolynomial.gradient_eval_ofLp_apply`,
  `MvPolynomial.IsSmoothRealZero.exists_pderiv_ne_zero`,
  `MvPolynomial.IsSmoothRealZero.gradient_ne_zero_of_eval_eq_zero`.
-: `MvPolynomial.homogenize`,
  `MvPolynomial.isHomogeneous_homogenize`, `MvPolynomial.eval_homogenize_of_ne_zero`,
  `MvPolynomial.eval_homogenize_one`, `MvPolynomial.eval_homogenize_one_zero`,
  `MvPolynomial.isRealZero_iff_isHyperbolic_homogenize`,
  `MvPolynomial.mem_rigidlyConvexSet_iff_mem_hyperbolicityCone_homogenize`,
  `MvPolynomial.mem_openRigidlyConvexSet_iff_mem_openHyperbolicityCone_homogenize`.
- `MvPolynomial.isClosed_rigidlyConvexSet`,
  `MvPolynomial.convex_rigidlyConvexSet`, `MvPolynomial.isOpen_openRigidlyConvexSet`,
  `MvPolynomial.convex_openRigidlyConvexSet`, `MvPolynomial.zero_mem_openRigidlyConvexSet`,
  `MvPolynomial.closure_openRigidlyConvexSet`, `MvPolynomial.interior_rigidlyConvexSet`,
  `MvPolynomial.zero_mem_interior_rigidlyConvexSet`,
  `MvPolynomial.eval_pos_of_mem_openRigidlyConvexSet`,
  `MvPolynomial.eval_nonneg_of_mem_rigidlyConvexSet`,
  `MvPolynomial.eval_eq_zero_of_mem_frontier_rigidlyConvexSet`,
  `MvPolynomial.isBounded_rigidlyConvexSet_iff`,
  `MvPolynomial.isBounded_rigidlyConvexSet_iff_homogenize`.
-
: `Matrix.detLmiPoly`, `Matrix.eval_detLmiPoly`,
  `Matrix.totalDegree_detLmiPoly_le`, `Matrix.rayPoly_detLmiPoly_eq_prod`,
  `Matrix.rootMultiplicity_rayPoly_detLmiPoly_eq_charpoly`,
  `Matrix.rootMultiplicity_rayPoly_detLmiPoly_eq_card_eigenvalues`,
  `Matrix.det_lmiEval_sub_smul_eq_zero_iff`, `Matrix.isRealZero_detLmiPoly`,
  `Matrix.rigidlyConvexSet_detLmiPoly`, `Matrix.openRigidlyConvexSet_detLmiPoly`,
  `MvPolynomial.not_isRealZero_one_add_X_sq`, `Matrix.pauliDiskLmi`,
  `Matrix.detLmiPoly_pauliDiskLmi`, `Matrix.isSmoothRealZero_detLmiPoly_pauliDiskLmi`,
  `Matrix.rigidlyConvexSet_detLmiPoly_pauliDiskLmi`,
  `Matrix.isBounded_rigidlyConvexSet_detLmiPoly_pauliDiskLmi`.

## References

* Andreas Klingler, Tim Netzer, *Homotopy Methods for Convex Optimization*, arXiv:2403.02095
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### Ray polynomials, real-zero polynomials, smoothness, and rigidly convex sets -/

private lemma rootMultiplicity_C_mul {c : ℝ} (hc : c ≠ 0) (p : Polynomial ℝ) (r : ℝ) :
    (Polynomial.C c * p).rootMultiplicity r = p.rootMultiplicity r := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hcp0 : Polynomial.C c * p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp0
  refine le_antisymm ?_ ?_
  · rw [Polynomial.rootMultiplicity_le_iff hcp0]; intro hdvd
    refine Polynomial.pow_rootMultiplicity_not_dvd hp0 r ?_
    have hmul := dvd_mul_of_dvd_right hdvd (Polynomial.C c⁻¹)
    rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul] at hmul
  · rw [Polynomial.le_rootMultiplicity_iff hcp0]
    exact dvd_mul_of_dvd_right (Polynomial.pow_rootMultiplicity_dvd p r) _

/-- Univariate polynomial `s ↦ p(s • x)` restricting `p : MvPolynomial ι ℝ` to the ray through
`x : ι → ℝ`. -/
noncomputable def rayPoly {ι : Type*} (p : MvPolynomial ι ℝ) (x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) * Polynomial.X) p

/-- Unfolded formula for `rayPoly`. -/
theorem rayPoly_def {ι : Type*} (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    rayPoly p x = MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) * Polynomial.X) p := by rfl

/-- Pointwise real evaluation of `rayPoly p x` at `s` equals `eval (s • x) p`. -/
@[simp, grind =] theorem eval_rayPoly {ι : Type*} (p : MvPolynomial ι ℝ) (x : ι → ℝ) (s : ℝ) :
    Polynomial.eval s (rayPoly p x) = eval (s • x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rayPoly]
  | add p q hp hq => simp only [rayPoly, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [rayPoly, map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, Pi.smul_apply, smul_eq_mul] at hp ⊢
    rw [hp]; ring

/-- Complex evaluation of `rayPoly p x` at `z : ℂ`. -/
@[simp] theorem aeval_complex_rayPoly {ι : Type*} (p : MvPolynomial ι ℝ) (x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (rayPoly p x) = MvPolynomial.aeval (fun i ↦ (x i : ℂ) * z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rayPoly]
  | add p q hp hq => simp only [rayPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [rayPoly, map_mul, aeval_X, Polynomial.aeval_C, Polynomial.aeval_X] at hp ⊢
    rw [hp]; rfl

/-- Along the zero direction, `rayPoly p 0` is the constant polynomial `C (eval 0 p)`. -/
@[simp, grind =] theorem rayPoly_zero_right {ι : Type*} (p : MvPolynomial ι ℝ) :
    rayPoly p 0 = Polynomial.C (eval 0 p) :=
  Polynomial.funext fun s ↦ by simp

/-- `rayPoly` preserves multiplication of multivariate polynomials. -/
@[simp, grind =] theorem rayPoly_mul {ι : Type*} (p q : MvPolynomial ι ℝ) (x : ι → ℝ) :
    rayPoly (p * q) x = rayPoly p x * rayPoly q x := by simp [rayPoly]

/-- On a constant multivariate polynomial `C c`, `rayPoly (C c) x` is `Polynomial.C c`. -/
@[simp, grind =] theorem rayPoly_C {ι : Type*} (c : ℝ) (x : ι → ℝ) :
    rayPoly (C c) x = Polynomial.C c := by simp [rayPoly]

/-- `rayPoly` commutes with constant scalar multiplication `C c * p`. -/
theorem rayPoly_C_mul {ι : Type*} (c : ℝ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    rayPoly (C c * p) x = Polynomial.C c * rayPoly p x := by simp

/-- Scaling the ray direction `c • x` composes `rayPoly p x` with `C c * X`. -/
theorem rayPoly_smul_right {ι : Type*} (p : MvPolynomial ι ℝ) (c : ℝ) (x : ι → ℝ) :
    rayPoly p (c • x) = (rayPoly p x).comp (Polynomial.C c * Polynomial.X) :=
  Polynomial.funext fun s ↦ by
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eval_rayPoly, eval_rayPoly, smul_smul, mul_comm c s]

private lemma eval_aeval_C_mul_X {ι : Type*} (c : ℝ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval x (MvPolynomial.aeval (fun i : ι ↦ C c * X i) p) = eval (c • x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, hp]

private lemma rayPoly_aeval_C_mul_X {ι : Type*} (c : ℝ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    rayPoly (MvPolynomial.aeval (fun i : ι ↦ C c * X i) p) x = rayPoly p (c • x) :=
  Polynomial.funext fun s ↦ by
    rw [eval_rayPoly, eval_aeval_C_mul_X, eval_rayPoly, smul_comm]

/-- A multivariate polynomial `p : MvPolynomial ι ℝ` is a real-zero polynomial if `eval 0 p > 0`
and `rayPoly p x` splits over `ℝ` for every `x : ι → ℝ`. -/
def IsRealZero {ι : Type*} (p : MvPolynomial ι ℝ) : Prop :=
  0 < eval 0 p ∧ ∀ x : ι → ℝ, (rayPoly p x).Splits

/-- Unfolded formula for `IsRealZero`. -/
theorem isRealZero_def {ι : Type*} (p : MvPolynomial ι ℝ) :
    p.IsRealZero = (0 < eval 0 p ∧ ∀ x : ι → ℝ, (rayPoly p x).Splits) := by rfl

/-- Characterization of `IsRealZero`. -/
@[simp, grind =] theorem isRealZero_iff {ι : Type*} {p : MvPolynomial ι ℝ} :
    p.IsRealZero ↔ 0 < eval 0 p ∧ ∀ x : ι → ℝ, (rayPoly p x).Splits := by rfl

/-- Every real-zero polynomial is strictly positive at the origin. -/
theorem IsRealZero.eval_zero_pos {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) :
    0 < eval 0 p := hp.1

/-- Every ray restriction of a real-zero polynomial splits over `ℝ`. -/
theorem IsRealZero.rayPoly_splits {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero)
    (x : ι → ℝ) : (rayPoly p x).Splits := hp.2 x

/-- Every ray restriction of a real-zero polynomial is nonzero. -/
theorem IsRealZero.rayPoly_ne_zero {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero)
    (x : ι → ℝ) : rayPoly p x ≠ 0 := fun h0 ↦ by
  have hev := congrArg (Polynomial.eval 0) h0
  simp only [eval_rayPoly, zero_smul, Polynomial.eval_zero] at hev
  exact hp.eval_zero_pos.ne' hev

/-- The product of two real-zero polynomials is a real-zero polynomial. -/
theorem IsRealZero.mul {ι : Type*} {p q : MvPolynomial ι ℝ} (hp : p.IsRealZero)
    (hq : q.IsRealZero) : (p * q).IsRealZero :=
  ⟨by rw [map_mul]; exact mul_pos hp.1 hq.1,
    fun x ↦ by rw [rayPoly_mul]; exact (hp.2 x).mul (hq.2 x)⟩

/-- Multiplying a real-zero polynomial by a positive constant preserves `IsRealZero`. -/
theorem IsRealZero.C_mul {ι : Type*} {p : MvPolynomial ι ℝ} {c : ℝ} (hc : 0 < c)
    (hp : p.IsRealZero) : (C c * p).IsRealZero :=
  ⟨by rw [map_mul, eval_C]; exact mul_pos hc hp.1,
    fun x ↦ by rw [rayPoly_C_mul]; exact (Polynomial.Splits.C c).mul (hp.2 x)⟩

/-- Scaling variables `X i ↦ c * X i` for any `c : ℝ` preserves `IsRealZero`. -/
theorem IsRealZero.scale {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) (c : ℝ) :
    (MvPolynomial.aeval (fun i : ι ↦ C c * X i) p).IsRealZero :=
  ⟨by rw [eval_aeval_C_mul_X, smul_zero]; exact hp.1,
    fun x ↦ by rw [rayPoly_aeval_C_mul_X]; exact hp.2 (c • x)⟩

/-- A real-zero polynomial `p` is smooth if for every `x ≠ 0` and `r : ℝ`, the multiplicity of `r`
in `rayPoly p x` is at most `1`. -/
def IsSmoothRealZero {ι : Type*} (p : MvPolynomial ι ℝ) : Prop :=
  p.IsRealZero ∧ ∀ x : ι → ℝ, x ≠ 0 → ∀ r : ℝ, (rayPoly p x).rootMultiplicity r ≤ 1

/-- Unfolded formula for `IsSmoothRealZero`. -/
theorem isSmoothRealZero_def {ι : Type*} (p : MvPolynomial ι ℝ) :
    p.IsSmoothRealZero = (p.IsRealZero ∧
      ∀ x : ι → ℝ, x ≠ 0 → ∀ r : ℝ, (rayPoly p x).rootMultiplicity r ≤ 1) := by rfl

/-- Characterization of `IsSmoothRealZero`. -/
@[simp, grind =] theorem isSmoothRealZero_iff {ι : Type*} {p : MvPolynomial ι ℝ} :
    p.IsSmoothRealZero ↔ p.IsRealZero ∧
      ∀ x : ι → ℝ, x ≠ 0 → ∀ r : ℝ, (rayPoly p x).rootMultiplicity r ≤ 1 := by rfl

/-- Every smooth real-zero polynomial is a real-zero polynomial. -/
theorem IsSmoothRealZero.isRealZero {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsSmoothRealZero) :
    p.IsRealZero := hp.1

/-- Multiplying a smooth real-zero polynomial by `c > 0` preserves `IsSmoothRealZero`. -/
theorem IsSmoothRealZero.C_mul {ι : Type*} {p : MvPolynomial ι ℝ} {c : ℝ} (hc : 0 < c)
    (hp : p.IsSmoothRealZero) : (C c * p).IsSmoothRealZero :=
  ⟨hp.1.C_mul hc, fun x hx r ↦ by
    rw [rayPoly_C_mul, rootMultiplicity_C_mul hc.ne']; exact hp.2 x hx r⟩

/-- Nonzero variable scaling `X i ↦ c * X i` (`c ≠ 0`) preserves `IsSmoothRealZero`. -/
theorem IsSmoothRealZero.scale {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsSmoothRealZero)
    {c : ℝ} (hc : c ≠ 0) : (MvPolynomial.aeval (fun i : ι ↦ C c * X i) p).IsSmoothRealZero :=
  ⟨hp.1.scale c, fun x hx r ↦ by
    rw [rayPoly_aeval_C_mul_X]; exact hp.2 (c • x) (smul_ne_zero hc hx) r⟩

/-- Directional chain rule for `rayPoly`: `((rayPoly p x).derivative).eval s` equals
`∑ i, x i * eval (s • x) (pderiv i p)`. -/
theorem eval_derivative_rayPoly {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) (x : ι → ℝ)
    (s : ℝ) :
    Polynomial.eval s (rayPoly p x).derivative = ∑ i : ι, x i * eval (s • x) (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [rayPoly]
  | add p q hp hq =>
    have hadd : rayPoly (p + q) x = rayPoly p x + rayPoly q x := by simp [rayPoly]
    rw [hadd, Polynomial.derivative_add, Polynomial.eval_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, map_add, mul_add]
  | mul_X p j hp =>
    have hmul : rayPoly (p * X j) x = rayPoly p x * (Polynomial.C (x j) * Polynomial.X) := by
      simp [rayPoly]
    rw [hmul, Polynomial.derivative_mul, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, eval_rayPoly, hp]
    simp_rw [pderiv_mul, map_add, map_mul, eval_X, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    have hsum1 : (∑ i : ι, x i * (eval (s • x) (pderiv i p) * (s * x j))) =
        (∑ i : ι, x i * eval (s • x) (pderiv i p)) * (x j * s) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : (∑ i : ι, x i * (eval (s • x) p * eval (s • x) (pderiv i (X j)))) =
        eval (s • x) p * x j := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      · rw [pderiv_X_self, map_one, mul_one, mul_comm]
      · rw [pderiv_X_of_ne hij.symm, map_zero, mul_zero, mul_zero]
    rw [hsum1, hsum2]

/-- Euclidean gradient formula for `z ↦ eval z.ofLp p` on `EuclideanSpace ℝ ι`. -/
theorem hasGradientAt_eval_ofLp {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    (y : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ eval z.ofLp p)
      (WithLp.toLp 2 fun i ↦ eval y.ofLp (pderiv i p)) y := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι))
        (WithLp.toLp 2 fun i : ι ↦ eval y.ofLp (pderiv i (C a))) = 0 := by
      ext v; simp [PiLp.inner_apply]
    have hc : (fun z : EuclideanSpace ℝ ι ↦ eval z.ofLp (C a)) = fun _ ↦ a :=
      funext fun _ ↦ eval_C a
    rw [h0, hc]; exact hasFDerivAt_const (𝕜 := ℝ) a y
  | add p q hp hq =>
    have heq : (fun z : EuclideanSpace ℝ ι ↦ eval z.ofLp (p + q)) =
        (fun z ↦ eval z.ofLp p) + fun z ↦ eval z.ofLp q := funext fun z ↦ by simp
    rw [heq]; refine (hp.add hq).congr_fderiv ?_
    ext v; simp [PiLp.inner_apply, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z.ofLp j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have heq : (fun z : EuclideanSpace ℝ ι ↦ eval z.ofLp (p * X j)) =
        fun z ↦ eval z.ofLp p * z.ofLp j := funext fun z ↦ by simp
    rw [heq]; refine (hp.mul hproj).congr_fderiv ?_
    ext v
    have hpv : (EuclideanSpace.proj (𝕜 := ℝ) j) v = v.ofLp j := rfl
    simp only [add_apply, smul_apply, smul_eq_mul, hpv,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      pderiv_mul, map_add, map_mul, eval_X]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i : ι, v.ofLp i * (eval y.ofLp (pderiv i p) * y.ofLp j)) =
        y.ofLp j * ∑ i : ι, v.ofLp i * eval y.ofLp (pderiv i p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ i : ι, v.ofLp i * (eval y.ofLp p * eval y.ofLp (pderiv i (X j)))) =
        eval y.ofLp p * v.ofLp j := by
      rw [Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      · rw [pderiv_X_self, map_one, mul_one, mul_comm]
      · rw [pderiv_X_of_ne hij.symm, map_zero, mul_zero, mul_zero]
    rw [h1, h2]; ring

/-- Coordinate `i` of `gradient (fun z ↦ eval z.ofLp p) y` equals `eval y.ofLp (pderiv i p)`. -/
theorem gradient_eval_ofLp_apply {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    (y : EuclideanSpace ℝ ι) (i : ι) :
    (gradient (fun z : EuclideanSpace ℝ ι ↦ eval z.ofLp p) y).ofLp i =
      eval y.ofLp (pderiv i p) := by
  rw [(hasGradientAt_eval_ofLp p y).gradient, WithLp.ofLp_toLp]

/-- At every real zero `eval x p = 0` of a smooth real-zero polynomial `p`, at least one partial
derivative `pderiv i p` is nonzero at `x`. -/
theorem IsSmoothRealZero.exists_pderiv_ne_zero {ι : Type*} [Finite ι] {p : MvPolynomial ι ℝ}
    (hp : p.IsSmoothRealZero) {x : ι → ℝ} (hx0 : eval x p = 0) :
    ∃ i : ι, eval x (pderiv i p) ≠ 0 := by
  have := Fintype.ofFinite ι
  have hx_ne : x ≠ 0 := fun h0 ↦ hp.1.eval_zero_pos.ne' (h0 ▸ hx0)
  have hroot1 : (rayPoly p x).IsRoot 1 := by simp [Polynomial.IsRoot, hx0]
  have hmult_der : (rayPoly p x).derivative.rootMultiplicity 1 = 0 := by
    have hle := hp.2 x hx_ne 1
    rw [Polynomial.rootMultiplicity_derivative_of_isRoot hroot1]; omega
  have hdeg_pos : 0 < (rayPoly p x).natDegree := by
    by_contra hdeg0; push Not at hdeg0
    have heq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg0)
    have h0 := congrArg (Polynomial.eval 0) heq
    have h1 := congrArg (Polynomial.eval 1) heq
    simp only [eval_rayPoly, zero_smul, one_smul, Polynomial.eval_C, hx0] at h0 h1
    linarith [hp.1.eval_zero_pos]
  have hder_ne : (rayPoly p x).derivative ≠ 0 :=
    Polynomial.derivative_ne_zero.mpr hdeg_pos.ne'
  have hder_eval_ne : Polynomial.eval 1 (rayPoly p x).derivative ≠ 0 := fun h0 ↦ by
    have hpos := (Polynomial.rootMultiplicity_pos hder_ne).mpr h0
    omega
  rw [eval_derivative_rayPoly, one_smul] at hder_eval_ne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hder_eval_ne with ⟨i, _, hi⟩
  exact ⟨i, right_ne_zero_of_mul hi⟩

/-- For a smooth real-zero polynomial `p`, the Euclidean gradient of `z ↦ eval z.ofLp p` is
nonzero at every zero `eval y.ofLp p = 0`. -/
theorem IsSmoothRealZero.gradient_ne_zero_of_eval_eq_zero {ι : Type*} [Fintype ι]
    {p : MvPolynomial ι ℝ} (hp : p.IsSmoothRealZero) {y : EuclideanSpace ℝ ι}
    (hy0 : eval y.ofLp p = 0) :
    gradient (fun z : EuclideanSpace ℝ ι ↦ eval z.ofLp p) y ≠ 0 := by
  rcases hp.exists_pderiv_ne_zero hy0 with ⟨i, hi⟩
  intro hgrad0
  exact hi (by rw [← gradient_eval_ofLp_apply, hgrad0, WithLp.ofLp_zero, Pi.zero_apply])

/-- Closed rigidly convex set `{x | ∀ s ∈ [0, 1), (rayPoly p x).eval s ≠ 0}` of `p`. -/
def rigidlyConvexSet {ι : Type*} (p : MvPolynomial ι ℝ) : Set (ι → ℝ) :=
  {x | ∀ s ∈ Set.Ico (0 : ℝ) 1, Polynomial.eval s (rayPoly p x) ≠ 0}

/-- Unfolded formula for `rigidlyConvexSet`. -/
theorem rigidlyConvexSet_def {ι : Type*} (p : MvPolynomial ι ℝ) :
    rigidlyConvexSet p = {x | ∀ s ∈ Set.Ico (0 : ℝ) 1, Polynomial.eval s (rayPoly p x) ≠ 0} := by
  rfl

/-- Membership in `rigidlyConvexSet p`. -/
@[simp, grind =] theorem mem_rigidlyConvexSet_iff {ι : Type*} {p : MvPolynomial ι ℝ} {x : ι → ℝ} :
    x ∈ rigidlyConvexSet p ↔
      ∀ s ∈ Set.Ico (0 : ℝ) 1, Polynomial.eval s (rayPoly p x) ≠ 0 := by rfl

/-- Open rigidly convex set `{x | ∀ s ∈ [0, 1], (rayPoly p x).eval s ≠ 0}` of `p`. -/
def openRigidlyConvexSet {ι : Type*} (p : MvPolynomial ι ℝ) : Set (ι → ℝ) :=
  {x | ∀ s ∈ Set.Icc (0 : ℝ) 1, Polynomial.eval s (rayPoly p x) ≠ 0}

/-- Unfolded formula for `openRigidlyConvexSet`. -/
theorem openRigidlyConvexSet_def {ι : Type*} (p : MvPolynomial ι ℝ) :
    openRigidlyConvexSet p =
      {x | ∀ s ∈ Set.Icc (0 : ℝ) 1, Polynomial.eval s (rayPoly p x) ≠ 0} := by rfl

/-- Membership in `openRigidlyConvexSet p`. -/
@[simp, grind =] theorem mem_openRigidlyConvexSet_iff {ι : Type*} {p : MvPolynomial ι ℝ}
    {x : ι → ℝ} :
    x ∈ openRigidlyConvexSet p ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, Polynomial.eval s (rayPoly p x) ≠ 0 := by rfl

/-- `openRigidlyConvexSet p` is contained in `rigidlyConvexSet p`. -/
theorem openRigidlyConvexSet_subset_rigidlyConvexSet {ι : Type*} (p : MvPolynomial ι ℝ) :
    openRigidlyConvexSet p ⊆ rigidlyConvexSet p :=
  fun _ hx s hs ↦ hx s (Set.Ico_subset_Icc_self hs)

/-- Nonzero constant scaling `C c * p` (`c ≠ 0`) leaves `rigidlyConvexSet` unchanged. -/
theorem rigidlyConvexSet_C_mul {ι : Type*} (p : MvPolynomial ι ℝ) {c : ℝ} (hc : c ≠ 0) :
    rigidlyConvexSet (C c * p) = rigidlyConvexSet p := by
  ext x; simp [hc]

/-- The rigidly convex set of a product `p * q` is the intersection of the rigidly convex sets. -/
theorem rigidlyConvexSet_mul {ι : Type*} (p q : MvPolynomial ι ℝ) :
    rigidlyConvexSet (p * q) = rigidlyConvexSet p ∩ rigidlyConvexSet q := by
  ext x; simp only [mem_rigidlyConvexSet_iff, Set.mem_inter_iff, eval_rayPoly, map_mul,
    mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩,
    fun ⟨hp, hq⟩ s hs ↦ ⟨hp s hs, hq s hs⟩⟩

/-- Variable scaling `X i ↦ c * X i` pulls back `rigidlyConvexSet p` along `x ↦ c • x`. -/
theorem rigidlyConvexSet_scale {ι : Type*} (p : MvPolynomial ι ℝ) (c : ℝ) :
    rigidlyConvexSet (MvPolynomial.aeval (fun i : ι ↦ C c * X i) p) =
      {x | c • x ∈ rigidlyConvexSet p} := by
  ext x
  simp only [mem_rigidlyConvexSet_iff, Set.mem_ofPred_eq, rayPoly_aeval_C_mul_X]

/-! ### Degree-`d` homogenization and hyperbolicity bridge -/

/-- Degree-`d` homogenization of `p : MvPolynomial ι ℝ` in `MvPolynomial (Option ι) ℝ`, adjoining
`X none` as the homogenizing variable. -/
noncomputable def homogenize {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  ∑ m ∈ p.support,
    X none ^ (d - ∑ i ∈ m.support, m i) * rename some (monomial m (p.coeff m))

/-- Unfolded formula for `homogenize`. -/
theorem homogenize_def {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) :
    homogenize d p = ∑ m ∈ p.support,
      X none ^ (d - ∑ i ∈ m.support, m i) * rename some (monomial m (p.coeff m)) := by rfl

private lemma deg_support_le_totalDegree {ι : Type*} {p : MvPolynomial ι ℝ} {m : ι →₀ ℕ}
    (hm : m ∈ p.support) : (∑ i ∈ m.support, m i) ≤ p.totalDegree := by
  rw [totalDegree]
  exact Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ e ↦ e) hm

/-- If `p.totalDegree ≤ d`, then `homogenize d p` is homogeneous of degree `d`. -/
theorem isHomogeneous_homogenize {ι : Type*} {d : ℕ} {p : MvPolynomial ι ℝ}
    (hd : p.totalDegree ≤ d) : (homogenize d p).IsHomogeneous d := by
  rw [homogenize]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hm_le : (∑ i ∈ m.support, m i) ≤ d := (deg_support_le_totalDegree hm).trans hd
  have h1 : (X (none : Option ι) ^ (d - ∑ i ∈ m.support, m i) :
      MvPolynomial (Option ι) ℝ).IsHomogeneous (d - ∑ i ∈ m.support, m i) :=
    isHomogeneous_X_pow none _
  have h2 : (rename some (monomial m (p.coeff m))).IsHomogeneous (∑ i ∈ m.support, m i) := by
    rw [rename_monomial]
    refine isHomogeneous_monomial (p.coeff m) ?_
    rw [Finsupp.degree_apply]
    change (Finsupp.mapDomain some m).sum (fun _ e ↦ e) = ∑ i ∈ m.support, m i
    exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  simpa [Nat.sub_add_cancel hm_le] using h1.mul h2

private lemma aeval_homogenize_of_ne_zero {K ι : Type*} [Field K] [Algebra ℝ K]
    {d : ℕ} {p : MvPolynomial ι ℝ} (hd : p.totalDegree ≤ d) {z₀ : K} (hz₀ : z₀ ≠ 0) (z : ι → K) :
    MvPolynomial.aeval (fun o : Option ι ↦ Option.elim o z₀ z) (homogenize d p) =
      z₀ ^ d * MvPolynomial.aeval (fun i ↦ z₀⁻¹ * z i) p := by
  rw [homogenize, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (∑ i ∈ m.support, m i) ≤ d := (deg_support_le_totalDegree hm).trans hd
  rw [map_mul, map_pow, aeval_X, Option.elim_none, aeval_rename, Function.comp_def]
  simp only [Option.elim_some, aeval_monomial, Finsupp.prod]
  have hprod : ∏ i ∈ m.support, (z₀⁻¹ * z i) ^ m i =
      (z₀⁻¹) ^ (∑ i ∈ m.support, m i) * ∏ i ∈ m.support, z i ^ m i := by
    simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow : z₀ ^ (d - ∑ i ∈ m.support, m i) = z₀ ^ d * (z₀⁻¹) ^ (∑ i ∈ m.support, m i) := by
    have h1 : z₀ ^ d = z₀ ^ (d - ∑ i ∈ m.support, m i) * z₀ ^ (∑ i ∈ m.support, m i) := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz₀, one_pow, mul_one]
  rw [hprod, hpow]; ring

/-- For `p.totalDegree ≤ d` and `x₀ ≠ 0`, evaluating `homogenize d p` at `Option.elim · x₀ x`
gives `x₀ ^ d * eval (x₀⁻¹ • x) p`. -/
theorem eval_homogenize_of_ne_zero {ι : Type*} {d : ℕ} {p : MvPolynomial ι ℝ}
    (hd : p.totalDegree ≤ d) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (x : ι → ℝ) :
    eval (fun o ↦ Option.elim o x₀ x) (homogenize d p) = x₀ ^ d * eval (x₀⁻¹ • x) p := by
  rw [← aeval_eq_eval, aeval_homogenize_of_ne_zero hd hx₀ x, aeval_eq_eval]; rfl

/-- Dehomogenizing `homogenize d p` at `x₀ = 1` recovers `eval x p`. -/
@[simp] theorem eval_homogenize_one {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ)
    (x : ι → ℝ) : eval (fun o ↦ Option.elim o 1 x) (homogenize d p) = eval x p := by
  rw [homogenize, map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_pow, eval_X, Option.elim_none, one_pow, one_mul, ← aeval_eq_eval, aeval_rename,
    Function.comp_def, aeval_eq_eval]
  rfl

/-- Evaluating `homogenize d p` at `e₀ = Option.elim · 1 0` recovers `eval 0 p`. -/
theorem eval_homogenize_one_zero {ι : Type*} (d : ℕ) (p : MvPolynomial ι ℝ) :
    eval (fun o ↦ Option.elim o 1 (0 : ι → ℝ)) (homogenize d p) = eval 0 p :=
  eval_homogenize_one d p 0

private lemma aeval_ne_zero_of_splits_im_pos {f : Polynomial ℝ} (hf0 : f ≠ 0) (hf : f.Splits)
    {z : ℂ} (hz : 0 < z.im) : Polynomial.aeval z f ≠ 0 := by
  rw [hf.eq_prod_roots, map_mul, Polynomial.aeval_C]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)) ?_
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    refine mul_ne_zero (fun h0 ↦ ?_) ih
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have him := congrArg Complex.im h0; simp at him; linarith

private lemma im_neg_inv_pos {u : ℂ} (hu : 0 < u.im) : 0 < (-u⁻¹).im := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hu (Complex.normSq_pos.mpr hu0)

/-- Homogenization hyperbolicity bridge: for `0 < eval 0 p` and `p.totalDegree ≤ d`, `p` is a
real-zero polynomial if and only if `homogenize d p` is hyperbolic of degree `d` in direction
`Option.elim · 1 0`. -/
theorem isRealZero_iff_isHyperbolic_homogenize {ι : Type*} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp0 : 0 < eval 0 p) (hd : p.totalDegree ≤ d) :
    p.IsRealZero ↔ (homogenize d p).IsHyperbolic d (fun o ↦ Option.elim o 1 0) := by
  let e₀ : Option ι → ℝ := fun o ↦ Option.elim o 1 0
  have hhom : (homogenize d p).IsHomogeneous d := isHomogeneous_homogenize hd
  have he₀ : eval e₀ (homogenize d p) ≠ 0 := by
    dsimp [e₀]; rw [eval_homogenize_one_zero]; exact hp0.ne'
  rw [isRealZero_iff, isHyperbolic_iff]
  refine ⟨fun ⟨_, hsp⟩ ↦ ⟨hhom, he₀, fun y ↦ ?_⟩, fun ⟨_, _, hsp⟩ ↦ ⟨hp0, fun x ↦ ?_⟩⟩
  · refine Polynomial.splits_of_aeval_complex_ne_zero (linePoly_ne_zero hhom he₀ y)
      fun z hz hzero ↦ ?_
    rw [aeval_complex_linePoly] at hzero
    let u : ℂ := z - (y none : ℂ)
    have hu_im : 0 < u.im := by simp [u, hz]
    have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_im
    let x : ι → ℝ := fun i ↦ y (some i)
    have hfun : (fun o : Option ι ↦ (e₀ o : ℂ) * z - (y o : ℂ)) =
        fun o ↦ Option.elim o u (fun i ↦ -(x i : ℂ)) := by
      ext o; cases o <;> simp [e₀, u, x]
    rw [hfun, aeval_homogenize_of_ne_zero hd hu0] at hzero
    have hray : MvPolynomial.aeval (fun i ↦ u⁻¹ * -(x i : ℂ)) p =
        Polynomial.aeval (-u⁻¹) (rayPoly p x) := by
      rw [aeval_complex_rayPoly]; congr 1; ext i; ring
    rw [hray] at hzero
    exact aeval_ne_zero_of_splits_im_pos (IsRealZero.rayPoly_ne_zero ⟨hp0, hsp⟩ x) (hsp x)
      (im_neg_inv_pos hu_im) ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero d hu0))
  · have hray_ne : rayPoly p x ≠ 0 := fun h0 ↦ by
      have hev := congrArg (Polynomial.eval 0) h0
      simp only [eval_rayPoly, zero_smul, Polynomial.eval_zero] at hev; exact hp0.ne' hev
    refine Polynomial.splits_of_aeval_complex_ne_zero hray_ne fun w hw hzero ↦ ?_
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
    let z : ℂ := -w⁻¹
    have hz_im : 0 < z.im := im_neg_inv_pos hw
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_im
    let y : Option ι → ℝ := fun o ↦ Option.elim o 0 x
    have hline_ne := aeval_ne_zero_of_splits_im_pos (linePoly_ne_zero hhom he₀ y) (hsp y) hz_im
    refine hline_ne ?_
    rw [aeval_complex_linePoly]
    have hfun : (fun o : Option ι ↦ (e₀ o : ℂ) * z - (y o : ℂ)) =
        fun o ↦ Option.elim o z (fun i ↦ -(x i : ℂ)) := by
      ext o; cases o <;> simp [e₀, y]
    rw [hfun, aeval_homogenize_of_ne_zero hd hz0]
    have hray : MvPolynomial.aeval (fun i ↦ z⁻¹ * -(x i : ℂ)) p =
        Polynomial.aeval w (rayPoly p x) := by
      rw [aeval_complex_rayPoly]; congr 1; ext i; dsimp [z]; field_simp [hw0]
    rw [hray, hzero, mul_zero]

/-- Closed hyperbolicity cone slice identification: for `p.IsRealZero` and `p.totalDegree ≤ d`,
`x ∈ rigidlyConvexSet p` iff `(1, x)` belongs to `hyperbolicityCone (homogenize d p) (1, 0)`. -/
theorem mem_rigidlyConvexSet_iff_mem_hyperbolicityCone_homogenize {ι : Type*}
    {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsRealZero) (hd : p.totalDegree ≤ d) (x : ι → ℝ) :
    x ∈ rigidlyConvexSet p ↔
      (fun o ↦ Option.elim o 1 x) ∈
        hyperbolicityCone (homogenize d p) (fun o ↦ Option.elim o 1 0) := by
  have hH := (isRealZero_iff_isHyperbolic_homogenize hp.1 hd).mp hp
  rw [mem_hyperbolicityCone_iff_eval_ne_zero hH, mem_rigidlyConvexSet_iff]
  have hadd : ∀ τ : ℝ, ((fun o ↦ Option.elim o (1 : ℝ) x) +
      τ • (fun o : Option ι ↦ Option.elim o (1 : ℝ) 0)) = fun o ↦ Option.elim o (1 + τ) x := by
    intro τ; ext o; cases o <;> simp
  refine ⟨fun hx τ hτ ↦ ?_, fun hcone s hs ↦ ?_⟩
  · have h1τ : 0 < 1 + τ := by linarith
    rw [hadd, eval_homogenize_of_ne_zero hd h1τ.ne', ← eval_rayPoly]
    refine mul_ne_zero (pow_ne_zero d h1τ.ne') (hx (1 + τ)⁻¹ ⟨inv_nonneg.mpr h1τ.le, ?_⟩)
    exact inv_lt_one_of_one_lt₀ (by linarith)
  · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [eval_rayPoly, zero_smul]; exact hp.1.ne'
    · have hτ_pos : 0 < s⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hs_pos).mpr hs.2)
      have h1 := hcone (s⁻¹ - 1) hτ_pos
      have h1τ : 1 + (s⁻¹ - 1) = s⁻¹ := by ring
      rw [hadd, h1τ, eval_homogenize_of_ne_zero hd (inv_ne_zero hs_pos.ne'), inv_inv,
        ← eval_rayPoly] at h1
      exact right_ne_zero_of_mul h1

/-- Open hyperbolicity cone slice identification: for `p.IsRealZero` and `p.totalDegree ≤ d`,
`x ∈ openRigidlyConvexSet p` iff `(1, x)` belongs to
`openHyperbolicityCone (homogenize d p) (1, 0)`. -/
theorem mem_openRigidlyConvexSet_iff_mem_openHyperbolicityCone_homogenize {ι : Type*}
    {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsRealZero) (hd : p.totalDegree ≤ d) (x : ι → ℝ) :
    x ∈ openRigidlyConvexSet p ↔
      (fun o ↦ Option.elim o 1 x) ∈
        openHyperbolicityCone (homogenize d p) (fun o ↦ Option.elim o 1 0) := by
  have hH := (isRealZero_iff_isHyperbolic_homogenize hp.1 hd).mp hp
  rw [mem_openHyperbolicityCone_iff_eval_ne_zero hH, mem_openRigidlyConvexSet_iff]
  have hadd : ∀ τ : ℝ, ((fun o ↦ Option.elim o (1 : ℝ) x) +
      τ • (fun o : Option ι ↦ Option.elim o (1 : ℝ) 0)) = fun o ↦ Option.elim o (1 + τ) x := by
    intro τ; ext o; cases o <;> simp
  refine ⟨fun hx τ hτ ↦ ?_, fun hcone s hs ↦ ?_⟩
  · have h1τ : 0 < 1 + τ := by linarith
    rw [hadd, eval_homogenize_of_ne_zero hd h1τ.ne', ← eval_rayPoly]
    exact mul_ne_zero (pow_ne_zero d h1τ.ne')
      (hx (1 + τ)⁻¹ ⟨inv_nonneg.mpr h1τ.le, inv_le_one_of_one_le₀ (by linarith)⟩)
  · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [eval_rayPoly, zero_smul]; exact hp.1.ne'
    · have hτ_nn : 0 ≤ s⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hs_pos).mpr hs.2)
      have h1 := hcone (s⁻¹ - 1) hτ_nn
      have h1τ : 1 + (s⁻¹ - 1) = s⁻¹ := by ring
      rw [hadd, h1τ, eval_homogenize_of_ne_zero hd (inv_ne_zero hs_pos.ne'), inv_inv,
        ← eval_rayPoly] at h1
      exact right_ne_zero_of_mul h1

/-! ### Topology, convexity, positivity, and boundedness of rigidly convex sets -/

private lemma continuous_optionElim_one (ι : Type*) :
    Continuous fun (x : ι → ℝ) (o : Option ι) ↦ Option.elim o (1 : ℝ) x :=
  continuous_pi fun o ↦ by cases o; exacts [continuous_const, continuous_apply _]

/-- If `p` is a real-zero polynomial, then `rigidlyConvexSet p` is closed in `ι → ℝ`. -/
theorem isClosed_rigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) :
    IsClosed (rigidlyConvexSet p) := by
  have hH := (isRealZero_iff_isHyperbolic_homogenize hp.1 le_rfl).mp hp
  have heq : rigidlyConvexSet p = (fun x o ↦ Option.elim o (1 : ℝ) x) ⁻¹'
      hyperbolicityCone (homogenize p.totalDegree p) (fun o ↦ Option.elim o 1 0) :=
    Set.ext fun x ↦ mem_rigidlyConvexSet_iff_mem_hyperbolicityCone_homogenize hp le_rfl x
  rw [heq]; exact (isClosed_hyperbolicityCone hH).preimage (continuous_optionElim_one ι)

/-- If `p` is a real-zero polynomial, then `rigidlyConvexSet p` is convex. -/
theorem convex_rigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) :
    Convex ℝ (rigidlyConvexSet p) := by
  have hH := (isRealZero_iff_isHyperbolic_homogenize hp.1 le_rfl).mp hp
  intro x hx y hy a b ha hb hab
  rw [mem_rigidlyConvexSet_iff_mem_hyperbolicityCone_homogenize hp le_rfl] at hx hy ⊢
  have hcomb : (fun o ↦ Option.elim o (1 : ℝ) (a • x + b • y)) =
      a • (fun o ↦ Option.elim o 1 x) + b • (fun o ↦ Option.elim o 1 y) := by
    ext o; cases o <;> simp [hab]
  rw [hcomb]; exact convex_hyperbolicityCone hH hx hy ha hb hab

/-- If `p` is a real-zero polynomial, then `openRigidlyConvexSet p` is open in `ι → ℝ`. -/
theorem isOpen_openRigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) :
    IsOpen (openRigidlyConvexSet p) := by
  have hH := (isRealZero_iff_isHyperbolic_homogenize hp.1 le_rfl).mp hp
  have heq : openRigidlyConvexSet p = (fun x o ↦ Option.elim o (1 : ℝ) x) ⁻¹'
      openHyperbolicityCone (homogenize p.totalDegree p) (fun o ↦ Option.elim o 1 0) :=
    Set.ext fun x ↦ mem_openRigidlyConvexSet_iff_mem_openHyperbolicityCone_homogenize hp le_rfl x
  rw [heq]; exact (isOpen_openHyperbolicityCone hH).preimage (continuous_optionElim_one ι)

/-- If `p` is a real-zero polynomial, then `openRigidlyConvexSet p` is convex. -/
theorem convex_openRigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) :
    Convex ℝ (openRigidlyConvexSet p) := by
  have hH := (isRealZero_iff_isHyperbolic_homogenize hp.1 le_rfl).mp hp
  intro x hx y hy a b ha hb hab
  rw [mem_openRigidlyConvexSet_iff_mem_openHyperbolicityCone_homogenize hp le_rfl] at hx hy ⊢
  have hcomb : (fun o ↦ Option.elim o (1 : ℝ) (a • x + b • y)) =
      a • (fun o ↦ Option.elim o 1 x) + b • (fun o ↦ Option.elim o 1 y) := by
    ext o; cases o <;> simp [hab]
  rw [hcomb]; exact convex_openHyperbolicityCone hH hx hy ha hb hab

/-- The origin `0` belongs to `openRigidlyConvexSet p` for every real-zero polynomial `p`. -/
theorem zero_mem_openRigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) :
    (0 : ι → ℝ) ∈ openRigidlyConvexSet p :=
  fun s _ ↦ by rw [rayPoly_zero_right, Polynomial.eval_C]; exact hp.1.ne'

/-- The closure of `openRigidlyConvexSet p` equals `rigidlyConvexSet p`. -/
theorem closure_openRigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) :
    closure (openRigidlyConvexSet p) = rigidlyConvexSet p := by
  refine Set.Subset.antisymm ((isClosed_rigidlyConvexSet hp).closure_subset_iff.mpr
    (openRigidlyConvexSet_subset_rigidlyConvexSet p)) fun x hx ↦ ?_
  have hcont : Continuous fun r : ℝ ↦ r • x := continuous_id.smul continuous_const
  have ht1 := hcont.tendsto 1; simp only [one_smul] at ht1
  have : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  refine mem_closure_of_tendsto (ht1.mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr s hs
  rw [eval_rayPoly, smul_smul, ← eval_rayPoly]
  refine hx (s * r) ⟨mul_nonneg hs.1 hr.1.le, ?_⟩
  exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hs.2 hr.1.le) hr.2

/-- The interior of `rigidlyConvexSet p` equals `openRigidlyConvexSet p`. -/
theorem interior_rigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ} (hp : p.IsRealZero) :
    interior (rigidlyConvexSet p) = openRigidlyConvexSet p := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (openRigidlyConvexSet_subset_rigidlyConvexSet p)
      (isOpen_openRigidlyConvexSet hp))
  have hcont : Continuous fun r : ℝ ↦ r • x := continuous_id.smul continuous_const
  have ht1 := hcont.tendsto 1; simp only [one_smul] at ht1
  have : (nhdsWithin (1 : ℝ) (Set.Ioi (1 : ℝ))).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  rcases (((ht1.eventually (isOpen_interior.mem_nhds hx)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ)))).exists with ⟨r, hr_int, hr_gt⟩
  have hr1 : (1 : ℝ) < r := hr_gt
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  intro s hs
  have hmem := interior_subset hr_int (s / r) ⟨div_nonneg hs.1 hr_pos.le,
    (div_lt_one hr_pos).mpr (lt_of_le_of_lt hs.2 hr1)⟩
  rwa [eval_rayPoly, smul_smul, div_mul_cancel₀ _ hr_pos.ne', ← eval_rayPoly] at hmem

/-- The origin belongs to `interior (rigidlyConvexSet p)` when `p.IsRealZero`. -/
theorem zero_mem_interior_rigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) : (0 : ι → ℝ) ∈ interior (rigidlyConvexSet p) := by
  rw [interior_rigidlyConvexSet hp]; exact zero_mem_openRigidlyConvexSet hp

/-- Every point in `openRigidlyConvexSet p` satisfies `0 < eval x p`. -/
theorem eval_pos_of_mem_openRigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) {x : ι → ℝ} (hx : x ∈ openRigidlyConvexSet p) : 0 < eval x p := by
  by_contra hle; push Not at hle
  rcases intermediate_value_Icc' zero_le_one (rayPoly p x).continuous.continuousOn
    ⟨by simpa using hle, by simpa using hp.1.le⟩ with ⟨s, hs, hs0⟩
  exact hx s hs hs0

/-- Every point in `rigidlyConvexSet p` satisfies `0 ≤ eval x p`. -/
theorem eval_nonneg_of_mem_rigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) {x : ι → ℝ} (hx : x ∈ rigidlyConvexSet p) : 0 ≤ eval x p := by
  by_contra hlt; push Not at hlt
  rcases intermediate_value_Icc' zero_le_one (rayPoly p x).continuous.continuousOn
    ⟨by simpa using hlt.le, by simpa using hp.1.le⟩ with ⟨s, hs, hs0⟩
  have hs_ne : s ≠ 1 := fun hs1 ↦ hlt.ne (by simpa [hs1] using hs0)
  exact hx s ⟨hs.1, lt_of_le_of_ne hs.2 hs_ne⟩ hs0

/-- `p` vanishes identically on `frontier (rigidlyConvexSet p)`. -/
theorem eval_eq_zero_of_mem_frontier_rigidlyConvexSet {ι : Type*} {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) {x : ι → ℝ} (hx : x ∈ frontier (rigidlyConvexSet p)) : eval x p = 0 := by
  rw [frontier, (isClosed_rigidlyConvexSet hp).closure_eq, interior_rigidlyConvexSet hp] at hx
  rcases hx with ⟨hx_cl, hx_not_open⟩
  simp only [mem_openRigidlyConvexSet_iff, not_forall, Classical.not_not] at hx_not_open
  rcases hx_not_open with ⟨s, hs_Icc, hs0⟩
  rcases eq_or_lt_of_le hs_Icc.2 with rfl | hs_lt
  · simpa using hs0
  · exact (hx_cl s ⟨hs_Icc.1, hs_lt⟩ hs0).elim

/-- Boundedness characterization for `rigidlyConvexSet p`: when `ι` is finite and `p.IsRealZero`,
`rigidlyConvexSet p` is bounded if and only if for every `x ≠ 0`, `rayPoly p x` has at least one
strictly positive root. -/
theorem isBounded_rigidlyConvexSet_iff {ι : Type*} [Finite ι] {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) :
    Bornology.IsBounded (rigidlyConvexSet p) ↔
      ∀ x : ι → ℝ, x ≠ 0 → ∃ s > 0, (rayPoly p x).IsRoot s := by
  have := Fintype.ofFinite ι
  refine ⟨fun hbdd x hx ↦ ?_, fun hroot ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rcases (Metric.isBounded_iff_subset_closedBall 0).mp hbdd with ⟨R, hR⟩
    let c : ℝ := (max R 0 + 1) / ‖x‖
    have hc_pos : 0 < c := div_pos (by positivity) hx_norm
    have hmem : c • x ∈ rigidlyConvexSet p := fun s hs ↦ by
      rw [eval_rayPoly, smul_smul, ← eval_rayPoly]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using hp.1.ne'
      · exact hno (s * c) (mul_pos hs_pos hc_pos)
    have hle : ‖c • x‖ ≤ R := by simpa using hR hmem
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hx_norm.ne'] at hle
    linarith [le_max_left R 0]
  · by_contra hunbdd
    have h0_mem : (0 : ι → ℝ) ∈ rigidlyConvexSet p :=
      openRigidlyConvexSet_subset_rigidlyConvexSet p (zero_mem_openRigidlyConvexSet hp)
    have hconv := convex_rigidlyConvexSet hp
    let K : ℕ → Set (ι → ℝ) := fun n ↦ Metric.sphere 0 1 ∩ {u | (n : ℝ) • u ∈ rigidlyConvexSet p}
    have hcl_smul : ∀ n : ℕ, IsClosed {u : ι → ℝ | (n : ℝ) • u ∈ rigidlyConvexSet p} := fun n ↦
      (isClosed_rigidlyConvexSet hp).preimage
        (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i))
    have hanti : ∀ n : ℕ, K (n + 1) ⊆ K n := fun n u ⟨hu_sph, hu_mem⟩ ↦ ⟨hu_sph, by
      change (n : ℝ) • u ∈ rigidlyConvexSet p
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hθ0 : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := div_nonneg (Nat.cast_nonneg n) hpos.le
      have hθ1 : 0 ≤ 1 - (n : ℝ) / ((n : ℝ) + 1) :=
        sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
      have heq : (n : ℝ) • u = (1 - (n : ℝ) / ((n : ℝ) + 1)) • (0 : ι → ℝ) +
          ((n : ℝ) / ((n : ℝ) + 1)) • (((n + 1 : ℕ) : ℝ) • u) := by
        rw [smul_zero, zero_add, smul_smul]; push_cast; rw [div_mul_cancel₀ _ hpos.ne']
      rw [heq]; exact hconv h0_mem hu_mem hθ1 hθ0 (by ring)⟩
    have hne_K : ∀ n : ℕ, (K n).Nonempty := fun n ↦ by
      have hnot_sub : ¬ (rigidlyConvexSet p ⊆ Metric.closedBall 0 (n : ℝ)) := fun hsub ↦
        hunbdd ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨n, hsub⟩)
      rcases Set.not_subset.mp hnot_sub with ⟨y, hy_mem, hy_out⟩
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy_out
      have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (Nat.cast_nonneg n) hy_out
      refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      · change (n : ℝ) • (‖y‖⁻¹ • y) ∈ rigidlyConvexSet p
        have hθ0 : 0 ≤ (n : ℝ) / ‖y‖ := div_nonneg (Nat.cast_nonneg n) hy_pos.le
        have hθ1 : 0 ≤ 1 - (n : ℝ) / ‖y‖ := sub_nonneg.mpr ((div_le_one hy_pos).mpr hy_out.le)
        have heq : (n : ℝ) • (‖y‖⁻¹ • y) =
            (1 - (n : ℝ) / ‖y‖) • (0 : ι → ℝ) + ((n : ℝ) / ‖y‖) • y := by
          rw [smul_zero, zero_add, smul_smul, div_eq_mul_inv]
        rw [heq]; exact hconv h0_mem hy_mem hθ1 hθ0 (by ring)
    have hcl : ∀ n : ℕ, IsClosed (K n) := fun n ↦ Metric.isClosed_sphere.inter (hcl_smul n)
    have hbox : IsCompact (Set.univ.pi fun _ : ι ↦ Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK0_compact : IsCompact (K 0) :=
      hbox.of_isClosed_subset (hcl 0) fun u ⟨hu_sph, _⟩ i _ ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hu_sph
        have hi : ‖u i‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hu_sph.le i
        exact abs_le.mp (by rwa [Real.norm_eq_abs] at hi)
    rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hanti hne_K
      hK0_compact hcl with ⟨u, hu_all⟩
    rw [Set.mem_iInter] at hu_all
    have hu_ne : u ≠ 0 := by intro hu0; have h1 := (hu_all 0).1; simp [hu0] at h1
    rcases hroot u hu_ne with ⟨s, hs_pos, hs_root⟩
    rcases exists_nat_gt s with ⟨n, hn_gt⟩
    have hn_pos : (0 : ℝ) < n := lt_trans hs_pos hn_gt
    have hmem_n := (hu_all n).2 (s / n)
      ⟨div_nonneg hs_pos.le hn_pos.le, (div_lt_one hn_pos).mpr hn_gt⟩
    rw [eval_rayPoly, smul_smul, div_mul_cancel₀ _ hn_pos.ne', ← eval_rayPoly] at hmem_n
    exact hmem_n hs_root.eq_zero

/-- Homogenized boundedness characterization: when `ι` is finite and `p.IsRealZero`,
`rigidlyConvexSet p` is bounded iff for every `x ≠ 0` there exists `u > 0` with
`eval (Option.elim · u x) (homogenize p.totalDegree p) = 0`. -/
theorem isBounded_rigidlyConvexSet_iff_homogenize {ι : Type*} [Finite ι] {p : MvPolynomial ι ℝ}
    (hp : p.IsRealZero) :
    Bornology.IsBounded (rigidlyConvexSet p) ↔
      ∀ x : ι → ℝ, x ≠ 0 →
        ∃ u > 0, eval (fun o ↦ Option.elim o u x) (homogenize p.totalDegree p) = 0 := by
  rw [isBounded_rigidlyConvexSet_iff hp]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases h x hx with ⟨s, hs_pos, hs_root⟩
    refine ⟨s⁻¹, inv_pos.mpr hs_pos, ?_⟩
    rw [eval_homogenize_of_ne_zero le_rfl (inv_ne_zero hs_pos.ne'), inv_inv, ← eval_rayPoly,
      hs_root.eq_zero, mul_zero]
  · rcases h x hx with ⟨u, hu_pos, hu0⟩
    rw [eval_homogenize_of_ne_zero le_rfl hu_pos.ne', ← eval_rayPoly] at hu0
    exact ⟨u⁻¹, inv_pos.mpr hu_pos,
      (mul_eq_zero.mp hu0).resolve_left (pow_ne_zero p.totalDegree hu_pos.ne')⟩

/-! ### Non-real-zero concrete witness -/

/-- Negative witness: `1 + X 0 ^ 2` on `Fin 1 → ℝ` satisfies `eval 0 p = 1 > 0` yet is not a
real-zero polynomial. -/
theorem not_isRealZero_one_add_X_sq :
    ¬ IsRealZero (1 + (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2) := by
  intro hp
  have hsp := hp.2 (fun _ ↦ 1)
  have hray : rayPoly (1 + (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2) (fun _ ↦ 1) =
      Polynomial.X ^ 2 + 1 := Polynomial.funext fun s ↦ by rw [eval_rayPoly]; simp; ring
  rw [hray] at hsp
  exact Polynomial.not_isPosLeadRealRooted_X_sq_add_one ⟨hsp, by
    have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]; norm_num⟩

end MvPolynomial

namespace Matrix

/-! ### Monic determinantal LMI polynomials and spectrahedra -/

/-- Monic determinantal polynomial `det (I_m + ∑ i, X i • A i)` in `MvPolynomial ι ℝ`. -/
noncomputable def detLmiPoly {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (A : ι → Matrix m m ℝ) : MvPolynomial ι ℝ :=
  (Matrix.of fun j k ↦
    (if j = k then (1 : MvPolynomial ι ℝ) else 0) +
      ∑ i : ι, MvPolynomial.X i * MvPolynomial.C (A i j k)).det

/-- Unfolded formula for `detLmiPoly`. -/
theorem detLmiPoly_def {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (A : ι → Matrix m m ℝ) :
    detLmiPoly A = (Matrix.of fun j k ↦
      (if j = k then (1 : MvPolynomial ι ℝ) else 0) +
        ∑ i : ι, MvPolynomial.X i * MvPolynomial.C (A i j k)).det := by rfl

/-- Evaluating `detLmiPoly A` at `x : ι → ℝ` yields `(lmiEval 1 A x).det`. -/
@[simp, grind =] theorem eval_detLmiPoly {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (A : ι → Matrix m m ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (detLmiPoly A) = (lmiEval 1 A x).det := by
  rw [detLmiPoly, RingHom.map_det]
  congr 1; ext j k
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, lmiEval_apply, Matrix.one_apply]

/-- The total degree of `detLmiPoly A` is at most `Fintype.card m`. -/
theorem totalDegree_detLmiPoly_le {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (A : ι → Matrix m m ℝ) : (detLmiPoly A).totalDegree ≤ Fintype.card m := by
  let M : Matrix m m (MvPolynomial ι ℝ) := Matrix.of fun j k ↦
    (if j = k then (1 : MvPolynomial ι ℝ) else 0) +
      ∑ i : ι, MvPolynomial.X i * MvPolynomial.C (A i j k)
  have hentry : ∀ j k : m, (M j k).totalDegree ≤ 1 := fun j k ↦ by
    dsimp only [M, Matrix.of_apply]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  rw [detLmiPoly_def, show (Matrix.of _) = M from rfl, Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  have hzsmul : ∀ (z : ℤ) (q : MvPolynomial ι ℝ), (z • q).totalDegree ≤ q.totalDegree :=
    fun z q ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ z q, ← MvPolynomial.C_mul']
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add])
  refine (hzsmul _ _).trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc ∑ j : m, (M (σ j) j).totalDegree ≤ ∑ _ : m, 1 := Finset.sum_le_sum fun j _ ↦ hentry (σ j) j
    _ = Fintype.card m := by simp

/-- Spectral factorization of the ray polynomial of `detLmiPoly A` along `x : ι → ℝ`: for
`hM : (∑ i, x i • A i).IsHermitian`, `rayPoly (detLmiPoly A) x` factors into linear terms
`∏ j, (1 + C (hM.eigenvalues j) * X)`. -/
theorem rayPoly_detLmiPoly_eq_prod {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (A : ι → Matrix m m ℝ) {x : ι → ℝ} (hM : (∑ i : ι, x i • A i).IsHermitian) :
    MvPolynomial.rayPoly (detLmiPoly A) x =
      ∏ j : m, (1 + Polynomial.C (hM.eigenvalues j) * Polynomial.X) :=
  Polynomial.funext fun s ↦ by
    rw [MvPolynomial.eval_rayPoly, eval_detLmiPoly]
    have hlmi : lmiEval 1 A (s • x) = 1 - (-s) • ∑ i : ι, x i • A i := by
      ext j k; simp [lmiEval_apply, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
    rw [hlmi, hM.det_one_sub_smul (-s), Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp; ring

private lemma rootMultiplicity_C_mul_poly {c : ℝ} (hc : c ≠ 0) (p : Polynomial ℝ) (r : ℝ) :
    (Polynomial.C c * p).rootMultiplicity r = p.rootMultiplicity r := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hcp0 : Polynomial.C c * p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp0
  refine le_antisymm ?_ ?_
  · rw [Polynomial.rootMultiplicity_le_iff hcp0]; intro hdvd
    refine Polynomial.pow_rootMultiplicity_not_dvd hp0 r ?_
    have hmul := dvd_mul_of_dvd_right hdvd (Polynomial.C c⁻¹)
    rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul] at hmul
  · rw [Polynomial.le_rootMultiplicity_iff hcp0]
    exact dvd_mul_of_dvd_right (Polynomial.pow_rootMultiplicity_dvd p r) _

private lemma rootMultiplicity_finset_prod {α : Type*} (s : Finset α) (f : α → Polynomial ℝ)
    (hf : ∀ a ∈ s, f a ≠ 0) (r : ℝ) :
    (∏ a ∈ s, f a).rootMultiplicity r = ∑ a ∈ s, (f a).rootMultiplicity r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht0 : (∏ b ∈ t, f b) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert hat, Finset.sum_insert hat,
      Polynomial.rootMultiplicity_mul (mul_ne_zero ha0 ht0),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma rootMultiplicity_X_sub_C_eq_ite (a r : ℝ) :
    (Polynomial.X - Polynomial.C a).rootMultiplicity r = if a = r then 1 else 0 := by
  split_ifs with h
  · subst h; exact Polynomial.rootMultiplicity_X_sub_C_self
  · refine Polynomial.rootMultiplicity_eq_zero fun hr ↦ h ?_
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
    exact (sub_eq_zero.mp hr).symm

private lemma rootMultiplicity_one_add_C_mul_X (μ : ℝ) {lam : ℝ} (hlam : lam ≠ 1) :
    (1 + Polynomial.C μ * Polynomial.X).rootMultiplicity (1 - lam)⁻¹ =
      if 1 + μ = lam then 1 else 0 := by
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  split_ifs with h
  · have hμ : μ = lam - 1 := by linarith
    have hμ0 : μ ≠ 0 := by intro h0; apply hlam; linarith
    have hfac : (1 + Polynomial.C μ * Polynomial.X) =
        Polynomial.C μ * (Polynomial.X - Polynomial.C (1 - lam)⁻¹) :=
      Polynomial.funext fun s ↦ by simp [hμ]; field_simp [h1lam]; ring
    rw [hfac, rootMultiplicity_C_mul_poly hμ0, Polynomial.rootMultiplicity_X_sub_C_self]
  · refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ h ?_
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hroot
    have hmul : (1 - lam) * (1 + μ * (1 - lam)⁻¹) = 0 := by rw [hroot, mul_zero]
    rw [mul_add, mul_one, mul_comm, mul_assoc, inv_mul_cancel₀ h1lam, mul_one] at hmul
    linarith

private lemma isHermitian_sum_smul {m ι : Type*} [Fintype ι] {A : ι → Matrix m m ℝ}
    (hA : ∀ i : ι, (A i).IsSymm) (x : ι → ℝ) : (∑ i : ι, x i • A i).IsHermitian := by
  have h0 : (0 : Matrix m m ℝ).IsHermitian := Matrix.isHermitian_zero
  have h := isHermitian_lmiEval h0 (fun i ↦ Matrix.isHermitian_iff_isSymm.mpr (hA i)) x
  simpa [lmiEval_def] using h

private lemma charpoly_lmiEval_eq_prod {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {A : ι → Matrix m m ℝ} {x : ι → ℝ} (hM : (∑ i : ι, x i • A i).IsHermitian) :
    (lmiEval 1 A x).charpoly =
      ∏ j : m, (Polynomial.X - Polynomial.C (1 + hM.eigenvalues j)) := by
  have hlmi : lmiEval 1 A x = 1 - (-1 : ℝ) • ∑ i : ι, x i • A i := by
    ext j k; simp [lmiEval_apply, Matrix.sum_apply]
  rw [hlmi, hM.one_sub_smul_eq_conjStarAlgAut_diagonal (-1 : ℝ), Unitary.conjStarAlgAut_apply,
    Matrix.charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
    Matrix.charpoly_diagonal]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Eigenvalue–root multiplicity correspondence (characteristic polynomial form): for symmetric
`A i` and `lam ≠ 1`, the root multiplicity of `(1 - lam)⁻¹` in `rayPoly (detLmiPoly A) x` equals
the root multiplicity of `lam` in `(lmiEval 1 A x).charpoly`. -/
theorem rootMultiplicity_rayPoly_detLmiPoly_eq_charpoly {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {A : ι → Matrix m m ℝ} (hA : ∀ i : ι, (A i).IsSymm) (x : ι → ℝ) {lam : ℝ}
    (hlam : lam ≠ 1) :
    (MvPolynomial.rayPoly (detLmiPoly A) x).rootMultiplicity (1 - lam)⁻¹ =
      (lmiEval 1 A x).charpoly.rootMultiplicity lam := by
  have hM := isHermitian_sum_smul hA x
  rw [rayPoly_detLmiPoly_eq_prod A hM, charpoly_lmiEval_eq_prod hM,
    rootMultiplicity_finset_prod _ _ (fun j _ h0 ↦ by
      have := congrArg (Polynomial.eval 0) h0; simp at this),
    rootMultiplicity_finset_prod _ _ (fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rootMultiplicity_one_add_C_mul_X _ hlam, rootMultiplicity_X_sub_C_eq_ite]

/-- Eigenvalue–root multiplicity correspondence (eigenvalue count form): for symmetric `A i`,
`hAx : (lmiEval 1 A x).IsHermitian`, and `lam ≠ 1`, the root multiplicity of `(1 - lam)⁻¹` in
`rayPoly (detLmiPoly A) x` equals `Fintype.card {j : m // hAx.eigenvalues j = lam}`. -/
theorem rootMultiplicity_rayPoly_detLmiPoly_eq_card_eigenvalues {m ι : Type*} [Fintype m]
    [DecidableEq m] [Fintype ι] {A : ι → Matrix m m ℝ} (hA : ∀ i : ι, (A i).IsSymm) {x : ι → ℝ}
    (hAx : (lmiEval 1 A x).IsHermitian) {lam : ℝ} (hlam : lam ≠ 1) :
    (MvPolynomial.rayPoly (detLmiPoly A) x).rootMultiplicity (1 - lam)⁻¹ =
      Fintype.card {j : m // hAx.eigenvalues j = lam} := by
  classical
  rw [rootMultiplicity_rayPoly_detLmiPoly_eq_charpoly hA x hlam, hAx.charpoly_eq,
    rootMultiplicity_finset_prod _ _ (fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [RCLike.ofReal_real_eq_id, id_eq, rootMultiplicity_X_sub_C_eq_ite, Finset.sum_boole,
    Nat.cast_id, Fintype.card_subtype]

/-- For `lam ≠ 1`, `(lmiEval 1 A x - lam • 1).det = 0` holds iff `(1 - lam)⁻¹` belongs to
`(rayPoly (detLmiPoly A) x).roots`. -/
theorem det_lmiEval_sub_smul_eq_zero_iff {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    (A : ι → Matrix m m ℝ) (x : ι → ℝ) {lam : ℝ} (hlam : lam ≠ 1) :
    (lmiEval 1 A x - lam • 1).det = 0 ↔
      (1 - lam)⁻¹ ∈ (MvPolynomial.rayPoly (detLmiPoly A) x).roots := by
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hscale : lmiEval 1 A x - lam • (1 : Matrix m m ℝ) =
      (1 - lam) • lmiEval 1 A ((1 - lam)⁻¹ • x) := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, lmiEval_apply, Matrix.one_apply,
      Pi.smul_apply, mul_add, Finset.mul_sum]
    have hsum : (∑ i : ι, (1 - lam) * ((1 - lam)⁻¹ * x i * A i j k)) =
        ∑ i : ι, x i * A i j k := Finset.sum_congr rfl fun i _ ↦ by field_simp [h1lam]
    rw [hsum]; split_ifs <;> ring
  have hray_ne : MvPolynomial.rayPoly (detLmiPoly A) x ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [MvPolynomial.eval_rayPoly, zero_smul, eval_detLmiPoly, lmiEval_zero, det_one,
      Polynomial.eval_zero, one_ne_zero] at hev
  rw [hscale, Matrix.det_smul, ← eval_detLmiPoly, ← MvPolynomial.eval_rayPoly,
    mul_eq_zero_iff_left (pow_ne_zero _ h1lam), Polynomial.mem_roots hray_ne, Polynomial.IsRoot]

/-- For symmetric matrices `A : ι → Matrix m m ℝ`, `detLmiPoly A` is a real-zero polynomial. -/
theorem isRealZero_detLmiPoly {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {A : ι → Matrix m m ℝ} (hA : ∀ i : ι, (A i).IsSymm) : (detLmiPoly A).IsRealZero := by
  refine ⟨by rw [eval_detLmiPoly, lmiEval_zero, det_one]; exact zero_lt_one, fun x ↦ ?_⟩
  rw [rayPoly_detLmiPoly_eq_prod A (isHermitian_sum_smul hA x)]
  have hdeg : ∀ j : m, (1 + Polynomial.C ((isHermitian_sum_smul hA x).eigenvalues j) *
      Polynomial.X).natDegree ≤ 1 := fun j ↦
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  exact Polynomial.Splits.prod fun j _ ↦ Polynomial.Splits.of_natDegree_le_one (hdeg j)

/-- Exact spectrahedral representation: for symmetric `A`, `rigidlyConvexSet (detLmiPoly A)`
equals `spectrahedron 1 A`. -/
theorem rigidlyConvexSet_detLmiPoly {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {A : ι → Matrix m m ℝ} (hA : ∀ i : ι, (A i).IsSymm) :
    MvPolynomial.rigidlyConvexSet (detLmiPoly A) = spectrahedron 1 A := by
  ext x
  have hM := isHermitian_sum_smul hA x
  have hlmi : lmiEval 1 A x = 1 - (-1 : ℝ) • ∑ i : ι, x i • A i := by
    ext j k; simp [lmiEval_apply, Matrix.sum_apply]
  have hpsd : (lmiEval 1 A x).PosSemidef ↔ ∀ j : m, 0 ≤ 1 + hM.eigenvalues j := by
    rw [hlmi, hM.one_sub_smul_eq_conjStarAlgAut_diagonal (-1 : ℝ), Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
      Matrix.posSemidef_diagonal_iff]
    exact forall_congr' fun j ↦ by simp
  rw [MvPolynomial.mem_rigidlyConvexSet_iff, mem_spectrahedron_iff, hpsd,
    rayPoly_detLmiPoly_eq_prod A hM]
  simp_rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  refine ⟨fun h j ↦ ?_, fun h s hs j ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hgt1 : 1 < -hM.eigenvalues j := by linarith
    have hpos : 0 < -hM.eigenvalues j := lt_trans zero_lt_one hgt1
    have hs_mem : (-hM.eigenvalues j)⁻¹ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hpos.le, inv_lt_one_of_one_lt₀ hgt1⟩
    exact h _ hs_mem j (by
      have hne : hM.eigenvalues j ≠ 0 := by linarith
      rw [inv_neg]; field_simp [hne]; ring)
  · have hid : 1 + hM.eigenvalues j * s = (1 - s) + s * (1 + hM.eigenvalues j) := by ring
    have hpos : 0 < 1 + hM.eigenvalues j * s := by
      rw [hid]; linarith [hs.2, mul_nonneg hs.1 (h j)]
    exact hpos.ne'

/-- Exact open spectrahedral representation: for symmetric `A`,
`openRigidlyConvexSet (detLmiPoly A)` equals `{x | (lmiEval 1 A x).PosDef}`. -/
theorem openRigidlyConvexSet_detLmiPoly {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {A : ι → Matrix m m ℝ} (hA : ∀ i : ι, (A i).IsSymm) :
    MvPolynomial.openRigidlyConvexSet (detLmiPoly A) = {x | (lmiEval 1 A x).PosDef} := by
  ext x
  have hM := isHermitian_sum_smul hA x
  have hlmi : lmiEval 1 A x = 1 - (-1 : ℝ) • ∑ i : ι, x i • A i := by
    ext j k; simp [lmiEval_apply, Matrix.sum_apply]
  have hpd : (lmiEval 1 A x).PosDef ↔ ∀ j : m, 0 < 1 + hM.eigenvalues j := by
    rw [hlmi, hM.posDef_one_sub_smul_iff (-1 : ℝ)]
    exact forall_congr' fun j ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [MvPolynomial.mem_openRigidlyConvexSet_iff, Set.mem_ofPred_eq, hpd,
    rayPoly_detLmiPoly_eq_prod A hM]
  simp_rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  refine ⟨fun h j ↦ ?_, fun h s hs j ↦ ?_⟩
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact h 1 ⟨zero_le_one, le_rfl⟩ j (by linarith)
    · have hgt1 : 1 < -hM.eigenvalues j := by linarith
      have hpos : 0 < -hM.eigenvalues j := lt_trans zero_lt_one hgt1
      have hs_mem : (-hM.eigenvalues j)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨inv_nonneg.mpr hpos.le, (inv_lt_one_of_one_lt₀ hgt1).le⟩
      exact h _ hs_mem j (by
        have hne : hM.eigenvalues j ≠ 0 := by linarith
        rw [inv_neg]; field_simp [hne]; ring)
  · have hid : 1 + hM.eigenvalues j * s = (1 - s) + s * (1 + hM.eigenvalues j) := by ring
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · have hpos : 0 < 1 + hM.eigenvalues j * s := by
        rw [hid]; linarith [hs.2, mul_pos hs_pos (h j)]
      exact hpos.ne'

/-! ### Concrete Pauli unit-disk determinantal witnesses -/

/-- The `2 × 2` real symmetric Pauli matrices `A₀ = diag(1, -1)` and `A₁ = [[0, 1], [1, 0]]`
realizing the closed Euclidean unit disk as `spectrahedron 1 pauliDiskLmi`. -/
def pauliDiskLmi (l : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if l = 0 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
    else (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0)

/-- Unfolded formula for `pauliDiskLmi`. -/
theorem pauliDiskLmi_def (l : Fin 2) :
    pauliDiskLmi l = Matrix.of fun i j ↦
      if l = 0 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
      else (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0) := by rfl

/-- Entrywise formula for `pauliDiskLmi`. -/
@[simp, grind =] theorem pauliDiskLmi_apply (l i j : Fin 2) :
    pauliDiskLmi l i j =
      if l = 0 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0)
      else (if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0) := by rfl

private lemma isSymm_pauliDiskLmi (l : Fin 2) : (pauliDiskLmi l).IsSymm := by
  ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp

/-- Explicit determinantal polynomial of `pauliDiskLmi`:
`detLmiPoly pauliDiskLmi = 1 - X 0 ^ 2 - X 1 ^ 2`. -/
theorem detLmiPoly_pauliDiskLmi :
    detLmiPoly pauliDiskLmi =
      1 - (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 - MvPolynomial.X 1 ^ 2 := by
  rw [detLmiPoly_def, Matrix.det_fin_two]
  simp [Matrix.of_apply, Fin.sum_univ_two]
  ring

/-- The Pauli determinantal polynomial `detLmiPoly pauliDiskLmi` is a smooth real-zero
polynomial. -/
theorem isSmoothRealZero_detLmiPoly_pauliDiskLmi :
    (detLmiPoly pauliDiskLmi).IsSmoothRealZero := by
  refine ⟨isRealZero_detLmiPoly isSymm_pauliDiskLmi, fun x hx r ↦ ?_⟩
  have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
  set ρ : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsq_pos
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_sq : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hsq_pos.le
  let q₁ : Polynomial ℝ := Polynomial.C (-ρ) * (Polynomial.X - Polynomial.C ρ⁻¹)
  let q₂ : Polynomial ℝ := Polynomial.C ρ * (Polynomial.X - Polynomial.C (-ρ⁻¹))
  have hfac : MvPolynomial.rayPoly (detLmiPoly pauliDiskLmi) x = q₁ * q₂ :=
    Polynomial.funext fun s ↦ by
      rw [MvPolynomial.eval_rayPoly, detLmiPoly_pauliDiskLmi]
      simp only [q₁, q₂, map_sub, map_one, map_pow, MvPolynomial.eval_X, Pi.smul_apply,
        smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X]
      calc 1 - (s * x 0) ^ 2 - (s * x 1) ^ 2 = 1 - (x 0 ^ 2 + x 1 ^ 2) * s ^ 2 := by ring
        _ = 1 - ρ ^ 2 * s ^ 2 := by rw [hρ_sq]
        _ = -ρ * (s - ρ⁻¹) * (ρ * (s - -ρ⁻¹)) := by field_simp [hρ_ne]; ring
  have hq₁_ne : q₁ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hρ_ne)) (Polynomial.X_sub_C_ne_zero _)
  have hq₂_ne : q₂ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hρ_ne) (Polynomial.X_sub_C_ne_zero _)
  rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hq₁_ne hq₂_ne)]
  dsimp only [q₁, q₂]
  rw [rootMultiplicity_C_mul_poly (neg_ne_zero.mpr hρ_ne), rootMultiplicity_C_mul_poly hρ_ne,
    rootMultiplicity_X_sub_C_eq_ite, rootMultiplicity_X_sub_C_eq_ite]
  have hne_roots : ρ⁻¹ ≠ -ρ⁻¹ := fun heq ↦ by linarith [inv_pos.mpr hρ_pos]
  split_ifs with h1 h2
  · exact (hne_roots (h1.trans h2.symm)).elim
  · simp
  · simp
  · simp

/-- The rigidly convex set of `detLmiPoly pauliDiskLmi` is the closed unit disk
`{u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 ≤ 1}`. -/
theorem rigidlyConvexSet_detLmiPoly_pauliDiskLmi :
    MvPolynomial.rigidlyConvexSet (detLmiPoly pauliDiskLmi) =
      {u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 ≤ 1} := by
  ext u
  rw [MvPolynomial.mem_rigidlyConvexSet_iff, Set.mem_ofPred_eq]
  have hev : ∀ s : ℝ, Polynomial.eval s (MvPolynomial.rayPoly (detLmiPoly pauliDiskLmi) u) =
      1 - s ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := fun s ↦ by
    rw [MvPolynomial.eval_rayPoly, detLmiPoly_pauliDiskLmi]
    simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun h ↦ ?_, fun hle s hs ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 := lt_trans zero_lt_one hgt
    set ρ : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
    have hρ_gt : 1 < ρ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hgt
    have hρ_pos : 0 < ρ := lt_trans zero_lt_one hρ_gt
    have hs_mem : ρ⁻¹ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hρ_pos.le, inv_lt_one_of_one_lt₀ hρ_gt⟩
    refine h ρ⁻¹ hs_mem ?_
    rw [hev, inv_pow, ← Real.sq_sqrt hpos.le, inv_mul_cancel₀ (pow_ne_zero 2 hρ_pos.ne'),
      sub_self]
  · rw [hev]
    have hs_sq : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    have hprod : s ^ 2 * (u 0 ^ 2 + u 1 ^ 2) ≤ s ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hle (sq_nonneg s)
    linarith

/-- The rigidly convex set of `detLmiPoly pauliDiskLmi` is bounded in `Fin 2 → ℝ`. -/
theorem isBounded_rigidlyConvexSet_detLmiPoly_pauliDiskLmi :
    Bornology.IsBounded (MvPolynomial.rigidlyConvexSet (detLmiPoly pauliDiskLmi)) := by
  rw [rigidlyConvexSet_detLmiPoly_pauliDiskLmi, Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun u hu ↦ ?_⟩
  have hu_le : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i
  · dsimp; rw [← sq_le_one_iff_abs_le_one]; nlinarith [hu_le, sq_nonneg (u 1)]
  · dsimp; rw [← sq_le_one_iff_abs_le_one]; nlinarith [hu_le, sq_nonneg (u 0)]

end Matrix
