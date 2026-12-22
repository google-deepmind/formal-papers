module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Analytic Centers of Convex Polyhedra

Foundational theory of the logarithmic barrier and analytic center for finite-dimensional
half-space polyhedra $P(A, b) = \{x \in \mathbb{R}^n \mid A x \le b\}$:

1. **Strict interior and logarithmic barrier potential**:
   `PaperLib.Optimization.polyhedronStrictInterior`, `PaperLib.Optimization.logBarrierPotential`,
   continuity, convexity (`PaperLib.Optimization.convexOn_logBarrierPotential`), strict convexity
   under boundedness (`PaperLib.Optimization.strictConvexOn_logBarrierPotential`), and explicit
   Fréchet derivative / gradient (`PaperLib.Optimization.hasFDerivAt_logBarrierPotential`).
2. **Full-dimensional analytic center**: `PaperLib.Optimization.IsAnalyticCenter`, first-order
   gradient characterization (`PaperLib.Optimization.isAnalyticCenter_iff_grad_eq_zero`),
   existence and uniqueness on nonempty bounded polyhedra with nonempty strict interior
   (`PaperLib.Optimization.existsUnique_isAnalyticCenter`), and canonical selector
   `PaperLib.Optimization.analyticCenter`.
3. **Intrinsic (relative-interior) analytic center**: `PaperLib.Optimization.nonTightRows`,
   `PaperLib.Optimization.intrinsicLogBarrier`, `PaperLib.Optimization.IsIntrinsicAnalyticCenter`,
   unconditional existence and uniqueness on every nonempty bounded polyhedron—including
   lower-dimensional faces and singletons
   (`PaperLib.Optimization.existsUnique_isIntrinsicAnalyticCenter`,
   `PaperLib.Optimization.intrinsicAnalyticCenter`)—singleton coincidence, and separation from
   extreme points when non-singleton
   (`PaperLib.Optimization.intrinsicAnalyticCenter_notMem_extremePoints`).
4. **Invariances and formulation dependence**: invariance under positive row scaling, equivariance
   under invertible affine transformations, exact computation on $[0, 1]$, and the
   redundant-inequality shift phenomenon.

## Main declarations

- `PaperLib.Optimization.polyhedronStrictInterior`, `PaperLib.Optimization.logBarrierPotential`,
  `PaperLib.Optimization.convexOn_logBarrierPotential`,
  `PaperLib.Optimization.strictConvexOn_logBarrierPotential`,
  `PaperLib.Optimization.hasFDerivAt_logBarrierPotential`.
- `PaperLib.Optimization.IsAnalyticCenter`,
  `PaperLib.Optimization.isAnalyticCenter_iff_grad_eq_zero`,
  `PaperLib.Optimization.existsUnique_isAnalyticCenter`, `PaperLib.Optimization.analyticCenter`.
- `PaperLib.Optimization.nonTightRows`, `PaperLib.Optimization.intrinsicLogBarrier`,
  `PaperLib.Optimization.IsIntrinsicAnalyticCenter`,
  `PaperLib.Optimization.existsUnique_isIntrinsicAnalyticCenter`,
  `PaperLib.Optimization.intrinsicAnalyticCenter`,
  `PaperLib.Optimization.intrinsicAnalyticCenter_eq_of_subsingleton`,
  `PaperLib.Optimization.intrinsicAnalyticCenter_notMem_extremePoints`,
  `PaperLib.Optimization.isIntrinsicAnalyticCenter_of_directional_grad_zero`.
- `PaperLib.Optimization.isAnalyticCenter_rowScale_iff`,
  `PaperLib.Optimization.isAnalyticCenter_affineMap_iff`,
  `PaperLib.Optimization.isAnalyticCenter_unitInterval_fin_one`,
  `PaperLib.Optimization.exists_redundant_inequality_analyticCenter_shift_fin_one`.

## References

* Thor Catteau, Benjamin Glancy, Allen Holder, Angela Milkowski, Alexa Renner, et al., *Central
  Path Art*, arXiv:2510.01933 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology
open scoped Matrix BigOperators

namespace PaperLib.Optimization

section StrictInterior

variable {m n : Type*} [Fintype n]

/-- The strict half-space interior $\{x \in \mathbb{R}^n \mid \forall i,\; (Ax)_i < b_i\}$ of
the matrix inequality system $A x \le b$. -/
@[expose]
def polyhedronStrictInterior (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | ∀ i, (A *ᵥ x) i < b i}

/-- Definitional equality for `polyhedronStrictInterior`. -/
lemma polyhedronStrictInterior_def (A : Matrix m n ℝ) (b : m → ℝ) :
    polyhedronStrictInterior A b = {x | ∀ i, (A *ᵥ x) i < b i} :=
  rfl

/-- Membership characterization for `polyhedronStrictInterior`. -/
@[grind =]
lemma mem_polyhedronStrictInterior_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ polyhedronStrictInterior A b ↔ ∀ i, (A *ᵥ x) i < b i :=
  Iff.rfl

/-- The strict interior is contained in `A.halfspacePolyhedron b`. -/
lemma polyhedronStrictInterior_subset_halfspacePolyhedron (A : Matrix m n ℝ) (b : m → ℝ) :
    polyhedronStrictInterior A b ⊆ A.halfspacePolyhedron b :=
  fun _ hx i ↦ (hx i).le

/-- The strict interior of a half-space polyhedron is convex. -/
theorem convex_polyhedronStrictInterior (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (polyhedronStrictInterior A b) := by
  intro x hx y hy a b₀ ha hb hab i
  have hmul : (A *ᵥ (a • x + b₀ • y)) i = a * (A *ᵥ x) i + b₀ * (A *ᵥ y) i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hmul]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b₀ = 1 := by linarith
    subst hb1
    simpa using hy i
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : a * (A *ᵥ x) i < a * b i := mul_lt_mul_of_pos_left (hx i) ha_pos
    have h2 : b₀ * (A *ᵥ y) i ≤ b₀ * b i := mul_le_mul_of_nonneg_left (hy i).le hb
    linarith [show a * b i + b₀ * b i = b i by linear_combination b i * hab]

/-- For a finite row index type `m`, `polyhedronStrictInterior A b` is open in `n → ℝ`. -/
theorem isOpen_polyhedronStrictInterior [Finite m] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsOpen (polyhedronStrictInterior A b) := by
  have heq : polyhedronStrictInterior A b = ⋂ i : m, {x : n → ℝ | (A *ᵥ x) i < b i} := by
    ext x
    simp [mem_polyhedronStrictInterior_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • ContinuousLinearMap.proj j
  have hℓ : (fun x : n → ℝ ↦ (A *ᵥ x) i) = ℓ := by
    ext x
    simp [ℓ, Matrix.mulVec, dotProduct]
  exact isOpen_lt (hℓ ▸ ℓ.continuous) continuous_const

/-- If `A.halfspacePolyhedron b` is nonempty and bounded, then `A` has trivial kernel on
`n → ℝ`. -/
theorem mulVec_eq_zero_of_isBounded {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    {v : n → ℝ} (hv : A *ᵥ v = 0) : v = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ)).mp hbdd
  by_contra hv0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖v‖
  have htp : 0 < t := div_pos (by positivity) hvp
  have hmem : x₀ + t • v ∈ A.halfspacePolyhedron b := by
    intro i
    have hmul : (A *ᵥ (x₀ + t • v)) i = (A *ᵥ x₀) i + t * (A *ᵥ v) i := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul, hv, Pi.zero_apply, mul_zero, add_zero]
    exact hx₀ i
  have hbd : ‖x₀ + t • v‖ ≤ R := by
    simpa [dist_zero_right] using hR hmem
  have htri : ‖t • v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • v) x₀
  have htv : ‖t • v‖ = max R 0 + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hvp.ne']
  linarith [le_max_left R 0]

private lemma continuous_mulVec_apply (A : Matrix m n ℝ) (i : m) :
    Continuous fun x : n → ℝ ↦ (A *ᵥ x) i := by
  let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • ContinuousLinearMap.proj j
  have hℓ : (fun x : n → ℝ ↦ (A *ᵥ x) i) = ℓ := by
    ext x
    simp [ℓ, Matrix.mulVec, dotProduct]
  exact hℓ ▸ ℓ.continuous

end StrictInterior

section LogBarrier

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The logarithmic barrier potential $-\sum_{i \in m} \log(b_i - (Ax)_i)$ associated with the
system $Ax \le b$. -/
@[expose]
noncomputable def logBarrierPotential (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : ℝ :=
  -∑ i : m, Real.log (b i - (A *ᵥ x) i)

/-- Definitional equality for `logBarrierPotential`. -/
lemma logBarrierPotential_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    logBarrierPotential A b x = -∑ i : m, Real.log (b i - (A *ᵥ x) i) :=
  rfl

/-- `logBarrierPotential A b` is continuous on `polyhedronStrictInterior A b`. -/
theorem continuousOn_logBarrierPotential (A : Matrix m n ℝ) (b : m → ℝ) :
    ContinuousOn (logBarrierPotential A b) (polyhedronStrictInterior A b) := by
  refine ContinuousOn.neg (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)
  refine ContinuousOn.comp Real.continuousOn_log
    (continuous_const.sub (continuous_mulVec_apply A i)).continuousOn fun x hx ↦ ?_
  exact ne_of_gt (sub_pos.mpr (hx i))

private lemma concaveOn_log_Ioi : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log :=
  strictConcaveOn_log_Ioi.concaveOn

private lemma convexOn_neg_log_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
  concaveOn_log_Ioi.neg

private lemma strictConvexOn_neg_log_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) :=
  strictConcaveOn_log_Ioi.neg

private lemma slack_affine_comb {m' : Type*} {A : Matrix m' n ℝ} {b : m' → ℝ} {x y : n → ℝ}
    {a b₀ : ℝ} (hab : a + b₀ = 1) (i : m') :
    b i - (A *ᵥ (a • x + b₀ • y)) i =
      a • (b i - (A *ᵥ x) i) + b₀ • (b i - (A *ᵥ y) i) := by
  have hmul : (A *ᵥ (a • x + b₀ • y)) i = a * (A *ᵥ x) i + b₀ * (A *ᵥ y) i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hmul, smul_eq_mul, smul_eq_mul]
  linear_combination -(b i) * hab

/-- `logBarrierPotential A b` is convex on `polyhedronStrictInterior A b`. -/
theorem convexOn_logBarrierPotential (A : Matrix m n ℝ) (b : m → ℝ) :
    ConvexOn ℝ (polyhedronStrictInterior A b) (logBarrierPotential A b) := by
  refine ⟨convex_polyhedronStrictInterior A b, fun x hx y hy a b₀ ha hb hab ↦ ?_⟩
  simp only [logBarrierPotential_def, smul_eq_mul, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [slack_affine_comb hab i]
  simpa [smul_eq_mul] using
    convexOn_neg_log_Ioi.2 (sub_pos.mpr (hx i)) (sub_pos.mpr (hy i)) ha hb hab

/-- When `A.halfspacePolyhedron b` is bounded, `logBarrierPotential A b` is strictly convex on
`polyhedronStrictInterior A b`. -/
theorem strictConvexOn_logBarrierPotential {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    StrictConvexOn ℝ (polyhedronStrictInterior A b) (logBarrierPotential A b) := by
  refine ⟨convex_polyhedronStrictInterior A b, fun x hx y hy hne a b₀ ha hb hab ↦ ?_⟩
  have hker : A *ᵥ (x - y) ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (mulVec_eq_zero_of_isBounded
    ⟨x, polyhedronStrictInterior_subset_halfspacePolyhedron A b hx⟩ hbdd h0))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, (A *ᵥ x) i₀ ≠ (A *ᵥ y) i₀ := by
    by_contra hall
    push Not at hall
    apply hker
    ext i
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact hall i
  have hslack_ne : b i₀ - (A *ᵥ x) i₀ ≠ b i₀ - (A *ᵥ y) i₀ := fun heq ↦ hi₀ (by linarith)
  simp only [logBarrierPotential_def, smul_eq_mul, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [slack_affine_comb hab i]
    simpa [smul_eq_mul] using
      convexOn_neg_log_Ioi.2 (sub_pos.mpr (hx i)) (sub_pos.mpr (hy i)) ha.le hb.le hab
  · rw [slack_affine_comb hab i₀]
    simpa [smul_eq_mul] using
      strictConvexOn_neg_log_Ioi.2 (sub_pos.mpr (hx i₀)) (sub_pos.mpr (hy i₀))
        hslack_ne ha hb hab

/-- Continuous linear functional representing the directional derivative of
`logBarrierPotential A b` at `x`. -/
@[expose]
noncomputable def logBarrierGradCLM (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    (n → ℝ) →L[ℝ] ℝ :=
  ∑ i : m, (1 / (b i - (A *ᵥ x) i)) •
    (∑ j : n, A i j • ContinuousLinearMap.proj j)

@[simp]
lemma logBarrierGradCLM_apply (A : Matrix m n ℝ) (b : m → ℝ) (x v : n → ℝ) :
    logBarrierGradCLM A b x v = (∑ i : m, (1 / (b i - (A *ᵥ x) i)) • A i) ⬝ᵥ v := by
  simp only [logBarrierGradCLM, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.proj_apply]
  ring

/-- Fréchet derivative of `logBarrierPotential A b` at any `x ∈ polyhedronStrictInterior A b`. -/
theorem hasFDerivAt_logBarrierPotential {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ polyhedronStrictInterior A b) :
    HasFDerivAt (logBarrierPotential A b) (logBarrierGradCLM A b x) x := by
  have hterm : ∀ i : m, HasFDerivAt (fun y : n → ℝ ↦ -Real.log (b i - (A *ᵥ y) i))
      ((1 / (b i - (A *ᵥ x) i)) •
        (∑ j : n, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j)) x := by
    intro i
    let ℓ : (n → ℝ) →L[ℝ] ℝ :=
      ∑ j : n, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j
    have hslack : HasFDerivAt (fun y : n → ℝ ↦ b i - (A *ᵥ y) i) (-ℓ) x := by
      have hℓ_fn : (fun y : n → ℝ ↦ b i - (A *ᵥ y) i) = fun y : n → ℝ ↦ b i - ℓ y := by
        ext y
        simp [ℓ, Matrix.mulVec, dotProduct]
      rw [hℓ_fn]
      simpa only [zero_sub] using (hasFDerivAt_const (b i) x).fun_sub ℓ.hasFDerivAt
    have hlog := (Real.hasDerivAt_log (ne_of_gt (sub_pos.mpr (hx i)))).comp_hasFDerivAt x hslack
    have hneg := hlog.neg
    have hderiv_eq : (1 / (b i - (A *ᵥ x) i)) • ℓ =
        -((b i - (A *ᵥ x) i)⁻¹ • (-ℓ)) := by
      ext v
      simp [one_div]
    rw [hderiv_eq]
    exact hneg
  have hsum : HasFDerivAt (fun y : n → ℝ ↦ ∑ i : m, -Real.log (b i - (A *ᵥ y) i))
      (logBarrierGradCLM A b x) x :=
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset m)) fun i _ ↦ hterm i
  convert hsum using 1
  ext y
  simp [logBarrierPotential_def, Finset.sum_neg_distrib]

end LogBarrier

section AnalyticCenter

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Predicate asserting that `x` is the analytic center of the inequality system `A x ≤ b`:
`x` lies in `polyhedronStrictInterior A b` and minimizes `logBarrierPotential A b` there. -/
@[expose]
def IsAnalyticCenter (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  x ∈ polyhedronStrictInterior A b ∧
    IsMinOn (logBarrierPotential A b) (polyhedronStrictInterior A b) x

/-- Definitional equality for `IsAnalyticCenter`. -/
lemma isAnalyticCenter_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsAnalyticCenter A b x =
      (x ∈ polyhedronStrictInterior A b ∧
        IsMinOn (logBarrierPotential A b) (polyhedronStrictInterior A b) x) :=
  rfl

/-- Unfolding equivalence for `IsAnalyticCenter`. -/
@[grind =]
lemma isAnalyticCenter_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsAnalyticCenter A b x ↔
      x ∈ polyhedronStrictInterior A b ∧
        IsMinOn (logBarrierPotential A b) (polyhedronStrictInterior A b) x :=
  Iff.rfl

/-- First-order gradient characterization: `x` is an analytic center of `(A, b)` if and only if
`x ∈ polyhedronStrictInterior A b` and $\sum_i (b_i - (Ax)_i)^{-1} A_i = 0$. -/
theorem isAnalyticCenter_iff_grad_eq_zero {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsAnalyticCenter A b x ↔
      x ∈ polyhedronStrictInterior A b ∧
        ∑ i : m, (1 / (b i - (A *ᵥ x) i)) • A i = 0 := by
  classical
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, ?_⟩
    have hfd := hasFDerivAt_logBarrierPotential hx
    have hlocal : IsLocalMin (logBarrierPotential A b) x :=
      hmin.isLocalMin ((isOpen_polyhedronStrictInterior A b).mem_nhds hx)
    have hzero : logBarrierGradCLM A b x = 0 := hlocal.hasFDerivAt_eq_zero hfd
    ext j
    have hv := congrArg (fun f : (n → ℝ) →L[ℝ] ℝ ↦ f (Pi.single j 1)) hzero
    simpa [logBarrierGradCLM_apply] using hv
  · rintro ⟨hx, hgrad⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hconv := convexOn_logBarrierPotential A b
    have hfd := hasFDerivAt_logBarrierPotential hx
    have hfd_zero : HasFDerivAt (logBarrierPotential A b) (0 : (n → ℝ) →L[ℝ] ℝ) x := by
      convert hfd using 1
      ext v
      simp only [zero_apply, logBarrierGradCLM_apply]
      rw [hgrad, zero_dotProduct]
    have hderiv : HasDerivAt (fun t : ℝ ↦ logBarrierPotential A b (x + t • (y - x))) 0 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
        have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) 0 := hasDerivAt_id (0 : ℝ)
        simpa using (hid.smul_const (y - x)).const_add x
      have hcomp := hfd_zero.comp_hasDerivAt_of_eq 0 hline (by simp)
      exact hcomp
    have htend : Tendsto (fun t : ℝ ↦ (logBarrierPotential A b (x + t • (y - x)) -
        logBarrierPotential A b x) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hslope := hderiv.tendsto_slope_zero_right
      simpa [smul_eq_mul, inv_mul_eq_div, zero_add] using hslope
    have hle_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (logBarrierPotential A b (x + t • (y - x)) - logBarrierPotential A b x) / t ≤
          logBarrierPotential A b y - logBarrierPotential A b x := by
      intro t ht
      have hmem : (1 - t) • x + t • y = x + t • (y - x) := by
        ext j; simp; ring
      have hle := hconv.2 hx hy (sub_pos.mpr ht.2).le ht.1.le (by ring)
      rw [hmem, smul_eq_mul, smul_eq_mul] at hle
      rw [div_le_iff₀ ht.1]
      linarith
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (logBarrierPotential A b (x + t • (y - x)) - logBarrierPotential A b x) / t ≤
          logBarrierPotential A b y - logBarrierPotential A b x := by
      have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo] with t ht using hle_diff t ht
    have h0le : 0 ≤ logBarrierPotential A b y - logBarrierPotential A b x :=
      le_of_tendsto htend hev
    change logBarrierPotential A b x ≤ logBarrierPotential A b y
    linarith

/-- Uniqueness of the analytic center when `A.halfspacePolyhedron b` is bounded. -/
theorem IsAnalyticCenter.eq_of_isAnalyticCenter {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ}
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (hx : IsAnalyticCenter A b x) (hy : IsAnalyticCenter A b y) : x = y :=
  (strictConvexOn_logBarrierPotential hbdd).eq_of_isMinOn hx.2 hy.2 hx.1 hy.1

/-- Existence and uniqueness of the analytic center for any bounded half-space polyhedron with
nonempty strict interior. -/
theorem existsUnique_isAnalyticCenter {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (polyhedronStrictInterior A b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    ∃! x : n → ℝ, IsAnalyticCenter A b x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases hm : IsEmpty m
  · have hx₀_mem : x₀ ∈ A.halfspacePolyhedron b :=
      polyhedronStrictInterior_subset_halfspacePolyhedron A b hx₀
    have hsub : Subsingleton (n → ℝ) := by
      refine ⟨fun u v ↦ ?_⟩
      by_contra huv
      have hv0 : A *ᵥ (u - v) = 0 := by ext i; exact hm.elim i
      exact huv (sub_eq_zero.mp (mulVec_eq_zero_of_isBounded ⟨x₀, hx₀_mem⟩ hbdd hv0))
    refine ⟨x₀, ⟨hx₀, fun y _ ↦ ?_⟩, fun y _ ↦ Subsingleton.elim y x₀⟩
    change logBarrierPotential A b x₀ ≤ logBarrierPotential A b y
    rw [Subsingleton.elim y x₀]
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ)).mp hbdd
  let rowBound : m → ℝ := fun k ↦ |b k| + ∑ j : n, |A k j| * max C 0
  let R : ℝ := max 1 (∑ k : m, rowBound k)
  have hslack_le : ∀ x ∈ A.halfspacePolyhedron b, ∀ i : m, b i - (A *ᵥ x) i ≤ R := by
    intro x hx i
    have hnorm : ‖x‖ ≤ max C 0 :=
      (by simpa [dist_zero_right] using hC hx : ‖x‖ ≤ C).trans (le_max_left C 0)
    have hAx : |(A *ᵥ x) i| ≤ ∑ j : n, |A i j| * max C 0 := by
      rw [Matrix.mulVec, dotProduct]
      calc |∑ j : n, A i j * x j|
          ≤ ∑ j : n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, |A i j| * |x j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : n, |A i j| * max C 0 := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (norm_le_pi_norm x j).trans hnorm
    have hle_sum : rowBound i ≤ ∑ k : m, rowBound k :=
      Finset.single_le_sum (f := rowBound) (fun k _ ↦ by positivity) (Finset.mem_univ i)
    calc b i - (A *ᵥ x) i ≤ |b i| + |(A *ᵥ x) i| := by
          linarith [le_abs_self (b i), neg_le_abs ((A *ᵥ x) i)]
      _ ≤ rowBound i := add_le_add le_rfl hAx
      _ ≤ ∑ k : m, rowBound k := hle_sum
      _ ≤ R := le_max_right 1 _
  let M₀ : ℝ := logBarrierPotential A b x₀
  let L : ℝ := M₀ + (Fintype.card m : ℝ) * max (Real.log R) 0
  let δ : ℝ := Real.exp (-L)
  have hδ_pos : 0 < δ := Real.exp_pos _
  let K : Set (n → ℝ) := {x | ∀ i : m, δ ≤ b i - (A *ᵥ x) i}
  have hK_sub_int : K ⊆ polyhedronStrictInterior A b := fun x hx i ↦ by
    have hle : δ ≤ b i - (A *ᵥ x) i := hx i
    linarith [hδ_pos]
  have hK_sub_P : K ⊆ A.halfspacePolyhedron b :=
    hK_sub_int.trans (polyhedronStrictInterior_subset_halfspacePolyhedron A b)
  have h_imp_K : ∀ x ∈ polyhedronStrictInterior A b, logBarrierPotential A b x ≤ M₀ → x ∈ K := by
    intro x hx hle i
    have hlog_le : ∀ j : m, Real.log (b j - (A *ᵥ x) j) ≤ max (Real.log R) 0 := fun j ↦
      (Real.log_le_log (sub_pos.mpr (hx j))
        (hslack_le x (polyhedronStrictInterior_subset_halfspacePolyhedron A b hx) j)).trans
        (le_max_left _ _)
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, Real.log (b j - (A *ᵥ x) j) ≤
        ((Fintype.card m - 1 : ℕ) : ℝ) * max (Real.log R) 0 := by
      calc ∑ j ∈ Finset.univ.erase i, Real.log (b j - (A *ᵥ x) j)
          ≤ ∑ _j ∈ Finset.univ.erase i, max (Real.log R) 0 :=
            Finset.sum_le_sum fun j _ ↦ hlog_le j
        _ = ((Finset.univ.erase i).card : ℝ) * max (Real.log R) 0 := by simp
        _ = ((Fintype.card m - 1 : ℕ) : ℝ) * max (Real.log R) 0 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hsum_all : ∑ j : m, Real.log (b j - (A *ᵥ x) j) =
        Real.log (b i - (A *ᵥ x) i) + ∑ j ∈ Finset.univ.erase i, Real.log (b j - (A *ᵥ x) j) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ Real.log (b j - (A *ᵥ x) j))
        (Finset.mem_univ i)).symm
    have hneg_log : -Real.log (b i - (A *ᵥ x) i) ≤ L := by
      have hcard_le : ((Fintype.card m - 1 : ℕ) : ℝ) ≤ (Fintype.card m : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card m) 1
      have hmax_nn : 0 ≤ max (Real.log R) 0 := le_max_right _ _
      have hlog_bound : logBarrierPotential A b x =
          -Real.log (b i - (A *ᵥ x) i) -
            ∑ j ∈ Finset.univ.erase i, Real.log (b j - (A *ᵥ x) j) := by
        rw [logBarrierPotential_def, hsum_all]; ring
      nlinarith
    have hlog_ge : -L ≤ Real.log (b i - (A *ᵥ x) i) := by linarith
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rwa [Real.exp_log (sub_pos.mpr (hx i))] at hexp
  have hx₀_K : x₀ ∈ K := h_imp_K x₀ hx₀ le_rfl
  have hK_closed : IsClosed K := by
    have heq : K = ⋂ i : m, {x : n → ℝ | δ ≤ b i - (A *ᵥ x) i} := by ext x; simp [K]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const
      (continuous_const.sub (continuous_mulVec_apply A i))
  have hK_compact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hK_closed (hbdd.subset hK_sub_P)
  obtain ⟨xstar, hxstar_K, hxstar_min⟩ :=
    hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩
      ((continuousOn_logBarrierPotential A b).mono hK_sub_int)
  have hmin_all : IsMinOn (logBarrierPotential A b) (polyhedronStrictInterior A b) xstar := by
    intro y hy
    change logBarrierPotential A b xstar ≤ logBarrierPotential A b y
    by_cases hyK : y ∈ K
    · exact hxstar_min hyK
    · have hgt : M₀ < logBarrierPotential A b y := by
        by_contra hle
        exact hyK (h_imp_K y hy (not_lt.mp hle))
      have hxstar_le : logBarrierPotential A b xstar ≤ M₀ := hxstar_min hx₀_K
      linarith
  exact ⟨xstar, ⟨hK_sub_int hxstar_K, hmin_all⟩, fun y hy ↦
    hy.eq_of_isAnalyticCenter hbdd ⟨hK_sub_int hxstar_K, hmin_all⟩⟩

/-- Canonical analytic center of `(A, b)` (defined via `Classical.epsilon` when unique; `0`
otherwise). -/
@[expose]
noncomputable def analyticCenter (A : Matrix m n ℝ) (b : m → ℝ) : n → ℝ :=
  Classical.epsilon (IsAnalyticCenter A b)

/-- Definitional equality for `analyticCenter`. -/
lemma analyticCenter_def (A : Matrix m n ℝ) (b : m → ℝ) :
    analyticCenter A b = Classical.epsilon (IsAnalyticCenter A b) :=
  rfl

/-- On any bounded polyhedron with nonempty strict interior, `analyticCenter A b` satisfies
`IsAnalyticCenter A b`. -/
theorem analyticCenter_spec {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (polyhedronStrictInterior A b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    IsAnalyticCenter A b (analyticCenter A b) := by
  obtain ⟨x, hx, _⟩ := existsUnique_isAnalyticCenter hne hbdd
  exact Classical.epsilon_spec ⟨x, hx⟩

/-- On any bounded polyhedron with nonempty strict interior, `analyticCenter A b` lies in
`polyhedronStrictInterior A b`. -/
theorem analyticCenter_mem_strictInterior {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (polyhedronStrictInterior A b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    analyticCenter A b ∈ polyhedronStrictInterior A b :=
  (analyticCenter_spec hne hbdd).1

/-- Any `IsAnalyticCenter A b x` on a bounded polyhedron equals `analyticCenter A b`. -/
theorem IsAnalyticCenter.eq_analyticCenter {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) (hx : IsAnalyticCenter A b x) :
    x = analyticCenter A b :=
  hx.eq_of_isAnalyticCenter hbdd (analyticCenter_spec ⟨x, hx.1⟩ hbdd)

end AnalyticCenter

section IntrinsicAnalyticCenter

section IntrinsicBasic

variable {m n : Type*} [Fintype n]

/-- Rows of `A *ᵥ x ≤ b` that are not identically tight on `A.halfspacePolyhedron b`. -/
@[expose]
def nonTightRows (A : Matrix m n ℝ) (b : m → ℝ) : Set m :=
  {i | ∃ x ∈ A.halfspacePolyhedron b, (A *ᵥ x) i < b i}

/-- Definitional equality for `nonTightRows`. -/
lemma nonTightRows_def (A : Matrix m n ℝ) (b : m → ℝ) :
    nonTightRows A b = {i | ∃ x ∈ A.halfspacePolyhedron b, (A *ᵥ x) i < b i} :=
  rfl

/-- Membership characterization for `nonTightRows`. -/
@[grind =]
lemma mem_nonTightRows_iff {A : Matrix m n ℝ} {b : m → ℝ} {i : m} :
    i ∈ nonTightRows A b ↔ ∃ x ∈ A.halfspacePolyhedron b, (A *ᵥ x) i < b i :=
  Iff.rfl

private def polyAffine (A : Matrix m n ℝ) (b : m → ℝ) (i : m) : (n → ℝ) →ᴬ[ℝ] ℝ :=
  (∑ j : n, A i j • ContinuousLinearMap.proj j).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (n → ℝ) (b i)

private lemma polyAffine_apply (A : Matrix m n ℝ) (b : m → ℝ) (i : m) (x : n → ℝ) :
    polyAffine A b i x = (A *ᵥ x) i - b i := by
  simp [polyAffine, Matrix.mulVec, dotProduct]

/-- Relative interior of `A.halfspacePolyhedron b` characterized via strictness on
`nonTightRows A b`. -/
theorem mem_intrinsicInterior_halfspacePolyhedron_iff [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ intrinsicInterior ℝ (A.halfspacePolyhedron b) ↔
      x ∈ A.halfspacePolyhedron b ∧ ∀ i ∈ nonTightRows A b, (A *ᵥ x) i < b i := by
  have hP : A.halfspacePolyhedron b =
      {y : n → ℝ | y ∈ affineSpan ℝ (A.halfspacePolyhedron b) ∧
        ∀ i : m, polyAffine A b i y ≤ 0} := by
    ext y
    constructor
    · intro hy
      refine ⟨subset_affineSpan ℝ _ hy, fun i ↦ ?_⟩
      simpa [polyAffine_apply, sub_nonpos] using hy i
    · rintro ⟨_, hy⟩ i
      simpa [polyAffine_apply, sub_nonpos] using hy i
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt (polyAffine A b) hP]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [mem_nonTightRows_iff, polyAffine_apply, sub_lt_zero]

/-- When `polyhedronStrictInterior A b` is nonempty, every row lies in `nonTightRows A b` and
`intrinsicInterior ℝ (A.halfspacePolyhedron b)` equals `polyhedronStrictInterior A b`. -/
theorem intrinsicInterior_eq_polyhedronStrictInterior [Finite m]
    {A : Matrix m n ℝ} {b : m → ℝ} (hne : (polyhedronStrictInterior A b).Nonempty) :
    intrinsicInterior ℝ (A.halfspacePolyhedron b) = polyhedronStrictInterior A b := by
  obtain ⟨x₀, hx₀⟩ := hne
  ext x
  rw [mem_intrinsicInterior_halfspacePolyhedron_iff, mem_polyhedronStrictInterior_iff]
  refine ⟨fun ⟨_, h⟩ i ↦ h i ⟨x₀, polyhedronStrictInterior_subset_halfspacePolyhedron A b hx₀,
    hx₀ i⟩, fun h ↦ ⟨fun i ↦ (h i).le, fun i _ ↦ h i⟩⟩

end IntrinsicBasic

section IntrinsicBarrier

variable {m n : Type*} [Finite m] [Fintype n]

/-- Non-tight rows finset helper for a finite row type `m`. -/
@[expose]
noncomputable def nonTightRowsFinset (A : Matrix m n ℝ) (b : m → ℝ) : Finset m :=
  let _ := Fintype.ofFinite m
  have : DecidablePred (fun i ↦ i ∈ nonTightRows A b) := Classical.decPred _
  Finset.univ.filter (fun i ↦ i ∈ nonTightRows A b)

lemma mem_nonTightRowsFinset_iff {A : Matrix m n ℝ} {b : m → ℝ} {i : m} :
    i ∈ nonTightRowsFinset A b ↔ i ∈ nonTightRows A b := by
  classical
  let _ := Fintype.ofFinite m
  simp [nonTightRowsFinset]

/-- The logarithmic barrier potential summed over the non-tight rows `nonTightRows A b`. -/
@[expose]
noncomputable def intrinsicLogBarrier (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : ℝ :=
  -∑ i ∈ nonTightRowsFinset A b, Real.log (b i - (A *ᵥ x) i)

/-- Definitional equality for `intrinsicLogBarrier`. -/
lemma intrinsicLogBarrier_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    intrinsicLogBarrier A b x =
      -∑ i ∈ nonTightRowsFinset A b, Real.log (b i - (A *ᵥ x) i) :=
  rfl

/-- Predicate asserting that `x` is the intrinsic analytic center of `A.halfspacePolyhedron b`:
`x` lies in `intrinsicInterior ℝ (A.halfspacePolyhedron b)` and minimizes `intrinsicLogBarrier A b`
on `intrinsicInterior ℝ (A.halfspacePolyhedron b)`. -/
@[expose]
def IsIntrinsicAnalyticCenter (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Prop :=
  x ∈ intrinsicInterior ℝ (A.halfspacePolyhedron b) ∧
    IsMinOn (intrinsicLogBarrier A b) (intrinsicInterior ℝ (A.halfspacePolyhedron b)) x

/-- Definitional equality for `IsIntrinsicAnalyticCenter`. -/
lemma isIntrinsicAnalyticCenter_def (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    IsIntrinsicAnalyticCenter A b x =
      (x ∈ intrinsicInterior ℝ (A.halfspacePolyhedron b) ∧
        IsMinOn (intrinsicLogBarrier A b) (intrinsicInterior ℝ (A.halfspacePolyhedron b)) x) :=
  rfl

/-- Unfolding equivalence for `IsIntrinsicAnalyticCenter`. -/
@[grind =]
lemma isIntrinsicAnalyticCenter_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    IsIntrinsicAnalyticCenter A b x ↔
      x ∈ intrinsicInterior ℝ (A.halfspacePolyhedron b) ∧
        IsMinOn (intrinsicLogBarrier A b) (intrinsicInterior ℝ (A.halfspacePolyhedron b)) x :=
  Iff.rfl

private lemma convex_intrinsicInterior_halfspacePolyhedron {m' : Type*}
    (A : Matrix m' n ℝ) (b : m' → ℝ) :
    Convex ℝ (intrinsicInterior ℝ (A.halfspacePolyhedron b)) := by
  have hconv := A.convex_halfspacePolyhedron b
  intro x hx y hy a b₀ ha hb hab
  rcases mem_intrinsicInterior.1 hx with ⟨x', hx', rfl⟩
  rcases mem_intrinsicInterior.1 hy with ⟨y', hy', rfl⟩
  have hz_mem : a • (x' : n → ℝ) + b₀ • (y' : n → ℝ) ∈ affineSpan ℝ (A.halfspacePolyhedron b) :=
    (affineSpan ℝ (A.halfspacePolyhedron b)).convex x'.property y'.property ha hb hab
  refine ⟨⟨a • (x' : n → ℝ) + b₀ • (y' : n → ℝ), hz_mem⟩, ?_, rfl⟩
  have : Nonempty (affineSpan ℝ (A.halfspacePolyhedron b)) := ⟨x'⟩
  let v := a • (x' -ᵥ y') +ᵥ y'
  have hv_mem : (v : n → ℝ) = a • (x' : n → ℝ) + b₀ • (y' : n → ℝ) := by
    have hv_coe : (v : n → ℝ) = a • ((x' : n → ℝ) - (y' : n → ℝ)) + (y' : n → ℝ) := rfl
    rw [hv_coe]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination -(y' : n → ℝ) j * hab
  have hv_int : v ∈ interior ((↑) ⁻¹' A.halfspacePolyhedron b :
      Set (affineSpan ℝ (A.halfspacePolyhedron b))) := by
    rw [mem_interior_iff_mem_nhds] at hx' hy' ⊢
    rw [mem_nhds_iff] at hx' hy'
    obtain ⟨Ux, hUxP, hUx_open, hxUx⟩ := hx'
    obtain ⟨Uy, hUyP, hUy_open, hyUy⟩ := hy'
    obtain ⟨εx, hεx_pos, hεx_ball⟩ := Metric.isOpen_iff.mp hUx_open x' hxUx
    obtain ⟨εy, hεy_pos, hεy_ball⟩ := Metric.isOpen_iff.mp hUy_open y' hyUy
    let ε : ℝ := min εx εy
    have hε_pos : 0 < ε := lt_min hεx_pos hεy_pos
    refine Filter.mem_of_superset (Metric.ball_mem_nhds v hε_pos) fun z hz ↦ ?_
    have hz_ball : dist (z : n → ℝ) (v : n → ℝ) < ε := hz
    let zx_val : n → ℝ := (x' : n → ℝ) + ((z : n → ℝ) - (v : n → ℝ))
    let zy_val : n → ℝ := (y' : n → ℝ) + ((z : n → ℝ) - (v : n → ℝ))
    have hzx_span : zx_val ∈ affineSpan ℝ (A.halfspacePolyhedron b) := by
      have hsub : (z : n → ℝ) - (v : n → ℝ) ∈
          (affineSpan ℝ (A.halfspacePolyhedron b)).direction :=
        AffineSubspace.vsub_mem_direction z.property v.property
      have := AffineSubspace.vadd_mem_of_mem_direction hsub x'.property
      simpa [zx_val, vadd_eq_add, add_comm] using this
    have hzy_span : zy_val ∈ affineSpan ℝ (A.halfspacePolyhedron b) := by
      have hsub : (z : n → ℝ) - (v : n → ℝ) ∈
          (affineSpan ℝ (A.halfspacePolyhedron b)).direction :=
        AffineSubspace.vsub_mem_direction z.property v.property
      have := AffineSubspace.vadd_mem_of_mem_direction hsub y'.property
      simpa [zy_val, vadd_eq_add, add_comm] using this
    have hzx_P : zx_val ∈ A.halfspacePolyhedron b := by
      have hd : dist (⟨zx_val, hzx_span⟩ : affineSpan ℝ (A.halfspacePolyhedron b)) x' < εx := by
        change dist zx_val (x' : n → ℝ) < εx
        rw [dist_eq_norm]
        simpa [zx_val, ← dist_eq_norm] using hz_ball.trans_le (min_le_left _ _)
      exact hUxP (hεx_ball hd)
    have hzy_P : zy_val ∈ A.halfspacePolyhedron b := by
      have hd : dist (⟨zy_val, hzy_span⟩ : affineSpan ℝ (A.halfspacePolyhedron b)) y' < εy := by
        change dist zy_val (y' : n → ℝ) < εy
        rw [dist_eq_norm]
        simpa [zy_val, ← dist_eq_norm] using hz_ball.trans_le (min_le_right _ _)
      exact hUyP (hεy_ball hd)
    have hz_comb : (z : n → ℝ) = a • zx_val + b₀ • zy_val := by
      ext j
      simp only [zx_val, zy_val, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hv_mem]
      calc (z : n → ℝ) j
          = (a + b₀) * ((z : n → ℝ) j - (a * (x' : n → ℝ) j + b₀ * (y' : n → ℝ) j)) +
              (a * (x' : n → ℝ) j + b₀ * (y' : n → ℝ) j) := by rw [hab, one_mul]; ring
        _ = a * ((x' : n → ℝ) j + ((z : n → ℝ) j - (a * (x' : n → ℝ) j + b₀ * (y' : n → ℝ) j))) +
              b₀ * ((y' : n → ℝ) j +
                ((z : n → ℝ) j - (a * (x' : n → ℝ) j + b₀ * (y' : n → ℝ) j))) := by
            ring
    change (z : n → ℝ) ∈ A.halfspacePolyhedron b
    rw [hz_comb]
    exact hconv hzx_P hzy_P ha hb hab
  convert hv_int using 1
  exact Subtype.ext hv_mem.symm

/-- Convexity of `intrinsicLogBarrier A b` on `intrinsicInterior ℝ (A.halfspacePolyhedron b)`. -/
theorem convexOn_intrinsicLogBarrier (A : Matrix m n ℝ) (b : m → ℝ) :
    ConvexOn ℝ (intrinsicInterior ℝ (A.halfspacePolyhedron b)) (intrinsicLogBarrier A b) := by
  classical
  refine ⟨convex_intrinsicInterior_halfspacePolyhedron A b,
    fun x hx y hy a b₀ ha hb hab ↦ ?_⟩
  rw [mem_intrinsicInterior_halfspacePolyhedron_iff] at hx hy
  simp only [intrinsicLogBarrier_def, smul_eq_mul, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_mem : i ∈ nonTightRows A b := mem_nonTightRowsFinset_iff.mp hi
  have hslack : b i - (A *ᵥ (a • x + b₀ • y)) i =
      a • (b i - (A *ᵥ x) i) + b₀ • (b i - (A *ᵥ y) i) := by
    have hmul : (A *ᵥ (a • x + b₀ • y)) i = a * (A *ᵥ x) i + b₀ * (A *ᵥ y) i := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul, smul_eq_mul, smul_eq_mul]
    linear_combination -(b i) * hab
  rw [hslack]
  simpa [smul_eq_mul] using
    convexOn_neg_log_Ioi.2 (sub_pos.mpr (hx.2 i hi_mem)) (sub_pos.mpr (hy.2 i hi_mem)) ha hb hab

/-- Strict convexity of `intrinsicLogBarrier A b` on `intrinsicInterior ℝ (A.halfspacePolyhedron b)`
when `A.halfspacePolyhedron b` is bounded. -/
theorem strictConvexOn_intrinsicLogBarrier {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    StrictConvexOn ℝ (intrinsicInterior ℝ (A.halfspacePolyhedron b))
      (intrinsicLogBarrier A b) := by
  classical
  refine ⟨convex_intrinsicInterior_halfspacePolyhedron A b,
    fun x hx y hy hne a b₀ ha hb hab ↦ ?_⟩
  have hx' := mem_intrinsicInterior_halfspacePolyhedron_iff.mp hx
  have hy' := mem_intrinsicInterior_halfspacePolyhedron_iff.mp hy
  have hker : A *ᵥ (x - y) ≠ 0 :=
    fun h0 ↦ hne (sub_eq_zero.mp (mulVec_eq_zero_of_isBounded ⟨x, hx'.1⟩ hbdd h0))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, (A *ᵥ x) i₀ ≠ (A *ᵥ y) i₀ := by
    by_contra hall; push Not at hall; apply hker; ext i
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]; exact hall i
  have hi₀_nt : i₀ ∈ nonTightRows A b := by
    by_contra htight
    have heq_b : ∀ z ∈ A.halfspacePolyhedron b, (A *ᵥ z) i₀ = b i₀ := fun z hz ↦
      le_antisymm (hz i₀) (not_lt.mp fun hlt ↦ htight ⟨z, hz, hlt⟩)
    exact hi₀ ((heq_b x hx'.1).trans (heq_b y hy'.1).symm)
  have hslack_ne : b i₀ - (A *ᵥ x) i₀ ≠ b i₀ - (A *ᵥ y) i₀ := fun heq ↦ hi₀ (by linarith)
  simp only [intrinsicLogBarrier_def, smul_eq_mul, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i hi ↦ ?_)
    ⟨i₀, mem_nonTightRowsFinset_iff.mpr hi₀_nt, ?_⟩
  · have hi_mem : i ∈ nonTightRows A b := mem_nonTightRowsFinset_iff.mp hi
    have hslack : b i - (A *ᵥ (a • x + b₀ • y)) i =
        a • (b i - (A *ᵥ x) i) + b₀ • (b i - (A *ᵥ y) i) := by
      have hmul : (A *ᵥ (a • x + b₀ • y)) i = a * (A *ᵥ x) i + b₀ * (A *ᵥ y) i := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hmul, smul_eq_mul, smul_eq_mul]
      linear_combination -(b i) * hab
    rw [hslack]
    simpa [smul_eq_mul] using
      convexOn_neg_log_Ioi.2 (sub_pos.mpr (hx'.2 i hi_mem)) (sub_pos.mpr (hy'.2 i hi_mem))
        ha.le hb.le hab
  · have hslack : b i₀ - (A *ᵥ (a • x + b₀ • y)) i₀ =
        a • (b i₀ - (A *ᵥ x) i₀) + b₀ • (b i₀ - (A *ᵥ y) i₀) := by
      have hmul : (A *ᵥ (a • x + b₀ • y)) i₀ = a * (A *ᵥ x) i₀ + b₀ * (A *ᵥ y) i₀ := by
        simp [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hmul, smul_eq_mul, smul_eq_mul]
      linear_combination -(b i₀) * hab
    rw [hslack]
    simpa [smul_eq_mul] using
      strictConvexOn_neg_log_Ioi.2 (sub_pos.mpr (hx'.2 i₀ hi₀_nt))
        (sub_pos.mpr (hy'.2 i₀ hi₀_nt)) hslack_ne ha hb hab

/-- Uniqueness of the intrinsic analytic center on any bounded polyhedron. -/
theorem IsIntrinsicAnalyticCenter.eq_of_isIntrinsicAnalyticCenter {A : Matrix m n ℝ} {b : m → ℝ}
    {x y : n → ℝ} (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (hx : IsIntrinsicAnalyticCenter A b x) (hy : IsIntrinsicAnalyticCenter A b y) : x = y :=
  (strictConvexOn_intrinsicLogBarrier hbdd).eq_of_isMinOn hx.2 hy.2 hx.1 hy.1

/-- Existence and uniqueness of the intrinsic analytic center for **every** nonempty bounded
half-space polyhedron `A.halfspacePolyhedron b`. -/
theorem existsUnique_isIntrinsicAnalyticCenter {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    ∃! x : n → ℝ, IsIntrinsicAnalyticCenter A b x := by
  classical
  let _ := Fintype.ofFinite m
  have hint_ne : (intrinsicInterior ℝ (A.halfspacePolyhedron b)).Nonempty :=
    hne.intrinsicInterior (A.convex_halfspacePolyhedron b)
  obtain ⟨x₀, hx₀⟩ := hint_ne
  let S : Finset m := nonTightRowsFinset A b
  by_cases hS : S.Nonempty
  · obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : n → ℝ)).mp hbdd
    let rowBound : m → ℝ := fun k ↦ |b k| + ∑ j : n, |A k j| * max C 0
    let R : ℝ := max 1 (∑ k : m, rowBound k)
    have hslack_le : ∀ x ∈ A.halfspacePolyhedron b, ∀ i : m, b i - (A *ᵥ x) i ≤ R := by
      intro x hx i
      have hnorm : ‖x‖ ≤ max C 0 :=
        (by simpa [dist_zero_right] using hC hx : ‖x‖ ≤ C).trans (le_max_left C 0)
      have hAx : |(A *ᵥ x) i| ≤ ∑ j : n, |A i j| * max C 0 := by
        rw [Matrix.mulVec, dotProduct]
        calc |∑ j : n, A i j * x j|
            ≤ ∑ j : n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : n, |A i j| * |x j| := by simp_rw [abs_mul]
          _ ≤ ∑ j : n, |A i j| * max C 0 := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (norm_le_pi_norm x j).trans hnorm
      have hle_sum : rowBound i ≤ ∑ k : m, rowBound k :=
        Finset.single_le_sum (f := rowBound) (fun k _ ↦ by positivity) (Finset.mem_univ i)
      calc b i - (A *ᵥ x) i ≤ |b i| + |(A *ᵥ x) i| := by
            linarith [le_abs_self (b i), neg_le_abs ((A *ᵥ x) i)]
        _ ≤ rowBound i := add_le_add le_rfl hAx
        _ ≤ ∑ k : m, rowBound k := hle_sum
        _ ≤ R := le_max_right 1 _
    let M₀ : ℝ := intrinsicLogBarrier A b x₀
    let L : ℝ := M₀ + (S.card : ℝ) * max (Real.log R) 0
    let δ : ℝ := Real.exp (-L)
    have hδ_pos : 0 < δ := Real.exp_pos _
    let K : Set (n → ℝ) := {x ∈ A.halfspacePolyhedron b | ∀ i ∈ S, δ ≤ b i - (A *ᵥ x) i}
    have hK_sub_int : K ⊆ intrinsicInterior ℝ (A.halfspacePolyhedron b) := by
      intro x hx
      rw [mem_intrinsicInterior_halfspacePolyhedron_iff]
      refine ⟨hx.1, fun i hi ↦ ?_⟩
      have hiS : i ∈ S := mem_nonTightRowsFinset_iff.mpr hi
      linarith [hx.2 i hiS, hδ_pos]
    have hK_sub_P : K ⊆ A.halfspacePolyhedron b := fun _ hx ↦ hx.1
    have h_imp_K : ∀ x ∈ intrinsicInterior ℝ (A.halfspacePolyhedron b),
        intrinsicLogBarrier A b x ≤ M₀ → x ∈ K := by
      intro x hx hle
      have hx' := mem_intrinsicInterior_halfspacePolyhedron_iff.mp hx
      refine ⟨hx'.1, fun i hiS ↦ ?_⟩
      have hi_nt : i ∈ nonTightRows A b := mem_nonTightRowsFinset_iff.mp hiS
      have hlog_le : ∀ j ∈ S, Real.log (b j - (A *ᵥ x) j) ≤ max (Real.log R) 0 := fun j hj ↦
        (Real.log_le_log (sub_pos.mpr (hx'.2 j (mem_nonTightRowsFinset_iff.mp hj)))
          (hslack_le x hx'.1 j)).trans (le_max_left _ _)
      have hsum_erase : ∑ j ∈ S.erase i, Real.log (b j - (A *ᵥ x) j) ≤
          ((S.card - 1 : ℕ) : ℝ) * max (Real.log R) 0 := by
        calc ∑ j ∈ S.erase i, Real.log (b j - (A *ᵥ x) j)
            ≤ ∑ _j ∈ S.erase i, max (Real.log R) 0 :=
              Finset.sum_le_sum fun j hj ↦ hlog_le j (Finset.erase_subset i S hj)
          _ = ((S.erase i).card : ℝ) * max (Real.log R) 0 := by simp
          _ = ((S.card - 1 : ℕ) : ℝ) * max (Real.log R) 0 := by
              rw [Finset.card_erase_of_mem hiS]
      have hsum_all : ∑ j ∈ S, Real.log (b j - (A *ᵥ x) j) =
          Real.log (b i - (A *ᵥ x) i) + ∑ j ∈ S.erase i, Real.log (b j - (A *ᵥ x) j) :=
        (Finset.add_sum_erase S (fun j ↦ Real.log (b j - (A *ᵥ x) j)) hiS).symm
      have hneg_log : -Real.log (b i - (A *ᵥ x) i) ≤ L := by
        have hcard_le : ((S.card - 1 : ℕ) : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Nat.sub_le S.card 1
        have hmax_nn : 0 ≤ max (Real.log R) 0 := le_max_right _ _
        have hlog_bound : intrinsicLogBarrier A b x =
            -Real.log (b i - (A *ᵥ x) i) -
              ∑ j ∈ S.erase i, Real.log (b j - (A *ᵥ x) j) := by
          rw [intrinsicLogBarrier_def]
          change -∑ j ∈ S, Real.log (b j - (A *ᵥ x) j) =
            -Real.log (b i - (A *ᵥ x) i) - ∑ j ∈ S.erase i, Real.log (b j - (A *ᵥ x) j)
          rw [hsum_all]; ring
        nlinarith
      have hlog_ge : -L ≤ Real.log (b i - (A *ᵥ x) i) := by linarith
      have hexp := Real.exp_le_exp.mpr hlog_ge
      rwa [Real.exp_log (sub_pos.mpr (hx'.2 i hi_nt))] at hexp
    have hx₀_K : x₀ ∈ K := h_imp_K x₀ hx₀ le_rfl
    have hK_closed : IsClosed K := by
      have heq : K = A.halfspacePolyhedron b ∩ ⋂ i ∈ S, {x : n → ℝ | δ ≤ b i - (A *ᵥ x) i} := by
        ext x; simp [K]
      rw [heq]
      exact (A.isClosed_halfspacePolyhedron b).inter
        (isClosed_biInter fun i _ ↦ isClosed_le continuous_const
          (continuous_const.sub (continuous_mulVec_apply A i)))
    have hK_compact : IsCompact K :=
      Metric.isCompact_of_isClosed_isBounded hK_closed (hbdd.subset hK_sub_P)
    have hcont : ContinuousOn (intrinsicLogBarrier A b) K := by
      refine ContinuousOn.neg (continuousOn_finsetSum S fun i hi ↦ ?_)
      refine ContinuousOn.comp Real.continuousOn_log
        (continuous_const.sub (continuous_mulVec_apply A i)).continuousOn fun x hx ↦ ?_
      have hiS : i ∈ S := hi
      exact ne_of_gt (lt_of_lt_of_le hδ_pos (hx.2 i hiS))
    obtain ⟨xstar, hxstar_K, hxstar_min⟩ := hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩ hcont
    have hmin_int : IsMinOn (intrinsicLogBarrier A b)
        (intrinsicInterior ℝ (A.halfspacePolyhedron b)) xstar := by
      intro y hy
      change intrinsicLogBarrier A b xstar ≤ intrinsicLogBarrier A b y
      by_cases hyK : y ∈ K
      · exact hxstar_min hyK
      · have hgt : M₀ < intrinsicLogBarrier A b y := by
          by_contra hle
          exact hyK (h_imp_K y hy (not_lt.mp hle))
        have hxstar_le : intrinsicLogBarrier A b xstar ≤ M₀ := hxstar_min hx₀_K
        linarith
    exact ⟨xstar, ⟨hK_sub_int hxstar_K, hmin_int⟩, fun y hy ↦
      hy.eq_of_isIntrinsicAnalyticCenter hbdd ⟨hK_sub_int hxstar_K, hmin_int⟩⟩
  · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hsub : ∀ y ∈ A.halfspacePolyhedron b, y = x₀ := by
      intro y hy
      have hx₀P : x₀ ∈ A.halfspacePolyhedron b := intrinsicInterior_subset hx₀
      have hker : A *ᵥ (y - x₀) = 0 := by
        ext i
        have hi_not : i ∉ nonTightRows A b := by
          intro hi
          have hmem : i ∈ S := mem_nonTightRowsFinset_iff.mpr hi
          rw [hS_empty] at hmem
          exact Finset.notMem_empty i hmem
        have hy_eq : (A *ᵥ y) i = b i :=
          le_antisymm (hy i) (not_lt.mp fun hlt ↦ hi_not ⟨y, hy, hlt⟩)
        have hx_eq : (A *ᵥ x₀) i = b i :=
          le_antisymm (hx₀P i) (not_lt.mp fun hlt ↦ hi_not ⟨x₀, hx₀P, hlt⟩)
        rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, hy_eq, hx_eq, sub_self]
      exact sub_eq_zero.mp (mulVec_eq_zero_of_isBounded ⟨x₀, hx₀P⟩ hbdd hker)
    refine ⟨x₀, ⟨hx₀, fun y hy ↦ ?_⟩, fun y hy ↦ hsub y (intrinsicInterior_subset hy.1)⟩
    change intrinsicLogBarrier A b x₀ ≤ intrinsicLogBarrier A b y
    rw [hsub y (intrinsicInterior_subset hy)]

/-- Canonical intrinsic analytic center of `A.halfspacePolyhedron b`. -/
@[expose]
noncomputable def intrinsicAnalyticCenter (A : Matrix m n ℝ) (b : m → ℝ) : n → ℝ :=
  Classical.epsilon (IsIntrinsicAnalyticCenter A b)

/-- Definitional equality for `intrinsicAnalyticCenter`. -/
lemma intrinsicAnalyticCenter_def (A : Matrix m n ℝ) (b : m → ℝ) :
    intrinsicAnalyticCenter A b = Classical.epsilon (IsIntrinsicAnalyticCenter A b) :=
  rfl

/-- On any nonempty bounded polyhedron, `intrinsicAnalyticCenter A b` satisfies
`IsIntrinsicAnalyticCenter A b`. -/
theorem intrinsicAnalyticCenter_spec {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    IsIntrinsicAnalyticCenter A b (intrinsicAnalyticCenter A b) := by
  obtain ⟨x, hx, _⟩ := existsUnique_isIntrinsicAnalyticCenter hne hbdd
  exact Classical.epsilon_spec ⟨x, hx⟩

/-- Any `IsIntrinsicAnalyticCenter A b x` on a bounded polyhedron equals
`intrinsicAnalyticCenter A b`. -/
theorem IsIntrinsicAnalyticCenter.eq_intrinsicAnalyticCenter {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b))
    (hx : IsIntrinsicAnalyticCenter A b x) :
    x = intrinsicAnalyticCenter A b :=
  hx.eq_of_isIntrinsicAnalyticCenter hbdd
    (intrinsicAnalyticCenter_spec ⟨x, intrinsicInterior_subset hx.1⟩ hbdd)

/-- If `A.halfspacePolyhedron b` is a singleton `{x₀}`, then its intrinsic analytic center is
`x₀`. -/
theorem intrinsicAnalyticCenter_eq_of_subsingleton {A : Matrix m n ℝ} {b : m → ℝ} {x₀ : n → ℝ}
    (hP : A.halfspacePolyhedron b = {x₀}) :
    intrinsicAnalyticCenter A b = x₀ := by
  have hne : (A.halfspacePolyhedron b).Nonempty := ⟨x₀, by simp [hP]⟩
  have hbdd : Bornology.IsBounded (A.halfspacePolyhedron b) := by
    rw [hP]; exact Bornology.isBounded_singleton
  have hc := intrinsicAnalyticCenter_spec hne hbdd
  have hmem : intrinsicAnalyticCenter A b ∈ A.halfspacePolyhedron b :=
    intrinsicInterior_subset hc.1
  simpa [hP] using hmem

/-- If `A.halfspacePolyhedron b` is bounded and contains two distinct points, then
`intrinsicAnalyticCenter A b` is not an extreme point of `A.halfspacePolyhedron b`. -/
theorem intrinsicAnalyticCenter_notMem_extremePoints {A : Matrix m n ℝ} {b : m → ℝ}
    {x₁ x₂ : n → ℝ} (hx₁ : x₁ ∈ A.halfspacePolyhedron b) (hx₂ : x₂ ∈ A.halfspacePolyhedron b)
    (hne_pts : x₁ ≠ x₂) (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    intrinsicAnalyticCenter A b ∉ (A.halfspacePolyhedron b).extremePoints ℝ := by
  intro hext
  have hc := (intrinsicAnalyticCenter_spec ⟨x₁, hx₁⟩ hbdd).1
  let c := intrinsicAnalyticCenter A b
  obtain ⟨y, hy⟩ : ∃ y ∈ A.halfspacePolyhedron b, y ≠ c := by
    by_cases h1 : x₁ = c
    · exact ⟨x₂, hx₂, fun h2 ↦ hne_pts (h1.trans h2.symm)⟩
    · exact ⟨x₁, hx₁, h1⟩
  rcases hc with ⟨c_sub, hc_sub_int, hc_eq⟩
  have hc_sub_eq : (c_sub : n → ℝ) = c := hc_eq
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff] at hc_sub_int
  obtain ⟨U, hUP, hU_open, hcU⟩ := hc_sub_int
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hU_open c_sub hcU
  have hball : Metric.ball c_sub ε ⊆ ((↑) : affineSpan ℝ (A.halfspacePolyhedron b) → n → ℝ) ⁻¹'
      A.halfspacePolyhedron b := hε_ball.trans hUP
  have hy_sub : y ∈ affineSpan ℝ (A.halfspacePolyhedron b) :=
    subset_affineSpan ℝ _ hy.1
  have hdist_pos : 0 < dist y c := dist_pos.mpr hy.2
  let t : ℝ := min (1 / 2) (ε / (2 * dist y c))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε_pos (by positivity))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let z₁ : n → ℝ := c + t • (y - c)
  let z₂ : n → ℝ := c - t • (y - c)
  have hz₁_span : z₁ ∈ affineSpan ℝ (A.halfspacePolyhedron b) := by
    have heq : z₁ = t • y + (1 - t) • c := by ext j; simp [z₁]; ring
    rw [heq]
    exact (affineSpan ℝ (A.halfspacePolyhedron b)).convex
      hy_sub (hc_sub_eq ▸ c_sub.property) ht_pos.le (sub_pos.mpr ht_lt_one).le (by ring)
  have hz₂_span : z₂ ∈ affineSpan ℝ (A.halfspacePolyhedron b) := by
    have haff : z₂ = AffineMap.lineMap c y (-t) := by
      ext j; simp [AffineMap.lineMap_apply_module, z₂]; ring
    rw [haff]
    exact AffineMap.lineMap_mem (-t) (hc_sub_eq ▸ c_sub.property) hy_sub
  have hdist_z₁ : dist (⟨z₁, hz₁_span⟩ : affineSpan ℝ (A.halfspacePolyhedron b)) c_sub < ε := by
    change dist z₁ (c_sub : n → ℝ) < ε
    rw [hc_sub_eq, dist_eq_norm]
    have hdiff : z₁ - c = t • (y - c) := by simp [z₁]
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
    calc t * dist y c ≤ (ε / (2 * dist y c)) * dist y c :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hdist_pos.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε_pos
  have hdist_z₂ : dist (⟨z₂, hz₂_span⟩ : affineSpan ℝ (A.halfspacePolyhedron b)) c_sub < ε := by
    change dist z₂ (c_sub : n → ℝ) < ε
    rw [hc_sub_eq, dist_eq_norm]
    have hdiff : z₂ - c = (-t) • (y - c) := by ext j; simp [z₂]
    rw [hdiff, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr ht_pos.le), neg_neg, ← dist_eq_norm]
    calc t * dist y c ≤ (ε / (2 * dist y c)) * dist y c :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hdist_pos.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε_pos
  have hz₁_P : z₁ ∈ A.halfspacePolyhedron b := hball hdist_z₁
  have hz₂_P : z₂ ∈ A.halfspacePolyhedron b := hball hdist_z₂
  have hc_mid : c ∈ openSegment ℝ z₁ z₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp [z₁, z₂]
    ring
  have hcz : z₁ = c := hext.2 hz₁_P hz₂_P hc_mid
  have hzero : t • (y - c) = 0 := by
    have : z₁ - c = 0 := sub_eq_zero.mpr hcz
    simpa [z₁] using this
  rcases smul_eq_zero.mp hzero with ht0 | hyc0
  · exact ht_pos.ne' ht0
  · exact hy.2 (sub_eq_zero.mp hyc0)

end IntrinsicBarrier

section IntrinsicFintype

variable {m n : Type*} [Fintype m] [Fintype n]

/-- When `polyhedronStrictInterior A b` is nonempty, `intrinsicLogBarrier` agrees with
`logBarrierPotential`. -/
theorem intrinsicLogBarrier_eq_logBarrierPotential {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (polyhedronStrictInterior A b).Nonempty) :
    intrinsicLogBarrier A b = logBarrierPotential A b := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  ext x
  have hfilt : nonTightRowsFinset A b = Finset.univ := by
    ext i
    simp only [mem_nonTightRowsFinset_iff, Finset.mem_univ, iff_true]
    exact ⟨x₀, polyhedronStrictInterior_subset_halfspacePolyhedron A b hx₀, hx₀ i⟩
  rw [intrinsicLogBarrier_def, hfilt, logBarrierPotential_def]

/-- When `polyhedronStrictInterior A b` is nonempty, `IsIntrinsicAnalyticCenter` coincides with
`IsAnalyticCenter`. -/
theorem isIntrinsicAnalyticCenter_iff_isAnalyticCenter {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (polyhedronStrictInterior A b).Nonempty) {x : n → ℝ} :
    IsIntrinsicAnalyticCenter A b x ↔ IsAnalyticCenter A b x := by
  rw [isIntrinsicAnalyticCenter_def, isAnalyticCenter_def,
    intrinsicInterior_eq_polyhedronStrictInterior hne,
    intrinsicLogBarrier_eq_logBarrierPotential hne]

/-- When `polyhedronStrictInterior A b` is nonempty and `A.halfspacePolyhedron b` is bounded,
`intrinsicAnalyticCenter A b = analyticCenter A b`. -/
theorem intrinsicAnalyticCenter_eq_analyticCenter {A : Matrix m n ℝ} {b : m → ℝ}
    (hne : (polyhedronStrictInterior A b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    intrinsicAnalyticCenter A b = analyticCenter A b := by
  have hspec := analyticCenter_spec hne hbdd
  rw [← isIntrinsicAnalyticCenter_iff_isAnalyticCenter hne] at hspec
  exact (hspec.eq_intrinsicAnalyticCenter hbdd).symm

end IntrinsicFintype

section IntrinsicFinite

variable {m n : Type*} [Finite m] [Fintype n]

/-- Sufficient first-order condition for `IsIntrinsicAnalyticCenter`: if `x` lies in
`intrinsicInterior ℝ (A.halfspacePolyhedron b)` and the directional derivative of
`intrinsicLogBarrier A b` along every `y - x` (`y ∈ A.halfspacePolyhedron b`) vanishes, then
`IsIntrinsicAnalyticCenter A b x`. -/
theorem isIntrinsicAnalyticCenter_of_directional_grad_zero {A : Matrix m n ℝ} {b : m → ℝ}
    {x : n → ℝ} (hx : x ∈ intrinsicInterior ℝ (A.halfspacePolyhedron b))
    (hgrad : ∀ y ∈ A.halfspacePolyhedron b,
      ∑ i ∈ nonTightRowsFinset A b,
        (1 / (b i - (A *ᵥ x) i)) * (A i ⬝ᵥ (y - x)) = 0) :
    IsIntrinsicAnalyticCenter A b x := by
  classical
  let _ := Fintype.ofFinite m
  refine ⟨hx, fun y hy ↦ ?_⟩
  let S : Finset m := nonTightRowsFinset A b
  have hx' := mem_intrinsicInterior_halfspacePolyhedron_iff.mp hx
  have hyP : y ∈ A.halfspacePolyhedron b := intrinsicInterior_subset hy
  let φ : ℝ → ℝ := fun t ↦ intrinsicLogBarrier A b (x + t • (y - x))
  have hderiv : HasDerivAt φ
      (∑ i ∈ S, (1 / (b i - (A *ᵥ x) i)) * (A i ⬝ᵥ (y - x))) 0 := by
    have hterm : ∀ i ∈ S, HasDerivAt
        (fun t : ℝ ↦ -Real.log (b i - (A *ᵥ (x + t • (y - x))) i))
        ((1 / (b i - (A *ᵥ x) i)) * (A i ⬝ᵥ (y - x))) 0 := by
      intro i hi
      have hi_nt : i ∈ nonTightRows A b := mem_nonTightRowsFinset_iff.mp hi
      have hline : HasDerivAt (fun t : ℝ ↦ b i - (A *ᵥ (x + t • (y - x))) i)
          (-(A i ⬝ᵥ (y - x))) 0 := by
        have heq : (fun t : ℝ ↦ b i - (A *ᵥ (x + t • (y - x))) i) =
            fun t : ℝ ↦ (b i - (A *ᵥ x) i) + t * (-(A i ⬝ᵥ (y - x))) := by
          ext t
          have hmul : (A *ᵥ (x + t • (y - x))) i = (A *ᵥ x) i + t * (A i ⬝ᵥ (y - x)) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rfl
          rw [hmul]; ring
        rw [heq]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(A i ⬝ᵥ (y - x)))).const_add
          (b i - (A *ᵥ x) i)
      have hlog : HasDerivAt Real.log (b i - (A *ᵥ x) i)⁻¹
          (b i - (A *ᵥ (x + (0 : ℝ) • (y - x))) i) := by
        simpa using Real.hasDerivAt_log (ne_of_gt (sub_pos.mpr (hx'.2 i hi_nt)))
      have hcomp := (hlog.comp 0 hline).neg
      have hcomp' : HasDerivAt (fun t : ℝ ↦ -Real.log (b i - (A *ᵥ (x + t • (y - x))) i))
          ((1 / (b i - (A *ᵥ x) i)) * (A i ⬝ᵥ (y - x))) 0 := by
        have heq_f : (-Real.log ∘ fun t : ℝ ↦ b i - (A *ᵥ (x + t • (y - x))) i) =
            fun t : ℝ ↦ -Real.log (b i - (A *ᵥ (x + t • (y - x))) i) := rfl
        have heq_d : -((b i - (A *ᵥ x) i)⁻¹ * -(A i ⬝ᵥ (y - x))) =
            (1 / (b i - (A *ᵥ x) i)) * (A i ⬝ᵥ (y - x)) := by
          rw [one_div]; ring
        rw [← heq_f, ← heq_d]
        exact hcomp
      exact hcomp'
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    ext t
    simp only [φ, intrinsicLogBarrier_def, Finset.sum_neg_distrib]
    rfl
  have hderiv0 : HasDerivAt φ 0 0 := hgrad y hyP ▸ hderiv
  have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hslope := hderiv0.tendsto_slope_zero_right
    simpa [smul_eq_mul, inv_mul_eq_div, zero_add] using hslope
  have hconv := convexOn_intrinsicLogBarrier A b
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (φ t - φ 0) / t ≤
      intrinsicLogBarrier A b y - intrinsicLogBarrier A b x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • x + t • y = x + t • (y - x) := by ext j; simp; ring
    have hle := hconv.2 hx hy (sub_pos.mpr ht.2).le ht.1.le (by ring)
    rw [hmem, smul_eq_mul, smul_eq_mul] at hle
    have hφ0 : φ 0 = intrinsicLogBarrier A b x := by simp [φ]
    rw [hφ0, div_le_iff₀ ht.1]
    have hmul_le : φ t - intrinsicLogBarrier A b x ≤
        (intrinsicLogBarrier A b y - intrinsicLogBarrier A b x) * t := by
      dsimp only [φ] at hle ⊢
      linarith
    exact hmul_le
  have h0le : 0 ≤ intrinsicLogBarrier A b y - intrinsicLogBarrier A b x :=
    le_of_tendsto htend hev
  change intrinsicLogBarrier A b x ≤ intrinsicLogBarrier A b y
  linarith

end IntrinsicFinite

end IntrinsicAnalyticCenter

section InvarianceAndExamples

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma rowScale_mulVec_apply [DecidableEq m] (A : Matrix m n ℝ) (w : m → ℝ)
    (x : n → ℝ) (i : m) :
    ((Matrix.diagonal w * A) *ᵥ x) i = w i * (A *ᵥ x) i := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- Positive row scaling of `A *ᵥ x ≤ b` preserves `polyhedronStrictInterior`. -/
theorem polyhedronStrictInterior_rowScale [DecidableEq m] {A : Matrix m n ℝ} {b w : m → ℝ}
    (hw : ∀ i, 0 < w i) :
    polyhedronStrictInterior (Matrix.diagonal w * A) (fun i ↦ w i * b i) =
      polyhedronStrictInterior A b := by
  ext x
  simp only [mem_polyhedronStrictInterior_iff, rowScale_mulVec_apply]
  refine forall_congr' fun i ↦ mul_lt_mul_iff_right₀ (hw i)

/-- Positive row scaling shifts `logBarrierPotential` by a constant independent of `x`. -/
theorem logBarrierPotential_rowScale [DecidableEq m] {A : Matrix m n ℝ} {b w : m → ℝ}
    (hw : ∀ i, 0 < w i) {x : n → ℝ} (hx : x ∈ polyhedronStrictInterior A b) :
    logBarrierPotential (Matrix.diagonal w * A) (fun i ↦ w i * b i) x =
      logBarrierPotential A b x - ∑ i : m, Real.log (w i) := by
  simp only [logBarrierPotential_def, rowScale_mulVec_apply]
  have hsum : ∑ i : m, Real.log (w i * b i - w i * (A *ᵥ x) i) =
      ∑ i : m, (Real.log (w i) + Real.log (b i - (A *ᵥ x) i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, Real.log_mul (hw i).ne' (ne_of_gt (sub_pos.mpr (hx i)))]
  rw [hsum, Finset.sum_add_distrib]
  ring

/-- Positive row scaling leaves `IsAnalyticCenter` invariant. -/
theorem isAnalyticCenter_rowScale_iff [DecidableEq m] {A : Matrix m n ℝ} {b w : m → ℝ}
    (hw : ∀ i, 0 < w i) {x : n → ℝ} :
    IsAnalyticCenter (Matrix.diagonal w * A) (fun i ↦ w i * b i) x ↔ IsAnalyticCenter A b x := by
  rw [isAnalyticCenter_iff, isAnalyticCenter_iff, polyhedronStrictInterior_rowScale hw]
  refine and_congr_right fun hx ↦ ?_
  constructor
  · intro hmin y hy
    have h := hmin hy
    change logBarrierPotential (Matrix.diagonal w * A) (fun i ↦ w i * b i) x ≤
      logBarrierPotential (Matrix.diagonal w * A) (fun i ↦ w i * b i) y at h
    rw [logBarrierPotential_rowScale hw hx, logBarrierPotential_rowScale hw hy] at h
    change logBarrierPotential A b x ≤ logBarrierPotential A b y
    linarith
  · intro hmin y hy
    have h := hmin hy
    change logBarrierPotential A b x ≤ logBarrierPotential A b y at h
    change logBarrierPotential (Matrix.diagonal w * A) (fun i ↦ w i * b i) x ≤
      logBarrierPotential (Matrix.diagonal w * A) (fun i ↦ w i * b i) y
    rw [logBarrierPotential_rowScale hw hx, logBarrierPotential_rowScale hw hy]
    linarith

/-- Equivariance of `IsAnalyticCenter` under an invertible affine transformation
`x ↦ M *ᵥ x + d` with inverse `N * M = 1`, `M * N = 1`. -/
theorem isAnalyticCenter_affineMap_iff {n' : Type*} [Fintype n'] [DecidableEq n] [DecidableEq n']
    {A : Matrix m n ℝ} {b : m → ℝ}
    {M : Matrix n' n ℝ} {N : Matrix n n' ℝ}
    (hMN : M * N = 1) (hNM : N * M = 1) (d : n' → ℝ) {x : n → ℝ} :
    IsAnalyticCenter (A * N) (b + (A * N) *ᵥ d) (M *ᵥ x + d) ↔ IsAnalyticCenter A b x := by
  have hslack_fwd : ∀ (z : n → ℝ) (i : m),
      (b + (A * N) *ᵥ d) i - ((A * N) *ᵥ (M *ᵥ z + d)) i = b i - (A *ᵥ z) i := by
    intro z i
    have hmul : (A * N) *ᵥ (M *ᵥ z + d) = A *ᵥ z + (A * N) *ᵥ d := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, hNM, Matrix.mul_one]
    rw [Pi.add_apply, hmul, Pi.add_apply]
    ring
  have hslack_bwd : ∀ (y : n' → ℝ) (i : m),
      b i - (A *ᵥ (N *ᵥ (y - d))) i = (b + (A * N) *ᵥ d) i - ((A * N) *ᵥ y) i := by
    intro y i
    have hmul : (A * N) *ᵥ y = A *ᵥ (N *ᵥ (y - d)) + (A * N) *ᵥ d := by
      have hy : y = (y - d) + d := (sub_add_cancel y d).symm
      conv_lhs => rw [hy]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [Pi.add_apply, hmul, Pi.add_apply]
    ring
  have hmem_iff (z : n → ℝ) :
      M *ᵥ z + d ∈ polyhedronStrictInterior (A * N) (b + (A * N) *ᵥ d) ↔
        z ∈ polyhedronStrictInterior A b := by
    simp only [mem_polyhedronStrictInterior_iff]
    refine forall_congr' fun i ↦ ?_
    have h := hslack_fwd z i
    constructor <;> intro hlt <;> linarith
  have hlog_eq (z : n → ℝ) :
      logBarrierPotential (A * N) (b + (A * N) *ᵥ d) (M *ᵥ z + d) = logBarrierPotential A b z := by
    simp only [logBarrierPotential_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hslack_fwd z i]
  rw [isAnalyticCenter_iff, isAnalyticCenter_iff, hmem_iff x]
  refine and_congr_right fun _ ↦ ⟨fun hmin y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hy' : M *ᵥ y + d ∈ polyhedronStrictInterior (A * N) (b + (A * N) *ᵥ d) :=
      (hmem_iff y).mpr hy
    have hle := hmin hy'
    change logBarrierPotential (A * N) (b + (A * N) *ᵥ d) (M *ᵥ x + d) ≤
      logBarrierPotential (A * N) (b + (A * N) *ᵥ d) (M *ᵥ y + d) at hle
    rwa [hlog_eq x, hlog_eq y] at hle
  · let y' : n → ℝ := N *ᵥ (y - d)
    have hy' : y' ∈ polyhedronStrictInterior A b := by
      intro i
      have h := hslack_bwd y i
      have hyi := hy i
      linarith
    have hy_eq : M *ᵥ y' + d = y := by
      simp only [y', Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec, sub_add_cancel]
    have hle := hmin hy'
    change logBarrierPotential A b x ≤ logBarrierPotential A b y' at hle
    change logBarrierPotential (A * N) (b + (A * N) *ᵥ d) (M *ᵥ x + d) ≤
      logBarrierPotential (A * N) (b + (A * N) *ᵥ d) y
    rwa [← hlog_eq x, ← hlog_eq y', hy_eq] at hle

/-- The analytic center of the unit interval $[0, 1] \subseteq \mathbb{R}^1$ defined by
$-x_0 \le 0$ and $x_0 \le 1$ is $1/2$. -/
theorem isAnalyticCenter_unitInterval_fin_one :
    IsAnalyticCenter
      (Matrix.of fun i (_ : Fin 1) ↦ if i = (0 : Fin 2) then (-1 : ℝ) else 1)
      (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)
      (fun _ ↦ 1 / 2) := by
  rw [isAnalyticCenter_iff_grad_eq_zero]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]; norm_num
  · ext j
    obtain rfl : j = 0 := Fin.eq_zero j
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    norm_num

/-- Redundant-inequality shift: duplicating the inequality $x_0 \le 1$ in the presentation of
$[0, 1] \subseteq \mathbb{R}^1$ leaves the feasible polyhedron unchanged while shifting the
analytic center from $1/2$ to $1/3$. -/
theorem exists_redundant_inequality_analyticCenter_shift_fin_one :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 1
    let b₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let A₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 else 1
    let b₂ : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else 1
    A₁.halfspacePolyhedron b₁ = A₂.halfspacePolyhedron b₂ ∧
      IsAnalyticCenter A₁ b₁ (fun _ ↦ 1 / 2) ∧
      IsAnalyticCenter A₂ b₂ (fun _ ↦ 1 / 3) ∧
      analyticCenter A₁ b₁ ≠ analyticCenter A₂ b₂ := by
  intro A₁ b₁ A₂ b₂
  have hP : A₁.halfspacePolyhedron b₁ = A₂.halfspacePolyhedron b₂ := by
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Fin.forall_fin_succ, Fin.isValue, A₁, b₁, A₂, b₂]
    norm_num
  have h1 : IsAnalyticCenter A₁ b₁ (fun _ ↦ 1 / 2) := isAnalyticCenter_unitInterval_fin_one
  have h2 : IsAnalyticCenter A₂ b₂ (fun _ ↦ 1 / 3) := by
    rw [isAnalyticCenter_iff_grad_eq_zero]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [A₂, b₂, Matrix.mulVec, dotProduct] <;> norm_num
    · ext j
      obtain rfl : j = 0 := Fin.eq_zero j
      simp only [Fin.sum_univ_three, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, A₂, b₂]
      norm_num
  have hbdd₁ : Bornology.IsBounded (A₁.halfspacePolyhedron b₁) := by
    refine (Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 1 → ℝ))).mpr ⟨1, fun x hx ↦ ?_⟩
    have hx0 := hx 0
    have hx1 := hx 1
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, A₁, b₁] at hx0 hx1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    rw [Real.norm_eq_abs, abs_le]
    norm_num at hx0 hx1
    constructor <;> linarith
  have hbdd₂ : Bornology.IsBounded (A₂.halfspacePolyhedron b₂) := hP ▸ hbdd₁
  have hne : analyticCenter A₁ b₁ ≠ analyticCenter A₂ b₂ := by
    rw [← h1.eq_analyticCenter hbdd₁, ← h2.eq_analyticCenter hbdd₂]
    intro heq
    have h0 := congrFun heq 0
    norm_num at h0
  exact ⟨hP, h1, h2, hne⟩

end InvarianceAndExamples

end PaperLib.Optimization
