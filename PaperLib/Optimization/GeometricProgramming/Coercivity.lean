module

public import PaperLib.Optimization.GeometricProgramming.LogTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Compactness.Compact

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Posynomial Calculus, Strict Convexity, and Coercivity in Exponential Coordinates

First- and second-order differential calculus, strict convexity, polar-cone / convex-hull
coercivity equivalences, and global minimizer existence/uniqueness for posynomials in exponential
coordinates $y \mapsto p(\exp_\iota(y))$ over arbitrary finite index types `ι` and `κ`:

1. **First and second Fréchet derivatives, gradient, and Hessian**:
   - `Optimization.dotProductCLM_zero`, `Optimization.dotProductCLM_add`,
     `Optimization.dotProductCLM_smul`, `Optimization.dotProductCLM_sum`.
   - `Optimization.Monomial.contDiff_eval_coordExp`,
     `Optimization.Monomial.hasFDerivAt_eval_coordExp`,
     `Optimization.Monomial.fderiv_eval_coordExp`,
     `Optimization.Monomial.convexOn_univ_eval_coordExp`.
   - `Optimization.Posynomial.contDiff_eval_coordExp`,
     `Optimization.Posynomial.continuous_eval_coordExp`,
     `Optimization.Posynomial.hasFDerivAt_eval_coordExp`,
     `Optimization.Posynomial.fderiv_eval_coordExp`,
     `Optimization.Posynomial.fderiv_eval_coordExp_clm`,
     `Optimization.Posynomial.fderiv_eval_coordExp_eq_dotProduct`,
     `Optimization.Posynomial.gradient_eval_coordExp`,
     `Optimization.Posynomial.hasGradientAt_eval_coordExp_euclidean`,
     `Optimization.Posynomial.gradient_eval_coordExp_euclidean`,
     `Optimization.Posynomial.hasFDerivAt_fderiv_eval_coordExp`,
     `Optimization.Posynomial.fderiv_fderiv_eval_coordExp`,
     `Optimization.Posynomial.fderiv_fderiv_eval_coordExp_self`,
     `Optimization.Posynomial.hessian_eval_coordExp_nonneg`,
     `Optimization.Posynomial.hessian_eval_coordExp_pos_iff`,
     `Optimization.Posynomial.convexOn_univ_eval_coordExp`.
2. **Strict convexity criterion**:
   - `Optimization.Posynomial.strictConvexOn_univ_eval_coordExp_iff`: for finite `κ`,
     $y \mapsto p(\exp_\iota(y))$ is strictly convex on `Set.univ` if and only if the exponent
     vectors $\{(p.\mathrm{terms}\,k).\mathrm{exp} \mid k \in \kappa\}$ span
     $\iota \to \mathbb{R}$.
3. **Polar cone, convex-hull interior, and coercivity equivalence**:
   - Finite-family convex-geometric equivalences (`Optimization.polarCone_eq_zero_iff_forall_pos`,
     `Optimization.polarCone_eq_zero_iff_exists_pos_sup'_dotProduct`,
     `Optimization.zero_mem_interior_convexHull_iff_polarCone_eq_zero`,
     `Optimization.zero_mem_interior_convexHull_iff_span_eq_top_and_exists_pos_convex_comb`).
   - Posynomial coercivity equivalences (`Optimization.Posynomial.coercive_tfae` and individual
     equivalences) linking the polar cone $\{z \mid \forall k,\, z \cdot a_k \le 0\} = \{0\}$,
     origin-in-interior $0 \in \mathrm{int}(\mathrm{conv}\{a_k\})$, cocompact coercivity
     `Filter.Tendsto (fun y ↦ p.eval (coordExp y)) (Filter.cocompact (ι → ℝ)) Filter.atTop`, norm
     coercivity `∀ M, ∃ R, ∀ y, R ≤ ‖y‖ → M ≤ p.eval (coordExp y)`, log-space coercivity,
     exponential radial growth, compact sublevel sets, and existence/uniqueness of unconstrained
     global minimizers on `Set.univ` and `positiveOrthant ι`.
4. **Concrete `Fin 2` non-vacuity and sharpness witnesses**:
   - `Optimization.coercivePosynomialFin2` ($x_0^{-3} + 3 x_0^{-1} x_1^{-2} + x_0 x_1$) and
     `Optimization.exists_coercive_strictConvex_posynomial_fin2` (strictly convex, coercive, and
     attaining its unique unconstrained minimum at
     $y^\star = (\frac{1}{5}\log 6, \frac{1}{5}\log 6)$).
   - `Optimization.exists_nonspanning_convex_posynomial_fin2` (rank-1 spanning failure: convex with
     minimizers, yet neither strictly convex nor coercive).
   - `Optimization.exists_spanning_noncoercive_posynomial_fin2` (missing-origin failure: spanning
     and strictly convex, yet non-coercive with a polar ray along which values converge to $0$).

## Main declarations

- `Optimization.Posynomial.hasFDerivAt_eval_coordExp`,
  `Optimization.Posynomial.fderiv_eval_coordExp`,
  `Optimization.Posynomial.gradient_eval_coordExp`,
  `Optimization.Posynomial.fderiv_fderiv_eval_coordExp`,
  `Optimization.Posynomial.fderiv_fderiv_eval_coordExp_self`,
  `Optimization.Posynomial.convexOn_univ_eval_coordExp`,
  `Optimization.Posynomial.strictConvexOn_univ_eval_coordExp_iff`.
- `Optimization.zero_mem_interior_convexHull_iff_polarCone_eq_zero`,
  `Optimization.zero_mem_interior_convexHull_iff_span_eq_top_and_exists_pos_convex_comb`,
  `Optimization.Posynomial.polarCone_eq_zero_iff_tendsto_cocompact`,
  `Optimization.Posynomial.zero_mem_interior_convexHull_iff_tendsto_cocompact`,
  `Optimization.Posynomial.zero_mem_interior_convexHull_iff_norm_coercive`,
  `Optimization.Posynomial.tendsto_cocompact_atTop_iff_forall_norm_le`,
  `Optimization.Posynomial.coercive_tfae`,
  `Optimization.Posynomial.existsUnique_isMinOn_univ_eval_coordExp_of_zero_mem_interior_convexHull`,
  `Optimization.Posynomial.existsUnique_isMinOn_positiveOrthant_of_zero_mem_interior_convexHull`.
- `Optimization.exists_coercive_strictConvex_posynomial_fin2`,
  `Optimization.exists_nonspanning_convex_posynomial_fin2`,
  `Optimization.exists_spanning_noncoercive_posynomial_fin2`.

## References

* Hua Zhou, Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*,
  arXiv:1201.3593 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Set BigOperators Filter
open scoped Topology

namespace Optimization

/-! ### 1. Linear-Algebraic and `dotProductCLM` Helpers -/

section DotProductHelpers

variable {ι : Type*} [Fintype ι]

/-- `dotProductCLM 0 = 0`. -/
@[simp, grind =]
theorem dotProductCLM_zero : dotProductCLM (0 : ι → ℝ) = 0 := by
  ext d
  simp

/-- Additivity of `dotProductCLM` in the weight vector. -/
@[simp]
theorem dotProductCLM_add (a b : ι → ℝ) :
    dotProductCLM (a + b) = dotProductCLM a + dotProductCLM b := by
  ext d
  simp [add_dotProduct]

/-- Scalar homogeneity of `dotProductCLM` in the weight vector. -/
@[simp]
theorem dotProductCLM_smul (c : ℝ) (a : ι → ℝ) :
    dotProductCLM (c • a) = c • dotProductCLM a := by
  ext d
  simp [smul_dotProduct]

/-- Linearity of `dotProductCLM` across finite weighted sums. -/
theorem dotProductCLM_sum {α : Type*} (s : Finset α) (w : α → ℝ) (a : α → ι → ℝ) :
    dotProductCLM (∑ k ∈ s, w k • a k) = ∑ k ∈ s, w k • dotProductCLM (a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

private lemma dotProduct_self_pos_of_ne_zero {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hex : ∃ i : ι, v i ≠ 0 := by
    by_contra! h0
    exact hv (funext h0)
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
  have hle : v i₀ * v i₀ ≤ ∑ i : ι, v i * v i :=
    Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀)
  exact hterm.trans_le hle

private lemma dotProduct_self_eq_zero_iff (v : ι → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  exact (dotProduct_self_pos_of_ne_zero hv).ne' h

/-- Dual characterization of spanning for a finite family `a : κ → (ι → ℝ)`:
`Submodule.span ℝ (Set.range a) = ⊤` iff no nonzero vector `v` is orthogonal to every `a k`. -/
theorem span_range_eq_top_iff_forall_dotProduct_ne_zero {κ : Type*} (a : κ → (ι → ℝ)) :
    Submodule.span ℝ (Set.range a) = ⊤ ↔ ∀ v : ι → ℝ, v ≠ 0 → ∃ k : κ, a k ⬝ᵥ v ≠ 0 := by
  classical
  constructor
  · intro hspan v hv
    by_contra! horth
    have hmem : v ∈ Submodule.span ℝ (Set.range a) := by
      rw [hspan]
      trivial
    have hzero : ∀ w ∈ Submodule.span ℝ (Set.range a), w ⬝ᵥ v = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [add_dotProduct, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [smul_dotProduct, hx, smul_zero]) hw
      rintro _ ⟨k, rfl⟩
      exact horth k
    exact (dotProduct_self_pos_of_ne_zero hv).ne' (hzero v hmem)
  · intro hsep
    by_contra hne
    obtain ⟨f, hf0, hker⟩ :=
      (Submodule.span ℝ (Set.range a)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let v : ι → ℝ := fun i ↦ f (Pi.single i 1)
    have hf_eq : ∀ w : ι → ℝ, w ⬝ᵥ v = f w := fun w ↦ by
      have hw : w = ∑ i : ι, w i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw]
      simp [v, map_sum, map_smul, smul_eq_mul, dotProduct]
    have hv0 : v ≠ 0 := by
      intro hv
      apply hf0
      refine LinearMap.ext fun w ↦ ?_
      simpa [hv] using (hf_eq w).symm
    obtain ⟨k, hk⟩ := hsep v hv0
    have hak : a k ∈ LinearMap.ker f := hker (Submodule.subset_span ⟨k, rfl⟩)
    rw [LinearMap.mem_ker, ← hf_eq (a k)] at hak
    exact hk hak

end DotProductHelpers

/-! ### 2. First/Second Derivatives, Gradient, Hessian, and Convexity in Exp Coordinates -/

section CalculusAndConvexity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A monomial in exponential coordinates `y ↦ m.eval (coordExp y)` is `C^∞`. -/
theorem Monomial.contDiff_eval_coordExp (m : Monomial ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ι → ℝ ↦ m.eval (coordExp y)) := by
  have heq : (fun y : ι → ℝ ↦ m.eval (coordExp y)) =
      fun y ↦ Real.exp (dotProductCLM m.exp y + Real.log m.coeff) := by
    ext y
    simp [Monomial.eval_coordExp]
  rw [heq]
  exact Real.contDiff_exp.comp ((dotProductCLM m.exp).contDiff.add contDiff_const)

/-- Fréchet derivative of a monomial in exponential coordinates `y ↦ m.eval (coordExp y)`. -/
theorem Monomial.hasFDerivAt_eval_coordExp (m : Monomial ι) (y : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ m.eval (coordExp z))
      (m.eval (coordExp y) • dotProductCLM m.exp) y := by
  have heq : (fun z : ι → ℝ ↦ m.eval (coordExp z)) =
      fun z ↦ Real.exp (dotProductCLM m.exp z + Real.log m.coeff) := by
    ext z
    simp [Monomial.eval_coordExp]
  rw [heq]
  have hlin : HasFDerivAt (fun z : ι → ℝ ↦ dotProductCLM m.exp z + Real.log m.coeff)
      (dotProductCLM m.exp) y :=
    (dotProductCLM m.exp).hasFDerivAt.add_const _
  have hexp := (Real.hasDerivAt_exp _).hasFDerivAt.comp y hlin
  have hmap : ContinuousLinearMap.toSpanSingleton ℝ
        (Real.exp (dotProductCLM m.exp y + Real.log m.coeff)) ∘L dotProductCLM m.exp =
      m.eval (coordExp y) • dotProductCLM m.exp := by
    ext d
    simp [Monomial.eval_coordExp, mul_comm]
  rwa [hmap] at hexp

/-- Directional derivative of a monomial in exponential coordinates. -/
theorem Monomial.fderiv_eval_coordExp (m : Monomial ι) (y d : ι → ℝ) :
    fderiv ℝ (fun z : ι → ℝ ↦ m.eval (coordExp z)) y d =
      m.eval (coordExp y) * (m.exp ⬝ᵥ d) := by
  rw [(m.hasFDerivAt_eval_coordExp y).fderiv]
  simp

/-- Global convexity of a monomial in exponential coordinates `y ↦ m.eval (coordExp y)`. -/
theorem Monomial.convexOn_univ_eval_coordExp (m : Monomial ι) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ m.eval (coordExp y)) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Monomial.eval_coordExp, smul_eq_mul]
  have haff : m.exp ⬝ᵥ (a • y₁ + b • y₂) + Real.log m.coeff =
      a * (m.exp ⬝ᵥ y₁ + Real.log m.coeff) + b * (m.exp ⬝ᵥ y₂ + Real.log m.coeff) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * (m.exp ⬝ᵥ y₁) + b * (m.exp ⬝ᵥ y₂) + Real.log m.coeff
        = a * (m.exp ⬝ᵥ y₁) + b * (m.exp ⬝ᵥ y₂) + (a + b) * Real.log m.coeff := by
          rw [hab, one_mul]
      _ = _ := by ring
  rw [haff]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Every posynomial in exponential coordinates `y ↦ p.eval (coordExp y)` is `C^∞`. -/
theorem Posynomial.contDiff_eval_coordExp (p : Posynomial ι κ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ι → ℝ ↦ p.eval (coordExp y)) := by
  have heq : (fun y : ι → ℝ ↦ p.eval (coordExp y)) =
      fun y ↦ ∑ k : κ, (p.terms k).eval (coordExp y) := by
    ext y
    exact p.eval_def (coordExp y)
  rw [heq]
  exact ContDiff.sum fun k _ ↦ (p.terms k).contDiff_eval_coordExp

/-- Continuity of `y ↦ p.eval (coordExp y)` on `ι → ℝ`. -/
theorem Posynomial.continuous_eval_coordExp (p : Posynomial ι κ) :
    Continuous (fun y : ι → ℝ ↦ p.eval (coordExp y)) :=
  p.contDiff_eval_coordExp.continuous

/-- **Fréchet derivative of a posynomial in exponential coordinates**:
`D(p ∘ coordExp)(y)` is the weighted dot-product functional
`dotProductCLM (∑ k, (p.terms k).eval (coordExp y) • (p.terms k).exp)`. -/
theorem Posynomial.hasFDerivAt_eval_coordExp (p : Posynomial ι κ) (y : ι → ℝ) :
    HasFDerivAt (fun z : ι → ℝ ↦ p.eval (coordExp z))
      (dotProductCLM (∑ k : κ, (p.terms k).eval (coordExp y) • (p.terms k).exp)) y := by
  have heq : (fun z : ι → ℝ ↦ p.eval (coordExp z)) =
      fun z ↦ ∑ k : κ, (p.terms k).eval (coordExp z) := by
    ext z
    exact p.eval_def (coordExp z)
  rw [heq, dotProductCLM_sum]
  exact HasFDerivAt.fun_sum fun k _ ↦ (p.terms k).hasFDerivAt_eval_coordExp y

/-- Explicit `fderiv` CLM identity for `y ↦ p.eval (coordExp y)`. -/
theorem Posynomial.fderiv_eval_coordExp_clm (p : Posynomial ι κ) (y : ι → ℝ) :
    fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z)) y =
      dotProductCLM (∑ k : κ, (p.terms k).eval (coordExp y) • (p.terms k).exp) :=
  (p.hasFDerivAt_eval_coordExp y).fderiv

/-- Explicit directional derivative of a posynomial in exponential coordinates:
`fderiv (p ∘ coordExp) y d = ∑ k, (p.terms k).eval (coordExp y) * ((p.terms k).exp ⬝ᵥ d)`. -/
theorem Posynomial.fderiv_eval_coordExp (p : Posynomial ι κ) (y d : ι → ℝ) :
    fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z)) y d =
      ∑ k : κ, (p.terms k).eval (coordExp y) * ((p.terms k).exp ⬝ᵥ d) := by
  rw [p.fderiv_eval_coordExp_clm, dotProductCLM_sum]
  simp

/-- Dot-product pairing form of `fderiv ℝ (fun z ↦ p.eval (coordExp z)) y d`. -/
theorem Posynomial.fderiv_eval_coordExp_eq_dotProduct (p : Posynomial ι κ) (y d : ι → ℝ) :
    fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z)) y d =
      (∑ k : κ, (p.terms k).eval (coordExp y) • (p.terms k).exp) ⬝ᵥ d := by
  rw [p.fderiv_eval_coordExp_clm, dotProductCLM_apply]

/-- **Coordinate gradient formula** for a posynomial in exponential coordinates:
`∇(p ∘ coordExp)(y) = ∑ k, (p.terms k).eval (coordExp y) • (p.terms k).exp`. -/
theorem Posynomial.gradient_eval_coordExp [DecidableEq ι] (p : Posynomial ι κ) (y : ι → ℝ) :
    (fun i : ι ↦ fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z)) y (Pi.single i 1)) =
      ∑ k : κ, (p.terms k).eval (coordExp y) • (p.terms k).exp := by
  ext i
  rw [p.fderiv_eval_coordExp]
  simp [dotProduct_single]

/-- Euclidean `HasGradientAt` formula for `y ↦ p.eval (coordExp y.ofLp)` on
`EuclideanSpace ℝ ι`. -/
theorem Posynomial.hasGradientAt_eval_coordExp_euclidean (p : Posynomial ι κ)
    (y : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ p.eval (coordExp z.ofLp))
      ((EuclideanSpace.equiv ι ℝ).symm
        (∑ k : κ, (p.terms k).eval (coordExp y.ofLp) • (p.terms k).exp)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let e : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    (EuclideanSpace.equiv ι ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp := (p.hasFDerivAt_eval_coordExp y.ofLp).comp y e.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext d
  simp only [ContinuousLinearMap.comp_apply, e, ContinuousLinearEquiv.coe_coe,
    dotProductCLM_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]
  rfl

/-- Euclidean `gradient` formula for `y ↦ p.eval (coordExp y.ofLp)` on `EuclideanSpace ℝ ι`. -/
theorem Posynomial.gradient_eval_coordExp_euclidean (p : Posynomial ι κ)
    (y : EuclideanSpace ℝ ι) :
    gradient (fun z : EuclideanSpace ℝ ι ↦ p.eval (coordExp z.ofLp)) y =
      (EuclideanSpace.equiv ι ℝ).symm
        (∑ k : κ, (p.terms k).eval (coordExp y.ofLp) • (p.terms k).exp) :=
  (p.hasGradientAt_eval_coordExp_euclidean y).gradient

/-- **Second Fréchet derivative of a posynomial in exponential coordinates**. -/
theorem Posynomial.hasFDerivAt_fderiv_eval_coordExp (p : Posynomial ι κ) (y : ι → ℝ) :
    HasFDerivAt (fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z)))
      (∑ k : κ, ((p.terms k).eval (coordExp y) • dotProductCLM (p.terms k).exp).smulRight
        (dotProductCLM (p.terms k).exp)) y := by
  have heq : fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z)) =
      fun z ↦ ∑ k : κ, (p.terms k).eval (coordExp z) • dotProductCLM (p.terms k).exp := by
    ext z
    rw [p.fderiv_eval_coordExp_clm, dotProductCLM_sum]
  have hsum : HasFDerivAt
      (fun z : ι → ℝ ↦ ∑ k : κ, (p.terms k).eval (coordExp z) • dotProductCLM (p.terms k).exp)
      (∑ k : κ, ((p.terms k).eval (coordExp y) • dotProductCLM (p.terms k).exp).smulRight
        (dotProductCLM (p.terms k).exp)) y := by
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun k _ ↦
      ((p.terms k).hasFDerivAt_eval_coordExp y).smul_const (dotProductCLM (p.terms k).exp)
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by rw [heq])

/-- **Hessian bilinear form of a posynomial in exponential coordinates**:
`D²(p ∘ coordExp)(y)(u, v) = ∑ k, (p.terms k).eval (coordExp y) * (a_k ⬝ᵥ u) * (a_k ⬝ᵥ v)`. -/
theorem Posynomial.fderiv_fderiv_eval_coordExp (p : Posynomial ι κ) (y u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z))) y u v =
      ∑ k : κ, (p.terms k).eval (coordExp y) * ((p.terms k).exp ⬝ᵥ u) *
        ((p.terms k).exp ⬝ᵥ v) := by
  rw [(p.hasFDerivAt_fderiv_eval_coordExp y).fderiv]
  simp

/-- **Hessian quadratic form of a posynomial in exponential coordinates**:
`D²(p ∘ coordExp)(y)(v, v) = ∑ k, (p.terms k).eval (coordExp y) * ((p.terms k).exp ⬝ᵥ v) ^ 2`. -/
theorem Posynomial.fderiv_fderiv_eval_coordExp_self (p : Posynomial ι κ) (y v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z))) y v v =
      ∑ k : κ, (p.terms k).eval (coordExp y) * ((p.terms k).exp ⬝ᵥ v) ^ 2 := by
  rw [p.fderiv_fderiv_eval_coordExp]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive-semidefiniteness of the Hessian quadratic form of `y ↦ p.eval (coordExp y)`. -/
theorem Posynomial.hessian_eval_coordExp_nonneg (p : Posynomial ι κ) (y v : ι → ℝ) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z))) y v v := by
  rw [p.fderiv_fderiv_eval_coordExp_self]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg ((p.terms k).eval_pos (coordExp_mem_positiveOrthant y)).le (sq_nonneg _)

/-- **Positive-definiteness criterion for the posynomial Hessian**: at any `y : ι → ℝ`, the
Hessian quadratic form `v ↦ D²(p ∘ coordExp)(y)(v, v)` is strictly positive on `v ≠ 0` if and
only if the exponent vectors span `ι → ℝ`. -/
theorem Posynomial.hessian_eval_coordExp_pos_iff (p : Posynomial ι κ) (y : ι → ℝ) :
    (∀ v : ι → ℝ, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z))) y v v) ↔
      Submodule.span ℝ (Set.range fun k : κ ↦ (p.terms k).exp) = ⊤ := by
  rw [span_range_eq_top_iff_forall_dotProduct_ne_zero]
  constructor
  · intro hpos v hv
    by_contra! horth
    have h0 := hpos v hv
    rw [p.fderiv_fderiv_eval_coordExp_self] at h0
    simp only [horth, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero] at h0
    exact lt_irrefl 0 h0
  · intro hsep v hv
    obtain ⟨k₀, hk₀⟩ := hsep v hv
    rw [p.fderiv_fderiv_eval_coordExp_self]
    refine Finset.sum_pos'
      (fun k _ ↦ mul_nonneg ((p.terms k).eval_pos (coordExp_mem_positiveOrthant y)).le
        (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos ((p.terms k₀).eval_pos (coordExp_mem_positiveOrthant y))
        (sq_pos_of_ne_zero hk₀)⟩

/-- **Global convexity of posynomials in exponential coordinates**:
for every posynomial `p`, `y ↦ p.eval (coordExp y)` is convex on `Set.univ`. -/
theorem Posynomial.convexOn_univ_eval_coordExp (p : Posynomial ι κ) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ p.eval (coordExp y)) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Posynomial.eval_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa only [smul_eq_mul] using
    (p.terms k).convexOn_univ_eval_coordExp.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab

/-- **Strict convexity criterion for posynomials in exponential coordinates**:
for finite `κ`, `y ↦ p.eval (coordExp y)` is strictly convex on `Set.univ` if and only
if the exponent vectors `{(p.terms k).exp | k : κ}` span `ι → ℝ`. -/
theorem Posynomial.strictConvexOn_univ_eval_coordExp_iff (p : Posynomial ι κ) :
    StrictConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ p.eval (coordExp y)) ↔
      Submodule.span ℝ (Set.range fun k : κ ↦ (p.terms k).exp) = ⊤ := by
  constructor
  · intro hstrict
    rw [span_range_eq_top_iff_forall_dotProduct_ne_zero]
    intro v hv
    by_contra! horth
    have hmid :
        p.eval (coordExp ((1 / 2 : ℝ) • (0 : ι → ℝ) + (1 / 2 : ℝ) • v)) <
          (1 / 2 : ℝ) • p.eval (coordExp (0 : ι → ℝ)) + (1 / 2 : ℝ) • p.eval (coordExp v) :=
      hstrict.2 (Set.mem_univ (0 : ι → ℝ)) (Set.mem_univ v) hv.symm
        (by norm_num) (by norm_num) (by norm_num)
    have hconst (t : ℝ) : p.eval (coordExp (t • v)) = p.eval (coordExp (0 : ι → ℝ)) := by
      simp only [Posynomial.eval_coordExp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, horth k, mul_zero, dotProduct_zero]
    have h1 : (1 / 2 : ℝ) • (0 : ι → ℝ) + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • v := by simp
    have h0 : p.eval (coordExp (0 : ι → ℝ)) = p.eval (coordExp ((0 : ℝ) • v)) := by simp
    have hv1 : p.eval (coordExp v) = p.eval (coordExp ((1 : ℝ) • v)) := by simp
    simp only [smul_eq_mul] at hmid
    rw [h1, hconst (1 / 2 : ℝ), h0, hconst 0, hv1, hconst 1] at hmid
    linarith
  · intro hspan
    exact Convex.strictConvexOn_of_hessian_pos isOpen_univ convex_univ
      ((p.contDiff_eval_coordExp.of_le (by simp)).contDiffOn)
      fun z _ v hv ↦ (p.hessian_eval_coordExp_pos_iff z).mpr hspan v hv

end CalculusAndConvexity

/-! ### 3. Polar Cone, Convex-Hull Interior, and Posynomial Coercivity -/

section PolarConeAndConvexHull

/-- A family's polar cone `{z | ∀ k, z ⬝ᵥ a k ≤ 0}` equals `{0}` if and only if every
nonzero vector pairs strictly positively with at least one `a k`. -/
theorem polarCone_eq_zero_iff_forall_pos {ι κ : Type*} [Fintype ι] (a : κ → (ι → ℝ)) :
    {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ a k ≤ 0} = {0} ↔
      ∀ z : ι → ℝ, z ≠ 0 → ∃ k : κ, 0 < z ⬝ᵥ a k := by
  constructor
  · intro hpol z hz
    by_contra! hle
    have hzmem : z ∈ {w : ι → ℝ | ∀ k : κ, w ⬝ᵥ a k ≤ 0} := hle
    rw [hpol, Set.mem_singleton_iff] at hzmem
    exact hz hzmem
  · intro hpos
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun h0 k ↦ by simp [h0]⟩
    by_contra hne
    obtain ⟨k, hk⟩ := hpos z hne
    exact not_le_of_gt hk (hz k)

private lemma continuous_sup'_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (a : κ → (ι → ℝ)) :
    Continuous (fun z : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ z ⬝ᵥ a k) := by
  classical
  have hcont_fin : ∀ s : Finset κ, (hs : s.Nonempty) →
      Continuous (fun z : ι → ℝ ↦ s.sup' hs fun k ↦ z ⬝ᵥ a k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert k s hk ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simpa using (dotProductCLM (a k)).continuous.congr fun z ↦ by
          simp [dotProductCLM_apply, dotProduct_comm]
      · have heq : (fun z : ι → ℝ ↦ (insert k s).sup' (Finset.insert_nonempty k s)
            fun j ↦ z ⬝ᵥ a j) =
            fun z ↦ max (z ⬝ᵥ a k) (s.sup' hsne fun j ↦ z ⬝ᵥ a j) := by
          ext z
          exact Finset.sup'_insert hsne _
        rw [heq]
        have hkcont : Continuous (fun z : ι → ℝ ↦ z ⬝ᵥ a k) :=
          (dotProductCLM (a k)).continuous.congr fun z ↦ by
            simp [dotProductCLM_apply, dotProduct_comm]
        exact hkcont.max (ih hsne)
  exact hcont_fin Finset.univ Finset.univ_nonempty

/-- Compactness on the unit sphere upgrades the polar-cone condition
`{z | ∀ k, z ⬝ᵥ a k ≤ 0} = {0}` to a uniform positive radial margin
`δ * ‖z‖ ≤ max_k (z ⬝ᵥ a k)`. -/
theorem polarCone_eq_zero_iff_exists_pos_sup'_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] (a : κ → (ι → ℝ)) :
    {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ a k ≤ 0} = {0} ↔
      ∃ δ > 0, ∀ z : ι → ℝ,
        δ * ‖z‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun k : κ ↦ z ⬝ᵥ a k := by
  rw [polarCone_eq_zero_iff_forall_pos]
  constructor
  · intro hpos
    rcases subsingleton_or_nontrivial (ι → ℝ) with hsub | hnt
    · refine ⟨1, one_pos, fun z ↦ ?_⟩
      have hz0 : z = 0 := Subsingleton.elim z 0
      simp [hz0]
    · set Φ : (ι → ℝ) → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ z ⬝ᵥ a k
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn
          (NormedSpace.sphere_nonempty.mpr zero_le_one)
          (continuous_sup'_dotProduct a).continuousOn
      have hz₀_norm : ‖z₀‖ = 1 := by simpa [Metric.mem_sphere] using hz₀_mem
      have hz₀_ne : z₀ ≠ 0 := by
        intro h0
        simp [h0] at hz₀_norm
      obtain ⟨k₀, hk₀⟩ := hpos z₀ hz₀_ne
      have hδ_pos : 0 < Φ z₀ :=
        hk₀.trans_le (Finset.le_sup' (fun k ↦ z₀ ⬝ᵥ a k) (Finset.mem_univ k₀))
      refine ⟨Φ z₀, hδ_pos, fun z ↦ ?_⟩
      by_cases hz : z = 0
      · simp [hz, Φ]
      · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hunit : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ι → ℝ) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hnz.ne']
        have hle : Φ z₀ ≤ Φ (‖z‖⁻¹ • z) := hz₀_min hunit
        have hscale : Φ (‖z‖⁻¹ • z) = ‖z‖⁻¹ * Φ z := by
          simp only [Φ]
          have hinv_nn : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr hnz.le
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ fun k hk ↦ ?_
            rw [smul_dotProduct, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j ↦ z ⬝ᵥ a j) hk) hinv_nn
          · obtain ⟨km, _, hkm⟩ :=
              Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k ↦ z ⬝ᵥ a k
            rw [hkm]
            have hmem := Finset.le_sup' (fun k ↦ (‖z‖⁻¹ • z) ⬝ᵥ a k) (Finset.mem_univ km)
            rwa [smul_dotProduct, smul_eq_mul] at hmem
        rw [hscale] at hle
        change Φ z₀ * ‖z‖ ≤ Φ z
        exact (mul_le_mul_of_nonneg_right hle hnz.le).trans_eq (by field_simp [hnz.ne'])
  · rintro ⟨δ, hδ, hsup⟩ z hz
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlt : 0 < Finset.univ.sup' Finset.univ_nonempty fun k : κ ↦ z ⬝ᵥ a k :=
      (mul_pos hδ hnz).trans_le (hsup z)
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k : κ ↦ z ⬝ᵥ a k
    exact ⟨k, hk ▸ hlt⟩

/-- **Polar-cone / convex-hull interior equivalence**:
`0 ∈ interior (convexHull ℝ (Set.range a))` if and only if the polar cone
`{z : ι → ℝ | ∀ k : κ, z ⬝ᵥ a k ≤ 0}` reduces to `{0}`. -/
theorem zero_mem_interior_convexHull_iff_polarCone_eq_zero {ι κ : Type*} [Fintype ι] [Finite κ]
    [Nonempty κ] (a : κ → (ι → ℝ)) :
    (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range a)) ↔
      {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ a k ≤ 0} = {0} := by
  let _ : Fintype κ := Fintype.ofFinite κ
  constructor
  · intro h0
    rw [polarCone_eq_zero_iff_forall_pos]
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let w : ι → ℝ := (r / (2 * ‖z‖)) • z
    have hw_norm : ‖w‖ = r / 2 := by
      simp only [w, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / (2 * ‖z‖))]
      field_simp [hnz.ne']
    have hw_mem : w ∈ convexHull ℝ (Set.range a) :=
      hball (by rw [Metric.mem_ball, dist_zero_right, hw_norm]; linarith)
    have hzw_pos : 0 < z ⬝ᵥ w := by
      simp only [w, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by positivity) (dotProduct_self_pos_of_ne_zero hz)
    by_contra! hle
    let H : Set (ι → ℝ) := {u : ι → ℝ | z ⬝ᵥ u ≤ 0}
    have hH_conv : Convex ℝ H := fun u₁ hu₁ u₂ hu₂ α β hα hβ _ ↦ by
      simp only [H, Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hu₁ hu₂ ⊢
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hu₁)
        (mul_nonpos_of_nonneg_of_nonpos hβ hu₂)
    have hsub : Set.range a ⊆ H := by
      rintro _ ⟨k, rfl⟩
      exact hle k
    have hle_w : z ⬝ᵥ w ≤ 0 := convexHull_min hsub hH_conv hw_mem
    exact not_le_of_gt hzw_pos hle_w
  · intro hpol
    obtain ⟨δ, hδ, hsup⟩ := (polarCone_eq_zero_iff_exists_pos_sup'_dotProduct a).mp hpol
    let K : Set (ι → ℝ) := convexHull ℝ (Set.range a)
    have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range a)
    have hK_closed : IsClosed K := (Set.finite_range a).isClosed_convexHull ℝ
    let r : ℝ := δ / ((Fintype.card ι : ℝ) + 1)
    have hr : 0 < r := div_pos hδ (by positivity)
    refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun x hx ↦ ?_⟩)
    by_contra hxK
    obtain ⟨f, s, hKs, hfx⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hxK
    classical
    let z : ι → ℝ := fun i ↦ f (Pi.single i 1)
    have hf_eq : ∀ u : ι → ℝ, f u = z ⬝ᵥ u := fun u ↦ by
      have hu : u = ∑ i : ι, u i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      simp [z, map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]
    have hzne : z ≠ 0 := by
      intro hz0
      obtain ⟨k₀⟩ := ‹Nonempty κ›
      have hk₀ : a k₀ ∈ K := subset_convexHull ℝ (Set.range a) ⟨k₀, rfl⟩
      have h1 := hKs (a k₀) hk₀
      rw [hf_eq, hz0, zero_dotProduct] at h1
      rw [hf_eq, hz0, zero_dotProduct] at hfx
      linarith
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hsup_lt : Finset.univ.sup' Finset.univ_nonempty (fun k : κ ↦ z ⬝ᵥ a k) < s := by
      rw [Finset.sup'_lt_iff]
      intro k _
      have hk : a k ∈ K := subset_convexHull ℝ (Set.range a) ⟨k, rfl⟩
      simpa [hf_eq] using hKs (a k) hk
    have hzx_le : z ⬝ᵥ x ≤ (Fintype.card ι : ℝ) * ‖z‖ * ‖x‖ := by
      calc
        z ⬝ᵥ x = ∑ i : ι, z i * x i := rfl
        _ ≤ ∑ i : ι, |z i| * |x i| :=
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul (z i) (x i))
        _ ≤ ∑ _ : ι, ‖z‖ * ‖x‖ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i)
                (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
                (abs_nonneg _) (norm_nonneg z)
        _ = (Fintype.card ι : ℝ) * ‖z‖ * ‖x‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hx_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hcard_lt : (Fintype.card ι : ℝ) * ‖z‖ * ‖x‖ < δ * ‖z‖ := by
      have h1 : (Fintype.card ι : ℝ) * ‖z‖ * ‖x‖ ≤ (Fintype.card ι : ℝ) * ‖z‖ * r :=
        mul_le_mul_of_nonneg_left hx_lt.le (by positivity)
      have h2 : (Fintype.card ι : ℝ) * r < δ := by
        simp only [r]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      calc
        (Fintype.card ι : ℝ) * ‖z‖ * ‖x‖ ≤ (Fintype.card ι : ℝ) * ‖z‖ * r := h1
        _ = ((Fintype.card ι : ℝ) * r) * ‖z‖ := by ring
        _ < δ * ‖z‖ := mul_lt_mul_of_pos_right h2 hnz
    have hlow : δ * ‖z‖ ≤ Finset.univ.sup' Finset.univ_nonempty fun k : κ ↦ z ⬝ᵥ a k := hsup z
    rw [hf_eq] at hfx
    linarith

/-- If the polar cone `{z | ∀ k, z ⬝ᵥ a k ≤ 0}` is `{0}`, then `a` spans `ι → ℝ`. -/
theorem span_range_eq_top_of_polarCone_eq_zero {ι κ : Type*} [Fintype ι] (a : κ → (ι → ℝ))
    (hpol : {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ a k ≤ 0} = {0}) :
    Submodule.span ℝ (Set.range a) = ⊤ := by
  rw [span_range_eq_top_iff_forall_dotProduct_ne_zero]
  intro v hv
  obtain ⟨k, hk⟩ := (polarCone_eq_zero_iff_forall_pos a).mp hpol v hv
  exact ⟨k, by rw [dotProduct_comm]; exact hk.ne'⟩

/-- If `0 ∈ interior (convexHull ℝ (Set.range a))`, then `a` spans `ι → ℝ`. -/
theorem span_range_eq_top_of_zero_mem_interior_convexHull {ι κ : Type*} [Finite ι] [Finite κ]
    [Nonempty κ] (a : κ → (ι → ℝ))
    (h0 : (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range a))) :
    Submodule.span ℝ (Set.range a) = ⊤ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact span_range_eq_top_of_polarCone_eq_zero a
    ((zero_mem_interior_convexHull_iff_polarCone_eq_zero a).mp h0)

/-- **Stiemke/Barycentric characterization of `0 ∈ interior (convexHull ℝ (Set.range a))`**:
for nonempty finite `κ`, `0` lies in the interior of `convexHull ℝ (Set.range a)` if and only if
`a` spans `ι → ℝ` and `0` is a strictly positive convex combination `∑ k, θ k • a k = 0`. -/
theorem zero_mem_interior_convexHull_iff_span_eq_top_and_exists_pos_convex_comb
    {ι κ : Type*} [Finite ι] [Fintype κ] [Nonempty κ] (a : κ → (ι → ℝ)) :
    (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range a)) ↔
      Submodule.span ℝ (Set.range a) = ⊤ ∧
        ∃ θ : κ → ℝ, (∀ k : κ, 0 < θ k) ∧ ∑ k : κ, θ k = 1 ∧ ∑ k : κ, θ k • a k = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [zero_mem_interior_convexHull_iff_polarCone_eq_zero]
  constructor
  · intro hpol
    refine ⟨span_range_eq_top_of_polarCone_eq_zero a hpol, ?_⟩
    let T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
      { toFun := fun z k ↦ z ⬝ᵥ a k
        map_add' := fun z₁ z₂ ↦ by ext k; exact add_dotProduct z₁ z₂ (a k)
        map_smul' := fun c z ↦ by ext k; simp [smul_dotProduct] }
    let S : Submodule ℝ (κ → ℝ) := LinearMap.range T
    have hS : ∀ y ∈ S, 0 ≤ y → y = 0 := by
      rintro y ⟨z, rfl⟩ hy
      have hneg : (-z) ∈ {w : ι → ℝ | ∀ k : κ, w ⬝ᵥ a k ≤ 0} := fun k ↦ by
        simp only [neg_dotProduct]
        exact neg_nonpos.mpr (hy k)
      rw [hpol, Set.mem_singleton_iff, neg_eq_zero] at hneg
      dsimp [T]
      ext k
      simp [hneg]
    obtain ⟨c, hc_pos, hc_orth⟩ := (Submodule.exists_pos_dotProduct_eq_zero_iff S).mpr hS
    let sumC : ℝ := ∑ k : κ, c k
    have hsumC_pos : 0 < sumC := Finset.sum_pos (fun k _ ↦ hc_pos k) Finset.univ_nonempty
    let vsum : ι → ℝ := ∑ k : κ, c k • a k
    have hvsum_mem : (fun k : κ ↦ vsum ⬝ᵥ a k) ∈ S := ⟨vsum, rfl⟩
    have hvsum_dot : vsum ⬝ᵥ vsum = 0 := by
      calc
        vsum ⬝ᵥ vsum = (∑ k : κ, c k • a k) ⬝ᵥ vsum := rfl
        _ = ∑ k : κ, c k * (a k ⬝ᵥ vsum) := by
            simp [sum_dotProduct, smul_dotProduct, smul_eq_mul]
        _ = ∑ k : κ, c k * (vsum ⬝ᵥ a k) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [dotProduct_comm]
        _ = c ⬝ᵥ fun k : κ ↦ vsum ⬝ᵥ a k := rfl
        _ = 0 := hc_orth _ hvsum_mem
    have hvsum0 : vsum = 0 := (dotProduct_self_eq_zero_iff vsum).mp hvsum_dot
    refine ⟨fun k ↦ c k / sumC, fun k ↦ div_pos (hc_pos k) hsumC_pos, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hsumC_pos.ne']
    · have heq : ∑ k : κ, (c k / sumC) • a k = sumC⁻¹ • vsum := by
        simp only [vsum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
      rw [heq, hvsum0, smul_zero]
  · rintro ⟨hspan, θ, hθ_pos, _, hθ_sum⟩
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun h0 k ↦ by simp [h0]⟩
    have hdot0 : ∑ k : κ, θ k * (z ⬝ᵥ a k) = 0 := by
      calc
        ∑ k : κ, θ k * (z ⬝ᵥ a k) = z ⬝ᵥ (∑ k : κ, θ k • a k) := by
          simp [dotProduct_sum, dotProduct_smul, smul_eq_mul]
        _ = 0 := by rw [hθ_sum, dotProduct_zero]
    have hneg_zero : ∑ k : κ, -(θ k * (z ⬝ᵥ a k)) = 0 := by
      rw [Finset.sum_neg_distrib, hdot0, neg_zero]
    have hterm_zero : ∀ k ∈ (Finset.univ : Finset κ), -(θ k * (z ⬝ᵥ a k)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hθ_pos k).le (hz k))).mp hneg_zero
    have horth : ∀ k : κ, a k ⬝ᵥ z = 0 := fun k ↦ by
      have hk := hterm_zero k (Finset.mem_univ k)
      rw [neg_eq_zero, mul_eq_zero] at hk
      rw [dotProduct_comm]
      exact hk.resolve_left (hθ_pos k).ne'
    by_contra hz0
    obtain ⟨k, hk⟩ := (span_range_eq_top_iff_forall_dotProduct_ne_zero a).mp hspan z hz0
    exact hk (horth k)

end PolarConeAndConvexHull

section PosynomialCoercivity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Equivalence between cocompact coercivity
`Tendsto (fun y ↦ p.eval (coordExp y)) (cocompact (ι → ℝ)) atTop`
and norm coercivity `∀ M, ∃ R, ∀ y, R ≤ ‖y‖ → M ≤ p.eval (coordExp y)`. -/
theorem Posynomial.tendsto_cocompact_atTop_iff_forall_norm_le (p : Posynomial ι κ) :
    Filter.Tendsto (fun y : ι → ℝ ↦ p.eval (coordExp y))
        (Filter.cocompact (ι → ℝ)) Filter.atTop ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ y : ι → ℝ, R ≤ ‖y‖ → M ≤ p.eval (coordExp y) := by
  constructor
  · intro htend M
    rw [Filter.tendsto_atTop] at htend
    obtain ⟨R, hR⟩ :=
      Metric.closedBall_compl_subset_of_mem_cocompact (htend M) (0 : ι → ℝ)
    refine ⟨max R 0 + 1, fun y hy ↦ ?_⟩
    have hy_not : y ∉ Metric.closedBall (0 : ι → ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      linarith [le_max_left R 0]
    exact hR hy_not
  · intro hnorm
    rw [Filter.tendsto_atTop]
    intro M
    obtain ⟨R, hR⟩ := hnorm M
    exact Metric.mem_cocompact_of_closedBall_compl_subset (0 : ι → ℝ)
      ⟨R, fun y hy ↦ by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
        exact hR y hy.le⟩

variable [Nonempty κ]

/-- **Radial exponential growth lower bound**: when
`0 ∈ interior (convexHull ℝ (Set.range exp))`, there exist `c > 0` and `δ > 0` such that
`c * Real.exp (δ * ‖y‖) ≤ p.eval (coordExp y)` for all `y : ι → ℝ`. -/
theorem Posynomial.exists_exp_lower_bound_of_zero_mem_interior_convexHull
    (p : Posynomial ι κ)
    (h0 : (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp))) :
    ∃ c > 0, ∃ δ > 0, ∀ y : ι → ℝ, c * Real.exp (δ * ‖y‖) ≤ p.eval (coordExp y) := by
  have hpol := (zero_mem_interior_convexHull_iff_polarCone_eq_zero _).mp h0
  obtain ⟨δ, hδ, hsup⟩ := (polarCone_eq_zero_iff_exists_pos_sup'_dotProduct _).mp hpol
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k : κ ↦ (p.terms k).coeff
  have hc_min : 0 < c_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ (p.terms k).coeff_pos
  refine ⟨c_min, hc_min, δ, hδ, fun y ↦ ?_⟩
  obtain ⟨k₀, _, hk₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k : κ ↦ y ⬝ᵥ (p.terms k).exp
  have hdot : δ * ‖y‖ ≤ (p.terms k₀).exp ⬝ᵥ y := by
    have h1 := hsup y
    rw [hk₀, dotProduct_comm] at h1
    exact h1
  have hc₀ : c_min ≤ (p.terms k₀).coeff := Finset.inf'_le _ (Finset.mem_univ k₀)
  have hterm : c_min * Real.exp (δ * ‖y‖) ≤ (p.terms k₀).eval (coordExp y) := by
    rw [Monomial.eval_coordExp, Real.exp_add, Real.exp_log (p.terms k₀).coeff_pos,
      mul_comm _ (p.terms k₀).coeff]
    exact mul_le_mul hc₀ (Real.exp_le_exp.mpr hdot) (Real.exp_nonneg _) (p.terms k₀).coeff_pos.le
  have hsum : (p.terms k₀).eval (coordExp y) ≤ p.eval (coordExp y) := by
    rw [Posynomial.eval_def]
    exact Finset.single_le_sum
      (fun k _ ↦ ((p.terms k).eval_pos (coordExp_mem_positiveOrthant y)).le) (Finset.mem_univ k₀)
  exact hterm.trans hsum

/-- **Polar cone vs cocompact coercivity equivalence**:
`{z | ∀ k, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0}` if and only if `p.eval (coordExp y) → ∞` along
`Filter.cocompact (ι → ℝ)`. -/
theorem Posynomial.polarCone_eq_zero_iff_tendsto_cocompact (p : Posynomial ι κ) :
    {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0} ↔
      Filter.Tendsto (fun y : ι → ℝ ↦ p.eval (coordExp y))
        (Filter.cocompact (ι → ℝ)) Filter.atTop := by
  constructor
  · intro hpol
    have h0 := (zero_mem_interior_convexHull_iff_polarCone_eq_zero _).mpr hpol
    obtain ⟨c, hc, δ, hδ, hbound⟩ :=
      p.exists_exp_lower_bound_of_zero_mem_interior_convexHull h0
    rw [p.tendsto_cocompact_atTop_iff_forall_norm_le]
    intro M
    refine ⟨max 0 (Real.log (max M 1 / c) / δ), fun y hy ↦ ?_⟩
    have hlog : Real.log (max M 1 / c) / δ ≤ ‖y‖ := (le_max_right 0 _).trans hy
    have hexp : max M 1 / c ≤ Real.exp (δ * ‖y‖) := by
      rw [← Real.exp_log (div_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hc)]
      exact Real.exp_le_exp.mpr ((div_le_iff₀' hδ).mp hlog)
    have hM : M ≤ c * Real.exp (δ * ‖y‖) := by
      have h1 : max M 1 ≤ c * Real.exp (δ * ‖y‖) := by
        have := mul_le_mul_of_nonneg_left hexp hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      exact (le_max_left M 1).trans h1
    exact hM.trans (hbound y)
  · intro htend
    have hnorm := p.tendsto_cocompact_atTop_iff_forall_norm_le.mp htend
    rw [polarCone_eq_zero_iff_forall_pos]
    intro z hz
    by_contra! hle
    obtain ⟨R, hR⟩ := hnorm (p.eval (coordExp (0 : ι → ℝ)) + 1)
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let t : ℝ := max 0 (R / ‖z‖) + 1
    have ht_pos : 0 < t := by positivity
    have hnorm_tz : R ≤ ‖t • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have htz : R / ‖z‖ ≤ t := (le_max_right 0 _).trans (by linarith)
      exact (div_le_iff₀ hnz).mp htz
    have hle_tz : p.eval (coordExp (t • z)) ≤ p.eval (coordExp (0 : ι → ℝ)) := by
      simp only [Posynomial.eval_coordExp]
      refine Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_zero, zero_add]
      have hk : t * ((p.terms k).exp ⬝ᵥ z) ≤ 0 := by
        rw [dotProduct_comm]
        exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hle k)
      linarith
    have hge_tz := hR (t • z) hnorm_tz
    linarith

/-- **Convex-hull interior vs cocompact coercivity equivalence**:
`0 ∈ interior (convexHull ℝ (Set.range fun k ↦ (p.terms k).exp))` if and only if
`Filter.Tendsto (fun y ↦ p.eval (coordExp y)) (Filter.cocompact (ι → ℝ)) Filter.atTop`. -/
theorem Posynomial.zero_mem_interior_convexHull_iff_tendsto_cocompact (p : Posynomial ι κ) :
    (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp)) ↔
      Filter.Tendsto (fun y : ι → ℝ ↦ p.eval (coordExp y))
        (Filter.cocompact (ι → ℝ)) Filter.atTop :=
  (zero_mem_interior_convexHull_iff_polarCone_eq_zero _).trans
    p.polarCone_eq_zero_iff_tendsto_cocompact

/-- **Convex-hull interior vs norm coercivity equivalence**. -/
theorem Posynomial.zero_mem_interior_convexHull_iff_norm_coercive (p : Posynomial ι κ) :
    (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp)) ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ y : ι → ℝ, R ≤ ‖y‖ → M ≤ p.eval (coordExp y) :=
  p.zero_mem_interior_convexHull_iff_tendsto_cocompact.trans
    p.tendsto_cocompact_atTop_iff_forall_norm_le

/-- Coercivity of `y ↦ Real.log (p.eval (coordExp y))` along `cocompact (ι → ℝ)` is equivalent to
coercivity of `y ↦ p.eval (coordExp y)`. -/
theorem Posynomial.tendsto_log_eval_coordExp_cocompact_iff (p : Posynomial ι κ) :
    Filter.Tendsto (fun y : ι → ℝ ↦ Real.log (p.eval (coordExp y)))
        (Filter.cocompact (ι → ℝ)) Filter.atTop ↔
      Filter.Tendsto (fun y : ι → ℝ ↦ p.eval (coordExp y))
        (Filter.cocompact (ι → ℝ)) Filter.atTop := by
  constructor
  · intro hlog
    have hexp := Real.tendsto_exp_atTop.comp hlog
    refine hexp.congr fun y ↦ ?_
    exact Real.exp_log (p.eval_pos (coordExp_mem_positiveOrthant y))
  · intro heval
    exact Real.tendsto_log_atTop.comp heval

/-- Every posynomial whose exponent hull contains `0` in its interior is strictly convex on
`Set.univ` in exponential coordinates. -/
theorem Posynomial.strictConvexOn_univ_eval_coordExp_of_zero_mem_interior_convexHull
    (p : Posynomial ι κ)
    (h0 : (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp))) :
    StrictConvexOn ℝ Set.univ (fun y : ι → ℝ ↦ p.eval (coordExp y)) :=
  (p.strictConvexOn_univ_eval_coordExp_iff).mpr
    (span_range_eq_top_of_zero_mem_interior_convexHull _ h0)

/-- Compactness of all sublevel sets `{y | p.eval (coordExp y) ≤ C}` when
`0 ∈ interior (convexHull ℝ (Set.range fun k ↦ (p.terms k).exp))`. -/
theorem Posynomial.isCompact_sublevel_eval_coordExp_of_zero_mem_interior_convexHull
    (p : Posynomial ι κ)
    (h0 : (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp)))
    (C : ℝ) :
    IsCompact {y : ι → ℝ | p.eval (coordExp y) ≤ C} := by
  have hnorm := p.zero_mem_interior_convexHull_iff_norm_coercive.mp h0
  obtain ⟨R, hR⟩ := hnorm (C + 1)
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le p.continuous_eval_coordExp continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)]
  refine ⟨max R 0, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlt
  have hle : R ≤ ‖y‖ := (le_max_left R 0).trans hlt.le
  have hge : C + 1 ≤ p.eval (coordExp y) := hR y hle
  have hy' : p.eval (coordExp y) ≤ C := hy
  linarith

/-- Compactness of all log-space sublevel sets `{y | Real.log (p.eval (coordExp y)) ≤ C}` when
`0 ∈ interior (convexHull ℝ (Set.range fun k ↦ (p.terms k).exp))`. -/
theorem Posynomial.isCompact_sublevel_log_eval_coordExp_of_zero_mem_interior_convexHull
    (p : Posynomial ι κ)
    (h0 : (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp)))
    (C : ℝ) :
    IsCompact {y : ι → ℝ | Real.log (p.eval (coordExp y)) ≤ C} := by
  have heq : {y : ι → ℝ | Real.log (p.eval (coordExp y)) ≤ C} =
      {y : ι → ℝ | p.eval (coordExp y) ≤ Real.exp C} := by
    ext y
    exact p.log_eval_coordExp_le_iff y C
  rw [heq]
  exact p.isCompact_sublevel_eval_coordExp_of_zero_mem_interior_convexHull h0 (Real.exp C)

/-- **Existence and uniqueness of unconstrained global minimizer in log-space**:
if `0 ∈ interior (convexHull ℝ (Set.range fun k ↦ (p.terms k).exp))`, then
`y ↦ p.eval (coordExp y)` attains a unique global minimum on `Set.univ`. -/
theorem Posynomial.existsUnique_isMinOn_univ_eval_coordExp_of_zero_mem_interior_convexHull
    (p : Posynomial ι κ)
    (h0 : (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp))) :
    ∃! yStar : ι → ℝ, IsMinOn (fun y : ι → ℝ ↦ p.eval (coordExp y)) Set.univ yStar := by
  have hnorm := p.zero_mem_interior_convexHull_iff_norm_coercive.mp h0
  obtain ⟨R, hR⟩ := hnorm (p.eval (coordExp (0 : ι → ℝ)) + 1)
  let R₀ : ℝ := max R 0
  have hne : (Metric.closedBall (0 : ι → ℝ) R₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  obtain ⟨yStar, _, hyStar_min⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) R₀).exists_isMinOn hne
      p.continuous_eval_coordExp.continuousOn
  have hyStar_univ : IsMinOn (fun y : ι → ℝ ↦ p.eval (coordExp y)) Set.univ yStar := by
    intro y _
    by_cases hy : y ∈ Metric.closedBall (0 : ι → ℝ) R₀
    · exact hyStar_min hy
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have h1 : p.eval (coordExp yStar) ≤ p.eval (coordExp (0 : ι → ℝ)) :=
        hyStar_min (Metric.mem_closedBall_self (le_max_right R 0))
      have h2 : p.eval (coordExp (0 : ι → ℝ)) + 1 ≤ p.eval (coordExp y) :=
        hR y ((le_max_left R 0).trans hy.le)
      change p.eval (coordExp yStar) ≤ p.eval (coordExp y)
      linarith
  refine ⟨yStar, hyStar_univ, fun y' hy' ↦ ?_⟩
  by_contra hne'
  have hstrict := p.strictConvexOn_univ_eval_coordExp_of_zero_mem_interior_convexHull h0
  have hmid :
      p.eval (coordExp ((1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • yStar)) <
        (1 / 2 : ℝ) • p.eval (coordExp y') + (1 / 2 : ℝ) • p.eval (coordExp yStar) :=
    hstrict.2 (Set.mem_univ y') (Set.mem_univ yStar) hne' (by norm_num) (by norm_num) (by norm_num)
  have hmin0 : p.eval (coordExp yStar) ≤ p.eval (coordExp y') := hyStar_univ (Set.mem_univ y')
  have hmin1 : p.eval (coordExp y') ≤ p.eval (coordExp yStar) := hy' (Set.mem_univ yStar)
  have hmin2 :
      p.eval (coordExp yStar) ≤ p.eval (coordExp ((1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • yStar)) :=
    hyStar_univ (Set.mem_univ _)
  simp only [smul_eq_mul] at hmid
  linarith

/-- **Existence and uniqueness of unconstrained primal minimizer on `positiveOrthant ι`**. -/
theorem Posynomial.existsUnique_isMinOn_positiveOrthant_of_zero_mem_interior_convexHull
    (p : Posynomial ι κ)
    (h0 : (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp))) :
    ∃! xStar : ι → ℝ, xStar ∈ positiveOrthant ι ∧ IsMinOn p.eval (positiveOrthant ι) xStar := by
  obtain ⟨yStar, hyStar_min, hyStar_uniq⟩ :=
    p.existsUnique_isMinOn_univ_eval_coordExp_of_zero_mem_interior_convexHull h0
  refine ⟨coordExp yStar, ⟨coordExp_mem_positiveOrthant yStar, fun x hx ↦ ?_⟩, ?_⟩
  · change p.eval (coordExp yStar) ≤ p.eval x
    have h := hyStar_min (Set.mem_univ (coordLog x))
    change p.eval (coordExp yStar) ≤ p.eval (coordExp (coordLog x)) at h
    rwa [coordExp_coordLog hx] at h
  · rintro x ⟨hx_pos, hx_min⟩
    have hlog_min : IsMinOn (fun y : ι → ℝ ↦ p.eval (coordExp y)) Set.univ (coordLog x) := by
      intro y _
      change p.eval (coordExp (coordLog x)) ≤ p.eval (coordExp y)
      rw [coordExp_coordLog hx_pos]
      exact hx_min (coordExp_mem_positiveOrthant y)
    have heq : coordLog x = yStar := hyStar_uniq (coordLog x) hlog_min
    rw [← coordExp_coordLog hx_pos, heq]

/-- **Critical-point characterization of coercivity**:
`0 ∈ interior (convexHull ℝ (Set.range fun k ↦ (p.terms k).exp))` if and only if the exponents
span `ι → ℝ` and `y ↦ p.eval (coordExp y)` admits a stationary point. -/
theorem Posynomial.zero_mem_interior_convexHull_iff_span_eq_top_and_exists_fderiv_eq_zero
    (p : Posynomial ι κ) :
    (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp)) ↔
      Submodule.span ℝ (Set.range fun k : κ ↦ (p.terms k).exp) = ⊤ ∧
        ∃ y₀ : ι → ℝ, fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z)) y₀ = 0 := by
  constructor
  · intro h0
    refine ⟨span_range_eq_top_of_zero_mem_interior_convexHull _ h0, ?_⟩
    obtain ⟨yStar, hyStar_min, _⟩ :=
      p.existsUnique_isMinOn_univ_eval_coordExp_of_zero_mem_interior_convexHull h0
    refine ⟨yStar, (hyStar_min.isLocalMin Filter.univ_mem).fderiv_eq_zero⟩
  · rintro ⟨hspan, y₀, hy₀⟩
    have hf' : HasFDerivAt (fun z : ι → ℝ ↦ p.eval (coordExp z)) (0 : (ι → ℝ) →L[ℝ] ℝ) y₀ := by
      rw [← hy₀]
      exact (p.hasFDerivAt_eval_coordExp y₀).fderiv ▸ p.hasFDerivAt_eval_coordExp y₀
    have htend :
        Filter.Tendsto (fun z : ι → ℝ ↦ p.eval (coordExp z))
          (Filter.cocompact (ι → ℝ)) Filter.atTop :=
      Convex.tendsto_cocompact_atTop_of_hasFDerivAt_zero_of_hessian_pos
        p.convexOn_univ_eval_coordExp hf' one_pos
        ((p.contDiff_eval_coordExp.of_le (by simp)).contDiffOn)
        fun z _ v hv ↦ (p.hessian_eval_coordExp_pos_iff z).mpr hspan v hv
    exact p.zero_mem_interior_convexHull_iff_tendsto_cocompact.mpr htend

/-- **Master `TFAE` equivalence for posynomial coercivity in exponential coordinates**. -/
theorem Posynomial.coercive_tfae (p : Posynomial ι κ) :
    List.TFAE
      [ {z : ι → ℝ | ∀ k : κ, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0},
        (0 : ι → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : κ ↦ (p.terms k).exp)),
        Filter.Tendsto (fun y : ι → ℝ ↦ p.eval (coordExp y))
          (Filter.cocompact (ι → ℝ)) Filter.atTop,
        ∀ M : ℝ, ∃ R : ℝ, ∀ y : ι → ℝ, R ≤ ‖y‖ → M ≤ p.eval (coordExp y),
        Filter.Tendsto (fun y : ι → ℝ ↦ Real.log (p.eval (coordExp y)))
          (Filter.cocompact (ι → ℝ)) Filter.atTop,
        Submodule.span ℝ (Set.range fun k : κ ↦ (p.terms k).exp) = ⊤ ∧
          ∃ θ : κ → ℝ, (∀ k : κ, 0 < θ k) ∧ ∑ k : κ, θ k = 1 ∧
            ∑ k : κ, θ k • (p.terms k).exp = 0,
        Submodule.span ℝ (Set.range fun k : κ ↦ (p.terms k).exp) = ⊤ ∧
          ∃ y₀ : ι → ℝ, fderiv ℝ (fun z : ι → ℝ ↦ p.eval (coordExp z)) y₀ = 0 ] := by
  tfae_have 1 ↔ 2 := (zero_mem_interior_convexHull_iff_polarCone_eq_zero _).symm
  tfae_have 1 ↔ 3 := p.polarCone_eq_zero_iff_tendsto_cocompact
  tfae_have 3 ↔ 4 := p.tendsto_cocompact_atTop_iff_forall_norm_le
  tfae_have 5 ↔ 3 := p.tendsto_log_eval_coordExp_cocompact_iff
  tfae_have 2 ↔ 6 :=
    zero_mem_interior_convexHull_iff_span_eq_top_and_exists_pos_convex_comb _
  tfae_have 2 ↔ 7 :=
    p.zero_mem_interior_convexHull_iff_span_eq_top_and_exists_fderiv_eq_zero
  tfae_finish

end PosynomialCoercivity

/-! ### 4. Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete coercive two-variable posynomial
$p_0(x_0, x_1) = x_0^{-3} + 3 x_0^{-1} x_1^{-2} + x_0 x_1$ with exponent vectors
$(-3, 0)$, $(-1, -2)$, and $(1, 1)$. -/
noncomputable def coercivePosynomialFin2 : Posynomial (Fin 2) (Fin 3) :=
  ⟨![⟨1, zero_lt_one, ![-3, 0]⟩, ⟨3, by norm_num, ![-1, -2]⟩, ⟨1, zero_lt_one, ![1, 1]⟩]⟩

private lemma coercivePosynomialFin2_term0 :
    coercivePosynomialFin2.terms 0 = ⟨1, zero_lt_one, ![-3, 0]⟩ := rfl

private lemma coercivePosynomialFin2_term1 :
    coercivePosynomialFin2.terms 1 = ⟨3, by norm_num, ![-1, -2]⟩ := rfl

private lemma coercivePosynomialFin2_term2 :
    coercivePosynomialFin2.terms 2 = ⟨1, zero_lt_one, ![1, 1]⟩ := rfl

/-- **Positive `Fin 2` witness**: `coercivePosynomialFin2` satisfies the polar-cone condition,
contains `0` in the interior of the convex hull of its exponents, has full exponent span, is
strictly convex and cocompactly coercive in exponential coordinates, attains its unique global
minimum at `yStar = ![Real.log 6 / 5, Real.log 6 / 5]`, and attains a unique primal minimum on
`positiveOrthant (Fin 2)`. -/
theorem exists_coercive_strictConvex_posynomial_fin2 :
    let p := coercivePosynomialFin2
    let yStar : Fin 2 → ℝ := ![Real.log 6 / 5, Real.log 6 / 5]
    {z : Fin 2 → ℝ | ∀ k : Fin 3, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0} ∧
      (0 : Fin 2 → ℝ) ∈ interior (convexHull ℝ (Set.range fun k : Fin 3 ↦ (p.terms k).exp)) ∧
      Submodule.span ℝ (Set.range fun k : Fin 3 ↦ (p.terms k).exp) = ⊤ ∧
      StrictConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) ∧
      Filter.Tendsto (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y))
        (Filter.cocompact (Fin 2 → ℝ)) Filter.atTop ∧
      fderiv ℝ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) yStar = 0 ∧
      IsMinOn (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) Set.univ yStar ∧
      (∃! y₀ : Fin 2 → ℝ, IsMinOn (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) Set.univ y₀) ∧
      (∃! x₀ : Fin 2 → ℝ, x₀ ∈ positiveOrthant (Fin 2) ∧
        IsMinOn p.eval (positiveOrthant (Fin 2)) x₀) := by
  let p := coercivePosynomialFin2
  let yStar : Fin 2 → ℝ := ![Real.log 6 / 5, Real.log 6 / 5]
  have hpol : {z : Fin 2 → ℝ | ∀ k : Fin 3, z ⬝ᵥ (p.terms k).exp ≤ 0} = {0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun h0 k ↦ by simp [h0]⟩
    have h0 : z ⬝ᵥ (coercivePosynomialFin2.terms 0).exp ≤ 0 := hz 0
    have h1 : z ⬝ᵥ (coercivePosynomialFin2.terms 1).exp ≤ 0 := hz 1
    have h2 : z ⬝ᵥ (coercivePosynomialFin2.terms 2).exp ≤ 0 := hz 2
    rw [coercivePosynomialFin2_term0] at h0
    rw [coercivePosynomialFin2_term1] at h1
    rw [coercivePosynomialFin2_term2] at h2
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    have hz0 : z 0 = 0 := by linarith
    have hz1 : z 1 = 0 := by linarith
    ext i
    fin_cases i <;> [exact hz0; exact hz1]
  have h0 : (0 : Fin 2 → ℝ) ∈
      interior (convexHull ℝ (Set.range fun k : Fin 3 ↦ (p.terms k).exp)) :=
    (zero_mem_interior_convexHull_iff_polarCone_eq_zero _).mpr hpol
  have hspan : Submodule.span ℝ (Set.range fun k : Fin 3 ↦ (p.terms k).exp) = ⊤ :=
    span_range_eq_top_of_zero_mem_interior_convexHull _ h0
  have hstrict : StrictConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) :=
    p.strictConvexOn_univ_eval_coordExp_of_zero_mem_interior_convexHull h0
  have htend : Filter.Tendsto (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y))
      (Filter.cocompact (Fin 2 → ℝ)) Filter.atTop :=
    p.zero_mem_interior_convexHull_iff_tendsto_cocompact.mp h0
  have hfderiv0 : fderiv ℝ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) yStar = 0 := by
    rw [p.fderiv_eval_coordExp_clm]
    have hvec : ∑ k : Fin 3, (p.terms k).eval (coordExp yStar) • (p.terms k).exp = 0 := by
      have ht0 : (p.terms 0).eval (coordExp yStar) = Real.exp (-3 * (Real.log 6 / 5)) := by
        rw [show p.terms 0 = coercivePosynomialFin2.terms 0 from rfl, coercivePosynomialFin2_term0,
          Monomial.eval_coordExp]
        simp [yStar, dotProduct, Fin.sum_univ_two]
      have ht1 : (p.terms 1).eval (coordExp yStar) = 3 * Real.exp (-3 * (Real.log 6 / 5)) := by
        rw [show p.terms 1 = coercivePosynomialFin2.terms 1 from rfl, coercivePosynomialFin2_term1,
          Monomial.eval_coordExp]
        simp only [yStar, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (-1 : ℝ) * (Real.log 6 / 5) + -2 * (Real.log 6 / 5) + Real.log 3 =
            -3 * (Real.log 6 / 5) + Real.log 3 by ring, Real.exp_add,
          Real.exp_log (by norm_num : (0 : ℝ) < 3), mul_comm]
      have ht2 : (p.terms 2).eval (coordExp yStar) = 6 * Real.exp (-3 * (Real.log 6 / 5)) := by
        rw [show p.terms 2 = coercivePosynomialFin2.terms 2 from rfl, coercivePosynomialFin2_term2,
          Monomial.eval_coordExp]
        simp only [yStar, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.log_one, add_zero]
        rw [show (1 : ℝ) * (Real.log 6 / 5) + 1 * (Real.log 6 / 5) =
            Real.log 6 + -3 * (Real.log 6 / 5) by ring, Real.exp_add,
          Real.exp_log (by norm_num : (0 : ℝ) < 6)]
      ext i
      rw [Fin.sum_univ_three]
      simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht0, ht1, ht2]
      rw [show p.terms 0 = coercivePosynomialFin2.terms 0 from rfl, coercivePosynomialFin2_term0,
        show p.terms 1 = coercivePosynomialFin2.terms 1 from rfl, coercivePosynomialFin2_term1,
        show p.terms 2 = coercivePosynomialFin2.terms 2 from rfl, coercivePosynomialFin2_term2]
      fin_cases i <;> simp <;> ring
    rw [hvec, dotProductCLM_zero]
  have hf' : HasFDerivAt (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y))
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) yStar := by
    rw [← hfderiv0, p.fderiv_eval_coordExp_clm]
    exact p.hasFDerivAt_eval_coordExp yStar
  have hmin : IsMinOn (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) Set.univ yStar :=
    p.convexOn_univ_eval_coordExp.isMinOn_univ_of_hasFDerivAt_zero hf'
  exact ⟨hpol, h0, hspan, hstrict, htend, hfderiv0, hmin,
    p.existsUnique_isMinOn_univ_eval_coordExp_of_zero_mem_interior_convexHull h0,
    p.existsUnique_isMinOn_positiveOrthant_of_zero_mem_interior_convexHull h0⟩

/-- **Sharpness witness 1 (spanning failure)**: for $p(x_0, x_1) = x_0 + x_0^{-1}$,
$y \mapsto p(\exp y)$ is convex on `Set.univ` and attains a minimum at $0$, yet its exponents
only span a 1-dimensional subspace, so it is neither strictly convex nor coercive. -/
theorem exists_nonspanning_convex_posynomial_fin2 :
    ∃ p : Posynomial (Fin 2) (Fin 2),
      ConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) ∧
      Submodule.span ℝ (Set.range fun k : Fin 2 ↦ (p.terms k).exp) ≠ ⊤ ∧
      ¬ StrictConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) ∧
      (0 : Fin 2 → ℝ) ∉ interior (convexHull ℝ (Set.range fun k : Fin 2 ↦ (p.terms k).exp)) ∧
      ¬ Filter.Tendsto (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y))
        (Filter.cocompact (Fin 2 → ℝ)) Filter.atTop := by
  let p : Posynomial (Fin 2) (Fin 2) :=
    ⟨![⟨1, zero_lt_one, ![1, 0]⟩, ⟨1, zero_lt_one, ![-1, 0]⟩]⟩
  have hspan_ne : Submodule.span ℝ (Set.range fun k : Fin 2 ↦ (p.terms k).exp) ≠ ⊤ := by
    intro htop
    obtain ⟨k, hk⟩ :=
      (span_range_eq_top_iff_forall_dotProduct_ne_zero _).mp htop ![0, 1] (by
        intro h0
        have := congrFun h0 1
        norm_num at this)
    fin_cases k <;> simp [p, dotProduct, Fin.sum_univ_two] at hk
  have hnot_strict : ¬ StrictConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) :=
    fun h ↦ hspan_ne (p.strictConvexOn_univ_eval_coordExp_iff.mp h)
  have h0_not : (0 : Fin 2 → ℝ) ∉
      interior (convexHull ℝ (Set.range fun k : Fin 2 ↦ (p.terms k).exp)) :=
    fun h ↦ hspan_ne (span_range_eq_top_of_zero_mem_interior_convexHull _ h)
  have hnot_coerc : ¬ Filter.Tendsto (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y))
      (Filter.cocompact (Fin 2 → ℝ)) Filter.atTop :=
    fun h ↦ h0_not (p.zero_mem_interior_convexHull_iff_tendsto_cocompact.mpr h)
  exact ⟨p, p.convexOn_univ_eval_coordExp, hspan_ne, hnot_strict, h0_not, hnot_coerc⟩

/-- **Sharpness witness 2 (missing-origin failure)**: for $p(x_0, x_1) = x_0 + x_1$, the
exponents $(1, 0)$ and $(0, 1)$ span `Fin 2 → ℝ`, so $y \mapsto p(\exp y)$ is strictly convex on
`Set.univ`; yet $z = (-1, -1)$ lies in the polar cone, $0$ does not lie in the interior of the
convex hull, $p(\exp(t z)) \to 0$ as $t \to \infty$, and $p(\exp y)$ is neither coercive nor has a
global minimum. -/
theorem exists_spanning_noncoercive_posynomial_fin2 :
    ∃ p : Posynomial (Fin 2) (Fin 2),
      Submodule.span ℝ (Set.range fun k : Fin 2 ↦ (p.terms k).exp) = ⊤ ∧
      StrictConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) ∧
      (![-1, -1] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | ∀ k : Fin 2, z ⬝ᵥ (p.terms k).exp ≤ 0} ∧
      (![-1, -1] : Fin 2 → ℝ) ≠ 0 ∧
      (0 : Fin 2 → ℝ) ∉ interior (convexHull ℝ (Set.range fun k : Fin 2 ↦ (p.terms k).exp)) ∧
      Filter.Tendsto (fun t : ℝ ↦ p.eval (coordExp (t • (![-1, -1] : Fin 2 → ℝ))))
        Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y))
        (Filter.cocompact (Fin 2 → ℝ)) Filter.atTop ∧
      ¬ ∃ y₀ : Fin 2 → ℝ, IsMinOn (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) Set.univ y₀ := by
  let p : Posynomial (Fin 2) (Fin 2) :=
    ⟨![⟨1, zero_lt_one, ![1, 0]⟩, ⟨1, zero_lt_one, ![0, 1]⟩]⟩
  have hspan : Submodule.span ℝ (Set.range fun k : Fin 2 ↦ (p.terms k).exp) = ⊤ := by
    rw [span_range_eq_top_iff_forall_dotProduct_ne_zero]
    intro v hv
    by_contra! horth
    have h0 := horth 0
    have h1 := horth 1
    simp only [p, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero, zero_add] at h0 h1
    apply hv
    ext i
    fin_cases i <;> [exact h0; exact h1]
  have hstrict : StrictConvexOn ℝ Set.univ (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) :=
    p.strictConvexOn_univ_eval_coordExp_iff.mpr hspan
  have hpol_mem :
      (![-1, -1] : Fin 2 → ℝ) ∈ {z : Fin 2 → ℝ | ∀ k : Fin 2, z ⬝ᵥ (p.terms k).exp ≤ 0} := by
    intro k
    fin_cases k <;> simp [p, dotProduct, Fin.sum_univ_two]
  have hne : (![-1, -1] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num at this
  have h0_not : (0 : Fin 2 → ℝ) ∉
      interior (convexHull ℝ (Set.range fun k : Fin 2 ↦ (p.terms k).exp)) := by
    intro h0
    have hpol := (zero_mem_interior_convexHull_iff_polarCone_eq_zero _).mp h0
    have heq := hpol_mem
    rw [hpol, Set.mem_singleton_iff] at heq
    exact hne heq
  have hray : Filter.Tendsto (fun t : ℝ ↦ p.eval (coordExp (t • (![-1, -1] : Fin 2 → ℝ))))
      Filter.atTop (nhds 0) := by
    have heq : (fun t : ℝ ↦ p.eval (coordExp (t • (![-1, -1] : Fin 2 → ℝ)))) =
        fun t : ℝ ↦ 2 * Real.exp (-t) := by
      ext t
      simp only [p, Posynomial.eval_coordExp, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.log_one, add_zero, dotProduct, Pi.smul_apply, smul_eq_mul]
      ring_nf
    rw [heq]
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot))
  have hnot_coerc : ¬ Filter.Tendsto (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y))
      (Filter.cocompact (Fin 2 → ℝ)) Filter.atTop :=
    fun h ↦ h0_not (p.zero_mem_interior_convexHull_iff_tendsto_cocompact.mpr h)
  have hnot_min : ¬ ∃ y₀ : Fin 2 → ℝ,
      IsMinOn (fun y : Fin 2 → ℝ ↦ p.eval (coordExp y)) Set.univ y₀ := by
    rintro ⟨y₀, hy₀⟩
    have hpos : 0 < p.eval (coordExp y₀) := p.eval_pos (coordExp_mem_positiveOrthant y₀)
    have hle : ∀ t : ℝ, p.eval (coordExp y₀) ≤
        p.eval (coordExp (t • (![-1, -1] : Fin 2 → ℝ))) := fun t ↦ hy₀ (Set.mem_univ _)
    have hlim_le : p.eval (coordExp y₀) ≤ 0 := ge_of_tendsto hray (Eventually.of_forall hle)
    linarith
  exact ⟨p, hspan, hstrict, hpol_mem, hne, h0_not, hray, hnot_coerc, hnot_min⟩

end ConcreteWitnesses

end Optimization
