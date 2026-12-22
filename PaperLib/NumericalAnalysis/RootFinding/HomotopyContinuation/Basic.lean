module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Convex Homotopy Continuation, Arclength Curvature, and Euler Tangent Predictor Bounds

Coordinate-free analytical infrastructure for homotopy continuation and first-order Euler
tangent predictor--corrector curve tracing on real modules, normed spaces, and inner product
spaces:

- Convex and additive-regularization homotopy maps (`convexHomotopy`, `additiveHomotopy`) and
  their zero locus over `[0, 1]` (`homotopySolutionSet`), including endpoint reductions at
  `λ = 0` and `λ = 1`, stationary common-zero segments, reflection symmetry `λ ↦ 1 - λ`, and
  linear map / equivalence equivariance.
- State-space continuation Jacobians (`homotopyStateJacobian`), chain-rule differentiation of
  composite residuals along parameterized curves (`hasDerivAt_convexHomotopy_comp`), the implicit
  tangent equation (`homotopyStateJacobian_eq_of_eventually_zero`), and absence of simple
  turning/fold bifurcations (`lam_deriv_ne_zero_of_injective_jacobian`) together with the
  explicit inverse-Jacobian tangent formula (`state_deriv_eq_symm_of_equiv_jacobian`).
- Unit-speed arclength parameterizations (`IsUnitSpeedOn`), total curve curvature
  (`curveCurvature`), first-order Euler tangent predictors (`tangentPredictor`), velocity--
  acceleration orthogonality (`inner_deriv_secondDeriv_eq_zero`), Hahn--Banach quadratic state
  error bounds (`norm_sub_tangentPredictor_le`), uniform arclength step scaling, Lipschitz and
  direct $C^2$ Taylor tangent-ray homotopy residual bounds, and curvature--basin admissible
  predictor step bounds on `WithLp 2 (E × ℝ)` (`fst_tangentPredictor_mem_closedBall`).
- Canonical zero-curvature affine-line and positive-curvature circular-arc benchmarks
  (`affineLine`, `circleArc`).

## Main declarations

- `PaperLib.NumericalAnalysis.HomotopyContinuation.convexHomotopy`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.additiveHomotopy`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.additiveHomotopy_eq_convexHomotopy`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.homotopySolutionSet`.
- `PaperLib.NumericalAnalysis.HomotopyContinuation.homotopyStateJacobian`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.hasDerivAt_convexHomotopy_comp`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.homotopyStateJacobian_eq_of_eventually_zero`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.lam_deriv_ne_zero_of_injective_jacobian`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.state_deriv_eq_symm_of_equiv_jacobian`.
- `PaperLib.NumericalAnalysis.HomotopyContinuation.IsUnitSpeedOn`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.curveCurvature`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.tangentPredictor`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.inner_deriv_secondDeriv_eq_zero`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.norm_sub_tangentPredictor_le`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.norm_sub_tangentPredictor_le_of_contDiffOn`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.norm_sub_tangentPredictor_div_nat_le`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.norm_apply_tangentPredictor_le_of_lipschitzOn`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.norm_fderiv_apply_secondDeriv_le`,
  `norm_apply_tangentPredictor_le_of_norm_fderiv_fderiv_le` (in
  `PaperLib.NumericalAnalysis.HomotopyContinuation`),
  `PaperLib.NumericalAnalysis.HomotopyContinuation.fst_tangentPredictor_mem_closedBall`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.abs_div_nat_le_sqrt_of_ceil_le`.
- `PaperLib.NumericalAnalysis.HomotopyContinuation.affineLine`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.isUnitSpeedOn_affineLine`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.curveCurvature_affineLine`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.tangentPredictor_affineLine_exact`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.circleArc`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.isUnitSpeedOn_circleArc`,
  `PaperLib.NumericalAnalysis.HomotopyContinuation.curveCurvature_circleArc`.

## References

* Peter von Schultzendorff, Jakub Wiktor Both, Jan Martin Nordbotten, Tor Harald Sandve,
  *Efficient design of continuation methods for hyperbolic transport problems in porous media*,
  arXiv:2603.10730 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace PaperLib.NumericalAnalysis.HomotopyContinuation

/-! ### Convex and Additive Homotopy Maps and Zero Locus -/

section HomotopyMonoid
variable {E V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- The convex homotopy map `H(X, λ) = λ • G(X) + (1 - λ) • F(X)` deforming an auxiliary system
`G(X) = 0` at `λ = 1` into a target system `F(X) = 0` at `λ = 0`. -/
def convexHomotopy (F G : E → V) (X : E) (lam : ℝ) : V :=
  lam • G X + (1 - lam) • F X

lemma convexHomotopy_def (F G : E → V) (X : E) (lam : ℝ) :
    convexHomotopy F G X lam = lam • G X + (1 - lam) • F X := by rfl

@[simp, grind =] lemma convexHomotopy_zero (F G : E → V) (X : E) :
    convexHomotopy F G X 0 = F X := by
  simp only [convexHomotopy_def, zero_smul, sub_zero, one_smul, zero_add]

@[simp, grind =] lemma convexHomotopy_one (F G : E → V) (X : E) : convexHomotopy F G X 1 = G X := by
  simp only [convexHomotopy_def, one_smul, sub_self, zero_smul, add_zero]

@[simp, grind =] lemma convexHomotopy_self (F : E → V) (X : E) (lam : ℝ) :
    convexHomotopy F F X lam = F X := by
  rw [convexHomotopy_def, ← add_smul, add_sub_cancel, one_smul]

/-- Reflection symmetry of `convexHomotopy` under `λ ↦ 1 - λ`, swapping target and auxiliary
maps. -/
@[simp, grind =] lemma convexHomotopy_one_sub (F G : E → V) (X : E) (lam : ℝ) :
    convexHomotopy F G X (1 - lam) = convexHomotopy G F X lam := by
  rw [convexHomotopy_def, convexHomotopy_def, sub_sub_cancel, add_comm]

/-- Common zeros of `F` and `G` annul `convexHomotopy F G` at every homotopy parameter `lam`. -/
lemma convexHomotopy_eq_zero_of_eq_zero {F G : E → V} {X : E} (hF : F X = 0) (hG : G X = 0)
    (lam : ℝ) : convexHomotopy F G X lam = 0 := by
  simp only [convexHomotopy_def, hF, hG, smul_zero, add_zero]

lemma convexHomotopy_comp {E' : Type*} (F G : E → V) (S : E' → E) (Y : E') (lam : ℝ) :
    convexHomotopy F G (S Y) lam = convexHomotopy (F ∘ S) (G ∘ S) Y lam := by rfl

/-- Any `ℝ`-linear map (including `LinearMap` and `ContinuousLinearMap`) commutes with
`convexHomotopy`. -/
lemma map_convexHomotopy {V' L : Type*} [AddCommMonoid V'] [Module ℝ V']
    [FunLike L V V'] [LinearMapClass L ℝ V V'] (T : L) (F G : E → V) (X : E) (lam : ℝ) :
    T (convexHomotopy F G X lam) = convexHomotopy (T ∘ F) (T ∘ G) X lam := by
  simp only [convexHomotopy_def, Function.comp_apply, map_add, map_smul]

/-- Combined postcomposition by an `ℝ`-linear map `T` and precomposition by `S : E' → E` on
`convexHomotopy`. -/
theorem map_convexHomotopy_comp {E' V' L : Type*} [AddCommMonoid V'] [Module ℝ V']
    [FunLike L V V'] [LinearMapClass L ℝ V V']
    (T : L) (F G : E → V) (S : E' → E) (Y : E') (lam : ℝ) :
    T (convexHomotopy F G (S Y) lam) = convexHomotopy (T ∘ F ∘ S) (T ∘ G ∘ S) Y lam := by
  simp only [convexHomotopy_def, Function.comp_apply, map_add, map_smul]

/-- The additive regularization homotopy map `H_add(X, λ) = F(X) + λ • D(X)` perturbing `F` by a
regularization operator `D`. -/
def additiveHomotopy (F D : E → V) (X : E) (lam : ℝ) : V :=
  F X + lam • D X

lemma additiveHomotopy_def (F D : E → V) (X : E) (lam : ℝ) :
    additiveHomotopy F D X lam = F X + lam • D X := by rfl

@[simp, grind =] lemma additiveHomotopy_zero (F D : E → V) (X : E) :
    additiveHomotopy F D X 0 = F X := by
  simp only [additiveHomotopy_def, zero_smul, add_zero]

@[simp, grind =] lemma additiveHomotopy_one (F D : E → V) (X : E) :
    additiveHomotopy F D X 1 = F X + D X := by
  simp only [additiveHomotopy_def, one_smul]

lemma map_additiveHomotopy {V' L : Type*} [AddCommMonoid V'] [Module ℝ V']
    [FunLike L V V'] [LinearMapClass L ℝ V V'] (T : L) (F D : E → V) (X : E) (lam : ℝ) :
    T (additiveHomotopy F D X lam) = additiveHomotopy (T ∘ F) (T ∘ D) X lam := by
  simp only [additiveHomotopy_def, Function.comp_apply, map_add, map_smul]

/-- The homotopy solution locus `{(X, λ) ∈ E × ℝ | λ ∈ [0, 1] ∧ convexHomotopy F G X λ = 0}` over
the unit homotopy interval `[0, 1]`. -/
def homotopySolutionSet (F G : E → V) : Set (E × ℝ) :=
  {p | p.2 ∈ Set.Icc 0 1 ∧ convexHomotopy F G p.1 p.2 = 0}

lemma homotopySolutionSet_def (F G : E → V) :
    homotopySolutionSet F G = {p | p.2 ∈ Set.Icc 0 1 ∧ convexHomotopy F G p.1 p.2 = 0} := by rfl

@[simp, grind =] lemma mem_homotopySolutionSet {F G : E → V} {p : E × ℝ} :
    p ∈ homotopySolutionSet F G ↔ p.2 ∈ Set.Icc 0 1 ∧ convexHomotopy F G p.1 p.2 = 0 := Iff.rfl

/-- Target slice at `λ = 0`: `(X, 0)` lies in `homotopySolutionSet F G` if and only if
`F X = 0`. -/
theorem mk_zero_mem_homotopySolutionSet_iff {F G : E → V} {X : E} :
    (X, (0 : ℝ)) ∈ homotopySolutionSet F G ↔ F X = 0 := by simp

/-- Auxiliary slice at `λ = 1`: `(X, 1)` lies in `homotopySolutionSet F G` if and only if
`G X = 0`. -/
theorem mk_one_mem_homotopySolutionSet_iff {F G : E → V} {X : E} :
    (X, (1 : ℝ)) ∈ homotopySolutionSet F G ↔ G X = 0 := by simp

/-- Any common root `X` of `F` and `G` yields a stationary solution `(X, lam)` across `[0, 1]`. -/
theorem mk_mem_homotopySolutionSet_of_eq_zero {F G : E → V} {X : E} {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) (hF : F X = 0) (hG : G X = 0) :
    (X, lam) ∈ homotopySolutionSet F G :=
  ⟨hlam, convexHomotopy_eq_zero_of_eq_zero hF hG lam⟩

/-- For any common zero `X` of `F` and `G`, the entire vertical segment `{X} ×ˢ [0, 1]` is
contained in `homotopySolutionSet F G`. -/
theorem singleton_prod_Icc_subset_homotopySolutionSet {F G : E → V} {X : E}
    (hF : F X = 0) (hG : G X = 0) :
    ({X} ×ˢ Set.Icc (0 : ℝ) 1 : Set (E × ℝ)) ⊆ homotopySolutionSet F G := by
  rintro ⟨Y, lam⟩ h
  rcases Set.mem_prod.mp h with ⟨hY, hlam⟩; dsimp only at hY hlam
  rw [Set.mem_singleton_iff.mp hY]
  exact mk_mem_homotopySolutionSet_of_eq_zero hlam hF hG

/-- Parameter reflection `(X, 1 - lam)` swaps the roles of `F` and `G` in `homotopySolutionSet`. -/
theorem mk_one_sub_mem_homotopySolutionSet_iff {F G : E → V} {X : E} {lam : ℝ} :
    (X, 1 - lam) ∈ homotopySolutionSet F G ↔ (X, lam) ∈ homotopySolutionSet G F := by
  simp only [mem_homotopySolutionSet, Set.mem_Icc, convexHomotopy_one_sub]
  constructor <;> rintro ⟨⟨h0, h1⟩, hH⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hH⟩

/-- Postcomposing `F` and `G` by an `ℝ`-linear equivalence leaves `homotopySolutionSet`
invariant. -/
theorem mem_homotopySolutionSet_comp_equiv_iff {V' L : Type*} [AddCommMonoid V'] [Module ℝ V']
    [EquivLike L V V'] [LinearEquivClass L ℝ V V'] (T : L) (F G : E → V) (p : E × ℝ) :
    p ∈ homotopySolutionSet (T ∘ F) (T ∘ G) ↔ p ∈ homotopySolutionSet F G := by
  rw [mem_homotopySolutionSet, mem_homotopySolutionSet, ← map_convexHomotopy,
    _root_.map_eq_zero_iff T (EquivLike.injective T)]

@[simp, grind =] lemma homotopySolutionSet_comp_linearEquiv {V' : Type*}
    [AddCommMonoid V'] [Module ℝ V'] (T : V ≃ₗ[ℝ] V') (F G : E → V) :
    homotopySolutionSet (T ∘ F) (T ∘ G) = homotopySolutionSet F G := by
  ext p; exact mem_homotopySolutionSet_comp_equiv_iff T F G p
end HomotopyMonoid

section HomotopyGroup
variable {E V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Affine-in-`λ` decomposition `convexHomotopy F G X λ = F X + λ • (G X - F X)`. -/
lemma convexHomotopy_eq_add_smul_sub (F G : E → V) (X : E) (lam : ℝ) :
    convexHomotopy F G X lam = F X + lam • (G X - F X) := by
  rw [convexHomotopy_def, sub_smul, one_smul, smul_sub]
  abel

/-- Every additive-regularization homotopy `F(X) + λ • D(X)` coincides identically with the convex
homotopy between `F` and `F + D`. -/
theorem additiveHomotopy_eq_convexHomotopy (F D : E → V) (X : E) (lam : ℝ) :
    additiveHomotopy F D X lam = convexHomotopy F (fun Y ↦ F Y + D Y) X lam := by
  rw [convexHomotopy_eq_add_smul_sub, add_sub_cancel_left, additiveHomotopy_def]

/-- Every convex homotopy `convexHomotopy F G` coincides with the additive homotopy perturbing `F`
by `G - F`. -/
lemma convexHomotopy_eq_additiveHomotopy (F G : E → V) (X : E) (lam : ℝ) :
    convexHomotopy F G X lam = additiveHomotopy F (fun Y ↦ G Y - F Y) X lam :=
  convexHomotopy_eq_add_smul_sub F G X lam
end HomotopyGroup

/-! ### Implicit Tangent Equation and Absence of Simple Bifurcations -/

section TangentRegularity
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The state-space continuation Jacobian `J_λ = λ • DG + (1 - λ) • DF` interpolating between the
Fréchet derivatives `DF` and `DG`. -/
def homotopyStateJacobian (DF DG : E →L[ℝ] V) (lam : ℝ) : E →L[ℝ] V :=
  lam • DG + (1 - lam) • DF

lemma homotopyStateJacobian_def (DF DG : E →L[ℝ] V) (lam : ℝ) :
    homotopyStateJacobian DF DG lam = lam • DG + (1 - lam) • DF := by rfl

@[simp, grind =] lemma homotopyStateJacobian_apply (DF DG : E →L[ℝ] V) (lam : ℝ) (v : E) :
    homotopyStateJacobian DF DG lam v = lam • DG v + (1 - lam) • DF v := by rfl

@[simp, grind =] lemma homotopyStateJacobian_zero (DF DG : E →L[ℝ] V) :
    homotopyStateJacobian DF DG 0 = DF := by ext v; simp

@[simp, grind =] lemma homotopyStateJacobian_one (DF DG : E →L[ℝ] V) :
    homotopyStateJacobian DF DG 1 = DG := by ext v; simp

@[simp, grind =] lemma homotopyStateJacobian_self (DF : E →L[ℝ] V) (lam : ℝ) :
    homotopyStateJacobian DF DF lam = DF := by ext v; simp [← add_smul]

lemma homotopyStateJacobian_one_sub (DF DG : E →L[ℝ] V) (lam : ℝ) :
    homotopyStateJacobian DF DG (1 - lam) = homotopyStateJacobian DG DF lam := by
  ext v; simp only [homotopyStateJacobian_apply, sub_sub_cancel, add_comm]

/-- Chain-rule derivative of the composite homotopy residual `t ↦ convexHomotopy F G (X t) (lam t)`
along a differentiable curve `(X, lam)` in `E × ℝ`. -/
theorem hasDerivAt_convexHomotopy_comp {F G : E → V} {DF DG : E →L[ℝ] V}
    {X : ℝ → E} {X' : E} {lam : ℝ → ℝ} {lam' s : ℝ}
    (hF : HasFDerivAt F DF (X s)) (hG : HasFDerivAt G DG (X s))
    (hX : HasDerivAt X X' s) (hlam : HasDerivAt lam lam' s) :
    HasDerivAt (fun t ↦ convexHomotopy F G (X t) (lam t))
      (homotopyStateJacobian DF DG (lam s) X' + lam' • (G (X s) - F (X s))) s := by
  have hFX : HasDerivAt (fun t ↦ F (X t)) (DF X') s := hF.comp_hasDerivAt s hX
  have hGX : HasDerivAt (fun t ↦ G (X t)) (DG X') s := hG.comp_hasDerivAt s hX
  have hsum : HasDerivAt (fun t ↦ F (X t) + lam t • (G (X t) - F (X t)))
      (DF X' + (lam s • (DG X' - DF X') + lam' • (G (X s) - F (X s)))) s :=
    hFX.add (hlam.smul (hGX.sub hFX))
  have hfun : (fun t ↦ convexHomotopy F G (X t) (lam t)) =
      fun t ↦ F (X t) + lam t • (G (X t) - F (X t)) :=
    funext fun t ↦ convexHomotopy_eq_add_smul_sub F G (X t) (lam t)
  rw [hfun]
  convert hsum using 1
  simp only [homotopyStateJacobian_apply, sub_smul, one_smul, smul_sub]
  abel

/-- `deriv` form of the composite homotopy residual chain rule for differentiable maps `F`, `G`
and curve components `X`, `lam`. -/
theorem deriv_convexHomotopy_comp {F G : E → V} {X : ℝ → E} {lam : ℝ → ℝ} {s : ℝ}
    (hF : DifferentiableAt ℝ F (X s)) (hG : DifferentiableAt ℝ G (X s))
    (hX : DifferentiableAt ℝ X s) (hlam : DifferentiableAt ℝ lam s) :
    deriv (fun t ↦ convexHomotopy F G (X t) (lam t)) s =
      homotopyStateJacobian (fderiv ℝ F (X s)) (fderiv ℝ G (X s)) (lam s) (deriv X s) +
        deriv lam s • (G (X s) - F (X s)) :=
  (hasDerivAt_convexHomotopy_comp hF.hasFDerivAt hG.hasFDerivAt hX.hasDerivAt
    hlam.hasDerivAt).deriv

/-- Implicit tangent equation along a continuation branch: if `convexHomotopy F G (X t) (lam t) = 0`
eventually near `s`, then `J_{λ(s)}(X(s)) X' = λ' • (F(X(s)) - G(X(s)))`. -/
theorem homotopyStateJacobian_eq_of_eventually_zero {F G : E → V} {DF DG : E →L[ℝ] V}
    {X : ℝ → E} {X' : E} {lam : ℝ → ℝ} {lam' s : ℝ}
    (hF : HasFDerivAt F DF (X s)) (hG : HasFDerivAt G DG (X s))
    (hX : HasDerivAt X X' s) (hlam : HasDerivAt lam lam' s)
    (hzero : ∀ᶠ t in nhds s, convexHomotopy F G (X t) (lam t) = 0) :
    homotopyStateJacobian DF DG (lam s) X' = lam' • (F (X s) - G (X s)) := by
  have hd := hasDerivAt_convexHomotopy_comp hF hG hX hlam
  have hd0 : HasDerivAt (fun t ↦ convexHomotopy F G (X t) (lam t)) 0 s :=
    (hasDerivAt_const s (0 : V)).congr_of_eventuallyEq hzero
  have heq := hd.unique hd0
  rw [add_eq_zero_iff_eq_neg, ← smul_neg, neg_sub] at heq
  exact heq

/-- Absence of simple fold/turning bifurcations: if the state-space Jacobian `J_{λ(s)}(X(s))` is
injective and the curve `(X, lam)` has nonzero tangent `(X', lam') ≠ (0, 0)` along the zero locus
of `convexHomotopy F G`, then `lam' ≠ 0`. -/
theorem lam_deriv_ne_zero_of_injective_jacobian {F G : E → V} {DF DG : E →L[ℝ] V}
    {X : ℝ → E} {X' : E} {lam : ℝ → ℝ} {lam' s : ℝ}
    (hF : HasFDerivAt F DF (X s)) (hG : HasFDerivAt G DG (X s))
    (hX : HasDerivAt X X' s) (hlam : HasDerivAt lam lam' s)
    (hzero : ∀ᶠ t in nhds s, convexHomotopy F G (X t) (lam t) = 0)
    (hinj : Function.Injective (homotopyStateJacobian DF DG (lam s)))
    (htan : (X', lam') ≠ (0, 0)) :
    lam' ≠ 0 := by
  intro hlam0
  have hJ := homotopyStateJacobian_eq_of_eventually_zero hF hG hX hlam hzero
  rw [hlam0, zero_smul, ← map_zero (homotopyStateJacobian DF DG (lam s))] at hJ
  exact htan (Prod.ext (hinj hJ) hlam0)

/-- Explicit state-tangent formula along a continuation branch when `J : E ≃L[ℝ] V` represents the
invertible state-space Jacobian `homotopyStateJacobian DF DG (lam s)`. -/
theorem state_deriv_eq_symm_of_equiv_jacobian {F G : E → V} {DF DG : E →L[ℝ] V}
    {X : ℝ → E} {X' : E} {lam : ℝ → ℝ} {lam' s : ℝ} (J : E ≃L[ℝ] V)
    (hF : HasFDerivAt F DF (X s)) (hG : HasFDerivAt G DG (X s))
    (hX : HasDerivAt X X' s) (hlam : HasDerivAt lam lam' s)
    (hzero : ∀ᶠ t in nhds s, convexHomotopy F G (X t) (lam t) = 0)
    (hJ : (J : E →L[ℝ] V) = homotopyStateJacobian DF DG (lam s)) :
    X' = lam' • J.symm (F (X s) - G (X s)) := by
  have heq := homotopyStateJacobian_eq_of_eventually_zero hF hG hX hlam hzero
  rw [← hJ] at heq
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    map_smul] using congrArg J.symm heq
end TangentRegularity

section CoerciveJacobian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any coercive operator on a real inner product space is injective, hence excludes simple fold
points when representing `homotopyStateJacobian`. -/
theorem lam_deriv_ne_zero_of_coercive_jacobian {F G : E → E} {DF DG : E →L[ℝ] E}
    {X : ℝ → E} {X' : E} {lam : ℝ → ℝ} {lam' s c : ℝ}
    (hF : HasFDerivAt F DF (X s)) (hG : HasFDerivAt G DG (X s))
    (hX : HasDerivAt X X' s) (hlam : HasDerivAt lam lam' s)
    (hzero : ∀ᶠ t in nhds s, convexHomotopy F G (X t) (lam t) = 0)
    (hc : 0 < c) (hcoer : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪homotopyStateJacobian DF DG (lam s) v, v⟫_ℝ)
    (htan : (X', lam') ≠ (0, 0)) :
    lam' ≠ 0 := by
  refine lam_deriv_ne_zero_of_injective_jacobian hF hG hX hlam hzero (fun u v huv ↦ ?_) htan
  have hsub : homotopyStateJacobian DF DG (lam s) (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hle := hcoer (u - v)
  rw [hsub, inner_zero_left] at hle
  have hsq : ‖u - v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
end CoerciveJacobian

/-! ### Unit-Speed Arclength Curves, Curvature, and First-Order Euler Predictor -/

section ArclengthNormed
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A curve `q : ℝ → W` is unit-speed on `I ⊆ ℝ` if it is differentiable at every `s ∈ I` with
`‖deriv q s‖ = 1`. -/
def IsUnitSpeedOn (q : ℝ → W) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, DifferentiableAt ℝ q s ∧ ‖deriv q s‖ = 1

lemma isUnitSpeedOn_def (q : ℝ → W) (I : Set ℝ) :
    IsUnitSpeedOn q I ↔ ∀ s ∈ I, DifferentiableAt ℝ q s ∧ ‖deriv q s‖ = 1 := Iff.rfl

@[grind =] lemma isUnitSpeedOn_iff {q : ℝ → W} {I : Set ℝ} :
    IsUnitSpeedOn q I ↔ ∀ s ∈ I, DifferentiableAt ℝ q s ∧ ‖deriv q s‖ = 1 := Iff.rfl

lemma IsUnitSpeedOn.differentiableAt {q : ℝ → W} {I : Set ℝ} (hq : IsUnitSpeedOn q I)
    {s : ℝ} (hs : s ∈ I) : DifferentiableAt ℝ q s := (hq s hs).1

lemma IsUnitSpeedOn.norm_deriv_eq_one {q : ℝ → W} {I : Set ℝ} (hq : IsUnitSpeedOn q I)
    {s : ℝ} (hs : s ∈ I) : ‖deriv q s‖ = 1 := (hq s hs).2

lemma IsUnitSpeedOn.mono {q : ℝ → W} {I J : Set ℝ} (hq : IsUnitSpeedOn q J) (hIJ : I ⊆ J) :
    IsUnitSpeedOn q I := fun s hs ↦ hq s (hIJ hs)

/-- Total curvature `κ_q(s) = ‖(q')'(s)‖` of a parameterized curve `q : ℝ → W` at `s`. -/
noncomputable def curveCurvature (q : ℝ → W) (s : ℝ) : ℝ := ‖deriv (deriv q) s‖

lemma curveCurvature_def (q : ℝ → W) (s : ℝ) : curveCurvature q s = ‖deriv (deriv q) s‖ := by rfl

@[simp] lemma curveCurvature_nonneg (q : ℝ → W) (s : ℝ) : 0 ≤ curveCurvature q s := norm_nonneg _

/-- First-order Euler tangent predictor `q_pred(s, γ) = q(s) + γ • q'(s)` advancing from `q(s)`
along the tangent vector `deriv q s`. -/
noncomputable def tangentPredictor (q : ℝ → W) (s γ : ℝ) : W := q s + γ • deriv q s

lemma tangentPredictor_def (q : ℝ → W) (s γ : ℝ) :
    tangentPredictor q s γ = q s + γ • deriv q s := by rfl

@[simp, grind =] lemma tangentPredictor_zero (q : ℝ → W) (s : ℝ) :
    tangentPredictor q s 0 = q s := by
  simp only [tangentPredictor_def, zero_smul, add_zero]

/-- Continuous `ℝ`-linear maps commute with `tangentPredictor` whenever `q` is differentiable at
`s`. -/
lemma map_tangentPredictor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : W →L[ℝ] V) {q : ℝ → W} {s : ℝ} (hq : DifferentiableAt ℝ q s) (γ : ℝ) :
    L (tangentPredictor q s γ) = tangentPredictor (L ∘ q) s γ := by
  rw [tangentPredictor_def, tangentPredictor_def, map_add, map_smul, Function.comp_apply,
    (L.hasFDerivAt.comp_hasDerivAt s hq.hasDerivAt).deriv]
end ArclengthNormed

section ArclengthInnerProduct
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Along a unit-speed curve in a real inner product space, `⟪q'(s), q'(s)⟫_ℝ = 1`. -/
theorem inner_deriv_self_eq_one {q : ℝ → W} {I : Set ℝ} (hq : IsUnitSpeedOn q I)
    {s : ℝ} (hs : s ∈ I) : ⟪deriv q s, deriv q s⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hq.norm_deriv_eq_one hs, one_pow]

/-- Inner-product characterization of `IsUnitSpeedOn`: `q` is unit-speed on `I` if and only if it
is differentiable on `I` with `⟪deriv q s, deriv q s⟫_ℝ = 1`. -/
theorem isUnitSpeedOn_iff_inner_deriv_self {q : ℝ → W} {I : Set ℝ} :
    IsUnitSpeedOn q I ↔ ∀ s ∈ I, DifferentiableAt ℝ q s ∧ ⟪deriv q s, deriv q s⟫_ℝ = 1 := by
  simp only [isUnitSpeedOn_iff, real_inner_self_eq_norm_sq]
  refine forall₂_congr fun s _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro h; rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg (deriv q s)]

/-- Euclidean square-root representation `√⟪q''(s), q''(s)⟫_ℝ = curveCurvature q s` in a real
inner product space. -/
theorem sqrt_inner_deriv_deriv_self (q : ℝ → W) (s : ℝ) :
    Real.sqrt ⟪deriv (deriv q) s, deriv (deriv q) s⟫_ℝ = curveCurvature q s := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), curveCurvature_def]

/-- Velocity--acceleration orthogonality: if `q` is unit-speed on an open set `U` and `deriv q`
is differentiable at `s ∈ U`, then `⟪deriv q s, deriv (deriv q) s⟫_ℝ = 0`. -/
theorem inner_deriv_secondDeriv_eq_zero {q : ℝ → W} {U : Set ℝ} {s : ℝ}
    (hq : IsUnitSpeedOn q U) (hU : IsOpen U) (hs : s ∈ U)
    (hdd : DifferentiableAt ℝ (deriv q) s) :
    ⟪deriv q s, deriv (deriv q) s⟫_ℝ = 0 := by
  have hd : HasDerivAt (deriv q) (deriv (deriv q) s) s := hdd.hasDerivAt
  have hinner : HasDerivAt (fun t ↦ ⟪deriv q t, deriv q t⟫_ℝ)
      (⟪deriv q s, deriv (deriv q) s⟫_ℝ + ⟪deriv (deriv q) s, deriv q s⟫_ℝ) s :=
    hd.inner ℝ hd
  have hev : (fun t ↦ ⟪deriv q t, deriv q t⟫_ℝ) =ᶠ[nhds s] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hs) fun t ht ↦ inner_deriv_self_eq_one hq ht
  have hd0 : HasDerivAt (fun t ↦ ⟪deriv q t, deriv q t⟫_ℝ) 0 s :=
    (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
  have heq := hinner.unique hd0
  rw [real_inner_comm (deriv q s) (deriv (deriv q) s)] at heq
  linarith
end ArclengthInnerProduct

/-! ### Quadratic Tangent-Predictor Error and Homotopy Residual Scaling -/

section PredictorErrorBounds

private lemma real_sub_tangent_le_half_mul_sq {h h₁ h₂ : ℝ → ℝ} {s ds K : ℝ}
    (hh : ∀ t ∈ Set.uIcc s (s + ds), HasDerivAt h (h₁ t) t)
    (hh₁ : ∀ t ∈ Set.uIcc s (s + ds), HasDerivAt h₁ (h₂ t) t)
    (hK : ∀ t ∈ Set.uIcc s (s + ds), h₂ t ≤ K) :
    h (s + ds) - h s - ds * h₁ s ≤ (1 / 2 : ℝ) * K * ds ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ h t - h s - (t - s) * h₁ s - (1 / 2 : ℝ) * K * (t - s) ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ h₁ t - h₁ s - K * (t - s)
  have hψ_deriv : ∀ t ∈ Set.uIcc s (s + ds), HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have hts : HasDerivAt (fun τ ↦ τ - s) 1 t := (hasDerivAt_id t).sub_const s
    have hlin : HasDerivAt (fun τ ↦ (τ - s) * h₁ s) (1 * h₁ s) t := hts.mul_const (h₁ s)
    have hquad : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * K * (τ - s) ^ 2)
        ((1 / 2 : ℝ) * K * ((2 : ℕ) * (t - s) ^ (2 - 1) * 1)) t :=
      (hts.pow 2).const_mul ((1 / 2 : ℝ) * K)
    convert (((hh t ht).sub_const (h s)).sub hlin).sub hquad using 1
    push_cast; ring
  have hψ'_deriv : ∀ t ∈ Set.uIcc s (s + ds), HasDerivAt ψ' (h₂ t - K) t := fun t ht ↦ by
    have hts : HasDerivAt (fun τ ↦ K * (τ - s)) (K * 1) t :=
      ((hasDerivAt_id t).sub_const s).const_mul K
    convert ((hh₁ t ht).sub_const (h₁ s)).sub hts using 1; ring
  have hψ'_anti : AntitoneOn ψ' (Set.uIcc s (s + ds)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_uIcc s (s + ds))
      (fun t ht ↦ (hψ'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ'_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonpos.mpr (hK t (interior_subset ht)))
  have hψ_cont : ContinuousOn ψ (Set.uIcc s (s + ds)) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hψ's : ψ' s = 0 := by simp [ψ']
  have hψs : ψ s = 0 := by simp [ψ]
  have hle : ψ (s + ds) ≤ ψ s := by
    rcases le_total 0 ds with hds | hds
    · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_uIcc s (s + ds)) hψ_cont
        (fun t ht ↦ (hψ_deriv t (interior_subset ht)).hasDerivWithinAt) (fun t ht ↦ ?_)
        Set.left_mem_uIcc Set.right_mem_uIcc (by linarith)
      have ht_mem := interior_subset ht
      have hst : s ≤ t := by rw [Set.uIcc_of_le (by linarith)] at ht_mem; exact ht_mem.1
      exact (hψ'_anti Set.left_mem_uIcc ht_mem hst).trans_eq hψ's
    · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_uIcc s (s + ds)) hψ_cont
        (fun t ht ↦ (hψ_deriv t (interior_subset ht)).hasDerivWithinAt) (fun t ht ↦ ?_)
        Set.right_mem_uIcc Set.left_mem_uIcc (by linarith)
      have ht_mem := interior_subset ht
      have hts : t ≤ s := by rw [Set.uIcc_of_ge (by linarith)] at ht_mem; exact ht_mem.2
      exact hψ's.symm.trans_le (hψ'_anti ht_mem Set.left_mem_uIcc hts)
  rw [hψs] at hle
  have hgoal : ψ (s + ds) = h (s + ds) - h s - ds * h₁ s - (1 / 2 : ℝ) * K * ds ^ 2 := by
    simp only [ψ, add_sub_cancel_left]
  linarith

private lemma norm_sub_add_smul_le_of_hasDerivAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g g₁ g₂ : ℝ → V} {s ds K : ℝ}
    (hg : ∀ t ∈ Set.uIcc s (s + ds), HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t ∈ Set.uIcc s (s + ds), HasDerivAt g₁ (g₂ t) t)
    (hK : ∀ t ∈ Set.uIcc s (s + ds), ‖g₂ t‖ ≤ K) :
    ‖g (s + ds) - (g s + ds • g₁ s)‖ ≤ (1 / 2 : ℝ) * K * ds ^ 2 := by
  obtain ⟨ℓ, hℓ_norm, hℓ_eq⟩ := exists_dual_vector'' ℝ (g (s + ds) - (g s + ds • g₁ s))
  have hK_nn : 0 ≤ K := le_trans (norm_nonneg _) (hK s Set.left_mem_uIcc)
  have h1d := real_sub_tangent_le_half_mul_sq
    (h := fun t ↦ ℓ (g t)) (h₁ := fun t ↦ ℓ (g₁ t)) (h₂ := fun t ↦ ℓ (g₂ t)) (K := K)
    (fun t ht ↦ ℓ.hasFDerivAt.comp_hasDerivAt t (hg t ht))
    (fun t ht ↦ ℓ.hasFDerivAt.comp_hasDerivAt t (hg₁ t ht))
    fun t ht ↦ by
      calc ℓ (g₂ t) ≤ |ℓ (g₂ t)| := le_abs_self _
        _ = ‖ℓ (g₂ t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ‖ * ‖g₂ t‖ := ℓ.le_opNorm (g₂ t)
        _ ≤ 1 * K := mul_le_mul hℓ_norm (hK t ht) (norm_nonneg _) zero_le_one
        _ = K := one_mul K
  have hlin : ℓ (g (s + ds) - (g s + ds • g₁ s)) =
      ℓ (g (s + ds)) - ℓ (g s) - ds * ℓ (g₁ s) := by
    rw [map_sub, map_add, map_smul, smul_eq_mul, sub_add_eq_sub_sub]
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ_eq
  linarith [hK_nn]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Quadratic tangent-predictor state error bound: if `q` and `deriv q` are differentiable at
every point of the closed segment `Set.uIcc s (s + ds)` with `curveCurvature q t ≤ K`, then
`‖q (s + ds) - tangentPredictor q s ds‖ ≤ (1 / 2) * K * ds ^ 2` (for `ds` of arbitrary sign and
without requiring `CompleteSpace W`). -/
theorem norm_sub_tangentPredictor_le {q : ℝ → W} {s ds K : ℝ}
    (hq : ∀ t ∈ Set.uIcc s (s + ds), DifferentiableAt ℝ q t)
    (hdq : ∀ t ∈ Set.uIcc s (s + ds), DifferentiableAt ℝ (deriv q) t)
    (hK : ∀ t ∈ Set.uIcc s (s + ds), curveCurvature q t ≤ K) :
    ‖q (s + ds) - tangentPredictor q s ds‖ ≤ (1 / 2 : ℝ) * K * ds ^ 2 :=
  norm_sub_add_smul_le_of_hasDerivAt (fun t ht ↦ (hq t ht).hasDerivAt)
    (fun t ht ↦ (hdq t ht).hasDerivAt) hK

/-- $C^2$ open-interval version of `norm_sub_tangentPredictor_le`: if `U ⊆ ℝ` is open,
`ContDiffOn ℝ 2 q U`, `Set.uIcc s (s + ds) ⊆ U`, and `curveCurvature q t ≤ K` along
`Set.uIcc s (s + ds)`, then `‖q (s + ds) - tangentPredictor q s ds‖ ≤ (1 / 2) * K * ds ^ 2`. -/
theorem norm_sub_tangentPredictor_le_of_contDiffOn {q : ℝ → W} {U : Set ℝ} {s ds K : ℝ}
    (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U) (hsub : Set.uIcc s (s + ds) ⊆ U)
    (hK : ∀ t ∈ Set.uIcc s (s + ds), curveCurvature q t ≤ K) :
    ‖q (s + ds) - tangentPredictor q s ds‖ ≤ (1 / 2 : ℝ) * K * ds ^ 2 := by
  have hd : ContDiffOn ℝ 1 (deriv q) U := hq.deriv_of_isOpen hU (by norm_num)
  exact norm_sub_tangentPredictor_le
    (fun t ht ↦ (hq.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by norm_num))
    (fun t ht ↦ (hd.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt one_ne_zero) hK

/-- Uniform arclength step scaling: partitioning total arclength `sTot` into `N ≠ 0` equal steps
`ds = sTot / N` bounds each step's tangent-predictor error by `sTot ^ 2 * K / (2 * N ^ 2)`. -/
theorem norm_sub_tangentPredictor_div_nat_le {q : ℝ → W} {s sTot K : ℝ} {N : ℕ} (hN : N ≠ 0)
    (hq : ∀ t ∈ Set.uIcc s (s + sTot / (N : ℝ)), DifferentiableAt ℝ q t)
    (hdq : ∀ t ∈ Set.uIcc s (s + sTot / (N : ℝ)), DifferentiableAt ℝ (deriv q) t)
    (hK : ∀ t ∈ Set.uIcc s (s + sTot / (N : ℝ)), curveCurvature q t ≤ K) :
    ‖q (s + sTot / (N : ℝ)) - tangentPredictor q s (sTot / (N : ℝ))‖ ≤
      sTot ^ 2 * K / (2 * (N : ℝ) ^ 2) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  calc ‖q (s + sTot / (N : ℝ)) - tangentPredictor q s (sTot / (N : ℝ))‖
      ≤ (1 / 2 : ℝ) * K * (sTot / (N : ℝ)) ^ 2 := norm_sub_tangentPredictor_le hq hdq hK
    _ = sTot ^ 2 * K / (2 * (N : ℝ) ^ 2) := by field_simp [hNR]

/-- First-order Euler homotopy residual scaling under Lipschitz continuity: if `H (q (s + ds)) = 0`
and `H` is `L`-Lipschitz on `S` containing `q (s + ds)` and `tangentPredictor q s ds`, then
`‖H (tangentPredictor q s ds)‖ ≤ (1 / 2) * L * K * ds ^ 2`. -/
theorem norm_apply_tangentPredictor_le_of_lipschitzOn {V : Type*} [SeminormedAddCommGroup V]
    {H : W → V} {S : Set W} {L : NNReal} {q : ℝ → W} {s ds K : ℝ}
    (hq : ∀ t ∈ Set.uIcc s (s + ds), DifferentiableAt ℝ q t)
    (hdq : ∀ t ∈ Set.uIcc s (s + ds), DifferentiableAt ℝ (deriv q) t)
    (hK : ∀ t ∈ Set.uIcc s (s + ds), curveCurvature q t ≤ K)
    (hH0 : H (q (s + ds)) = 0) (hLip : LipschitzOnWith L H S)
    (hq_mem : q (s + ds) ∈ S) (hpred_mem : tangentPredictor q s ds ∈ S) :
    ‖H (tangentPredictor q s ds)‖ ≤ (1 / 2 : ℝ) * (L : ℝ) * K * ds ^ 2 := by
  have hdist := hLip.dist_le_mul _ hpred_mem _ hq_mem
  rw [dist_eq_norm, hH0, sub_zero, dist_comm, dist_eq_norm] at hdist
  calc ‖H (tangentPredictor q s ds)‖
      ≤ (L : ℝ) * ‖q (s + ds) - tangentPredictor q s ds‖ := hdist
    _ ≤ (L : ℝ) * ((1 / 2 : ℝ) * K * ds ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_sub_tangentPredictor_le hq hdq hK) L.coe_nonneg
    _ = (1 / 2 : ℝ) * (L : ℝ) * K * ds ^ 2 := by ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First-order residual vanishing along a solution curve: if `H (q t) = 0` eventually near `s`,
then `fderiv ℝ H (q s) (deriv q s) = 0`. -/
theorem fderiv_apply_deriv_eq_zero_of_eventually_zero {H : W → V} {q : ℝ → W} {s : ℝ}
    (hH : DifferentiableAt ℝ H (q s)) (hq : DifferentiableAt ℝ q s)
    (hzero : ∀ᶠ t in nhds s, H (q t) = 0) :
    fderiv ℝ H (q s) (deriv q s) = 0 := by
  have hd : HasDerivAt (fun t ↦ H (q t)) (fderiv ℝ H (q s) (deriv q s)) s :=
    hH.hasFDerivAt.comp_hasDerivAt s hq.hasDerivAt
  have hd0 : HasDerivAt (fun t ↦ H (q t)) 0 s :=
    (hasDerivAt_const s (0 : V)).congr_of_eventuallyEq hzero
  exact hd.unique hd0

/-- Twice-differentiated residual bound along `H ∘ q = 0` on an open set `U`: if `‖deriv q s‖ ≤ 1`
and `‖fderiv ℝ (fderiv ℝ H) (q s)‖ ≤ M₂`, then `‖fderiv ℝ H (q s) (deriv (deriv q) s)‖ ≤ M₂`. -/
theorem norm_fderiv_apply_secondDeriv_le {H : W → V} {q : ℝ → W} {U : Set ℝ} {s M₂ : ℝ}
    (hU : IsOpen U) (hs : s ∈ U) (hzero : ∀ t ∈ U, H (q t) = 0)
    (hq : ∀ t ∈ U, DifferentiableAt ℝ q t) (hddq : DifferentiableAt ℝ (deriv q) s)
    (hH : ∀ t ∈ U, DifferentiableAt ℝ H (q t)) (hH2 : DifferentiableAt ℝ (fderiv ℝ H) (q s))
    (hv : ‖deriv q s‖ ≤ 1) (hM₂ : ‖fderiv ℝ (fderiv ℝ H) (q s)‖ ≤ M₂) :
    ‖fderiv ℝ H (q s) (deriv (deriv q) s)‖ ≤ M₂ := by
  have hev : (fun t ↦ fderiv ℝ H (q t) (deriv q t)) =ᶠ[nhds s] fun _ ↦ (0 : V) :=
    Filter.eventually_of_mem (hU.mem_nhds hs) fun t ht ↦
      fderiv_apply_deriv_eq_zero_of_eventually_zero (hH t ht) (hq t ht)
        (Filter.eventually_of_mem (hU.mem_nhds ht) hzero)
  have hd_prod : HasDerivAt (fun t ↦ fderiv ℝ H (q t) (deriv q t))
      ((fderiv ℝ (fderiv ℝ H) (q s) (deriv q s)) (deriv q s) +
        fderiv ℝ H (q s) (deriv (deriv q) s)) s :=
    (hH2.hasFDerivAt.comp_hasDerivAt s (hq s hs).hasDerivAt).clm_apply hddq.hasDerivAt
  have heq : fderiv ℝ H (q s) (deriv (deriv q) s) =
      -((fderiv ℝ (fderiv ℝ H) (q s) (deriv q s)) (deriv q s)) :=
    eq_neg_of_add_eq_zero_right (hd_prod.unique
      ((hasDerivAt_const s (0 : V)).congr_of_eventuallyEq hev))
  have hM₂_nn : 0 ≤ M₂ := le_trans (norm_nonneg _) hM₂
  have hv_sq : ‖deriv q s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (deriv q s)]
  rw [heq, norm_neg]
  calc ‖(fderiv ℝ (fderiv ℝ H) (q s) (deriv q s)) (deriv q s)‖
      ≤ ‖fderiv ℝ (fderiv ℝ H) (q s) (deriv q s)‖ * ‖deriv q s‖ :=
        (fderiv ℝ (fderiv ℝ H) (q s) (deriv q s)).le_opNorm _
    _ ≤ (‖fderiv ℝ (fderiv ℝ H) (q s)‖ * ‖deriv q s‖) * ‖deriv q s‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ H) (q s)).le_opNorm _) (norm_nonneg _)
    _ ≤ (M₂ * ‖deriv q s‖) * ‖deriv q s‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM₂ (norm_nonneg _)) (norm_nonneg _)
    _ = M₂ * ‖deriv q s‖ ^ 2 := by ring
    _ ≤ M₂ * 1 := by gcongr
    _ = M₂ := mul_one M₂

/-- Direct $C^2$ Taylor residual bound along the tangent ray from `q s`: if `H (q s) = 0` and
`fderiv ℝ H (q s) (deriv q s) = 0`, and `H` and `fderiv ℝ H` are differentiable along
`segment ℝ (q s) (tangentPredictor q s ds)` with `‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M₂`, then
`‖H (tangentPredictor q s ds)‖ ≤ (1 / 2) * M₂ * ‖deriv q s‖ ^ 2 * ds ^ 2`. -/
theorem norm_apply_tangentPredictor_le_of_norm_fderiv_fderiv_le {H : W → V} {q : ℝ → W}
    {s ds M₂ : ℝ}
    (hH0 : H (q s) = 0) (hDH0 : fderiv ℝ H (q s) (deriv q s) = 0)
    (hH1 : ∀ x ∈ segment ℝ (q s) (tangentPredictor q s ds), DifferentiableAt ℝ H x)
    (hH2 : ∀ x ∈ segment ℝ (q s) (tangentPredictor q s ds), DifferentiableAt ℝ (fderiv ℝ H) x)
    (hM₂ : ∀ x ∈ segment ℝ (q s) (tangentPredictor q s ds), ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M₂) :
    ‖H (tangentPredictor q s ds)‖ ≤ (1 / 2 : ℝ) * M₂ * ‖deriv q s‖ ^ 2 * ds ^ 2 := by
  let v := deriv q s
  let r : ℝ → W := fun θ ↦ q s + θ • v
  have hr_mem : ∀ θ ∈ Set.uIcc (0 : ℝ) ds, r θ ∈ segment ℝ (q s) (tangentPredictor q s ds) := by
    intro θ hθ
    rcases eq_or_ne ds 0 with rfl | hds
    · simp only [Set.uIcc_self, Set.mem_singleton_iff] at hθ; subst hθ
      simpa only [r, zero_smul, add_zero, tangentPredictor_zero] using
        left_mem_segment ℝ (q s) (q s)
    · refine ⟨1 - θ / ds, θ / ds, ?_, ?_, by ring, ?_⟩
      · rcases le_total 0 ds with hpos | hneg
        · rw [Set.uIcc_of_le hpos] at hθ
          exact sub_nonneg.mpr ((div_le_one (lt_of_le_of_ne hpos hds.symm)).mpr hθ.2)
        · rw [Set.uIcc_of_ge hneg] at hθ
          exact sub_nonneg.mpr ((div_le_one_of_neg (lt_of_le_of_ne hneg hds)).mpr hθ.1)
      · rcases le_total 0 ds with hpos | hneg
        · rw [Set.uIcc_of_le hpos] at hθ; exact div_nonneg hθ.1 hpos
        · rw [Set.uIcc_of_ge hneg] at hθ; exact div_nonneg_of_nonpos hθ.2 hneg
      · simp only [r, tangentPredictor_def, v, smul_add, smul_smul, div_mul_cancel₀ _ hds]
        rw [sub_smul, one_smul]; abel
  have hr_deriv : ∀ θ : ℝ, HasDerivAt r v θ := fun θ ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' θ).smul_const v).const_add (q s)
  let ev : (W →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  have hg : ∀ θ ∈ Set.uIcc (0 : ℝ) ds,
      HasDerivAt (fun t ↦ H (r t)) (fderiv ℝ H (r θ) v) θ := fun θ hθ ↦
    (hH1 (r θ) (hr_mem θ hθ)).hasFDerivAt.comp_hasDerivAt θ (hr_deriv θ)
  have hg₁ : ∀ θ ∈ Set.uIcc (0 : ℝ) ds,
      HasDerivAt (fun t ↦ fderiv ℝ H (r t) v) (fderiv ℝ (fderiv ℝ H) (r θ) v v) θ := fun θ hθ ↦
    ev.hasFDerivAt.comp_hasDerivAt θ
      ((hH2 (r θ) (hr_mem θ hθ)).hasFDerivAt.comp_hasDerivAt θ (hr_deriv θ))
  have hbd : ∀ θ ∈ Set.uIcc (0 : ℝ) ds,
      ‖fderiv ℝ (fderiv ℝ H) (r θ) v v‖ ≤ M₂ * ‖v‖ ^ 2 := fun θ hθ ↦ by
    calc ‖fderiv ℝ (fderiv ℝ H) (r θ) v v‖
        ≤ ‖fderiv ℝ (fderiv ℝ H) (r θ) v‖ * ‖v‖ := (fderiv ℝ (fderiv ℝ H) (r θ) v).le_opNorm v
      _ ≤ (‖fderiv ℝ (fderiv ℝ H) (r θ)‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ H) (r θ)).le_opNorm v) (norm_nonneg v)
      _ ≤ (M₂ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hM₂ (r θ) (hr_mem θ hθ)) (norm_nonneg v)) (norm_nonneg v)
      _ = M₂ * ‖v‖ ^ 2 := by ring
  have hmain := norm_sub_add_smul_le_of_hasDerivAt (s := 0) (ds := ds)
    (by simpa only [zero_add] using hg) (by simpa only [zero_add] using hg₁)
    (by simpa only [zero_add] using hbd)
  have hr0 : r 0 = q s := by simp [r]
  have hrds : r ds = tangentPredictor q s ds := rfl
  rw [zero_add, hrds, hr0, hH0, hDH0, smul_zero, add_zero, sub_zero] at hmain
  linarith

/-- Direct $C^2$ Taylor tangent-ray residual bound under `‖deriv q s‖ ≤ 1` (in particular for
unit-speed curves): `‖H (tangentPredictor q s ds)‖ ≤ (1 / 2) * M₂ * ds ^ 2`. -/
theorem norm_apply_tangentPredictor_le_half_mul_sq_of_norm_deriv_le_one {H : W → V} {q : ℝ → W}
    {s ds M₂ : ℝ}
    (hH0 : H (q s) = 0) (hDH0 : fderiv ℝ H (q s) (deriv q s) = 0) (hv : ‖deriv q s‖ ≤ 1)
    (hH1 : ∀ x ∈ segment ℝ (q s) (tangentPredictor q s ds), DifferentiableAt ℝ H x)
    (hH2 : ∀ x ∈ segment ℝ (q s) (tangentPredictor q s ds), DifferentiableAt ℝ (fderiv ℝ H) x)
    (hM₂ : ∀ x ∈ segment ℝ (q s) (tangentPredictor q s ds), ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M₂) :
    ‖H (tangentPredictor q s ds)‖ ≤ (1 / 2 : ℝ) * M₂ * ds ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂ (q s) (left_mem_segment ℝ _ _))
  have hv_sq : ‖deriv q s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (deriv q s)]
  calc ‖H (tangentPredictor q s ds)‖
      ≤ (1 / 2 : ℝ) * M₂ * ‖deriv q s‖ ^ 2 * ds ^ 2 :=
        norm_apply_tangentPredictor_le_of_norm_fderiv_fderiv_le hH0 hDH0 hH1 hH2 hM₂
    _ ≤ (1 / 2 : ℝ) * M₂ * 1 * ds ^ 2 := by gcongr
    _ = (1 / 2 : ℝ) * M₂ * ds ^ 2 := by ring
end PredictorErrorBounds

/-! ### Curvature--Basin Admissible Predictor Step Size -/

section CurvatureBasinStep
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-coordinate projection of `tangentPredictor` on `WithLp 2 (E × ℝ)` coincides with the
state-space `tangentPredictor` whenever `q` is differentiable at `s`. -/
lemma fst_tangentPredictor_eq {q : ℝ → WithLp 2 (E × ℝ)} {s : ℝ}
    (hq : DifferentiableAt ℝ q s) (ds : ℝ) :
    (WithLp.ofLp (tangentPredictor q s ds)).1 =
      tangentPredictor (fun t ↦ (WithLp.ofLp (q t)).1) s ds := by
  let proj : WithLp 2 (E × ℝ) →L[ℝ] E :=
    (WithLp.fstₗ 2 ℝ E ℝ).mkContinuous 1 fun x ↦ by
      simpa only [one_mul, WithLp.fstₗ_apply] using WithLp.norm_fst_le (x := x)
  exact map_tangentPredictor proj hq ds

/-- Second-coordinate projection of `tangentPredictor` on `WithLp 2 (E × ℝ)` coincides with the
parameter-space `tangentPredictor` whenever `q` is differentiable at `s`. -/
lemma snd_tangentPredictor_eq {q : ℝ → WithLp 2 (E × ℝ)} {s : ℝ}
    (hq : DifferentiableAt ℝ q s) (ds : ℝ) :
    (WithLp.ofLp (tangentPredictor q s ds)).2 =
      tangentPredictor (fun t ↦ (WithLp.ofLp (q t)).2) s ds := by
  let proj : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
    (WithLp.sndₗ 2 ℝ E ℝ).mkContinuous 1 fun x ↦ by
      simpa only [one_mul, WithLp.sndₗ_apply] using WithLp.norm_snd_le (x := x)
  exact map_tangentPredictor proj hq ds

/-- State-space projection from `WithLp 2 (E × ℝ)` is $1$-Lipschitz, so the state predictor error
never exceeds the full Euclidean product predictor error. -/
theorem norm_fst_sub_tangentPredictor_le_norm_sub (q : ℝ → WithLp 2 (E × ℝ)) (s ds : ℝ) :
    ‖(WithLp.ofLp (q (s + ds))).1 - (WithLp.ofLp (tangentPredictor q s ds)).1‖ ≤
      ‖q (s + ds) - tangentPredictor q s ds‖ :=
  WithLp.norm_fst_le (x := q (s + ds) - tangentPredictor q s ds)

/-- State-space predictor error bound along a curve `q : ℝ → WithLp 2 (E × ℝ)` with curvature at
most `K`: `‖X(s + ds) - X_pred(s, ds)‖ ≤ (1 / 2) * K * ds ^ 2`. -/
theorem norm_fst_sub_tangentPredictor_le {q : ℝ → WithLp 2 (E × ℝ)} {s ds K : ℝ}
    (hq : ∀ t ∈ Set.uIcc s (s + ds), DifferentiableAt ℝ q t)
    (hdq : ∀ t ∈ Set.uIcc s (s + ds), DifferentiableAt ℝ (deriv q) t)
    (hK : ∀ t ∈ Set.uIcc s (s + ds), curveCurvature q t ≤ K) :
    ‖(WithLp.ofLp (q (s + ds))).1 - (WithLp.ofLp (tangentPredictor q s ds)).1‖ ≤
      (1 / 2 : ℝ) * K * ds ^ 2 :=
  (norm_fst_sub_tangentPredictor_le_norm_sub q s ds).trans
    (norm_sub_tangentPredictor_le hq hdq hK)

/-- Curvature--basin admissible predictor step theorem: along a curve `q : ℝ → WithLp 2 (E × ℝ)`
whose curvature on `Set.uIcc s (s + ds)` is bounded by `K > 0`, any step size satisfying
`|ds| ≤ √(2 ρ / K)` (`0 ≤ ρ`) keeps the predicted state `(ofLp (tangentPredictor q s ds)).1` inside
the closed corrector convergence ball `Metric.closedBall (ofLp (q (s + ds))).1 ρ`. -/
theorem fst_tangentPredictor_mem_closedBall {q : ℝ → WithLp 2 (E × ℝ)} {s ds K ρ : ℝ}
    (hK_pos : 0 < K) (hρ : 0 ≤ ρ) (hds : |ds| ≤ Real.sqrt (2 * ρ / K))
    (hq : ∀ t ∈ Set.uIcc s (s + ds), DifferentiableAt ℝ q t)
    (hdq : ∀ t ∈ Set.uIcc s (s + ds), DifferentiableAt ℝ (deriv q) t)
    (hK : ∀ t ∈ Set.uIcc s (s + ds), curveCurvature q t ≤ K) :
    (WithLp.ofLp (tangentPredictor q s ds)).1 ∈
      Metric.closedBall (WithLp.ofLp (q (s + ds))).1 ρ := by
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  have hsq : ds ^ 2 ≤ 2 * ρ / K := by
    calc ds ^ 2 = |ds| ^ 2 := (sq_abs ds).symm
      _ ≤ (Real.sqrt (2 * ρ / K)) ^ 2 := pow_le_pow_left₀ (abs_nonneg ds) hds 2
      _ = 2 * ρ / K := Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hρ) hK_pos.le)
  calc ‖(WithLp.ofLp (q (s + ds))).1 - (WithLp.ofLp (tangentPredictor q s ds)).1‖
      ≤ (1 / 2 : ℝ) * K * ds ^ 2 := norm_fst_sub_tangentPredictor_le hq hdq hK
    _ ≤ (1 / 2 : ℝ) * K * (2 * ρ / K) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hK_pos.le)
    _ = ρ := by field_simp [hK_pos.ne']

/-- $C^2$ open-interval version of `fst_tangentPredictor_mem_closedBall`. -/
theorem fst_tangentPredictor_mem_closedBall_of_contDiffOn
    {q : ℝ → WithLp 2 (E × ℝ)} {U : Set ℝ} {s ds K ρ : ℝ}
    (hU : IsOpen U) (hq : ContDiffOn ℝ 2 q U) (hsub : Set.uIcc s (s + ds) ⊆ U)
    (hK_pos : 0 < K) (hρ : 0 ≤ ρ) (hds : |ds| ≤ Real.sqrt (2 * ρ / K))
    (hK : ∀ t ∈ Set.uIcc s (s + ds), curveCurvature q t ≤ K) :
    (WithLp.ofLp (tangentPredictor q s ds)).1 ∈
      Metric.closedBall (WithLp.ofLp (q (s + ds))).1 ρ := by
  have hd : ContDiffOn ℝ 1 (deriv q) U := hq.deriv_of_isOpen hU (by norm_num)
  exact fst_tangentPredictor_mem_closedBall hK_pos hρ hds
    (fun t ht ↦ (hq.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by norm_num))
    (fun t ht ↦ (hd.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt one_ne_zero) hK

/-- Uniform step-count bound from curvature `K > 0` and basin radius `ρ > 0`: if `N ≠ 0` satisfies
`⌈sTot * √(K / (2 * ρ))⌉₊ ≤ N` for `0 ≤ sTot`, then the uniform step `sTot / N` obeys the
admissible step bound `|sTot / N| ≤ √(2 * ρ / K)`. -/
theorem abs_div_nat_le_sqrt_of_ceil_le {sTot K ρ : ℝ} {N : ℕ}
    (hsTot : 0 ≤ sTot) (hK_pos : 0 < K) (hρ_pos : 0 < ρ) (hN : N ≠ 0)
    (hceil : Nat.ceil (sTot * Real.sqrt (K / (2 * ρ))) ≤ N) :
    |sTot / (N : ℝ)| ≤ Real.sqrt (2 * ρ / K) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [abs_of_nonneg (div_nonneg hsTot hN_pos.le), div_le_iff₀ hN_pos]
  have hle_N : sTot * Real.sqrt (K / (2 * ρ)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
  have hsqrt_pos : 0 < Real.sqrt (K / (2 * ρ)) :=
    Real.sqrt_pos.mpr (div_pos hK_pos (mul_pos two_pos hρ_pos))
  have hprod : Real.sqrt (K / (2 * ρ)) * Real.sqrt (2 * ρ / K) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hK_pos.le (mul_nonneg zero_le_two hρ_pos.le))]
    have h1 : K / (2 * ρ) * (2 * ρ / K) = 1 := by field_simp [hK_pos.ne', hρ_pos.ne']
    rw [h1, Real.sqrt_one]
  calc sTot = sTot * (Real.sqrt (K / (2 * ρ)) * Real.sqrt (2 * ρ / K)) := by rw [hprod, mul_one]
    _ = (sTot * Real.sqrt (K / (2 * ρ))) * Real.sqrt (2 * ρ / K) := by ring
    _ ≤ (N : ℝ) * Real.sqrt (2 * ρ / K) :=
        mul_le_mul_of_nonneg_right hle_N (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * ρ / K) * (N : ℝ) := mul_comm _ _
end CurvatureBasinStep

/-! ### Affine-Line vs. Circular-Arc Curvature Benchmarks -/

section CurvatureBenchmarks

section AffineLine
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Parameterized affine line `q(s) = q₀ + s • v` in a real normed space `W`. -/
def affineLine (q₀ v : W) (s : ℝ) : W := q₀ + s • v

lemma affineLine_def (q₀ v : W) (s : ℝ) : affineLine q₀ v s = q₀ + s • v := by rfl

@[simp, grind =] lemma affineLine_zero (q₀ v : W) : affineLine q₀ v 0 = q₀ := by
  simp only [affineLine_def, zero_smul, add_zero]

lemma hasDerivAt_affineLine (q₀ v : W) (s : ℝ) : HasDerivAt (affineLine q₀ v) v s := by
  rw [show affineLine q₀ v = fun x ↦ q₀ + x • v from rfl]
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add q₀

@[simp, grind =] lemma deriv_affineLine (q₀ v : W) (s : ℝ) : deriv (affineLine q₀ v) s = v :=
  (hasDerivAt_affineLine q₀ v s).deriv

/-- Every unit-direction affine line (`‖v‖ = 1`) is unit-speed on any subset `I ⊆ ℝ`. -/
theorem isUnitSpeedOn_affineLine (q₀ : W) {v : W} (hv : ‖v‖ = 1) (I : Set ℝ) :
    IsUnitSpeedOn (affineLine q₀ v) I :=
  fun s _ ↦ ⟨(hasDerivAt_affineLine q₀ v s).differentiableAt, by rw [deriv_affineLine, hv]⟩

/-- Every affine line has identically zero curvature `curveCurvature (affineLine q₀ v) s = 0`. -/
@[simp, grind =] theorem curveCurvature_affineLine (q₀ v : W) (s : ℝ) :
    curveCurvature (affineLine q₀ v) s = 0 := by
  have hd : deriv (affineLine q₀ v) = fun _ ↦ v := funext (deriv_affineLine q₀ v)
  rw [curveCurvature_def, hd, deriv_const, norm_zero]

/-- On any affine line, the first-order Euler tangent predictor is exact at all step sizes `ds`. -/
@[simp, grind =] theorem tangentPredictor_affineLine_exact (q₀ v : W) (s ds : ℝ) :
    tangentPredictor (affineLine q₀ v) s ds = affineLine q₀ v (s + ds) := by
  rw [tangentPredictor_def, deriv_affineLine, affineLine_def, affineLine_def, add_smul, add_assoc]

/-- Equivalently, the state-space predictor error along an affine line vanishes identically. -/
theorem sub_tangentPredictor_affineLine_eq_zero (q₀ v : W) (s ds : ℝ) :
    affineLine q₀ v (s + ds) - tangentPredictor (affineLine q₀ v) s ds = 0 := by
  rw [tangentPredictor_affineLine_exact, sub_self]
end AffineLine

section CircleArc

/-- Arclength-parameterized circular arc `q_R(s) = (R cos(s / R), R sin(s / R))` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleArc (R s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![R * Real.cos (s / R), R * Real.sin (s / R)]

lemma circleArc_def (R s : ℝ) :
    circleArc R s = WithLp.toLp 2 ![R * Real.cos (s / R), R * Real.sin (s / R)] := by rfl

@[simp, grind =] lemma circleArc_zero (R : ℝ) : circleArc R 0 = WithLp.toLp 2 ![R, 0] := by
  simp [circleArc_def]

private lemma hasDerivAt_circleArc {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    HasDerivAt (circleArc R) (WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)]) s := by
  have hpi : HasDerivAt (fun t : ℝ ↦ ![R * Real.cos (t / R), R * Real.sin (t / R)])
      ![-Real.sin (s / R), Real.cos (s / R)] s := by
    rw [hasDerivAt_pi]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      convert (((hasDerivAt_id' s).div_const R).cos).const_mul R using 1; field_simp [hR]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      convert (((hasDerivAt_id' s).div_const R).sin).const_mul R using 1; field_simp [hR]
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt s hpi

private lemma deriv_circleArc_eq {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    deriv (circleArc R) s = WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)] :=
  (hasDerivAt_circleArc hR s).deriv

private lemma hasDerivAt_deriv_circleArc {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    HasDerivAt (deriv (circleArc R))
      (WithLp.toLp 2 ![-R⁻¹ * Real.cos (s / R), -R⁻¹ * Real.sin (s / R)]) s := by
  rw [funext (deriv_circleArc_eq hR)]
  have hpi : HasDerivAt (fun t : ℝ ↦ ![-Real.sin (t / R), Real.cos (t / R)])
      ![-R⁻¹ * Real.cos (s / R), -R⁻¹ * Real.sin (s / R)] s := by
    rw [hasDerivAt_pi]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero]
      convert (((hasDerivAt_id' s).div_const R).sin).neg using 1; field_simp [hR]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      convert ((hasDerivAt_id' s).div_const R).cos using 1; field_simp [hR]
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt s hpi

/-- For every positive radius `R > 0`, `circleArc R` is unit-speed on any subset `I ⊆ ℝ`. -/
theorem isUnitSpeedOn_circleArc {R : ℝ} (hR : 0 < R) (I : Set ℝ) :
    IsUnitSpeedOn (circleArc R) I := by
  intro s _
  refine ⟨(hasDerivAt_circleArc hR.ne' s).differentiableAt, ?_⟩
  rw [deriv_circleArc_eq hR.ne']
  have hsq : ‖(WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)] :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    exact Real.sin_sq_add_cos_sq (s / R)
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)] :
    EuclideanSpace ℝ (Fin 2))]

/-- For every positive radius `R > 0`, `circleArc R` has constant curvature `R⁻¹`. -/
theorem curveCurvature_circleArc {R : ℝ} (hR : 0 < R) (s : ℝ) :
    curveCurvature (circleArc R) s = R⁻¹ := by
  rw [curveCurvature_def, (hasDerivAt_deriv_circleArc hR.ne' s).deriv]
  have hsq : ‖(WithLp.toLp 2 ![-R⁻¹ * Real.cos (s / R), -R⁻¹ * Real.sin (s / R)] :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (R⁻¹) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    calc (-R⁻¹ * Real.cos (s / R)) ^ 2 + (-R⁻¹ * Real.sin (s / R)) ^ 2
        = (R⁻¹) ^ 2 * (Real.cos (s / R) ^ 2 + Real.sin (s / R) ^ 2) := by ring
      _ = (R⁻¹) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (R⁻¹) ^ 2 := mul_one _
  have hpos : 0 < R⁻¹ := inv_pos.mpr hR
  nlinarith [norm_nonneg (WithLp.toLp 2 ![-R⁻¹ * Real.cos (s / R), -R⁻¹ * Real.sin (s / R)] :
    EuclideanSpace ℝ (Fin 2))]

/-- Strict positivity of `curveCurvature (circleArc R)` for `R > 0`, strictly separating curved
continuation paths from zero-curvature affine lines. -/
theorem curveCurvature_circleArc_pos {R : ℝ} (hR : 0 < R) (s : ℝ) :
    0 < curveCurvature (circleArc R) s := by
  rw [curveCurvature_circleArc hR]; exact inv_pos.mpr hR
end CircleArc

end CurvatureBenchmarks

end PaperLib.NumericalAnalysis.HomotopyContinuation
