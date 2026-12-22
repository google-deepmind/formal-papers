module

public import PaperLib.Geometry.Lie.Exponential.Basic
public import PaperLib.Geometry.Lie.Exponential.Differentials
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basis
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Module.Dual.Functoriality
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
public import TauCeti.Geometry.Manifold.Algebra.TypeTags
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Lie.Exponential.BCH.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Asymptotic Expansions, BCH Remainder, Strong-Dual Expansions, and Concrete Witnesses

This module develops asymptotic Taylor expansions (`=O[𝓝 0]`) for the left- and right-trivialized
differentials `leftDexp`, `rightDexp`, their inverses `leftDexpInv`, `rightDexpInv`, and the
adjoint exponential `AdCLM (lieExp ·)`, proves the sharp multiplicative second-order
Baker--Campbell--Hausdorff remainder estimate `O(‖A‖ * ‖B‖ * (‖A‖ + ‖B‖))` near `(0, 0)`, lifts the
operator expansions along `ContinuousLinearMap.precomp ℝ` to `StrongDual ℝ`, and instantiates the
theory on both an abelian Lie group (`Multiplicative ℝ`) and a non-abelian Lie group (`GL₂(ℝ)`)
under standard Lean axioms.

## Main declarations

* `LeftInvariantDerivation.isBigO_leftDexp_sub_linear`,
  `LeftInvariantDerivation.isBigO_rightDexp_sub_linear`,
  `LeftInvariantDerivation.isBigO_leftDexpInv_sub_linear`,
  `LeftInvariantDerivation.isBigO_rightDexpInv_sub_linear`: second- and third-order asymptotic
  expansions of `leftDexp`, `rightDexp`, `leftDexpInv`, `rightDexpInv`, and `AdCLM (lieExp ·)`.
* `LeftInvariantDerivation.exists_norm_lieLog_lieExp_mul_lieExp_sub_bch_le`,
  `LeftInvariantDerivation.isBigO_lieLog_lieExp_mul_lieExp_sub_bch`: multiplicative second-order
  Baker--Campbell--Hausdorff remainder bound
  `‖lieLog (lieExp A * lieExp B) - (A + B + 2⁻¹ • ⁅A, B⁆)‖ ≤ C * ‖A‖ * ‖B‖ * (‖A‖ + ‖B‖)`.
* `LeftInvariantDerivation.precomp_AdCLM_inv_apply`,
  `LeftInvariantDerivation.isBigO_precomp_rightDexpInv_sub_linear`,
  `LeftInvariantDerivation.isBigO_precomp_AdCLM_lieExp_sub_linear`,
  `LeftInvariantDerivation.isBigO_precomp_coadjoint_lieExp_sub_linear`,
  `LeftInvariantDerivation.isBigO_precomp_AdCLM_lieExp_comp_rightDexpInv_sub_linear`,
  `LeftInvariantDerivation.isBigO_precomp_AdCLM_lieExp_comp_rightDexpInv_prod_sub_linear`:
  strong-dual expansions and coadjoint compatibility.
* `LeftInvariantDerivation.multiplicative_real_witness`,
  `LeftInvariantDerivation.gl2_real_witness`: nontrivial abelian and non-abelian concrete
  witnesses.

## References

* Minghang Du, François Gay-Balmaz, Tianzhi Li, Donghua Shi, *Stochastic Geometrically Exact
  Beams: Continuous-Time Geometric Principles and Variational Discretizations*, arXiv:2610.14717
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Manifold Topology
open scoped ContDiff Manifold

namespace LeftInvariantDerivation

open NormedSpace TauCeti TauCeti.Lie

/-! ### 1. Asymptotic expansions and second-order BCH remainder -/

section AsymptoticExpansions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] TauCeti.normedAlgebraRatOfReal

local instance instFiniteDimensionalLeftInvDerivExpAsymp :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

local instance instCompleteSpaceLeftInvDerivExpAsymp :
    CompleteSpace (LeftInvariantDerivation I G) :=
  FiniteDimensional.completeSpace ℝ _

private lemma isBigO_norm_adCLM_one :
    ((fun a : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G ↦ ‖a‖) ∘
        adCLM I G) =O[𝓝 0]
      fun X : LeftInvariantDerivation I G ↦ ‖X‖ := by
  refine isBigO_iff.2 ⟨‖adCLM I G‖, Filter.Eventually.of_forall fun X ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
  exact (adCLM I G).le_opNorm X

private lemma isBigO_norm_adCLM_pow (k : ℕ) :
    (fun X : LeftInvariantDerivation I G ↦ ‖adCLM I G X‖ ^ k) =O[𝓝 0]
      fun X : LeftInvariantDerivation I G ↦ ‖X‖ ^ k := by
  refine isBigO_iff.2 ⟨‖adCLM I G‖ ^ k, Filter.Eventually.of_forall fun X ↦ ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((adCLM I G).le_opNorm X) k

private lemma tendsto_adCLM_zero :
    Tendsto (adCLM (I := I) (G := G)) (𝓝 0) (𝓝 0) := by
  simpa using (adCLM I G).continuous.tendsto 0

/-- First-order Taylor estimate at `0`: `leftDexp X - 1 = O(‖X‖)`. -/
theorem isBigO_leftDexp_sub_one :
    (fun X : LeftInvariantDerivation I G ↦ leftDexp X - 1) =O[𝓝 0] fun X ↦ ‖X‖ := by
  have h := (NormedSpace.isBigO_oneSubExpNegDivSelf_sub_one (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← leftDexp_def] using
    h.trans (isBigO_norm_adCLM_one (I := I) (G := G))

/-- Second-order Taylor estimate at `0`: `leftDexp X - (1 - 2⁻¹ • ad X) = O(‖X‖ ^ 2)`. -/
theorem isBigO_leftDexp_sub_linear :
    (fun X : LeftInvariantDerivation I G ↦
      leftDexp X - (1 - (2⁻¹ : ℝ) • adCLM I G X)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 2 := by
  have h := (NormedSpace.isBigO_oneSubExpNegDivSelf_sub_linear (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← leftDexp_def] using
    h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 2)

/-- Third-order Taylor estimate at `0`:
`leftDexp X - (1 - 2⁻¹ • ad X + 6⁻¹ • (ad X) ^ 2) = O(‖X‖ ^ 3)`. -/
theorem isBigO_leftDexp_sub_quadratic :
    (fun X : LeftInvariantDerivation I G ↦
      leftDexp X - (1 - (2⁻¹ : ℝ) • adCLM I G X + (6⁻¹ : ℝ) • (adCLM I G X) ^ 2)) =O[𝓝 0]
      fun X ↦ ‖X‖ ^ 3 := by
  have h := (NormedSpace.isBigO_oneSubExpNegDivSelf_sub_quadratic (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← leftDexp_def] using
    h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 3)

/-- First-order Taylor estimate at `0`: `rightDexp X - 1 = O(‖X‖)`. -/
theorem isBigO_rightDexp_sub_one :
    (fun X : LeftInvariantDerivation I G ↦ rightDexp X - 1) =O[𝓝 0] fun X ↦ ‖X‖ := by
  have h := (NormedSpace.isBigO_oneSubExpNegDivSelf_neg_sub_one (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← rightDexp_def] using
    h.trans (isBigO_norm_adCLM_one (I := I) (G := G))

/-- Second-order Taylor estimate at `0`: `rightDexp X - (1 + 2⁻¹ • ad X) = O(‖X‖ ^ 2)`. -/
theorem isBigO_rightDexp_sub_linear :
    (fun X : LeftInvariantDerivation I G ↦
      rightDexp X - (1 + (2⁻¹ : ℝ) • adCLM I G X)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 2 := by
  have h := (NormedSpace.isBigO_oneSubExpNegDivSelf_neg_sub_linear (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← rightDexp_def] using
    h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 2)

/-- Third-order Taylor estimate at `0`:
`rightDexp X - (1 + 2⁻¹ • ad X + 6⁻¹ • (ad X) ^ 2) = O(‖X‖ ^ 3)`. -/
theorem isBigO_rightDexp_sub_quadratic :
    (fun X : LeftInvariantDerivation I G ↦
      rightDexp X - (1 + (2⁻¹ : ℝ) • adCLM I G X + (6⁻¹ : ℝ) • (adCLM I G X) ^ 2)) =O[𝓝 0]
      fun X ↦ ‖X‖ ^ 3 := by
  have h := (NormedSpace.isBigO_oneSubExpNegDivSelf_neg_sub_quadratic (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← rightDexp_def] using
    h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 3)

/-- First-order Taylor estimate at `0`: `leftDexpInv X - 1 = O(‖X‖)`. -/
theorem isBigO_leftDexpInv_sub_one :
    (fun X : LeftInvariantDerivation I G ↦ leftDexpInv X - 1) =O[𝓝 0] fun X ↦ ‖X‖ := by
  have h := (NormedSpace.isBigO_ringInverse_oneSubExpNegDivSelf_sub_one (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← leftDexp_def, ← leftDexpInv_def] using
    h.trans (isBigO_norm_adCLM_one (I := I) (G := G))

/-- Second-order Taylor estimate at `0`: `leftDexpInv X - (1 + 2⁻¹ • ad X) = O(‖X‖ ^ 2)`. -/
theorem isBigO_leftDexpInv_sub_linear :
    (fun X : LeftInvariantDerivation I G ↦
      leftDexpInv X - (1 + (2⁻¹ : ℝ) • adCLM I G X)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 2 := by
  have h := (NormedSpace.isBigO_ringInverse_oneSubExpNegDivSelf_sub_linear (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← leftDexp_def, ← leftDexpInv_def] using
    h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 2)

/-- Third-order Taylor estimate at `0`:
`leftDexpInv X - (1 + 2⁻¹ • ad X + 12⁻¹ • (ad X) ^ 2) = O(‖X‖ ^ 3)`. -/
theorem isBigO_leftDexpInv_sub_quadratic :
    (fun X : LeftInvariantDerivation I G ↦
      leftDexpInv X - (1 + (2⁻¹ : ℝ) • adCLM I G X + (12⁻¹ : ℝ) • (adCLM I G X) ^ 2)) =O[𝓝 0]
      fun X ↦ ‖X‖ ^ 3 := by
  have h := (NormedSpace.isBigO_ringInverse_oneSubExpNegDivSelf_sub_quadratic (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← leftDexp_def, ← leftDexpInv_def] using
    h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 3)

/-- First-order Taylor estimate at `0`: `rightDexpInv X - 1 = O(‖X‖)`. -/
theorem isBigO_rightDexpInv_sub_one :
    (fun X : LeftInvariantDerivation I G ↦ rightDexpInv X - 1) =O[𝓝 0] fun X ↦ ‖X‖ := by
  have h := (NormedSpace.isBigO_ringInverse_oneSubExpNegDivSelf_neg_sub_one (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← rightDexp_def, ← rightDexpInv_def] using
    h.trans (isBigO_norm_adCLM_one (I := I) (G := G))

/-- Second-order Taylor estimate at `0`: `rightDexpInv X - (1 - 2⁻¹ • ad X) = O(‖X‖ ^ 2)`. -/
theorem isBigO_rightDexpInv_sub_linear :
    (fun X : LeftInvariantDerivation I G ↦
      rightDexpInv X - (1 - (2⁻¹ : ℝ) • adCLM I G X)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 2 := by
  have h := (NormedSpace.isBigO_ringInverse_oneSubExpNegDivSelf_neg_sub_linear (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← rightDexp_def, ← rightDexpInv_def] using
    h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 2)

/-- Third-order Taylor estimate at `0`:
`rightDexpInv X - (1 - 2⁻¹ • ad X + 12⁻¹ • (ad X) ^ 2) = O(‖X‖ ^ 3)`. -/
theorem isBigO_rightDexpInv_sub_quadratic :
    (fun X : LeftInvariantDerivation I G ↦
      rightDexpInv X - (1 - (2⁻¹ : ℝ) • adCLM I G X + (12⁻¹ : ℝ) • (adCLM I G X) ^ 2)) =O[𝓝 0]
      fun X ↦ ‖X‖ ^ 3 := by
  have h := (NormedSpace.isBigO_ringInverse_oneSubExpNegDivSelf_neg_sub_quadratic (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  simpa only [Function.comp_def, ← rightDexp_def, ← rightDexpInv_def] using
    h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 3)

/-- First-order Taylor estimate at `0`: `AdCLM (lieExp X) - 1 = O(‖X‖)`. -/
theorem isBigO_AdCLM_lieExp_sub_one :
    (fun X : LeftInvariantDerivation I G ↦
      AdCLM I (lieExp (I := I) X) - 1) =O[𝓝 0] fun X ↦ ‖X‖ := by
  have h := (NormedSpace.isBigO_exp_sub_one (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  refine (h.trans (isBigO_norm_adCLM_one (I := I) (G := G))).congr'
    (Filter.Eventually.of_forall fun X ↦ ?_) EventuallyEq.rfl
  simp [AdCLM_lieExp]

/-- Second-order Taylor estimate at `0`: `AdCLM (lieExp X) - (1 + ad X) = O(‖X‖ ^ 2)`. -/
theorem isBigO_AdCLM_lieExp_sub_linear :
    (fun X : LeftInvariantDerivation I G ↦
      AdCLM I (lieExp (I := I) X) - (1 + adCLM I G X)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 2 := by
  have h := (NormedSpace.isBigO_exp_sub_linear (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  refine (h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 2)).congr'
    (Filter.Eventually.of_forall fun X ↦ ?_) EventuallyEq.rfl
  simp [AdCLM_lieExp]

/-- Third-order Taylor estimate at `0`:
`AdCLM (lieExp X) - (1 + ad X + 2⁻¹ • (ad X) ^ 2) = O(‖X‖ ^ 3)`. -/
theorem isBigO_AdCLM_lieExp_sub_quadratic :
    (fun X : LeftInvariantDerivation I G ↦
      AdCLM I (lieExp (I := I) X) -
        (1 + adCLM I G X + (2⁻¹ : ℝ) • (adCLM I G X) ^ 2)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 3 := by
  have h := (NormedSpace.isBigO_exp_sub_quadratic ℝ (A :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp_tendsto
    (tendsto_adCLM_zero (I := I) (G := G))
  refine (h.trans (isBigO_norm_adCLM_pow (I := I) (G := G) 3)).congr'
    (Filter.Eventually.of_forall fun X ↦ ?_) EventuallyEq.rfl
  simp [AdCLM_lieExp]

/-- Second-order Taylor estimate at `0`: `AdCLM (lieExp (-X)) - (1 - ad X) = O(‖X‖ ^ 2)`. -/
theorem isBigO_AdCLM_lieExp_neg_sub_linear :
    (fun X : LeftInvariantDerivation I G ↦
      AdCLM I (lieExp (I := I) (-X)) - (1 - adCLM I G X)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 2 := by
  have h := (isBigO_AdCLM_lieExp_sub_linear (I := I) (G := G)).comp_tendsto
    (by simpa using (continuous_neg.continuousAt (x := (0 : LeftInvariantDerivation I G))).tendsto)
  refine h.congr' (Filter.Eventually.of_forall fun X ↦ ?_)
    (Filter.Eventually.of_forall fun X ↦ ?_)
  · simp [map_neg, sub_eq_add_neg]
  · simp only [Function.comp_def, norm_neg]

/-- Third-order Taylor estimate at `0`:
`AdCLM (lieExp (-X)) - (1 - ad X + 2⁻¹ • (ad X) ^ 2) = O(‖X‖ ^ 3)`. -/
theorem isBigO_AdCLM_lieExp_neg_sub_quadratic :
    (fun X : LeftInvariantDerivation I G ↦
      AdCLM I (lieExp (I := I) (-X)) -
        (1 - adCLM I G X + (2⁻¹ : ℝ) • (adCLM I G X) ^ 2)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 3 := by
  have h := (isBigO_AdCLM_lieExp_sub_quadratic (I := I) (G := G)).comp_tendsto
    (by simpa using (continuous_neg.continuousAt (x := (0 : LeftInvariantDerivation I G))).tendsto)
  refine h.congr' (Filter.Eventually.of_forall fun X ↦ ?_)
    (Filter.Eventually.of_forall fun X ↦ ?_)
  · simp [map_neg, sub_eq_add_neg, add_assoc]
  · simp only [Function.comp_def, norm_neg]

/-- Second-order Taylor estimate at `0`:
`rightDexpInv X ∘ AdCLM (lieExp X) - (1 + 2⁻¹ • ad X) = O(‖X‖ ^ 2)`. -/
theorem isBigO_rightDexpInv_comp_AdCLM_lieExp_sub_linear :
    (fun X : LeftInvariantDerivation I G ↦
      (rightDexpInv X).comp (AdCLM I (lieExp (I := I) X)) -
        (1 + (2⁻¹ : ℝ) • adCLM I G X)) =O[𝓝 0] fun X ↦ ‖X‖ ^ 2 := by
  simpa only [rightDexpInv_comp_AdCLM_lieExp] using
    isBigO_leftDexpInv_sub_linear (I := I) (G := G)

private lemma exists_norm_le_mul_norm_of_contDiffAt_two
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V × V → W} (hg : ContDiffAt ℝ 2 g (0, 0))
    (hx0 : ∀ x, g (x, 0) = 0) (h0y : ∀ᶠ y in 𝓝 (0 : V), g (0, y) = 0) :
    ∃ r > 0, ∃ K : ℝ, 0 ≤ K ∧
      ∀ x ∈ Metric.closedBall (0 : V) r, ∀ y ∈ Metric.closedBall (0 : V) r,
        ‖g (x, y)‖ ≤ K * ‖x‖ * ‖y‖ := by
  let ψ : V × V → V →L[ℝ] W := fun q ↦ (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ V V)
  have hψ1 : ContDiffAt ℝ 1 ψ (0, 0) :=
    (hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_comp contDiffAt_const
  have hev_prod : ∀ᶠ q in 𝓝 ((0, 0) : V × V), DifferentiableAt ℝ g q ∧ ContDiffAt ℝ 1 ψ q :=
    ((hg.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)).and
      (hψ1.eventually (by norm_num))
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := Metric.mem_nhds_iff.mp hev_prod
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := Metric.mem_nhds_iff.mp h0y
  let R : ℝ := min R₁ R₂
  have hR_pos : 0 < R := lt_min hR₁_pos hR₂_pos
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hrR : r < R := half_lt_self hR_pos
  have hsub1 : Metric.closedBall ((0, 0) : V × V) r ⊆ Metric.ball (0, 0) R₁ :=
    (Metric.closedBall_subset_ball hrR).trans (Metric.ball_subset_ball (min_le_left _ _))
  have hcont_dψ : ContinuousOn (fderiv ℝ ψ) (Metric.closedBall ((0, 0) : V × V) r) :=
    fun q hq ↦ ((hR₁ (hsub1 hq)).2.continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨q₀, _, hq₀⟩ := (isCompact_closedBall ((0, 0) : V × V) r).exists_isMaxOn
    ⟨(0, 0), Metric.mem_closedBall_self hr_pos.le⟩ hcont_dψ.norm
  let K : ℝ := ‖fderiv ℝ ψ q₀‖
  have hK_nonneg : 0 ≤ K := norm_nonneg _
  refine ⟨r, hr_pos, K, hK_nonneg, fun x hx y hy ↦ ?_⟩
  have hmemS : ∀ u ∈ Metric.closedBall (0 : V) r, ∀ v ∈ Metric.closedBall (0 : V) r,
      (u, v) ∈ Metric.closedBall ((0, 0) : V × V) r := fun u hu v hv ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (Metric.mem_closedBall.mp hu) (Metric.mem_closedBall.mp hv)
  have hψ_zero : ∀ u ∈ Metric.closedBall (0 : V) r, ψ (u, 0) = 0 := fun u hu ↦ by
    have hd : DifferentiableAt ℝ g (u, 0) :=
      (hR₁ (hsub1 (hmemS u hu 0 (Metric.mem_closedBall_self hr_pos.le)))).1
    have hslice := (TauCeti.fderiv_slice_left hd).symm
    have hconst : (fun z : V ↦ g (z, 0)) = Function.const V (0 : W) := funext hx0
    rw [hconst, fderiv_const, Pi.zero_apply] at hslice
    exact hslice
  have hψ_bound : ∀ u ∈ Metric.closedBall (0 : V) r, ∀ v ∈ Metric.closedBall (0 : V) r,
      ‖ψ (u, v)‖ ≤ K * ‖v‖ := fun u hu v hv ↦ by
    have hdiff_v : ∀ z ∈ Metric.closedBall (0 : V) r,
        DifferentiableAt ℝ (fun z ↦ ψ (u, z)) z := fun z hz ↦
      ((hR₁ (hsub1 (hmemS u hu z hz))).2.differentiableAt (by norm_num)).comp z
        (differentiableAt_const u |>.prodMk differentiableAt_id)
    have hnorm_v : ∀ z ∈ Metric.closedBall (0 : V) r,
        ‖fderiv ℝ (fun z ↦ ψ (u, z)) z‖ ≤ K := fun z hz ↦ by
      have hmem := hmemS u hu z hz
      have hd : DifferentiableAt ℝ ψ (u, z) :=
        (hR₁ (hsub1 hmem)).2.differentiableAt (by norm_num)
      rw [TauCeti.fderiv_slice_right hd]
      refine ContinuousLinearMap.opNorm_le_bound _ hK_nonneg fun w ↦ ?_
      calc ‖fderiv ℝ ψ (u, z) (0, w)‖
          ≤ ‖fderiv ℝ ψ (u, z)‖ * ‖((0 : V), w)‖ := (fderiv ℝ ψ (u, z)).le_opNorm (0, w)
        _ ≤ K * ‖w‖ := by
            have h1 : ‖fderiv ℝ ψ (u, z)‖ ≤ K := isMaxOn_iff.mp hq₀ (u, z) hmem
            have h2 : ‖((0 : V), w)‖ = ‖w‖ := by simp [Prod.norm_def]
            rw [h2]
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
    have hmvi := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff_v hnorm_v
      (convex_closedBall (0 : V) r) (Metric.mem_closedBall_self hr_pos.le) hv
    simpa only [hψ_zero u hu, sub_zero] using hmvi
  have hdiff_u : ∀ u ∈ Metric.closedBall (0 : V) r,
      DifferentiableAt ℝ (fun u ↦ g (u, y)) u := fun u hu ↦
    (hR₁ (hsub1 (hmemS u hu y hy))).1.comp u
      (differentiableAt_id.prodMk (differentiableAt_const y))
  have hnorm_u : ∀ u ∈ Metric.closedBall (0 : V) r,
      ‖fderiv ℝ (fun u ↦ g (u, y)) u‖ ≤ K * ‖y‖ := fun u hu ↦ by
    have hd : DifferentiableAt ℝ g (u, y) := (hR₁ (hsub1 (hmemS u hu y hy))).1
    rw [TauCeti.fderiv_slice_left hd]
    exact hψ_bound u hu y hy
  have hmvi_u := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff_u hnorm_u
    (convex_closedBall (0 : V) r) (Metric.mem_closedBall_self hr_pos.le) hx
  have hy_R₂ : y ∈ Metric.ball (0 : V) R₂ :=
    Metric.ball_subset_ball (min_le_right R₁ R₂) (Metric.closedBall_subset_ball hrR hy)
  have hg0y : g (0, y) = 0 := hR₂ hy_R₂
  rw [hg0y, sub_zero, sub_zero] at hmvi_u
  calc ‖g (x, y)‖ ≤ K * ‖y‖ * ‖x‖ := hmvi_u
    _ = K * ‖x‖ * ‖y‖ := by ring

/-- Multiplicative second-order Baker--Campbell--Hausdorff remainder bound near `0`:
there exist a neighborhood `U ∈ 𝓝 0` and `C ≥ 0` such that for all `A, B ∈ U`,
`‖lieLog (lieExp A * lieExp B) - (A + B + 2⁻¹ • ⁅A, B⁆)‖ ≤ C * ‖A‖ * ‖B‖ * (‖A‖ + ‖B‖)`. -/
theorem exists_norm_lieLog_lieExp_mul_lieExp_sub_bch_le :
    ∃ U ∈ 𝓝 (0 : LeftInvariantDerivation I G), ∃ C : ℝ, 0 ≤ C ∧
      ∀ A ∈ U, ∀ B ∈ U,
        ‖lieLog (I := I) (lieExp (I := I) A * lieExp (I := I) B) -
          (A + B + (2⁻¹ : ℝ) • ⁅A, B⁆)‖ ≤ C * ‖A‖ * ‖B‖ * (‖A‖ + ‖B‖) := by
  let 𝔤 := LeftInvariantDerivation I G
  let F : 𝔤 × 𝔤 → 𝔤 := fun p ↦
    lieLog (I := I) (lieExp (I := I) p.1 * lieExp (I := I) p.2) -
      (p.1 + p.2 + (2⁻¹ : ℝ) • ⁅p.1, p.2⁆)
  have hbch : ContDiffAt ℝ 3
      (fun p : 𝔤 × 𝔤 ↦ lieLog (I := I) (lieExp (I := I) p.1 * lieExp (I := I) p.2)) (0, 0) :=
    (TauCeti.contDiffAt_lieLocalBCH_representative (I := I) (G := G)).of_le (by simp)
  have hpoly : ContDiff ℝ 3 (fun p : 𝔤 × 𝔤 ↦ p.1 + p.2 + (2⁻¹ : ℝ) • adCLM I G p.1 p.2) := by
    fun_prop
  have hf3 : ContDiffAt ℝ 3 F (0, 0) := hbch.sub hpoly.contDiffAt
  let Φ : 𝔤 × 𝔤 → 𝔤 →L[ℝ] 𝔤 := fun q ↦ fderiv ℝ (fun y ↦ F (q.1, y)) q.2
  have hΦ2 : ContDiffAt ℝ 2 Φ (0, 0) := hf3.fderiv_slice (m := (2 : ℕ)) (by norm_num)
  let G_map : 𝔤 × 𝔤 → 𝔤 →L[ℝ] 𝔤 := fun q ↦ Φ q - Φ (q.1, 0)
  have hG2 : ContDiffAt ℝ 2 G_map (0, 0) :=
    hΦ2.sub (hΦ2.comp (0, 0) (contDiff_fst.prodMk contDiff_const).contDiffAt)
  have hF0y_ev : ∀ᶠ y in 𝓝 (0 : 𝔤), F (0, y) = 0 := by
    filter_upwards [eventually_lieLog_lieExp (I := I) (G := G)] with y hy
    have hy' : lieLog (I := I) (lieExp (I := I) y) = y := hy
    simp [F, hy', sub_self]
  have hG0y : ∀ᶠ y in 𝓝 (0 : 𝔤), G_map (0, y) = 0 := by
    have hΦ0 : ∀ᶠ y in 𝓝 (0 : 𝔤), Φ (0, y) = 0 := by
      filter_upwards [hF0y_ev.eventually_nhds] with y hy
      have hev : (fun z : 𝔤 ↦ F (0, z)) =ᶠ[𝓝 y] Function.const 𝔤 (0 : 𝔤) := hy
      simpa only [Φ, fderiv_const, Pi.zero_apply] using hev.fderiv_eq (𝕜 := ℝ)
    have hΦ00 : Φ (0, 0) = 0 := hΦ0.self_of_nhds
    filter_upwards [hΦ0] with y hy
    simp [G_map, hy, hΦ00]
  obtain ⟨r₁, hr₁_pos, K, hK_nonneg, hG_bound⟩ :=
    exists_norm_le_mul_norm_of_contDiffAt_two hG2 (fun x ↦ sub_self _) hG0y
  obtain ⟨C₁, hC₁_nonneg, hC₁_ev⟩ :=
    (isBigO_leftDexpInv_sub_linear (I := I) (G := G)).exists_nonneg
  have hev_F_diff : ∀ᶠ p in 𝓝 ((0, 0) : 𝔤 × 𝔤), DifferentiableAt ℝ F p :=
    (hf3.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  obtain ⟨R_F, hRF_pos, hRF⟩ := Metric.mem_nhds_iff.mp hev_F_diff
  have hev_0 : ∀ᶠ x in 𝓝 (0 : 𝔤),
      lieLog (I := I) (lieExp (I := I) x) = x ∧
      (∀ B : 𝔤, HasDerivAt
        (fun s : ℝ ↦ lieLog (I := I) (lieExp (I := I) x * lieExp (I := I) (s • B)))
        (leftDexpInv x B) 0) ∧
      ‖leftDexpInv x - (1 + (2⁻¹ : ℝ) • adCLM I G x)‖ ≤ C₁ * ‖x‖ ^ 2 :=
    (eventually_lieLog_lieExp (I := I) (G := G)).and
      ((eventually_hasDerivAt_lieLog_lieExp_mul_lieExp_smul (I := I) (G := G)).and
        (by
          filter_upwards [hC₁_ev.bound] with x hx
          simpa [Real.norm_of_nonneg (sq_nonneg ‖x‖)] using hx))
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := Metric.mem_nhds_iff.mp hev_0
  let r : ℝ := min r₁ (min (R_F / 2) (R₀ / 2))
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min (half_pos hRF_pos) (half_pos hR₀_pos))
  have hr_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_RF : r < R_F :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hRF_pos))
  have hr_R₀ : r < R₀ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR₀_pos))
  let C : ℝ := max C₁ K
  refine ⟨Metric.closedBall (0 : 𝔤) r, Metric.closedBall_mem_nhds 0 hr_pos, C,
    le_trans hC₁_nonneg (le_max_left _ _), fun A hA B hB ↦ ?_⟩
  have hA_R₀ : A ∈ Metric.ball (0 : 𝔤) R₀ := Metric.closedBall_subset_ball hr_R₀ hA
  obtain ⟨hlogA, hderivA, hlinA⟩ := hR₀ hA_R₀
  have hFA0 : F (A, 0) = 0 := by simp [F, hlogA]
  have hB_r : ‖B‖ ≤ r := by simpa using Metric.mem_closedBall.mp hB
  have hFA_diff : ∀ y ∈ Metric.closedBall (0 : 𝔤) ‖B‖,
      DifferentiableAt ℝ (fun y ↦ F (A, y)) y := fun y hy ↦ by
    have hy_r : y ∈ Metric.closedBall (0 : 𝔤) r := Metric.closedBall_subset_closedBall hB_r hy
    have hmem : (A, y) ∈ Metric.ball ((0, 0) : 𝔤 × 𝔤) R_F := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.closedBall_subset_ball hr_RF hA)
        (Metric.closedBall_subset_ball hr_RF hy_r)
    exact (hRF hmem).comp y ((differentiableAt_const A).prodMk differentiableAt_id)
  have hFA_bound : ∀ y ∈ Metric.closedBall (0 : 𝔤) ‖B‖,
      ‖fderiv ℝ (fun y ↦ F (A, y)) y - Φ (A, 0)‖ ≤ K * ‖A‖ * ‖B‖ := fun y hy ↦ by
    have hy_norm : ‖y‖ ≤ ‖B‖ := by simpa using Metric.mem_closedBall.mp hy
    have hy_r₁ : y ∈ Metric.closedBall (0 : 𝔤) r₁ :=
      Metric.closedBall_subset_closedBall (hB_r.trans hr_r₁) hy
    have hA_r₁ : A ∈ Metric.closedBall (0 : 𝔤) r₁ :=
      Metric.closedBall_subset_closedBall hr_r₁ hA
    calc ‖G_map (A, y)‖ ≤ K * ‖A‖ * ‖y‖ := hG_bound A hA_r₁ y hy_r₁
      _ ≤ K * ‖A‖ * ‖B‖ :=
          mul_le_mul_of_nonneg_left hy_norm (mul_nonneg hK_nonneg (norm_nonneg A))
  have hmvi := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (x := (0 : 𝔤)) (y := B) (φ := Φ (A, 0)) hFA_diff hFA_bound (convex_closedBall (0 : 𝔤) ‖B‖)
    (Metric.mem_closedBall_self (norm_nonneg B))
    (Metric.mem_closedBall.mpr (dist_zero_right B).le)
  rw [hFA0, sub_zero, sub_zero] at hmvi
  have hΦA0_eq : Φ (A, 0) B = (leftDexpInv A - (1 + (2⁻¹ : ℝ) • adCLM I G A)) B := by
    have hd0 : HasFDerivAt (fun y ↦ F (A, y)) (Φ (A, 0)) ((0 : ℝ) • B) := by
      simpa only [zero_smul] using
        (hFA_diff 0 (Metric.mem_closedBall_self (norm_nonneg B))).hasFDerivAt
    have hd_lhs : HasDerivAt (fun s : ℝ ↦ F (A, s • B)) (Φ (A, 0) B) 0 := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        hd0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const B)
    have hd_poly : HasDerivAt
        (fun s : ℝ ↦ A + s • B + (2⁻¹ : ℝ) • ⁅A, s • B⁆)
        (B + (2⁻¹ : ℝ) • ⁅A, B⁆) 0 := by
      have heq : (fun s : ℝ ↦ A + s • B + (2⁻¹ : ℝ) • ⁅A, s • B⁆) =
          fun s : ℝ ↦ A + s • (B + (2⁻¹ : ℝ) • ⁅A, B⁆) := by
        funext s
        rw [lie_smul, smul_comm (2⁻¹ : ℝ) s, smul_add, add_assoc]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (B + (2⁻¹ : ℝ) • ⁅A, B⁆)).const_add A
    have hd_rhs : HasDerivAt (fun s : ℝ ↦ F (A, s • B))
        (leftDexpInv A B - (B + (2⁻¹ : ℝ) • ⁅A, B⁆)) 0 :=
      (hderivA B).sub hd_poly
    rw [hd_lhs.unique hd_rhs]
    simp
  have hT1 : ‖Φ (A, 0) B‖ ≤ C₁ * ‖A‖ ^ 2 * ‖B‖ := by
    rw [hΦA0_eq]
    calc ‖(leftDexpInv A - (1 + (2⁻¹ : ℝ) • adCLM I G A)) B‖
        ≤ ‖leftDexpInv A - (1 + (2⁻¹ : ℝ) • adCLM I G A)‖ * ‖B‖ :=
          (leftDexpInv A - (1 + (2⁻¹ : ℝ) • adCLM I G A)).le_opNorm B
      _ ≤ (C₁ * ‖A‖ ^ 2) * ‖B‖ := mul_le_mul_of_nonneg_right hlinA (norm_nonneg B)
  have hC₁_le : C₁ ≤ C := le_max_left C₁ K
  have hK_le : K ≤ C := le_max_right C₁ K
  calc ‖F (A, B)‖
      = ‖(F (A, B) - Φ (A, 0) B) + Φ (A, 0) B‖ := by rw [sub_add_cancel]
    _ ≤ ‖F (A, B) - Φ (A, 0) B‖ + ‖Φ (A, 0) B‖ := norm_add_le _ _
    _ ≤ K * ‖A‖ * ‖B‖ * ‖B‖ + C₁ * ‖A‖ ^ 2 * ‖B‖ := add_le_add hmvi hT1
    _ ≤ C * ‖A‖ * ‖B‖ * ‖B‖ + C * ‖A‖ ^ 2 * ‖B‖ := by
          gcongr
    _ = C * ‖A‖ * ‖B‖ * (‖A‖ + ‖B‖) := by ring

/-- Asymptotic form of the multiplicative second-order Baker--Campbell--Hausdorff remainder:
`lieLog (lieExp p.1 * lieExp p.2) - (p.1 + p.2 + 2⁻¹ • ⁅p.1, p.2⁆) =
O(‖p.1‖ * ‖p.2‖ * (‖p.1‖ + ‖p.2‖))` at `(0, 0)`. -/
theorem isBigO_lieLog_lieExp_mul_lieExp_sub_bch :
    (fun p : LeftInvariantDerivation I G × LeftInvariantDerivation I G ↦
      lieLog (I := I) (lieExp (I := I) p.1 * lieExp (I := I) p.2) -
        (p.1 + p.2 + (2⁻¹ : ℝ) • ⁅p.1, p.2⁆)) =O[𝓝 (0, 0)]
      fun p ↦ ‖p.1‖ * ‖p.2‖ * (‖p.1‖ + ‖p.2‖) := by
  obtain ⟨U, hU, C, _, hC⟩ := exists_norm_lieLog_lieExp_mul_lieExp_sub_bch_le (I := I) (G := G)
  refine isBigO_iff.2 ⟨C, ?_⟩
  filter_upwards [prod_mem_nhds hU hU] with p hp
  have hnonneg : 0 ≤ ‖p.1‖ * ‖p.2‖ * (‖p.1‖ + ‖p.2‖) := by positivity
  rw [Real.norm_of_nonneg hnonneg, ← mul_assoc, ← mul_assoc]
  exact hC p.1 hp.1 p.2 hp.2

end AsymptoticExpansions

/-! ### 2. Strong-dual (`ContinuousLinearMap.precomp`) expansions -/

section DualExpansions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local instance instFiniteDimensionalLeftInvDerivExpDual :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

local instance instCompleteSpaceLeftInvDerivExpDual :
    CompleteSpace (LeftInvariantDerivation I G) :=
  FiniteDimensional.completeSpace ℝ _

private lemma isBigO_precomp_of_isBigO {α : Type*} {l : Filter α}
    {T S : α → LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G} {g : α → ℝ}
    (h : (fun a ↦ T a - S a) =O[l] g) :
    (fun a ↦
      (ContinuousLinearMap.precomp ℝ (T a) :
          StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
            StrongDual ℝ (LeftInvariantDerivation I G)) -
        ContinuousLinearMap.precomp ℝ (S a)) =O[l] g := by
  refine isBigO_iff.2 ?_
  obtain ⟨c, hc⟩ := isBigO_iff.1 h
  refine ⟨c, ?_⟩
  filter_upwards [hc] with a ha
  have hdiff : (ContinuousLinearMap.precomp ℝ (T a) :
      StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
        StrongDual ℝ (LeftInvariantDerivation I G)) -
      ContinuousLinearMap.precomp ℝ (S a) =
      ContinuousLinearMap.precomp ℝ (T a - S a) := by
    ext f X; simp
  rw [hdiff, ContinuousLinearMap.norm_precomp]
  exact ha

private lemma precomp_one_eq :
    (ContinuousLinearMap.precomp ℝ
      (1 : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) :
      StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
        StrongDual ℝ (LeftInvariantDerivation I G)) = 1 :=
  ContinuousLinearMap.precomp_id

private lemma precomp_smul_eq (c : ℝ)
    (T : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) :
    (ContinuousLinearMap.precomp ℝ (c • T) :
      StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
        StrongDual ℝ (LeftInvariantDerivation I G)) =
      c • ContinuousLinearMap.precomp ℝ T := by
  ext f X; simp

private lemma precomp_add_eq
    (S T : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) :
    (ContinuousLinearMap.precomp ℝ (S + T) :
      StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
        StrongDual ℝ (LeftInvariantDerivation I G)) =
      ContinuousLinearMap.precomp ℝ S + ContinuousLinearMap.precomp ℝ T := by
  ext f X; simp

private lemma precomp_sub_eq
    (S T : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) :
    (ContinuousLinearMap.precomp ℝ (S - T) :
      StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
        StrongDual ℝ (LeftInvariantDerivation I G)) =
      ContinuousLinearMap.precomp ℝ S - ContinuousLinearMap.precomp ℝ T := by
  ext f X; simp

private lemma precomp_sq_eq
    (T : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) :
    (ContinuousLinearMap.precomp ℝ (T ^ 2) :
      StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
        StrongDual ℝ (LeftInvariantDerivation I G)) =
      (ContinuousLinearMap.precomp ℝ T) ^ 2 := by
  rw [pow_two, pow_two]
  ext f X; simp

/-- Compatibility of `ContinuousLinearMap.precomp ℝ (AdCLM g⁻¹)` with
`TauCeti.Lie.coadjointRepresentation`. -/
theorem precomp_AdCLM_inv_apply (g : G)
    (f : StrongDual ℝ (LeftInvariantDerivation I G)) (X : LeftInvariantDerivation I G) :
    ContinuousLinearMap.precomp ℝ (AdCLM I g⁻¹) f X =
      TauCeti.Lie.coadjointRepresentation ℝ I G g
        (f.toLinearMap.comp
          (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint).symm.toLinearMap)
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint X) := by
  rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, AdCLM_apply,
    TauCeti.Lie.coadjointRepresentation_apply, LinearMap.comp_apply,
    ← TauCeti.Lie.tangentAd_apply,
    ← _root_.leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    ← TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad g⁻¹ X,
    _root_.leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

/-- Second-order strong-dual expansion of `[rightDexpInv A]*`:
`(rightDexpInv A)* = 1 - 2⁻¹ • (adCLM A)* + O(‖A‖ ^ 2)`. -/
theorem isBigO_precomp_rightDexpInv_sub_linear :
    (fun A : LeftInvariantDerivation I G ↦
      (ContinuousLinearMap.precomp ℝ (rightDexpInv A) :
        StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
          StrongDual ℝ (LeftInvariantDerivation I G)) -
        (1 - (2⁻¹ : ℝ) • ContinuousLinearMap.precomp ℝ (adCLM I G A))) =O[𝓝 0]
      fun A ↦ ‖A‖ ^ 2 := by
  have h := isBigO_precomp_of_isBigO (isBigO_rightDexpInv_sub_linear (I := I) (G := G))
  simpa only [precomp_sub_eq, precomp_one_eq, precomp_smul_eq] using h

/-- Third-order strong-dual expansion of `[rightDexpInv A]*`:
`(rightDexpInv A)* = 1 - 2⁻¹ • (adCLM A)* + 12⁻¹ • ((adCLM A)*)^2 + O(‖A‖ ^ 3)`. -/
theorem isBigO_precomp_rightDexpInv_sub_quadratic :
    (fun A : LeftInvariantDerivation I G ↦
      (ContinuousLinearMap.precomp ℝ (rightDexpInv A) :
        StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
          StrongDual ℝ (LeftInvariantDerivation I G)) -
        (1 - (2⁻¹ : ℝ) • ContinuousLinearMap.precomp ℝ (adCLM I G A) +
          (12⁻¹ : ℝ) • (ContinuousLinearMap.precomp ℝ (adCLM I G A)) ^ 2)) =O[𝓝 0]
      fun A ↦ ‖A‖ ^ 3 := by
  have h := isBigO_precomp_of_isBigO (isBigO_rightDexpInv_sub_quadratic (I := I) (G := G))
  simpa only [precomp_add_eq, precomp_sub_eq, precomp_one_eq, precomp_smul_eq, precomp_sq_eq]
    using h

/-- Second-order strong-dual expansion of `(Ad (lieExp A))*`:
`(Ad (lieExp A))* = 1 + (adCLM A)* + O(‖A‖ ^ 2)`. -/
theorem isBigO_precomp_AdCLM_lieExp_sub_linear :
    (fun A : LeftInvariantDerivation I G ↦
      (ContinuousLinearMap.precomp ℝ (AdCLM I (lieExp (I := I) A)) :
        StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
          StrongDual ℝ (LeftInvariantDerivation I G)) -
        (1 + ContinuousLinearMap.precomp ℝ (adCLM I G A))) =O[𝓝 0]
      fun A ↦ ‖A‖ ^ 2 := by
  have h := isBigO_precomp_of_isBigO (isBigO_AdCLM_lieExp_sub_linear (I := I) (G := G))
  simpa only [precomp_add_eq, precomp_one_eq] using h

/-- Third-order strong-dual expansion of `(Ad (lieExp A))*`:
`(Ad (lieExp A))* = 1 + (adCLM A)* + 2⁻¹ • ((adCLM A)*)^2 + O(‖A‖ ^ 3)`. -/
theorem isBigO_precomp_AdCLM_lieExp_sub_quadratic :
    (fun A : LeftInvariantDerivation I G ↦
      (ContinuousLinearMap.precomp ℝ (AdCLM I (lieExp (I := I) A)) :
        StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
          StrongDual ℝ (LeftInvariantDerivation I G)) -
        (1 + ContinuousLinearMap.precomp ℝ (adCLM I G A) +
          (2⁻¹ : ℝ) • (ContinuousLinearMap.precomp ℝ (adCLM I G A)) ^ 2)) =O[𝓝 0]
      fun A ↦ ‖A‖ ^ 3 := by
  have h := isBigO_precomp_of_isBigO (isBigO_AdCLM_lieExp_sub_quadratic (I := I) (G := G))
  simpa only [precomp_add_eq, precomp_one_eq, precomp_smul_eq, precomp_sq_eq] using h

/-- Second-order strong-dual expansion of the coadjoint action
`Ad*_{lieExp B} = (Ad (lieExp (-B)))*`: `Ad*_{lieExp B} = 1 - (adCLM B)* + O(‖B‖ ^ 2)`. -/
theorem isBigO_precomp_coadjoint_lieExp_sub_linear :
    (fun B : LeftInvariantDerivation I G ↦
      (ContinuousLinearMap.precomp ℝ (AdCLM I (lieExp (I := I) (-B))) :
        StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
          StrongDual ℝ (LeftInvariantDerivation I G)) -
        (1 - ContinuousLinearMap.precomp ℝ (adCLM I G B))) =O[𝓝 0]
      fun B ↦ ‖B‖ ^ 2 := by
  have h := isBigO_precomp_of_isBigO (isBigO_AdCLM_lieExp_neg_sub_linear (I := I) (G := G))
  simpa only [precomp_sub_eq, precomp_one_eq] using h

/-- Third-order strong-dual expansion of `Ad*_{lieExp B} = (Ad (lieExp (-B)))*`. -/
theorem isBigO_precomp_coadjoint_lieExp_sub_quadratic :
    (fun B : LeftInvariantDerivation I G ↦
      (ContinuousLinearMap.precomp ℝ (AdCLM I (lieExp (I := I) (-B))) :
        StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
          StrongDual ℝ (LeftInvariantDerivation I G)) -
        (1 - ContinuousLinearMap.precomp ℝ (adCLM I G B) +
          (2⁻¹ : ℝ) • (ContinuousLinearMap.precomp ℝ (adCLM I G B)) ^ 2)) =O[𝓝 0]
      fun B ↦ ‖B‖ ^ 3 := by
  have h := isBigO_precomp_of_isBigO (isBigO_AdCLM_lieExp_neg_sub_quadratic (I := I) (G := G))
  simpa only [precomp_add_eq, precomp_sub_eq, precomp_one_eq, precomp_smul_eq, precomp_sq_eq]
    using h

/-- Second-order strong-dual expansion of the composite `(Ad (lieExp A))* ∘ (rightDexpInv A)*`:
`(Ad (lieExp A))* ∘ (rightDexpInv A)* = 1 + 2⁻¹ • (adCLM A)* + O(‖A‖ ^ 2)`. -/
theorem isBigO_precomp_AdCLM_lieExp_comp_rightDexpInv_sub_linear :
    (fun A : LeftInvariantDerivation I G ↦
      (ContinuousLinearMap.precomp ℝ (AdCLM I (lieExp (I := I) A))).comp
          (ContinuousLinearMap.precomp ℝ (rightDexpInv A) :
            StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
              StrongDual ℝ (LeftInvariantDerivation I G)) -
        (1 + (2⁻¹ : ℝ) • ContinuousLinearMap.precomp ℝ (adCLM I G A))) =O[𝓝 0]
      fun A ↦ ‖A‖ ^ 2 := by
  have h := isBigO_precomp_of_isBigO
    (isBigO_rightDexpInv_comp_AdCLM_lieExp_sub_linear (I := I) (G := G))
  simpa only [ContinuousLinearMap.precomp_comp, precomp_add_eq, precomp_one_eq,
    precomp_smul_eq] using h

/-- Joint two-variable strong-dual expansion of `(Ad (lieExp B))* ∘ (rightDexpInv A)*`:
`(Ad (lieExp B))* ∘ (rightDexpInv A)* = 1 - 2⁻¹ • (adCLM A)* + (adCLM B)* + O(‖(A, B)‖ ^ 2)`.
-/
theorem isBigO_precomp_AdCLM_lieExp_comp_rightDexpInv_prod_sub_linear :
    (fun p : LeftInvariantDerivation I G × LeftInvariantDerivation I G ↦
      (ContinuousLinearMap.precomp ℝ (AdCLM I (lieExp (I := I) p.2))).comp
          (ContinuousLinearMap.precomp ℝ (rightDexpInv p.1) :
            StrongDual ℝ (LeftInvariantDerivation I G) →L[ℝ]
              StrongDual ℝ (LeftInvariantDerivation I G)) -
        (1 - (2⁻¹ : ℝ) • ContinuousLinearMap.precomp ℝ (adCLM I G p.1) +
          ContinuousLinearMap.precomp ℝ (adCLM I G p.2))) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 2 := by
  let 𝔤 := LeftInvariantDerivation I G
  let F : 𝔤 → StrongDual ℝ 𝔤 →L[ℝ] StrongDual ℝ 𝔤 :=
    fun B ↦ ContinuousLinearMap.precomp ℝ (AdCLM I (lieExp (I := I) B))
  let R : 𝔤 → StrongDual ℝ 𝔤 →L[ℝ] StrongDual ℝ 𝔤 :=
    fun A ↦ ContinuousLinearMap.precomp ℝ (rightDexpInv A)
  let L₁ : 𝔤 → StrongDual ℝ 𝔤 →L[ℝ] StrongDual ℝ 𝔤 :=
    fun A ↦ (2⁻¹ : ℝ) • ContinuousLinearMap.precomp ℝ (adCLM I G A)
  let L₂ : 𝔤 → StrongDual ℝ 𝔤 →L[ℝ] StrongDual ℝ 𝔤 :=
    fun B ↦ ContinuousLinearMap.precomp ℝ (adCLM I G B)
  have hfst : (fun p : 𝔤 × 𝔤 ↦ ‖p.1‖) =O[𝓝 (0, 0)] fun p : 𝔤 × 𝔤 ↦ ‖p‖ :=
    isBigO_iff.2 ⟨1, Filter.Eventually.of_forall fun p ↦ by simpa using norm_fst_le p⟩
  have hsnd : (fun p : 𝔤 × 𝔤 ↦ ‖p.2‖) =O[𝓝 (0, 0)] fun p : 𝔤 × 𝔤 ↦ ‖p‖ :=
    isBigO_iff.2 ⟨1, Filter.Eventually.of_forall fun p ↦ by simpa using norm_snd_le p⟩
  have hfst2 : (fun p : 𝔤 × 𝔤 ↦ ‖p.1‖ ^ 2) =O[𝓝 (0, 0)] fun p : 𝔤 × 𝔤 ↦ ‖p‖ ^ 2 :=
    hfst.pow 2
  have hsnd2 : (fun p : 𝔤 × 𝔤 ↦ ‖p.2‖ ^ 2) =O[𝓝 (0, 0)] fun p : 𝔤 × 𝔤 ↦ ‖p‖ ^ 2 :=
    hsnd.pow 2
  have hR_lin : (fun p : 𝔤 × 𝔤 ↦ R p.1 - (1 - L₁ p.1)) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 :=
    ((isBigO_precomp_rightDexpInv_sub_linear (I := I) (G := G)).comp_tendsto
      continuous_fst.continuousAt.tendsto).trans hfst2
  have hF_lin : (fun p : 𝔤 × 𝔤 ↦ F p.2 - (1 + L₂ p.2)) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ ^ 2 :=
    ((isBigO_precomp_AdCLM_lieExp_sub_linear (I := I) (G := G)).comp_tendsto
      continuous_snd.continuousAt.tendsto).trans hsnd2
  have hR_one : (fun p : 𝔤 × 𝔤 ↦ R p.1 - 1) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
    ((isBigO_precomp_of_isBigO (isBigO_rightDexpInv_sub_one (I := I) (G := G))).comp_tendsto
      continuous_fst.continuousAt.tendsto).trans hfst
  have hF_one : (fun p : 𝔤 × 𝔤 ↦ F p.2 - 1) =O[𝓝 (0, 0)] fun p ↦ ‖p‖ :=
    ((isBigO_precomp_of_isBigO (isBigO_AdCLM_lieExp_sub_one (I := I) (G := G))).comp_tendsto
      continuous_snd.continuousAt.tendsto).trans hsnd
  have hprod_one : (fun p : 𝔤 × 𝔤 ↦ (F p.2 - 1).comp (R p.1 - 1)) =O[𝓝 (0, 0)]
      fun p ↦ ‖p‖ ^ 2 := by
    have hmul := hF_one.mul hR_one
    refine hmul.congr' EventuallyEq.rfl (Filter.Eventually.of_forall fun p ↦ ?_)
    simp [pow_two]
  have hsum := (hprod_one.add hR_lin).add hF_lin
  refine hsum.congr' (Filter.Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
  change ((F p.2 - 1) * (R p.1 - 1) + (R p.1 - (1 - L₁ p.1)) + (F p.2 - (1 + L₂ p.2))) =
    F p.2 * R p.1 - (1 - L₁ p.1 + L₂ p.2)
  rw [sub_mul, mul_sub, one_mul, mul_one]
  abel

end DualExpansions

/-! ### 3. Concrete witnesses: abelian (`Multiplicative ℝ`) and non-abelian (`GL₂(ℝ)`) -/

section Witnesses

/-- Abelian `[Nontrivial]` witness: on `Multiplicative ℝ`, `adCLM = 0`, `AdCLM = 1`,
`leftDexp = rightDexp = leftDexpInv = rightDexpInv = 1`, and `lieExp` is globally a local
diffeomorphism. -/
theorem multiplicative_real_witness :
    Nontrivial (Multiplicative ℝ) ∧
      (∀ X : LeftInvariantDerivation 𝓘(ℝ) (Multiplicative ℝ),
        adCLM 𝓘(ℝ) (Multiplicative ℝ) X = 0 ∧
          leftDexp X = 1 ∧ rightDexp X = 1 ∧ leftDexpInv X = 1 ∧ rightDexpInv X = 1) ∧
      (∀ g : Multiplicative ℝ, AdCLM 𝓘(ℝ) g = 1) ∧
      IsLocalDiffeomorph 𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ) (Multiplicative ℝ)) 𝓘(ℝ) ∞
        (lieExp (I := 𝓘(ℝ)) (G := Multiplicative ℝ)) := by
  refine ⟨inferInstance, fun X ↦ ?_, fun g ↦ AdCLM_eq_one_of_isMulCommutative g, ?_⟩
  · exact ⟨adCLM_eq_zero_of_isMulCommutative X, leftDexp_eq_one_of_isMulCommutative X,
      rightDexp_eq_one_of_isMulCommutative X, leftDexpInv_eq_one_of_isMulCommutative X,
      rightDexpInv_eq_one_of_isMulCommutative X⟩
  · intro X
    have hnorm : ‖adCLM 𝓘(ℝ) (Multiplicative ℝ) X‖ < Real.log 2 := by
      rw [adCLM_eq_zero_of_isMulCommutative, norm_zero]
      exact Real.log_pos one_lt_two
    exact isLocalDiffeomorphAt_lieExp_of_norm_lt_log_two hnorm

section GL2Witness

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma oneSubExpNegDivSelf_of_cube_eq_zero {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    [TopologicalSpace 𝒜] [IsTopologicalRing 𝒜] {a : 𝒜} (ha : a ^ 3 = 0) :
    oneSubExpNegDivSelf ℝ a = 1 - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2 := by
  rw [oneSubExpNegDivSelf_eq_tsum]
  have hpow : ∀ n : ℕ, 3 ≤ n → a ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, ha, mul_zero]
  have hzero : ∀ n : ℕ, n ∉ Finset.range 3 →
      ((n + 1).factorial⁻¹ : ℝ) • (-a) ^ n = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    rw [← neg_one_smul ℝ a, smul_pow, hpow n hn, smul_zero, smul_zero]
  rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, neg_sq, smul_neg]
  norm_num [Nat.factorial]
  module

private lemma oneSubExpNegDivSelf_neg_of_cube_eq_zero {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    [TopologicalSpace 𝒜] [IsTopologicalRing 𝒜] {a : 𝒜} (ha : a ^ 3 = 0) :
    oneSubExpNegDivSelf ℝ (-a) = 1 + (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2 := by
  rw [oneSubExpNegDivSelf_eq_tsum]
  have hpow : ∀ n : ℕ, 3 ≤ n → a ^ n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, ha, mul_zero]
  have hzero : ∀ n : ℕ, n ∉ Finset.range 3 →
      ((n + 1).factorial⁻¹ : ℝ) • (- -a) ^ n = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    rw [neg_neg, hpow n hn, smul_zero]
  rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [neg_neg, pow_zero, pow_one]
  norm_num [Nat.factorial]

/-- Non-abelian `[Nontrivial]` witness on `GL₂(ℝ) = (Matrix (Fin 2) (Fin 2) ℝ)ˣ`:
there exist Lie-algebra elements `X, Y` with `adCLM X Y ≠ 0`, `(adCLM X) ^ 3 = 0`,
`leftDexp X ≠ 1`, `rightDexp X ≠ 1`, `leftDexp X ≠ rightDexp X`, an explicit nonzero `t > 0`
where `lieExp` is a local diffeomorphism at `t • X` with
`rightDexpInv (t • X) * rightDexp (t • X) = 1`, and a strong-dual functional `φ` with
`ContinuousLinearMap.precomp ℝ (adCLM X) φ ≠ 0`. -/
theorem gl2_real_witness :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ)ˣ ∧
      ∃ X Y : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
        adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X Y ≠ 0 ∧
          (adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X) ^ 3 = 0 ∧
          leftDexp X ≠ 1 ∧ rightDexp X ≠ 1 ∧ leftDexp X ≠ rightDexp X ∧
          (∃ t : ℝ, 0 < t ∧
            IsLocalDiffeomorphAt
              𝓘(ℝ, LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
                (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
              𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) ∞
              (lieExp (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
                (G := (Matrix (Fin 2) (Fin 2) ℝ)ˣ)) (t • X) ∧
            rightDexpInv (t • X) * rightDexp (t • X) = 1) ∧
          ∃ φ : StrongDual ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
            (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
            ContinuousLinearMap.precomp ℝ
              (adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X) φ ≠ 0 := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :=
    FiniteDimensional.completeSpace ℝ _
  let e : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ ≃ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℝ :=
    TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)
  let e12 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  let e21 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1
  let X := e.symm e12
  let Y := e.symm e21
  let entry00 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h00_00 : entry00 (Matrix.single (0 : Fin 2) 0 (1 : ℝ)) = 1 :=
    Matrix.single_apply_same (0 : Fin 2) 0 (1 : ℝ)
  have h00_01 : entry00 (Matrix.single (0 : Fin 2) 1 (1 : ℝ)) = 0 :=
    Matrix.single_apply_of_ne (0 : Fin 2) 1 (1 : ℝ) 0 0 (by decide)
  have h00_10 : entry00 (Matrix.single (1 : Fin 2) 0 (1 : ℝ)) = 0 :=
    Matrix.single_apply_of_ne (1 : Fin 2) 0 (1 : ℝ) 0 0 (by decide)
  have h00_11 : entry00 (Matrix.single (1 : Fin 2) 1 (1 : ℝ)) = 0 :=
    Matrix.single_apply_of_ne (1 : Fin 2) 1 (1 : ℝ) 0 0 (by decide)
  have he12_sq : e12 * e12 = 0 := by
    dsimp only [e12]
    exact Matrix.single_mul_single_of_ne (1 : ℝ) (0 : Fin 2) 1 0 (by decide) (1 : ℝ)
  have h12_21 : e12 * e21 = Matrix.single (0 : Fin 2) 0 1 := by
    dsimp only [e12, e21]
    rw [Matrix.single_mul_single_same, one_mul]
  have h21_12 : e21 * e12 = Matrix.single (1 : Fin 2) 1 1 := by
    dsimp only [e12, e21]
    rw [Matrix.single_mul_single_same, one_mul]
  have hXY_mat : e12 * e21 - e21 * e12 =
      Matrix.single (0 : Fin 2) 0 1 - Matrix.single 1 1 1 := by
    rw [h12_21, h21_12]
  have hstep : ∀ W : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      e (adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X W) =
        e12 * e W - e W * e12 := fun W ↦ by
    rw [adCLM_apply, LieEquiv.map_lie]
    simp only [X, LieEquiv.apply_symm_apply, LieRing.of_associative_ring_bracket]
  have hXY_val : e (adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ X Y) =
      Matrix.single (0 : Fin 2) 0 1 - Matrix.single 1 1 1 := by
    rw [hstep Y]
    simp only [Y, LieEquiv.apply_symm_apply, hXY_mat]
  have hXY_ne : adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ X Y ≠ 0 := by
    intro h0
    have h00 := congrArg (fun W ↦ entry00 (e W)) h0
    rw [hXY_val, map_zero, map_zero, map_sub, h00_00, h00_11] at h00
    norm_num at h00
  have hsq : ∀ Z : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
      e (((adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X) ^ 2) Z) =
        -(2 : ℝ) • (e12 * e Z * e12) := by
    intro Z
    rw [pow_two, mul_apply_eq_comp, hstep, hstep]
    calc e12 * (e12 * e Z - e Z * e12) - (e12 * e Z - e Z * e12) * e12
        = (e12 * e12) * e Z - e12 * e Z * e12 - (e12 * e Z * e12 - e Z * (e12 * e12)) := by
            simp only [mul_sub, sub_mul, mul_assoc]
      _ = -(2 : ℝ) • (e12 * e Z * e12) := by
            rw [he12_sq, zero_mul, mul_zero, zero_sub, sub_zero]; module
  have hcube : (adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ X) ^ 3 = 0 := by
    refine ContinuousLinearMap.ext fun Z ↦ e.injective ?_
    simp only [LieEquiv.coe_toLieHom]
    rw [pow_succ', mul_apply_eq_comp, hstep, hsq, zero_apply, map_zero]
    simp only [neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, neg_sub_neg]
    have h1 : e12 * (e12 * e Z * e12) = 0 := by
      rw [← mul_assoc, ← mul_assoc, he12_sq, zero_mul, zero_mul]
    have h2 : (e12 * e Z * e12) * e12 = 0 := by
      rw [mul_assoc (e12 * e Z), he12_sq, mul_zero]
    rw [h1, h2, smul_zero, sub_self]
  have hleft_eq : leftDexp X =
      1 - (2⁻¹ : ℝ) • adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X +
        (6⁻¹ : ℝ) •
          (adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X) ^ 2 := by
    rw [leftDexp_def]
    exact oneSubExpNegDivSelf_of_cube_eq_zero hcube
  have hright_eq : rightDexp X =
      1 + (2⁻¹ : ℝ) • adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X +
        (6⁻¹ : ℝ) •
          (adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X) ^ 2 := by
    rw [rightDexp_def]
    exact oneSubExpNegDivSelf_neg_of_cube_eq_zero hcube
  have hsq_Y : e (((adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ X) ^ 2) Y) = -(2 : ℝ) • e12 := by
    rw [hsq Y]
    congr 1
    simp only [Y, LieEquiv.apply_symm_apply]
    dsimp only [e12, e21]
    rw [Matrix.single_mul_mul_single, Matrix.single_apply_same, one_mul, one_mul]
  have hleft_00 : entry00 (e (leftDexp X Y)) = -(2⁻¹ : ℝ) := by
    rw [hleft_eq]
    simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, map_add, map_sub, map_smul,
      hXY_val, hsq_Y]
    simp only [Y, LieEquiv.apply_symm_apply, e12, e21, h00_00, h00_01, h00_10, h00_11,
      smul_eq_mul]
    norm_num
  have hright_00 : entry00 (e (rightDexp X Y)) = (2⁻¹ : ℝ) := by
    rw [hright_eq]
    simp only [add_apply, one_apply_eq_self, smul_apply, map_add, map_sub, map_smul,
      hXY_val, hsq_Y]
    simp only [Y, LieEquiv.apply_symm_apply, e12, e21, h00_00, h00_01, h00_10, h00_11,
      smul_eq_mul]
    norm_num
  have hY_00 : entry00 (e Y) = 0 := by
    simp only [Y, LieEquiv.apply_symm_apply, e21, h00_10]
  have hleft_ne : leftDexp X ≠ 1 := by
    intro h1
    have h00 := congrArg (fun T ↦ entry00 (e (T Y))) h1
    rw [hleft_00, one_apply_eq_self, hY_00] at h00
    norm_num at h00
  have hright_ne : rightDexp X ≠ 1 := by
    intro h1
    have h00 := congrArg (fun T ↦ entry00 (e (T Y))) h1
    rw [hright_00, one_apply_eq_self, hY_00] at h00
    norm_num at h00
  have hlr_ne : leftDexp X ≠ rightDexp X := by
    intro hlr
    have h00 := congrArg (fun T ↦ entry00 (e (T Y))) hlr
    rw [hleft_00, hright_00] at h00
    norm_num at h00
  let t : ℝ := (Real.log 2 / 2) /
    (‖adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X‖ + 1)
  have ht_pos : 0 < t := div_pos (half_pos (Real.log_pos one_lt_two)) (by positivity)
  have ht_norm : ‖adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ (t • X)‖ <
      Real.log 2 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlt1 :
        ‖adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X‖ /
          (‖adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X‖ + 1) < 1 :=
      (div_lt_one (by positivity)).2 (lt_add_one _)
    calc t * ‖adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X‖
        = (Real.log 2 / 2) *
            (‖adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X‖ /
              (‖adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X‖ + 1)) := by
            ring
      _ < (Real.log 2 / 2) * 1 := by gcongr
      _ = Real.log 2 / 2 := mul_one _
      _ < Real.log 2 := half_lt_self hlog2
  let φ : StrongDual ℝ (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ)ˣ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W ↦ entry00 (e W)
        map_add' := fun W₁ W₂ ↦ by simp
        map_smul' := fun c W ↦ by simp }
  have hφ_ne : ContinuousLinearMap.precomp ℝ
      (adCLM 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ) (Matrix (Fin 2) (Fin 2) ℝ)ˣ X) φ ≠ 0 := by
    intro h0
    have h00 := DFunLike.congr_fun h0 Y
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      zero_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, φ] at h00
    rw [hXY_val, map_sub, h00_00, h00_11] at h00
    norm_num at h00
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ)ˣ := by
    refine ⟨⟨⟨(2 : ℝ) • 1, (2⁻¹ : ℝ) • 1, ?_, ?_⟩, 1, fun h ↦ ?_⟩⟩
    · rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (by norm_num), one_smul]
    · rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (by norm_num), one_smul]
    · have h00 := congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ ↦
        entry00 (u : Matrix (Fin 2) (Fin 2) ℝ)) h
      change entry00 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        entry00 (1 : Matrix (Fin 2) (Fin 2) ℝ) at h00
      rw [map_smul, smul_eq_mul, show entry00 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 from rfl] at h00
      norm_num at h00
  exact ⟨hnt, X, Y, hXY_ne, hcube, hleft_ne, hright_ne, hlr_ne,
    ⟨t, ht_pos, isLocalDiffeomorphAt_lieExp_of_norm_lt_log_two ht_norm,
      rightDexpInv_mul_rightDexp (isUnit_rightDexp_of_norm_lt_log_two ht_norm)⟩,
    φ, hφ_ne⟩

end GL2Witness

end Witnesses

end LeftInvariantDerivation
