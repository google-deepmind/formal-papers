module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Analysis.InnerProductSpace.SpectralScale
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Bounded Spectral Functional Calculus for Compact Self-Adjoint Operators

This module develops the bounded spectral functional calculus `ContinuousLinearMap.compactFunCalc`
for compact self-adjoint operators `A : H →L[ℝ] H` on an arbitrary real Hilbert space `H`,
supporting arbitrary bounded (not necessarily continuous) filter functions `g : ℝ → ℝ` on the
eigenvalues of `A` — including spectral cut-off, Tikhonov regularization, and Landweber
iteration.

Using `ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector` and
`HilbertBasis.spectralMultiplier`, we define `compactFunCalc A hAc hAs g hg` and immediately
prove its basis-independent eigenvector characterization (`eq_compactFunCalc_iff`) from
`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`. All algebraic laws,
self-adjointness, positivity, exact operator-norm bounds, and compatibility with Mathlib's
continuous functional calculus `cfc`, `CFC.rpow`, `CFC.sqrt`, Tikhonov resolvents
`posAddSmulEquiv`, and `landweberFilter` polynomials follow from this characterization.

## Main declarations

* Eigenvalue bounds:
  `ContinuousLinearMap.abs_le_opNorm_of_hasEigenvalue`,
  `ContinuousLinearMap.mem_Icc_of_hasEigenvalue_of_nonneg`,
  `ContinuousLinearMap.exists_bound_on_eigenvalues_of_nonneg`,
  `ContinuousLinearMap.exists_bound_on_eigenvalues_of_continuous`.
* Bounded spectral functional calculus and uniqueness:
  `ContinuousLinearMap.compactFunCalc`,
  `ContinuousLinearMap.compactFunCalc_apply_of_apply_eq_smul`,
  `ContinuousLinearMap.eq_compactFunCalc_iff`.
* Algebraic laws, order, and norm bounds:
  `ContinuousLinearMap.compactFunCalc_congr`,
  `ContinuousLinearMap.compactFunCalc_const`, `ContinuousLinearMap.compactFunCalc_zero`,
  `ContinuousLinearMap.compactFunCalc_one`, `ContinuousLinearMap.compactFunCalc_id`,
  `ContinuousLinearMap.compactFunCalc_add`, `ContinuousLinearMap.compactFunCalc_sub`,
  `ContinuousLinearMap.compactFunCalc_neg`, `ContinuousLinearMap.compactFunCalc_smul`,
  `ContinuousLinearMap.compactFunCalc_comp`, `ContinuousLinearMap.compactFunCalc_mul`,
  `ContinuousLinearMap.compactFunCalc_comm`,
  `ContinuousLinearMap.isSelfAdjoint_compactFunCalc`,
  `ContinuousLinearMap.nonneg_compactFunCalc`,
  `ContinuousLinearMap.opNorm_compactFunCalc_le`,
  `ContinuousLinearMap.opNorm_compactFunCalc_le_of_nonneg`,
  `ContinuousLinearMap.opNorm_cfcSqrt_comp_le`,
  `ContinuousLinearMap.opNorm_cfcSqrt_comp_compactFunCalc_le`.
* Compatibility with `cfc`, `CFC.rpow`, `CFC.sqrt`, Tikhonov, and Landweber filters:
  `ContinuousLinearMap.compactFunCalc_eq_cfc`,
  `ContinuousLinearMap.compactFunCalc_rpow`,
  `ContinuousLinearMap.compactFunCalc_sqrt`,
  `ContinuousLinearMap.compactFunCalc_tikhonov`,
  `ContinuousLinearMap.landweberFilter`, `ContinuousLinearMap.landweberFilter_def`,
  `ContinuousLinearMap.landweberFilter_zero`, `ContinuousLinearMap.landweberFilter_succ`,
  `ContinuousLinearMap.mul_landweberFilter`, `ContinuousLinearMap.landweberFilter_eq_div`,
  `ContinuousLinearMap.landweberFilter_at_zero`,
  `ContinuousLinearMap.continuous_landweberFilter`,
  `ContinuousLinearMap.compactFunCalc_landweberFilter_zero`,
  `ContinuousLinearMap.compactFunCalc_landweberFilter_succ`,
  `ContinuousLinearMap.one_sub_comp_compactFunCalc_landweberFilter`.

## References

* Gilles Germain, *The general regularisation scheme applied to conditional density estimation*,
  arXiv:2605.09717 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module.End
open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### Eigenvalue Bounds -/

section EigenvalueBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every real eigenvalue `μ` of a bounded linear operator `A : H →L[ℝ] H` satisfies
`|μ| ≤ ‖A‖`. -/
theorem abs_le_opNorm_of_hasEigenvalue {A : H →L[ℝ] H} {μ : ℝ}
    (hμ : HasEigenvalue (A : Module.End ℝ H) μ) : |μ| ≤ ‖A‖ := by
  obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
  rw [mem_eigenspace_iff] at hx
  have hle := A.le_opNorm x
  change ‖(A : Module.End ℝ H) x‖ ≤ ‖A‖ * ‖x‖ at hle
  rw [hx, norm_smul, Real.norm_eq_abs] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx0)

/-- If `A : H →L[ℝ] H` is nonnegative (`0 ≤ A`) with `‖A‖ ≤ M`, then every real eigenvalue `μ` of
`A` lies in `Set.Icc 0 M`. -/
theorem mem_Icc_of_hasEigenvalue_of_nonneg {A : H →L[ℝ] H} (hA : 0 ≤ A) {M : ℝ} (hAM : ‖A‖ ≤ M)
    {μ : ℝ} (hμ : HasEigenvalue (A : Module.End ℝ H) μ) : μ ∈ Set.Icc 0 M := by
  have hpos := nonneg_iff_isPositive.mp hA
  have hμ0 : 0 ≤ μ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
    rw [mem_eigenspace_iff] at hx
    have hnn : 0 ≤ ⟪A x, x⟫_ℝ := by simpa using hpos.inner_nonneg_left x
    have hAx : A x = μ • x := hx
    rw [hAx, real_inner_smul_left, real_inner_self_eq_norm_sq] at hnn
    have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    nlinarith
  have hμM : μ ≤ M := (le_abs_self μ).trans ((abs_le_opNorm_of_hasEigenvalue hμ).trans hAM)
  exact ⟨hμ0, hμM⟩

/-- If `0 ≤ A`, `‖A‖ ≤ M`, and `|g σ| ≤ C` on `Set.Icc 0 M`, then `g` is uniformly bounded on the
eigenvalues of `A`. -/
theorem exists_bound_on_eigenvalues_of_nonneg {A : H →L[ℝ] H} (hA : 0 ≤ A) {M C : ℝ}
    (hAM : ‖A‖ ≤ M) {g : ℝ → ℝ} (hg : ∀ σ ∈ Set.Icc 0 M, |g σ| ≤ C) :
    ∃ C' : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C' :=
  ⟨C, fun μ hμ ↦ hg μ (mem_Icc_of_hasEigenvalue_of_nonneg hA hAM hμ)⟩

/-- Every continuous real function `g` is uniformly bounded on the eigenvalues of any bounded
linear operator `A : H →L[ℝ] H`. -/
theorem exists_bound_on_eigenvalues_of_continuous (A : H →L[ℝ] H) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -‖A‖) (b := ‖A‖)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨C, fun μ hμ ↦ by
    simpa [Real.norm_eq_abs] using hC μ (abs_le.mp (abs_le_opNorm_of_hasEigenvalue hμ))⟩

end EigenvalueBounds

/-! ### Definition, Eigenvector Action, and Basis Independence -/

section CompactFunCalcDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def eigenBasisData {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAs : IsSelfAdjoint A) :
    Σ (s : Set H) (b : HilbertBasis s ℝ H),
      { ν : s → ℝ // ⇑b = ((↑) : s → H) ∧ ∀ x : s, HasEigenvector (A : Module.End ℝ H) (ν x) x } :=
  let h := exists_hilbertBasis_forall_hasEigenvector hAc (isSelfAdjoint_iff_isSymmetric.mp hAs)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

/-- Bounded spectral functional calculus `g(A) : H →L[ℝ] H` of a compact self-adjoint operator
`A` for any real function `g : ℝ → ℝ` uniformly bounded on the eigenvalues of `A`. Defined via an
orthonormal eigenbasis of `A` and `HilbertBasis.spectralMultiplier`, and independent of the choice
of eigenbasis (`eq_compactFunCalc_iff`). -/
def compactFunCalc (A : H →L[ℝ] H) (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    (g : ℝ → ℝ) (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C) :
    H →L[ℝ] H :=
  let data := eigenBasisData hAc hAs
  let b := data.2.1
  let ν := data.2.2.val
  let hev := data.2.2.property.2
  b.spectralMultiplier (fun i ↦ g (ν i))
    ⟨hg.choose, fun i ↦ hg.choose_spec (ν i) (hasEigenvalue_of_hasEigenvector (hev i))⟩

/-- **Characteristic eigenvector identity**: if `A x = μ • x`, then
`compactFunCalc A hAc hAs g hg x = g μ • x`. -/
theorem compactFunCalc_apply_of_apply_eq_smul {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAs : IsSelfAdjoint A) (g : ℝ → ℝ)
    (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C)
    {μ : ℝ} {x : H} (hx : A x = μ • x) :
    compactFunCalc A hAc hAs g hg x = g μ • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  let data := eigenBasisData hAc hAs
  let b := data.2.1
  let ν := data.2.2.val
  let hbcoe := data.2.2.property.1
  let hev := data.2.2.property.2
  have hsym : (A : H →ₗ[ℝ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hAs
  apply b.repr.injective
  ext i
  change b.repr (b.spectralMultiplier (fun j ↦ g (ν j)) _ x) i = b.repr (g μ • x) i
  rw [b.repr_spectralMultiplier, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hν : ν i = μ
  · rw [hν]
  · have hortho := hsym.orthogonalFamily_eigenspaces hν
      ⟨b i, by
        rw [mem_eigenspace_iff]
        have hbi : (b i : H) = (i : H) := congrFun hbcoe i
        rw [hbi]
        exact mem_eigenspace_iff.mp (hev i).1⟩
      ⟨x, mem_eigenspace_iff.mpr hx⟩
    simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] at hortho
    have hrepri : b.repr x i = 0 := by
      rw [b.repr_apply_apply]
      exact hortho
    rw [hrepri, mul_zero, mul_zero]

/-- **Uniqueness and basis independence**: a bounded linear operator `B : H →L[ℝ] H` equals
`compactFunCalc A hAc hAs g hg` if and only if `B x = g μ • x` for every `μ : ℝ` and `x : H`
satisfying `A x = μ • x`. -/
theorem eq_compactFunCalc_iff {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    (g : ℝ → ℝ) (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C)
    (B : H →L[ℝ] H) :
    B = compactFunCalc A hAc hAs g hg ↔ ∀ (μ : ℝ) (x : H), A x = μ • x → B x = g μ • x := by
  refine ⟨fun h μ x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact compactFunCalc_apply_of_apply_eq_smul hAc hAs g hg hx
  · set T := compactFunCalc A hAc hAs g hg
    let E : Submodule ℝ H := ⨆ μ : ℝ, eigenspace (A : Module.End ℝ H) μ
    have hbot : Eᗮ = ⊥ :=
      orthogonalComplement_iSup_eigenspaces_eq_bot hAc (isSelfAdjoint_iff_isSymmetric.mp hAs)
    have hdense : Dense (E : Set H) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
      exact hbot
    have hEqOn : Set.EqOn B T (E : Set H) := by
      intro x hx
      have hle : E ≤ LinearMap.eqLocus (B : H →ₗ[ℝ] H) (T : H →ₗ[ℝ] H) := by
        refine iSup_le fun μ y hy ↦ ?_
        rw [mem_eigenspace_iff] at hy
        rw [LinearMap.mem_eqLocus, coe_coe, coe_coe, h μ y hy,
          compactFunCalc_apply_of_apply_eq_smul hAc hAs g hg hy]
      exact hle hx
    exact ext fun x ↦ (eqOn_closure_span (s := (E : Set H)) hEqOn)
      (by
        rw [Submodule.span_eq]
        exact hdense x)

end CompactFunCalcDef

/-! ### Algebraic Laws, Self-Adjointness, Positivity, and Operator Norm Bounds -/

section AlgebraAndNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Congruence: `compactFunCalc` depends only on the values of `g` on the eigenvalues of `A`. -/
theorem compactFunCalc_congr {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ| ≤ C)
    (hg₂ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₂ μ| ≤ C)
    (hfg : ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → g₁ μ = g₂ μ) :
    compactFunCalc A hAc hAs g₁ hg₁ = compactFunCalc A hAc hAs g₂ hg₂ := by
  refine (eq_compactFunCalc_iff hAc hAs g₂ hg₂ _).mpr fun μ x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hμ : HasEigenvalue (A : Module.End ℝ H) μ :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hx, hx0⟩
  rw [compactFunCalc_apply_of_apply_eq_smul hAc hAs g₁ hg₁ hx, hfg μ hμ]

/-- Constant filter `fun _ ↦ c` yields `c • 1`. -/
@[simp]
theorem compactFunCalc_const {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    (c : ℝ) (hc : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |c| ≤ C :=
      ⟨|c|, fun _ _ ↦ le_rfl⟩) :
    compactFunCalc A hAc hAs (fun _ ↦ c) hc = c • (1 : H →L[ℝ] H) :=
  ((eq_compactFunCalc_iff hAc hAs _ hc _).mpr fun _ _ _ ↦ rfl).symm

/-- Zero filter yields `0`. -/
theorem compactFunCalc_zero {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    (h0 : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |(0 : ℝ)| ≤ C :=
      ⟨0, fun _ _ ↦ by simp⟩) :
    compactFunCalc A hAc hAs (fun _ ↦ 0) h0 = 0 := by
  rw [compactFunCalc_const hAc hAs 0 h0, zero_smul]

/-- Unit filter `fun _ ↦ 1` yields `1`. -/
theorem compactFunCalc_one {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    (h1 : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |(1 : ℝ)| ≤ C :=
      ⟨1, fun _ _ ↦ by simp⟩) :
    compactFunCalc A hAc hAs (fun _ ↦ 1) h1 = 1 := by
  rw [compactFunCalc_const hAc hAs 1 h1, one_smul]

/-- Identity filter `id` recovers `A`. -/
@[simp]
theorem compactFunCalc_id {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    (hid : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |μ| ≤ C :=
      ⟨‖A‖, fun _ hμ ↦ abs_le_opNorm_of_hasEigenvalue hμ⟩) :
    compactFunCalc A hAc hAs id hid = A :=
  ((eq_compactFunCalc_iff hAc hAs id hid A).mpr fun _ _ hx ↦ hx).symm

/-- Additivity of `compactFunCalc` in the filter function. -/
theorem compactFunCalc_add {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ| ≤ C)
    (hg₂ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₂ μ| ≤ C)
    (hsum : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ + g₂ μ| ≤ C :=
      ⟨hg₁.choose + hg₂.choose, fun μ hμ ↦
        (abs_add_le _ _).trans (add_le_add (hg₁.choose_spec μ hμ) (hg₂.choose_spec μ hμ))⟩) :
    compactFunCalc A hAc hAs g₁ hg₁ + compactFunCalc A hAc hAs g₂ hg₂ =
      compactFunCalc A hAc hAs (fun σ ↦ g₁ σ + g₂ σ) hsum := by
  refine (eq_compactFunCalc_iff hAc hAs (fun σ ↦ g₁ σ + g₂ σ) hsum _).mpr fun μ x hx ↦ ?_
  rw [add_apply, compactFunCalc_apply_of_apply_eq_smul hAc hAs g₁ hg₁ hx,
    compactFunCalc_apply_of_apply_eq_smul hAc hAs g₂ hg₂ hx, add_smul]

/-- Subtractivity of `compactFunCalc` in the filter function. -/
theorem compactFunCalc_sub {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ| ≤ C)
    (hg₂ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₂ μ| ≤ C)
    (hdiff : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ - g₂ μ| ≤ C :=
      ⟨hg₁.choose + hg₂.choose, fun μ hμ ↦
        (abs_sub _ _).trans (add_le_add (hg₁.choose_spec μ hμ) (hg₂.choose_spec μ hμ))⟩) :
    compactFunCalc A hAc hAs g₁ hg₁ - compactFunCalc A hAc hAs g₂ hg₂ =
      compactFunCalc A hAc hAs (fun σ ↦ g₁ σ - g₂ σ) hdiff := by
  refine (eq_compactFunCalc_iff hAc hAs (fun σ ↦ g₁ σ - g₂ σ) hdiff _).mpr fun μ x hx ↦ ?_
  rw [sub_apply, compactFunCalc_apply_of_apply_eq_smul hAc hAs g₁ hg₁ hx,
    compactFunCalc_apply_of_apply_eq_smul hAc hAs g₂ hg₂ hx, sub_smul]

/-- Negation of `compactFunCalc` negates the filter function. -/
theorem compactFunCalc_neg {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g : ℝ → ℝ}
    (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C)
    (hneg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |-g μ| ≤ C :=
      ⟨hg.choose, fun μ hμ ↦ by simpa using hg.choose_spec μ hμ⟩) :
    -compactFunCalc A hAc hAs g hg = compactFunCalc A hAc hAs (fun σ ↦ -g σ) hneg := by
  refine (eq_compactFunCalc_iff hAc hAs (fun σ ↦ -g σ) hneg _).mpr fun μ x hx ↦ ?_
  rw [neg_apply, compactFunCalc_apply_of_apply_eq_smul hAc hAs g hg hx, neg_smul]

/-- Scalar multiplication of `compactFunCalc` scales the filter function. -/
theorem compactFunCalc_smul {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    (c : ℝ) {g : ℝ → ℝ}
    (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C)
    (hcg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |c * g μ| ≤ C :=
      ⟨|c| * max hg.choose 0, fun μ hμ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hg.choose_spec μ hμ).trans (le_max_left _ _))
          (abs_nonneg c)⟩) :
    c • compactFunCalc A hAc hAs g hg = compactFunCalc A hAc hAs (fun σ ↦ c * g σ) hcg := by
  refine (eq_compactFunCalc_iff hAc hAs (fun σ ↦ c * g σ) hcg _).mpr fun μ x hx ↦ ?_
  rw [smul_apply, compactFunCalc_apply_of_apply_eq_smul hAc hAs g hg hx, smul_smul]

/-- Composition of `compactFunCalc` operators multiplies their filter functions. -/
theorem compactFunCalc_comp {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ| ≤ C)
    (hg₂ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₂ μ| ≤ C)
    (hprod : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ * g₂ μ| ≤ C :=
      ⟨max hg₁.choose 0 * max hg₂.choose 0, fun μ hμ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((hg₁.choose_spec μ hμ).trans (le_max_left _ _))
          ((hg₂.choose_spec μ hμ).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩) :
    (compactFunCalc A hAc hAs g₁ hg₁).comp (compactFunCalc A hAc hAs g₂ hg₂) =
      compactFunCalc A hAc hAs (fun σ ↦ g₁ σ * g₂ σ) hprod := by
  refine (eq_compactFunCalc_iff hAc hAs (fun σ ↦ g₁ σ * g₂ σ) hprod _).mpr fun μ x hx ↦ ?_
  rw [comp_apply, compactFunCalc_apply_of_apply_eq_smul hAc hAs g₂ hg₂ hx, map_smul,
    compactFunCalc_apply_of_apply_eq_smul hAc hAs g₁ hg₁ hx, smul_smul, mul_comm]

/-- Multiplication in `H →L[ℝ] H` of `compactFunCalc` operators multiplies their filter
functions. -/
theorem compactFunCalc_mul {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ| ≤ C)
    (hg₂ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₂ μ| ≤ C)
    (hprod : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ * g₂ μ| ≤ C :=
      ⟨max hg₁.choose 0 * max hg₂.choose 0, fun μ hμ ↦ by
        rw [abs_mul]
        exact mul_le_mul ((hg₁.choose_spec μ hμ).trans (le_max_left _ _))
          ((hg₂.choose_spec μ hμ).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩) :
    compactFunCalc A hAc hAs g₁ hg₁ * compactFunCalc A hAc hAs g₂ hg₂ =
      compactFunCalc A hAc hAs (fun σ ↦ g₁ σ * g₂ σ) hprod :=
  compactFunCalc_comp hAc hAs hg₁ hg₂ hprod

/-- Any two `compactFunCalc` operators of the same `A` commute. -/
theorem compactFunCalc_comm {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₁ μ| ≤ C)
    (hg₂ : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g₂ μ| ≤ C) :
    Commute (compactFunCalc A hAc hAs g₁ hg₁) (compactFunCalc A hAc hAs g₂ hg₂) := by
  rw [Commute, SemiconjBy, mul_def, mul_def, compactFunCalc_comp hAc hAs hg₁ hg₂,
    compactFunCalc_comp hAc hAs hg₂ hg₁]
  exact compactFunCalc_congr hAc hAs _ _ fun μ _ ↦ mul_comm _ _

/-- Every `compactFunCalc A hAc hAs g hg` is self-adjoint. -/
theorem isSelfAdjoint_compactFunCalc {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAs : IsSelfAdjoint A) (g : ℝ → ℝ)
    (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C) :
    IsSelfAdjoint (compactFunCalc A hAc hAs g hg) :=
  isSelfAdjoint_iff'.mpr ((eigenBasisData hAc hAs).2.1.adjoint_spectralMultiplier _ _)

/-- If `g μ ≥ 0` for every eigenvalue `μ` of `A`, then `0 ≤ compactFunCalc A hAc hAs g hg`. -/
theorem nonneg_compactFunCalc {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g : ℝ → ℝ} (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C)
    (hnn : ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → 0 ≤ g μ) :
    0 ≤ compactFunCalc A hAc hAs g hg := by
  rw [nonneg_iff_isPositive, isPositive_iff']
  refine ⟨isSelfAdjoint_compactFunCalc hAc hAs g hg, fun x ↦ ?_⟩
  let data := eigenBasisData hAc hAs
  exact data.2.1.inner_spectralMultiplier_self_nonneg _
    (fun i ↦ hnn _ (hasEigenvalue_of_hasEigenvector (data.2.2.property.2 i))) x

/-- **Operator norm bound**: if `0 ≤ C` and `|g μ| ≤ C` on all eigenvalues of `A`, then
`‖compactFunCalc A hAc hAs g hg‖ ≤ C`. -/
theorem opNorm_compactFunCalc_le {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAs : IsSelfAdjoint A) {g : ℝ → ℝ}
    (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C) :
    ‖compactFunCalc A hAc hAs g hg‖ ≤ C := by
  let data := eigenBasisData hAc hAs
  exact data.2.1.norm_spectralMultiplier_le _ _ hC
    fun i ↦ hbound _ (hasEigenvalue_of_hasEigenvector (data.2.2.property.2 i))

/-- **Operator norm bound for nonnegative `A`**: if `0 ≤ A`, `‖A‖ ≤ M`, `0 ≤ C`, and
`∀ σ ∈ Set.Icc 0 M, |g σ| ≤ C`, then `‖compactFunCalc A hAc hAs g hg‖ ≤ C`. -/
theorem opNorm_compactFunCalc_le_of_nonneg {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hA : 0 ≤ A)
    {M C : ℝ} (hAM : ‖A‖ ≤ M) (hC : 0 ≤ C) {g : ℝ → ℝ}
    (hbound : ∀ σ ∈ Set.Icc 0 M, |g σ| ≤ C)
    (hg : ∃ C' : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C' :=
      exists_bound_on_eigenvalues_of_nonneg hA hAM hbound) :
    ‖compactFunCalc A hAc hA.isSelfAdjoint g hg‖ ≤ C :=
  opNorm_compactFunCalc_le hAc hA.isSelfAdjoint hg hC
    fun μ hμ ↦ hbound μ (mem_Icc_of_hasEigenvalue_of_nonneg hA hAM hμ)

/-- **Half-step interpolation norm bound**: for any `0 ≤ A : H →L[ℝ] H` and bounded operator
`G : H' →L[ℝ] H` with `‖A.comp G‖ ≤ D` and `‖G‖ ≤ B`, we have
`‖(CFC.sqrt A).comp G‖ ≤ Real.sqrt (D * B)`. -/
theorem opNorm_cfcSqrt_comp_le {H' : Type*} [SeminormedAddCommGroup H'] [NormedSpace ℝ H']
    {A : H →L[ℝ] H} (hA : 0 ≤ A) (G : H' →L[ℝ] H) {D B : ℝ}
    (hAD : ‖A.comp G‖ ≤ D) (hgB : ‖G‖ ≤ B) :
    ‖(CFC.sqrt A).comp G‖ ≤ Real.sqrt (D * B) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans hAD
  have hB : 0 ≤ B := (norm_nonneg _).trans hgB
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun h ↦ ?_
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg h)) ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hD hB), comp_apply,
    ← real_inner_self_eq_norm_sq, inner_sqrt_apply_sqrt_apply_eq_inner hA]
  have hcs := abs_real_inner_le_norm (A (G h)) (G h)
  have h1 : ‖A (G h)‖ ≤ D * ‖h‖ := (le_opNorm (A.comp G) h).trans
    (mul_le_mul_of_nonneg_right hAD (norm_nonneg h))
  have h2 : ‖G h‖ ≤ B * ‖h‖ := (le_opNorm G h).trans
    (mul_le_mul_of_nonneg_right hgB (norm_nonneg h))
  calc ⟪A (G h), G h⟫_ℝ ≤ |⟪A (G h), G h⟫_ℝ| := le_abs_self _
    _ ≤ ‖A (G h)‖ * ‖G h‖ := hcs
    _ ≤ (D * ‖h‖) * (B * ‖h‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = D * B * ‖h‖ ^ 2 := by ring

/-- **Half-step interpolation norm bound**: if `0 ≤ A`, `‖A.comp (g(A))‖ ≤ D`, and `‖g(A)‖ ≤ B`,
then `‖(CFC.sqrt A).comp (g(A))‖ ≤ Real.sqrt (D * B)`. -/
theorem opNorm_cfcSqrt_comp_compactFunCalc_le {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hA : 0 ≤ A) {g : ℝ → ℝ}
    (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C)
    {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hAD : ‖A.comp (compactFunCalc A hAc hA.isSelfAdjoint g hg)‖ ≤ D)
    (hgB : ‖compactFunCalc A hAc hA.isSelfAdjoint g hg‖ ≤ B) :
    ‖(CFC.sqrt A).comp (compactFunCalc A hAc hA.isSelfAdjoint g hg)‖ ≤ Real.sqrt (D * B) := by
  have _ := hD
  have _ := hB
  exact opNorm_cfcSqrt_comp_le hA _ hAD hgB

end AlgebraAndNorm

/-! ### Compatibility with `cfc`, `CFC.rpow`, `CFC.sqrt`, Tikhonov, and Landweber -/

section Compatibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma cfcHom_apply_of_apply_eq_smul {A : H →L[ℝ] H} (hAs : IsSelfAdjoint A)
    {μ : ℝ} {x : H} (hx : A x = μ • x)
    (hμ : μ ∈ spectrum ℝ A) (f : C(spectrum ℝ A, ℝ)) :
    cfcHom hAs f x = f ⟨μ, hμ⟩ • x := by
  have : CompactSpace (spectrum ℝ A) :=
    isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum A)
  let P : C(spectrum ℝ A, ℝ) → Prop := fun φ ↦ cfcHom hAs φ x = φ ⟨μ, hμ⟩ • x
  change P f
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    dsimp only [P]
    have hr : ContinuousMap.const (spectrum ℝ A) r = algebraMap ℝ C(spectrum ℝ A, ℝ) r := rfl
    rw [hr, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    rfl
  | id =>
    dsimp only [P]
    rw [cfcHom_id hAs]
    exact hx
  | star_id =>
    dsimp only [P]
    rw [map_star, cfcHom_id hAs]
    change (star A) x = star (μ : ℝ) • x
    rw [hAs.star_eq, star_trivial, hx]
  | add f₁ f₂ hf₁ hf₂ =>
    dsimp only [P] at hf₁ hf₂ ⊢
    rw [map_add, add_apply, hf₁, hf₂, add_apply, add_smul]
  | mul f₁ f₂ hf₁ hf₂ =>
    dsimp only [P] at hf₁ hf₂ ⊢
    rw [map_mul, mul_apply_eq_comp, hf₂, map_smul, hf₁, mul_apply,
      smul_smul, mul_comm]
  | frequently f hf =>
    have hclosed : IsClosed {φ : C(spectrum ℝ A, ℝ) | cfcHom hAs φ x = φ ⟨μ, hμ⟩ • x} := by
      refine isClosed_eq ?_ ?_
      · exact ((ContinuousLinearMap.apply ℝ H x).continuous).comp (cfcHom_continuous hAs)
      · exact ((continuous_eval_const (⟨μ, hμ⟩ : spectrum ℝ A)).smul continuous_const)
    exact hclosed.closure_subset_iff.mpr subset_rfl (mem_closure_iff_frequently.mpr hf)

private lemma cfc_apply_of_apply_eq_smul_real {A : H →L[ℝ] H} (hAs : IsSelfAdjoint A)
    {g : ℝ → ℝ} (hg : ContinuousOn g (spectrum ℝ A)) {μ : ℝ} {x : H} (hx : A x = μ • x) :
    cfc g A x = g μ • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hμ : μ ∈ spectrum ℝ A := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hx, hx0⟩).mem_spectrum
  rw [cfc_apply g A hAs hg]
  simpa using cfcHom_apply_of_apply_eq_smul hAs hx hμ ⟨_, hg.domRestrict⟩

/-- **Compatibility with Mathlib's `cfc`**: if `g` is continuous on `spectrum ℝ A`, then
`compactFunCalc A hAc hAs g hg = cfc g A`. -/
theorem compactFunCalc_eq_cfc {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hAs : IsSelfAdjoint A)
    {g : ℝ → ℝ} (hg : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |g μ| ≤ C)
    (hcont : ContinuousOn g (spectrum ℝ A)) :
    compactFunCalc A hAc hAs g hg = cfc g A :=
  ((eq_compactFunCalc_iff hAc hAs g hg (cfc g A)).mpr
    fun _ _ hx ↦ cfc_apply_of_apply_eq_smul_real hAs hcont hx).symm

/-- **Compatibility with fractional powers `CFC.rpow`**: for `0 ≤ A` and `0 < r`,
`compactFunCalc A hAc hA.isSelfAdjoint (fun σ ↦ σ ^ r) _ = A ^ r`. -/
theorem compactFunCalc_rpow {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hA : 0 ≤ A)
    {r : ℝ} (hr : 0 < r)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |μ ^ r| ≤ C :=
      exists_bound_on_eigenvalues_of_nonneg hA (le_refl ‖A‖) (C := ‖A‖ ^ r) fun σ hσ ↦ by
        rw [abs_of_nonneg (Real.rpow_nonneg hσ.1 r)]
        exact Real.rpow_le_rpow hσ.1 hσ.2 hr.le) :
    compactFunCalc A hAc hA.isSelfAdjoint (fun σ ↦ σ ^ r) hbd = A ^ r := by
  rw [CFC.rpow_eq_cfc_real hA]
  exact compactFunCalc_eq_cfc hAc hA.isSelfAdjoint hbd
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr.le)

/-- **Compatibility with `CFC.sqrt`**: for `0 ≤ A`,
`compactFunCalc A hAc hA.isSelfAdjoint Real.sqrt _ = CFC.sqrt A`. -/
theorem compactFunCalc_sqrt {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hA : 0 ≤ A)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |Real.sqrt μ| ≤ C :=
      exists_bound_on_eigenvalues_of_nonneg hA (le_refl ‖A‖) (C := Real.sqrt ‖A‖) fun σ hσ ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg σ)]
        exact Real.sqrt_le_sqrt hσ.2) :
    compactFunCalc A hAc hA.isSelfAdjoint Real.sqrt hbd = CFC.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc]
  exact compactFunCalc_eq_cfc hAc hA.isSelfAdjoint hbd Real.continuous_sqrt.continuousOn

/-- **Compatibility with Tikhonov resolvent**: for `0 ≤ A` and `0 < lam`,
`compactFunCalc A hAc hA.isSelfAdjoint (fun σ ↦ (σ + lam)⁻¹) _` equals
`(posAddSmulEquiv A (nonneg_iff_isPositive.mp hA) hlam).symm.toContinuousLinearMap`. -/
theorem compactFunCalc_tikhonov {A : H →L[ℝ] H} (hAc : IsCompactOperator A) (hA : 0 ≤ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ → |(μ + lam)⁻¹| ≤ C :=
      exists_bound_on_eigenvalues_of_nonneg hA (le_refl ‖A‖) (C := lam⁻¹) fun σ hσ ↦ by
        have hpos : 0 < σ + lam := by linarith [hσ.1]
        rw [abs_of_pos (inv_pos.mpr hpos)]
        exact inv_anti₀ hlam (by linarith [hσ.1])) :
    compactFunCalc A hAc hA.isSelfAdjoint (fun σ ↦ (σ + lam)⁻¹) hbd =
      (posAddSmulEquiv A (nonneg_iff_isPositive.mp hA) hlam).symm.toContinuousLinearMap := by
  set R := posAddSmulEquiv A (nonneg_iff_isPositive.mp hA) hlam
  refine ((eq_compactFunCalc_iff hAc hA.isSelfAdjoint (fun σ ↦ (σ + lam)⁻¹) hbd
    R.symm.toContinuousLinearMap).mpr fun μ x hx ↦ ?_).symm
  rw [ContinuousLinearEquiv.coe_coe]
  apply R.injective
  rw [R.apply_symm_apply, posAddSmulEquiv_apply, map_smul, hx, smul_smul, smul_smul, ← add_smul]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hμ : 0 ≤ μ := (mem_Icc_of_hasEigenvalue_of_nonneg hA (le_refl ‖A‖)
    (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hx, hx0⟩)).1
  have hne : μ + lam ≠ 0 := by linarith
  rw [mul_comm lam _, ← mul_add, inv_mul_cancel₀ hne, one_smul]

end Compatibility

/-! ### Landweber Polynomial Filters -/

section Landweber

/-- Landweber filter polynomial
`g_t(σ) = ∑ i ∈ Finset.range t, δ i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - δ j * σ)`
associated with step-size sequence `δ : ℕ → ℝ` and iteration count `t : ℕ`. -/
@[expose] def landweberFilter (δ : ℕ → ℝ) (t : ℕ) (σ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range t, δ i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - δ j * σ)

/-- Definitional formula for `ContinuousLinearMap.landweberFilter`. -/
theorem landweberFilter_def (δ : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    landweberFilter δ t σ =
      ∑ i ∈ Finset.range t, δ i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - δ j * σ) := rfl

/-- At `t = 0`, the Landweber filter vanishes identically. -/
@[simp]
theorem landweberFilter_zero (δ : ℕ → ℝ) (σ : ℝ) : landweberFilter δ 0 σ = 0 := by
  simp [landweberFilter_def]

/-- Recurrence relation for the Landweber filter:
`landweberFilter δ (t + 1) σ = (1 - δ t * σ) * landweberFilter δ t σ + δ t`. -/
theorem landweberFilter_succ (δ : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    landweberFilter δ (t + 1) σ = (1 - δ t * σ) * landweberFilter δ t σ + δ t := by
  rw [landweberFilter_def, Finset.sum_range_succ, landweberFilter_def, Finset.mul_sum]
  have hlast : δ t * ∏ j ∈ Finset.Ico (t + 1) (t + 1), (1 - δ j * σ) = δ t := by
    simp
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i + 1 ≤ t := Finset.mem_range.mp hi
  rw [Finset.prod_Ico_succ_top hit]
  ring

/-- Polynomial identity for the Landweber residual:
`σ * landweberFilter δ t σ = 1 - ∏ j ∈ Finset.range t, (1 - δ j * σ)`. -/
theorem mul_landweberFilter (δ : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    σ * landweberFilter δ t σ = 1 - ∏ j ∈ Finset.range t, (1 - δ j * σ) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [landweberFilter_succ, Finset.prod_range_succ]
    calc σ * ((1 - δ k * σ) * landweberFilter δ k σ + δ k)
        = (1 - δ k * σ) * (σ * landweberFilter δ k σ) + δ k * σ := by ring
      _ = (1 - δ k * σ) * (1 - ∏ j ∈ Finset.range k, (1 - δ j * σ)) + δ k * σ := by rw [ih]
      _ = 1 - (∏ j ∈ Finset.range k, (1 - δ j * σ)) * (1 - δ k * σ) := by ring

/-- Exact quotient formula for `landweberFilter` at nonzero `σ`:
`landweberFilter δ t σ = (1 - ∏ j ∈ Finset.range t, (1 - δ j * σ)) / σ`. -/
theorem landweberFilter_eq_div (δ : ℕ → ℝ) (t : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    landweberFilter δ t σ = (1 - ∏ j ∈ Finset.range t, (1 - δ j * σ)) / σ := by
  rw [← mul_landweberFilter, mul_div_cancel_left₀ _ hσ]

/-- At `σ = 0`, `landweberFilter δ t 0` equals the cumulative step-size sum
`∑ i ∈ Finset.range t, δ i`. -/
@[simp]
theorem landweberFilter_at_zero (δ : ℕ → ℝ) (t : ℕ) :
    landweberFilter δ t 0 = ∑ i ∈ Finset.range t, δ i := by
  simp [landweberFilter_def]

/-- The Landweber filter `σ ↦ landweberFilter δ t σ` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_landweberFilter (δ : ℕ → ℝ) (t : ℕ) :
    Continuous (landweberFilter δ t) := by
  rw [funext (landweberFilter_def δ t)]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  refine continuous_const.mul (continuous_finsetProd _ fun j _ ↦ ?_)
  exact continuous_const.sub (continuous_const.mul continuous_id)

section LandweberOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At `t = 0`, `compactFunCalc A hAc hAs (landweberFilter δ 0) _ = 0`. -/
@[simp]
theorem compactFunCalc_landweberFilter_zero {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAs : IsSelfAdjoint A) (δ : ℕ → ℝ)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ,
      HasEigenvalue (A : Module.End ℝ H) μ → |landweberFilter δ 0 μ| ≤ C :=
      exists_bound_on_eigenvalues_of_continuous A (continuous_landweberFilter δ 0)) :
    compactFunCalc A hAc hAs (landweberFilter δ 0) hbd = 0 := by
  rw [← compactFunCalc_zero hAc hAs]
  exact compactFunCalc_congr hAc hAs hbd _ fun μ _ ↦ landweberFilter_zero δ μ

/-- Operator Landweber iteration identity:
`compactFunCalc A hAc hAs (landweberFilter δ (t + 1)) _` equals
`(1 - δ t • A).comp (compactFunCalc A hAc hAs (landweberFilter δ t) _) + δ t • 1`. -/
theorem compactFunCalc_landweberFilter_succ {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAs : IsSelfAdjoint A) (δ : ℕ → ℝ) (t : ℕ)
    (hbd1 : ∃ C : ℝ, ∀ μ : ℝ,
      HasEigenvalue (A : Module.End ℝ H) μ → |landweberFilter δ (t + 1) μ| ≤ C :=
      exists_bound_on_eigenvalues_of_continuous A (continuous_landweberFilter δ (t + 1)))
    (hbd0 : ∃ C : ℝ, ∀ μ : ℝ,
      HasEigenvalue (A : Module.End ℝ H) μ → |landweberFilter δ t μ| ≤ C :=
      exists_bound_on_eigenvalues_of_continuous A (continuous_landweberFilter δ t)) :
    compactFunCalc A hAc hAs (landweberFilter δ (t + 1)) hbd1 =
      (1 - δ t • A).comp (compactFunCalc A hAc hAs (landweberFilter δ t) hbd0) +
        δ t • (1 : H →L[ℝ] H) := by
  refine ((eq_compactFunCalc_iff hAc hAs (landweberFilter δ (t + 1)) hbd1 _).mpr
    fun μ x hx ↦ ?_).symm
  rw [add_apply, comp_apply, compactFunCalc_apply_of_apply_eq_smul hAc hAs _ hbd0 hx,
    sub_apply, one_apply_eq_self, smul_apply, map_smul, hx, smul_apply, one_apply_eq_self,
    smul_smul, smul_smul, landweberFilter_succ]
  module

/-- Operator Landweber residual polynomial identity:
`1 - A.comp (compactFunCalc A hAc hAs (landweberFilter δ t) _) =`
`compactFunCalc A hAc hAs (fun σ ↦ ∏ j ∈ Finset.range t, (1 - δ j * σ)) _`. -/
theorem one_sub_comp_compactFunCalc_landweberFilter {A : H →L[ℝ] H} (hAc : IsCompactOperator A)
    (hAs : IsSelfAdjoint A) (δ : ℕ → ℝ) (t : ℕ)
    (hbd : ∃ C : ℝ, ∀ μ : ℝ,
      HasEigenvalue (A : Module.End ℝ H) μ → |landweberFilter δ t μ| ≤ C :=
      exists_bound_on_eigenvalues_of_continuous A (continuous_landweberFilter δ t))
    (hprod : ∃ C : ℝ, ∀ μ : ℝ, HasEigenvalue (A : Module.End ℝ H) μ →
      |∏ j ∈ Finset.range t, (1 - δ j * μ)| ≤ C :=
      exists_bound_on_eigenvalues_of_continuous A
        (continuous_finsetProd _ fun _ _ ↦
          continuous_const.sub (continuous_const.mul continuous_id))) :
    1 - A.comp (compactFunCalc A hAc hAs (landweberFilter δ t) hbd) =
      compactFunCalc A hAc hAs (fun σ ↦ ∏ j ∈ Finset.range t, (1 - δ j * σ)) hprod := by
  refine (eq_compactFunCalc_iff hAc hAs _ hprod _).mpr fun μ x hx ↦ ?_
  rw [sub_apply, one_apply_eq_self, comp_apply,
    compactFunCalc_apply_of_apply_eq_smul hAc hAs _ hbd hx, map_smul, hx, smul_smul,
    mul_comm (landweberFilter δ t μ) μ, mul_landweberFilter, sub_smul, one_smul]
  abel

end LandweberOp

end Landweber

end ContinuousLinearMap
