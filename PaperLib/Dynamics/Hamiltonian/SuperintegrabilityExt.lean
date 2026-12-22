module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Manifold.Opens

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.RegularValue.Rank
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Superintegrable Hamiltonian Systems and Sundman Conformal Multipliers

Foundations under standard Lean axioms for superintegrable and maximally superintegrable
Hamiltonian systems on finite-dimensional symplectic manifolds, Sundman conformal multiplier
Poisson-bracket identities on open phase-space domains, complex-pair first-integral constructors,
exterior-product functional independence criteria, weighted polynomial leading-determinant bounds,
and real-analytic density of regular loci.

## Main declarations

- **Superintegrable systems**: `Dynamics.joinIntegrals`, `Dynamics.joinIntegrals_def`,
  `Dynamics.joinIntegrals_inl`, `Dynamics.joinIntegrals_inr`, `Dynamics.IsSuperintegrable`,
  `Dynamics.IsMaximallySuperintegrable`,
  `Dynamics.IsSuperintegrable.isOpen_setOf_isRegularPoint`.
- **Dimensional upper bound ($2n - 1$ theorem)**:
  `Dynamics.hamiltonianVectorField_mem_ker_of_isFirstIntegral`,
  `Dynamics.card_le_finrank_sub_one_of_isRegularPoint`,
  `Dynamics.card_le_finrank_sub_one_of_dense`,
  `Dynamics.IsSuperintegrable.card_additional_le`.
- **Standard symplectic opens & Sundman conformal bracket calculus**:
  `Dynamics.stdSymplecticFormOn`, `Dynamics.isSymplectic_stdSymplecticFormOn`,
  `Dynamics.stdSymplecticFormOn_poissonBracket`,
  `Dynamics.stdSymplecticForm_poissonBracket_conformal_ham`,
  `Dynamics.stdSymplecticForm_poissonBracket_conformal_pair`,
  `Dynamics.poissonBracket_sq_add_mul_sq`, `Dynamics.isFirstIntegral_sq_add_mul_sq`,
  `Dynamics.isFirstIntegral_mul_add_mul`, `Dynamics.isFirstIntegral_mul_sub_mul`.
- **Exterior-product independence & analytic regular loci**:
  `Dynamics.wedgeOneForms`, `Dynamics.wedgeOneForms_apply_eq_det`,
  `Dynamics.isRegularPoint_iff_wedgeOneForms_ne_zero`,
  `Dynamics.wedgeOneForms_eq_zero_of_last_eq_sum`, `Dynamics.det_weighted_lead_eq`,
  `Dynamics.exists_eval_det_ne_zero_of_weighted_lead_det_ne_zero`,
  `Dynamics.dense_setOf_isRegularPoint_of_analytic`.
- **Witnesses**:
  `Dynamics.exists_isMaximallySuperintegrable_threeDim`,
  `Dynamics.exists_not_isSuperintegrable_of_dependent`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### Superintegrable and maximally superintegrable systems -/

section Superintegrable

/-- Combine two families of scalar functions `F : M → ι → ℝ` and `G : M → κ → ℝ` into a single
family indexed by the disjoint union `ι ⊕ κ`. -/
def joinIntegrals {M ι κ : Type*} (F : M → ι → ℝ) (G : M → κ → ℝ) (x : M) : ι ⊕ κ → ℝ :=
  Sum.elim (F x) (G x)

/-- Definitional equation for `Dynamics.joinIntegrals`. -/
theorem joinIntegrals_def {M ι κ : Type*} (F : M → ι → ℝ) (G : M → κ → ℝ) (x : M) :
    joinIntegrals F G x = Sum.elim (F x) (G x) :=
  rfl

/-- Evaluation of `Dynamics.joinIntegrals` on a left index. -/
@[simp]
theorem joinIntegrals_inl {M ι κ : Type*} (F : M → ι → ℝ) (G : M → κ → ℝ) (x : M) (i : ι) :
    joinIntegrals F G x (Sum.inl i) = F x i :=
  rfl

/-- Evaluation of `Dynamics.joinIntegrals` on a right index. -/
@[simp]
theorem joinIntegrals_inr {M ι κ : Type*} (F : M → ι → ℝ) (G : M → κ → ℝ) (x : M) (a : κ) :
    joinIntegrals F G x (Sum.inr a) = G x a :=
  rfl

/-- Joining two smooth families of real functions produces a smooth family. -/
theorem contMDiff_joinIntegrals {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H₀ M] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : M → ι → ℝ} {G : M → κ → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
    (hG : ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ G) :
    ContMDiff I 𝓘(ℝ, ι ⊕ κ → ℝ) ∞ (joinIntegrals F G) := by
  rw [contMDiff_pi_module_iff]
  rintro (i | a)
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff.comp hF
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) a).contMDiff.comp hG

/-- A smooth Hamiltonian `H` on a symplectic manifold `(M, σ)` is **superintegrable** with
base involutive integrable system `F : M → ι → ℝ` and additional integrals `G : M → κ → ℝ` when
every component of `F` and `G` is a first integral of `H`, the combined integral map `(F, G)` has
dense regular locus, and at least one additional integral is present. -/
structure IsSuperintegrable {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ) (F : M → ι → ℝ) (G : M → κ → ℝ) : Prop where
  /-- The base family `F` is a completely integrable system for `σ`. -/
  integrable : σ.IsIntegrableSystem F
  /-- The Hamiltonian `H` is smooth. -/
  contMDiff_hamiltonian : ContMDiff I 𝓘(ℝ) ∞ H
  /-- Each base integral `F_i` is a first integral of `H`. -/
  isFirstIntegral_involutive : ∀ i, σ.IsFirstIntegral H (F · i)
  /-- The additional integral map `G` is smooth. -/
  contMDiff_additional : ContMDiff I 𝓘(ℝ, κ → ℝ) ∞ G
  /-- Each additional integral `G_a` is a first integral of `H`. -/
  isFirstIntegral_additional : ∀ a, σ.IsFirstIntegral H (G · a)
  /-- The combined family `(F, G)` is regular on a dense subset of `M`. -/
  dense_setOf_isRegularPoint :
    Dense {x | TauCeti.IsRegularPoint I 𝓘(ℝ, ι ⊕ κ → ℝ) (joinIntegrals F G) x}
  /-- There is at least one additional first integral beyond the involutive base. -/
  card_additional_pos : 0 < Fintype.card κ

/-- A superintegrable system is **maximally superintegrable** when the total number of independent
first integrals reaches the upper bound `dim M - 1`. -/
structure IsMaximallySuperintegrable {E H₀ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M]
    [IsManifold I ∞ M] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : TauCeti.SmoothTwoForm I M) (H : M → ℝ) (F : M → ι → ℝ) (G : M → κ → ℝ) : Prop extends
    IsSuperintegrable σ H F G where
  /-- The total number of functionally independent first integrals equals `dim M - 1`. -/
  card_sum_eq : Fintype.card ι + Fintype.card κ = Module.finrank ℝ E - 1

section UpperBound

variable {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H₀ M] [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {H : M → ℝ}

/-- If every component of a differentiable family `K : M → τ → ℝ` is a first integral of `H`,
then the Hamiltonian vector field `X_H(x)` lies in `ker dK_x`. -/
theorem hamiltonianVectorField_mem_ker_of_isFirstIntegral
    {τ : Type*} [Fintype τ] {K : M → τ → ℝ} {x : M}
    (hHK : ∀ a, σ.IsFirstIntegral H (K · a))
    (hKx : MDifferentiableAt I 𝓘(ℝ, τ → ℝ) K x) :
    σ.hamiltonianVectorField H x ∈ (mfderiv I 𝓘(ℝ, τ → ℝ) K x).ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine funext fun a ↦ ?_
  change (mfderiv I 𝓘(ℝ, τ → ℝ) K x (σ.hamiltonianVectorField H x)) a = 0
  have hmv := mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := I) K x
    (σ.hamiltonianVectorField H x)
  rw [NormedSpace.fromTangentSpace_apply] at hmv
  rw [← hmv]
  have hp : mvfderiv I (K · a) x (σ.hamiltonianVectorField H x) = 0 := by
    by_cases hinv : (σ.flat x).IsInvertible
    · have hflat : σ.flat x (σ.hamiltonianVectorField (K · a) x) = mvfderiv I (K · a) x := by
        rw [TauCeti.SmoothTwoForm.hamiltonianVectorField_def]
        exact hinv.self_apply_inverse (mvfderiv I (K · a) x)
      have hpa : σ.poissonBracket (K · a) H x = 0 :=
        (TauCeti.SmoothTwoForm.isFirstIntegral_iff.1 (hHK a)) x
      rw [TauCeti.SmoothTwoForm.poissonBracket_def, ← TauCeti.SmoothTwoForm.flat_apply,
        hflat] at hpa
      exact hpa
    · have hzero : σ.hamiltonianVectorField H x = 0 := by
        rw [TauCeti.SmoothTwoForm.hamiltonianVectorField_def,
          ContinuousLinearMap.inverse_of_not_isInvertible hinv, zero_apply]
      rw [hzero, map_zero]
  rw [DFunLike.congr_fun (TauCeti.mvfderiv_apply hKx a)] at hp
  exact hp

/-- At a regular point `x` of a family `K` of first integrals where `dH_x ≠ 0` and `σ` is
nondegenerate, the number of integrals is at most `dim M - 1`. -/
theorem card_le_finrank_sub_one_of_isRegularPoint [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) {τ : Type*} [Fintype τ] {K : M → τ → ℝ} {x : M}
    (hHK : ∀ a, σ.IsFirstIntegral H (K · a))
    (hx : TauCeti.IsRegularPoint I 𝓘(ℝ, τ → ℝ) K x)
    (hxH : mvfderiv I H x ≠ 0) :
    Fintype.card τ ≤ Module.finrank ℝ E - 1 := by
  have hv_mem : σ.hamiltonianVectorField H x ∈ (mfderiv I 𝓘(ℝ, τ → ℝ) K x).ker :=
    hamiltonianVectorField_mem_ker_of_isFirstIntegral hHK hx.mdifferentiableAt
  have hv_ne : σ.hamiltonianVectorField H x ≠ 0 := by
    rwa [ne_eq, hσ.hamiltonianVectorField_eq_zero_iff]
  have : Nontrivial (mfderiv I 𝓘(ℝ, τ → ℝ) K x).ker :=
    ⟨⟨⟨_, hv_mem⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
  have hker_pos : 0 < Module.finrank ℝ (mfderiv I 𝓘(ℝ, τ → ℝ) K x).ker := Module.finrank_pos
  have hdim := hx.finrank_ker_mfderiv_add_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  omega

/-- If a family `K : M → τ → ℝ` of first integrals of a `C²` Hamiltonian `H` has dense regular
locus on a nondegenerate symplectic manifold `(M, σ)` and `dH` does not vanish identically, then
`Fintype.card τ ≤ dim M - 1`. -/
theorem card_le_finrank_sub_one_of_dense [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) {τ : Type*} [Fintype τ] {K : M → τ → ℝ}
    (hHK : ∀ a, σ.IsFirstIntegral H (K · a))
    (hdense : Dense {x | TauCeti.IsRegularPoint I 𝓘(ℝ, τ → ℝ) K x})
    (hH : ContMDiff I 𝓘(ℝ) 2 H) (hxH : ∃ x, mvfderiv I H x ≠ 0) :
    Fintype.card τ ≤ Module.finrank ℝ E - 1 := by
  have hset_eq : {y : M | mvfderiv I H y ≠ 0} =
      {y : M | 1 ≤ TauCeti.mfderivRank I 𝓘(ℝ) H y} := by
    ext y
    simp only [Set.mem_ofPred_eq, TauCeti.mfderivRank_def, ne_eq, TauCeti.mvfderiv_eq_zero_iff]
    constructor
    · intro hy
      by_contra hlt
      push Not at hlt
      have h0 : Module.finrank ℝ (LinearMap.range (mfderiv I 𝓘(ℝ) H y).toLinearMap) = 0 := by
        omega
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
      apply hy
      ext v
      exact LinearMap.congr_fun h0 v
    · intro hr h0
      rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hr
      omega
  have hopen : IsOpen {y : M | mvfderiv I H y ≠ 0} := by
    rw [hset_eq]
    exact TauCeti.isOpen_setOf_le_mfderivRank (hH.of_le (by norm_num)) le_rfl 1
  obtain ⟨x, hxH', hxK⟩ := hdense.inter_open_nonempty _ hopen hxH
  exact card_le_finrank_sub_one_of_isRegularPoint hσ hHK hxK hxH'

end UpperBound

namespace IsSuperintegrable

variable {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H₀ M] [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} {H : M → ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {F : M → ι → ℝ} {G : M → κ → ℝ}
  (h : IsSuperintegrable σ H F G)

include h

/-- The combined integral map `joinIntegrals F G` of a superintegrable system is smooth. -/
theorem contMDiff_joinIntegrals :
    ContMDiff I 𝓘(ℝ, ι ⊕ κ → ℝ) ∞ (joinIntegrals F G) :=
  Dynamics.contMDiff_joinIntegrals h.integrable.contMDiff h.contMDiff_additional

/-- Every component of `joinIntegrals F G` is a first integral of `H`. -/
theorem isFirstIntegral_joinIntegrals :
    ∀ s : ι ⊕ κ, σ.IsFirstIntegral H (joinIntegrals F G · s) := by
  rintro (i | a)
  · exact h.isFirstIntegral_involutive i
  · exact h.isFirstIntegral_additional a

/-- The regular locus of the combined integral map `joinIntegrals F G` is open in `M`. -/
theorem isOpen_setOf_isRegularPoint :
    IsOpen {x | TauCeti.IsRegularPoint I 𝓘(ℝ, ι ⊕ κ → ℝ) (joinIntegrals F G) x} :=
  TauCeti.isOpen_setOf_isRegularPoint h.contMDiff_joinIntegrals (by simp)

/-- **Dimensional upper bound for superintegrable systems ($2n - 1$ theorem).** On a
nondegenerate symplectic manifold of dimension `2n` with non-constant Hamiltonian, the total
number of independent integrals is at most `2n - 1`, and the number of additional integrals is at
most `n - 1`. -/
theorem card_additional_le (hσ : σ.IsNondegenerate) (hH : ∃ x, mvfderiv I H x ≠ 0) :
    Fintype.card ι + Fintype.card κ ≤ Module.finrank ℝ E - 1 ∧
      Fintype.card κ ≤ Fintype.card ι - 1 := by
  have hsum : Fintype.card ι + Fintype.card κ ≤ Module.finrank ℝ E - 1 := by
    have hcard := card_le_finrank_sub_one_of_dense hσ h.isFirstIntegral_joinIntegrals
      h.dense_setOf_isRegularPoint (h.contMDiff_hamiltonian.of_le (by simp)) hH
    simpa [Fintype.card_sum] using hcard
  have htwo := h.integrable.two_mul_card_eq_finrank
  have hpos := h.card_additional_pos
  exact ⟨hsum, by omega⟩

end IsSuperintegrable

end Superintegrable

/-! ### Standard symplectic opens and Sundman conformal bracket calculus -/

section SundmanCalculus

section Opens

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The standard symplectic form restricted to an open subset `Ω` of the phase space `V × V`. -/
noncomputable def stdSymplecticFormOn (Ω : TopologicalSpace.Opens (V × V)) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, V × V) Ω :=
  TauCeti.SmoothForm.mpullback (Subtype.val : Ω → V × V) contMDiff_subtypeVal
    (TauCeti.stdSymplecticForm (V := V)).constSmooth

/-- Definitional equation for `Dynamics.stdSymplecticFormOn`. -/
theorem stdSymplecticFormOn_def (Ω : TopologicalSpace.Opens (V × V)) :
    stdSymplecticFormOn V Ω =
      TauCeti.SmoothForm.mpullback (Subtype.val : Ω → V × V) contMDiff_subtypeVal
        (TauCeti.stdSymplecticForm (V := V)).constSmooth :=
  rfl

/-- Evaluation of `Dynamics.stdSymplecticFormOn` on two tangent vectors at `x : Ω`. -/
@[simp]
theorem stdSymplecticFormOn_apply (Ω : TopologicalSpace.Opens (V × V)) (x : Ω)
    (v w : TangentSpace 𝓘(ℝ, V × V) x) :
    (stdSymplecticFormOn V Ω).val x ![v, w] =
      ⟪(NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : V × V)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V × V)) x v)).1,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : V × V)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V × V)) x w)).2⟫_ℝ -
      ⟪(NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : V × V)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V × V)) x v)).2,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : V × V)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V × V)) x w)).1⟫_ℝ := by
  rw [← TauCeti.SmoothBundleForm.eval₂_apply, stdSymplecticFormOn_def,
    TauCeti.SmoothForm.eval₂_mpullback,
    TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq,
    TauCeti.stdSymplecticForm_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val]
  rfl

/-- The standard symplectic form on an open subset `Ω ⊆ V × V` is fiberwise nondegenerate. -/
theorem isNondegenerate_stdSymplecticFormOn (Ω : TopologicalSpace.Opens (V × V)) :
    (stdSymplecticFormOn V Ω).IsNondegenerate :=
  (TauCeti.SymplecticForm.isNondegenerate_constSmooth
    (TauCeti.stdSymplecticForm (V := V))).mpullback_subtype_val Ω

/-- The standard symplectic form on an open subset `Ω ⊆ V × V` is symplectic. -/
theorem isSymplectic_stdSymplecticFormOn (Ω : TopologicalSpace.Opens (V × V)) :
    (stdSymplecticFormOn V Ω).IsSymplectic :=
  (TauCeti.SymplecticForm.isSymplectic_constSmooth
    (TauCeti.stdSymplecticForm (V := V))).mpullback_subtype_val Ω

/-- Coordinate Poisson-bracket formula on an open phase-space domain `Ω ⊆ V × V`. -/
theorem stdSymplecticFormOn_poissonBracket {Ω : TopologicalSpace.Opens (V × V)}
    {F G : Ω → ℝ} {F₀ G₀ : V × V → ℝ} {x : Ω} {a b c d : V}
    (hF_eq : ∀ y : Ω, F y = F₀ y.val) (hG_eq : ∀ y : Ω, G y = G₀ y.val)
    (hF : HasFDerivAt F₀ ((innerSL ℝ a).coprod (innerSL ℝ b)) x.val)
    (hG : HasFDerivAt G₀ ((innerSL ℝ c).coprod (innerSL ℝ d)) x.val) :
    (stdSymplecticFormOn V Ω).poissonBracket F G x = ⟪a, d⟫_ℝ - ⟪b, c⟫_ℝ := by
  have hFfun : F = F₀ ∘ Subtype.val := funext hF_eq
  have hGfun : G = G₀ ∘ Subtype.val := funext hG_eq
  rw [hFfun, hGfun]
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, V × V) 𝓘(ℝ, V × V) (Subtype.val : Ω → V × V) x) := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, V × V)) x).surjective
  have hcomp := (isNondegenerate_stdSymplecticFormOn V Ω).poissonBracket_comp
    (TauCeti.SymplecticForm.isNondegenerate_constSmooth (TauCeti.stdSymplecticForm (V := V)))
    contMDiff_subtypeVal (stdSymplecticFormOn_def V Ω).symm hsurj
    hF.differentiableAt.mdifferentiableAt hG.differentiableAt.mdifferentiableAt
  rw [hcomp, TauCeti.SymplecticForm.poissonBracket_constSmooth]
  exact TauCeti.stdSymplecticForm_poissonBracket hF hG

end Opens

section ConformalBrackets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma hasFDerivAt_mul_of_snd_zero {μ H : V × V → ℝ} {z : V × V} {μq Hq Hp : V}
    (hμ : HasFDerivAt μ ((innerSL ℝ μq).coprod 0) z)
    (hH : HasFDerivAt H ((innerSL ℝ Hq).coprod (innerSL ℝ Hp)) z) :
    HasFDerivAt (fun y ↦ μ y * H y)
      ((innerSL ℝ (μ z • Hq + H z • μq)).coprod (innerSL ℝ (μ z • Hp))) z := by
  refine (hμ.mul hH).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, zero_apply,
    innerSL_apply_apply, smul_eq_mul, add_zero, inner_add_left, inner_smul_left, conj_trivial]
  ring

omit [FiniteDimensional ℝ V] in
private lemma hasFDerivAt_add_mul {A f B : V × V → ℝ} {z : V × V} {Aq Ap fq Bq Bp : V}
    (hA : HasFDerivAt A ((innerSL ℝ Aq).coprod (innerSL ℝ Ap)) z)
    (hf : HasFDerivAt f ((innerSL ℝ fq).coprod 0) z)
    (hB : HasFDerivAt B ((innerSL ℝ Bq).coprod (innerSL ℝ Bp)) z) :
    HasFDerivAt (fun y ↦ A y + f y * B y)
      ((innerSL ℝ (Aq + f z • Bq + B z • fq)).coprod (innerSL ℝ (Ap + f z • Bp))) z := by
  refine (hA.add (hf.mul hB)).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coprod_apply, zero_apply,
    innerSL_apply_apply, smul_eq_mul, add_zero, inner_add_left, inner_smul_left, conj_trivial]
  ring

/-- **Sundman conformal multiplier Hamiltonian Poisson-bracket identity.**
For a configuration-space conformal factor `μ(q)` and gauge shift `f(q)`, setting
`Hμ = μ * H` and `Fμ = F + f * Hμ` gives
`{Fμ, Hμ} = μ {F, H} + H (μ² ⟨∇_q f, ∇_p H⟩ - ⟨∇_p F, ∇_q μ⟩)`. -/
theorem stdSymplecticForm_poissonBracket_conformal_ham
    {H F μ f : V × V → ℝ} {z : V × V} {Hq Hp Fq Fp μq fq : V}
    (hH : HasFDerivAt H ((innerSL ℝ Hq).coprod (innerSL ℝ Hp)) z)
    (hF : HasFDerivAt F ((innerSL ℝ Fq).coprod (innerSL ℝ Fp)) z)
    (hμ : HasFDerivAt μ ((innerSL ℝ μq).coprod 0) z)
    (hf : HasFDerivAt f ((innerSL ℝ fq).coprod 0) z) :
    (TauCeti.stdSymplecticForm (V := V)).poissonBracket
        (fun y ↦ F y + f y * (μ y * H y)) (fun y ↦ μ y * H y) z =
      μ z * (⟪Fq, Hp⟫_ℝ - ⟪Fp, Hq⟫_ℝ) +
        H z * (μ z ^ 2 * ⟪fq, Hp⟫_ℝ - ⟪Fp, μq⟫_ℝ) := by
  have hHμ := hasFDerivAt_mul_of_snd_zero hμ hH
  have hFμ := hasFDerivAt_add_mul hF hf hHμ
  rw [TauCeti.stdSymplecticForm_poissonBracket hFμ hHμ]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm Hp Hq, real_inner_comm Hp μq]
  ring

/-- **Sundman conformal multiplier pair Poisson-bracket identity.**
For two shifted observables `G₁ = F₁ + f₁ * Hμ` and `G₂ = F₂ + f₂ * Hμ` with configuration-space
shifts `f₁(q), f₂(q)`,
`{G₁, G₂} = {F₁, F₂} + Hμ (⟨∇_q f₁, ∇_p F₂⟩ - ⟨∇_p F₁, ∇_q f₂⟩) + f₂ {G₁, Hμ} - f₁ {G₂, Hμ}`. -/
theorem stdSymplecticForm_poissonBracket_conformal_pair
    {Hμ F₁ F₂ f₁ f₂ : V × V → ℝ} {z : V × V} {Hμq Hμp F₁q F₁p F₂q F₂p f₁q f₂q : V}
    (hHμ : HasFDerivAt Hμ ((innerSL ℝ Hμq).coprod (innerSL ℝ Hμp)) z)
    (hF₁ : HasFDerivAt F₁ ((innerSL ℝ F₁q).coprod (innerSL ℝ F₁p)) z)
    (hF₂ : HasFDerivAt F₂ ((innerSL ℝ F₂q).coprod (innerSL ℝ F₂p)) z)
    (hf₁ : HasFDerivAt f₁ ((innerSL ℝ f₁q).coprod 0) z)
    (hf₂ : HasFDerivAt f₂ ((innerSL ℝ f₂q).coprod 0) z) :
    (TauCeti.stdSymplecticForm (V := V)).poissonBracket
        (fun y ↦ F₁ y + f₁ y * Hμ y) (fun y ↦ F₂ y + f₂ y * Hμ y) z =
      (⟪F₁q, F₂p⟫_ℝ - ⟪F₁p, F₂q⟫_ℝ) + Hμ z * (⟪f₁q, F₂p⟫_ℝ - ⟪F₁p, f₂q⟫_ℝ) +
        f₂ z * (TauCeti.stdSymplecticForm (V := V)).poissonBracket
          (fun y ↦ F₁ y + f₁ y * Hμ y) Hμ z -
        f₁ z * (TauCeti.stdSymplecticForm (V := V)).poissonBracket
          (fun y ↦ F₂ y + f₂ y * Hμ y) Hμ z := by
  have hG₁ := hasFDerivAt_add_mul hF₁ hf₁ hHμ
  have hG₂ := hasFDerivAt_add_mul hF₂ hf₂ hHμ
  rw [TauCeti.stdSymplecticForm_poissonBracket hG₁ hG₂,
    TauCeti.stdSymplecticForm_poissonBracket hG₁ hHμ,
    TauCeti.stdSymplecticForm_poissonBracket hG₂ hHμ]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm Hμp Hμq, real_inner_comm Hμp F₂q, real_inner_comm Hμp f₂q,
    real_inner_comm Hμp F₁q, real_inner_comm Hμq F₂p]
  ring

end ConformalBrackets

section ComplexPairs

variable {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H₀} {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M]
  [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M}

/-- Leibniz rule in the first slot of the manifold Poisson bracket for differentiable scalar
functions. -/
theorem poissonBracket_mul_left {f g H : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.poissonBracket (fun y ↦ f y * g y) H x =
      f x * σ.poissonBracket g H x + g x * σ.poissonBracket f H x := by
  have hmv : mvfderiv I (fun y ↦ f y * g y) x =
      f x • mvfderiv I g x + g x • mvfderiv I f x :=
    mvfderiv_mul hf hg
  have hX : σ.hamiltonianVectorField (fun y ↦ f y * g y) x =
      f x • σ.hamiltonianVectorField g x + g x • σ.hamiltonianVectorField f x := by
    simp only [TauCeti.SmoothTwoForm.hamiltonianVectorField_def, hmv, map_add, map_smul]
  rw [TauCeti.SmoothTwoForm.poissonBracket_def, hX, ← TauCeti.SmoothForm.bilinFormAt_apply,
    map_add, map_smul, map_smul]
  simp [TauCeti.SmoothTwoForm.poissonBracket_def, TauCeti.SmoothForm.bilinFormAt_apply]

/-- Poisson bracket of `A² + c B²` with `H` at a point of differentiability. -/
theorem poissonBracket_sq_add_mul_sq {A B H : M → ℝ} (c : ℝ) {x : M}
    (hA : MDifferentiableAt I 𝓘(ℝ) A x) (hB : MDifferentiableAt I 𝓘(ℝ) B x) :
    σ.poissonBracket (fun y ↦ A y ^ 2 + c * B y ^ 2) H x =
      2 * A x * σ.poissonBracket A H x + 2 * c * B x * σ.poissonBracket B H x := by
  have hA2 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ A y ^ 2) x := hA.pow 2
  have hcB2 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ c * B y ^ 2) x := (hB.pow 2).const_smul c
  have hsum : (fun y ↦ A y ^ 2 + c * B y ^ 2) = (fun y ↦ A y ^ 2) + (fun y ↦ c * B y ^ 2) := rfl
  rw [hsum, σ.poissonBracket_add_left hA2 hcB2]
  have h1 : σ.poissonBracket (fun y ↦ A y ^ 2) H x = 2 * A x * σ.poissonBracket A H x := by
    simp only [sq, poissonBracket_mul_left hA hA]
    ring
  have h2 : σ.poissonBracket (fun y ↦ c * B y ^ 2) H x = 2 * c * B x * σ.poissonBracket B H x := by
    have hsmul : (fun y ↦ c * B y ^ 2) = c • (fun y ↦ B y ^ 2) := rfl
    rw [hsmul, σ.poissonBracket_const_smul_left]
    simp only [sq, poissonBracket_mul_left hB hB, smul_eq_mul]
    ring
  rw [h1, h2]

/-- If smooth functions `A, B` satisfy the coupled Poisson-bracket equations `{A, H} = c Λ B` and
`{B, H} = -Λ A`, then `A² + c B²` is a first integral of `H`. -/
theorem isFirstIntegral_sq_add_mul_sq {A B H Λ : M → ℝ} (c : ℝ)
    (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hB : ContMDiff I 𝓘(ℝ) ∞ B)
    (hAH : ∀ x, σ.poissonBracket A H x = c * Λ x * B x)
    (hBH : ∀ x, σ.poissonBracket B H x = -(Λ x * A x)) :
    σ.IsFirstIntegral H (fun y ↦ A y ^ 2 + c * B y ^ 2) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro x
  rw [poissonBracket_sq_add_mul_sq c ((hA x).mdifferentiableAt (by simp))
    ((hB x).mdifferentiableAt (by simp)), hAH x, hBH x]
  ring

/-- If smooth pairs `(A₁, B₁)` and `(A₂, B₂)` satisfy `{Aᵢ, H} = c Λ Bᵢ` and `{Bᵢ, H} = -Λ Aᵢ`,
then `A₁ A₂ + c B₁ B₂` is a first integral of `H`. -/
theorem isFirstIntegral_mul_add_mul {A₁ B₁ A₂ B₂ H Λ : M → ℝ} (c : ℝ)
    (hA₁ : ContMDiff I 𝓘(ℝ) ∞ A₁) (hB₁ : ContMDiff I 𝓘(ℝ) ∞ B₁)
    (hA₂ : ContMDiff I 𝓘(ℝ) ∞ A₂) (hB₂ : ContMDiff I 𝓘(ℝ) ∞ B₂)
    (hA₁H : ∀ x, σ.poissonBracket A₁ H x = c * Λ x * B₁ x)
    (hB₁H : ∀ x, σ.poissonBracket B₁ H x = -(Λ x * A₁ x))
    (hA₂H : ∀ x, σ.poissonBracket A₂ H x = c * Λ x * B₂ x)
    (hB₂H : ∀ x, σ.poissonBracket B₂ H x = -(Λ x * A₂ x)) :
    σ.IsFirstIntegral H (fun y ↦ A₁ y * A₂ y + c * B₁ y * B₂ y) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro x
  have dA₁ := (hA₁ x).mdifferentiableAt (by simp)
  have dB₁ := (hB₁ x).mdifferentiableAt (by simp)
  have dA₂ := (hA₂ x).mdifferentiableAt (by simp)
  have dB₂ := (hB₂ x).mdifferentiableAt (by simp)
  have d1 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ A₁ y * A₂ y) x := dA₁.mul dA₂
  have d2 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ c * (B₁ y * B₂ y)) x := (dB₁.mul dB₂).const_smul c
  have h12 : (fun y ↦ A₁ y * A₂ y + c * B₁ y * B₂ y) =
      (fun y ↦ A₁ y * A₂ y) + (fun y ↦ c * (B₁ y * B₂ y)) := by
    ext y
    simp [mul_assoc]
  have hsmul : (fun y ↦ c * (B₁ y * B₂ y)) = c • (fun y ↦ B₁ y * B₂ y) := rfl
  rw [h12, σ.poissonBracket_add_left d1 d2, hsmul, σ.poissonBracket_const_smul_left,
    poissonBracket_mul_left dA₁ dA₂, poissonBracket_mul_left dB₁ dB₂,
    hA₁H x, hB₁H x, hA₂H x, hB₂H x]
  simp only [smul_eq_mul]
  ring

/-- If smooth pairs `(A₁, B₁)` and `(A₂, B₂)` satisfy `{Aᵢ, H} = c Λ Bᵢ` and `{Bᵢ, H} = -Λ Aᵢ`,
then `B₁ A₂ - B₂ A₁` is a first integral of `H`. -/
theorem isFirstIntegral_mul_sub_mul {A₁ B₁ A₂ B₂ H Λ : M → ℝ} (c : ℝ)
    (hA₁ : ContMDiff I 𝓘(ℝ) ∞ A₁) (hB₁ : ContMDiff I 𝓘(ℝ) ∞ B₁)
    (hA₂ : ContMDiff I 𝓘(ℝ) ∞ A₂) (hB₂ : ContMDiff I 𝓘(ℝ) ∞ B₂)
    (hA₁H : ∀ x, σ.poissonBracket A₁ H x = c * Λ x * B₁ x)
    (hB₁H : ∀ x, σ.poissonBracket B₁ H x = -(Λ x * A₁ x))
    (hA₂H : ∀ x, σ.poissonBracket A₂ H x = c * Λ x * B₂ x)
    (hB₂H : ∀ x, σ.poissonBracket B₂ H x = -(Λ x * A₂ x)) :
    σ.IsFirstIntegral H (fun y ↦ B₁ y * A₂ y - B₂ y * A₁ y) := by
  rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
  intro x
  have dA₁ := (hA₁ x).mdifferentiableAt (by simp)
  have dB₁ := (hB₁ x).mdifferentiableAt (by simp)
  have dA₂ := (hA₂ x).mdifferentiableAt (by simp)
  have dB₂ := (hB₂ x).mdifferentiableAt (by simp)
  have d1 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ B₁ y * A₂ y) x := dB₁.mul dA₂
  have d2 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ B₂ y * A₁ y) x := dB₂.mul dA₁
  have hsub : (fun y ↦ B₁ y * A₂ y - B₂ y * A₁ y) =
      (fun y ↦ B₁ y * A₂ y) - (fun y ↦ B₂ y * A₁ y) := rfl
  rw [hsub, σ.poissonBracket_sub_left d1 d2, poissonBracket_mul_left dB₁ dA₂,
    poissonBracket_mul_left dB₂ dA₁, hA₁H x, hB₁H x, hA₂H x, hB₂H x]
  ring

end ComplexPairs

end SundmanCalculus

/-! ### Exterior-product independence and analytic regular loci -/

section ExteriorAndAnalytic

section WedgeForms

variable {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H₀} {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M]

/-- Iterated wedge product `α₀ ∧ α₁ ∧ ⋯ ∧ α_{k-1}` of `k` real-valued `1`-forms on `M`. -/
noncomputable def wedgeOneForms :
    (k : ℕ) → (Fin k → TauCeti.RoughForm I M ℝ 1) → TauCeti.RoughForm I M ℝ k
  | 0, _ => TauCeti.RoughForm.ofFunction I 1
  | k + 1, α => (wedgeOneForms k (fun i ↦ α i.castSucc)).wedge (α (Fin.last k))

/-- The empty wedge product of `1`-forms is the constant `0`-form `1`. -/
@[simp]
theorem wedgeOneForms_zero (α : Fin 0 → TauCeti.RoughForm I M ℝ 1) :
    wedgeOneForms 0 α = TauCeti.RoughForm.ofFunction I 1 :=
  rfl

/-- Inductive step for `Dynamics.wedgeOneForms`. -/
@[simp]
theorem wedgeOneForms_succ (k : ℕ) (α : Fin (k + 1) → TauCeti.RoughForm I M ℝ 1) :
    wedgeOneForms (k + 1) α =
      (wedgeOneForms k (fun i ↦ α i.castSucc)).wedge (α (Fin.last k)) :=
  rfl

/-- Evaluation of an iterated wedge of `k` real `1`-forms equals the determinant of the
`k × k` pairing matrix `α_i(v_j)`. -/
theorem wedgeOneForms_apply_eq_det (k : ℕ) (α : Fin k → TauCeti.RoughForm I M ℝ 1)
    (x : M) (v : Fin k → TangentSpace I x) :
    wedgeOneForms k α x v = Matrix.det (fun i j ↦ α i x ![v j]) := by
  induction k with
  | zero =>
    rw [wedgeOneForms_zero, TauCeti.RoughForm.ofFunction_apply, Pi.one_apply]
    exact (Matrix.det_isEmpty (n := Fin 0) (R := ℝ)).symm
  | succ k ih =>
    rw [wedgeOneForms_succ, TauCeti.RoughForm.wedge_apply]
    simp only [Nat.factorial_one, smul_eq_mul]
    have hsub : ∀ σ : Equiv.Perm (Fin (k + 1)),
        wedgeOneForms k (fun i ↦ α i.castSucc) x (fun i ↦ v (σ (Fin.castAdd 1 i))) =
          ∑ ρ : Equiv.Perm (Fin k), ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
            ∏ i : Fin k, α i.castSucc x ![v (σ (ρ i).castSucc)] := by
      intro σ
      rw [ih]
      change (Matrix.of fun i j ↦ α i.castSucc x ![v (σ (Fin.castAdd 1 j))]).det = _
      rw [← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp
      rfl
    have hvec : ∀ σ : Equiv.Perm (Fin (k + 1)),
        (fun j : Fin 1 ↦ v (σ (Fin.natAdd k j))) = ![v (σ (Fin.last k))] := by
      intro σ
      ext j
      rw [Subsingleton.elim j 0]
      rfl
    simp_rw [hsub, hvec, Units.smul_def, zsmul_eq_mul]
    have hexch : (∑ σ : Equiv.Perm (Fin (k + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∑ ρ : Equiv.Perm (Fin k), ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
          ∏ i : Fin k, α i.castSucc x ![v (σ (ρ i).castSucc)]) *
        α (Fin.last k) x ![v (σ (Fin.last k))])) =
        ∑ ρ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
          ((∏ i : Fin k, α i.castSucc x ![v (σ (ρ i).castSucc)]) *
            α (Fin.last k) x ![v (σ (Fin.last k))]) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      ring
    rw [hexch]
    have hinner : ∀ ρ : Equiv.Perm (Fin k),
        (∑ σ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
          ((∏ i : Fin k, α i.castSucc x ![v (σ (ρ i).castSucc)]) *
            α (Fin.last k) x ![v (σ (Fin.last k))])) =
          Matrix.det (fun i j ↦ α i x ![v j]) := by
      intro ρ
      let ρ' : Equiv.Perm (Fin (k + 1)) :=
        Equiv.permCongr (finRotate (k + 1)).symm (Equiv.Perm.decomposeFin.symm (0, ρ))
      have hsign : Equiv.Perm.sign ρ' = Equiv.Perm.sign ρ :=
        (Equiv.Perm.sign_permCongr _ _).trans (by simp)
      have hcast : ∀ i : Fin k, ρ' i.castSucc = (ρ i).castSucc := by
        intro i
        dsimp [ρ', Equiv.permCongr_apply]
        have h1 : finRotate (k + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
        have h2 : finRotate (k + 1) (ρ i).castSucc = (ρ i).succ := finRotate_of_lt (ρ i).isLt
        rw [h1, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
        exact (finRotate (k + 1)).symm_apply_eq.2 h2.symm
      have hlast : ρ' (Fin.last k) = Fin.last k := by
        dsimp [ρ', Equiv.permCongr_apply]
        rw [finRotate_last, Equiv.Perm.decomposeFin_symm_apply_zero]
        exact (finRotate (k + 1)).symm_apply_eq.2 finRotate_last.symm
      have hrew : ∀ σ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) *
            ((∏ i : Fin k, α i.castSucc x ![v (σ (ρ i).castSucc)]) *
              α (Fin.last k) x ![v (σ (Fin.last k))]) =
            ((Equiv.Perm.sign (σ * ρ') : ℤ) : ℝ) *
              ∏ i : Fin (k + 1), α i x ![v ((σ * ρ') i)] := by
        intro σ
        rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, hsign]
        congr 1
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Equiv.Perm.mul_apply, hcast i]
        · rw [Equiv.Perm.mul_apply, hlast]
      simp_rw [hrew]
      refine (Fintype.sum_equiv (Equiv.mulRight ρ') _
        (fun π ↦ ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i : Fin (k + 1), α i x ![v (π i)])
        (fun _ ↦ rfl)).trans ?_
      change _ = (Matrix.of fun i j ↦ α i x ![v j]).det
      rw [← Matrix.det_transpose, Matrix.det_apply']
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_one, mul_one, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_mul]

private lemma surjective_of_det_ne_zero {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] {k : ℕ} (L : E' →L[ℝ] (Fin k → ℝ)) (w : Fin k → E')
    (hdet : Matrix.det (fun i j ↦ L (w j) i) ≠ 0) :
    Function.Surjective L := by
  intro y
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ L (w j) i
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  let c : Fin k → ℝ := Matrix.mulVec A⁻¹ y
  refine ⟨∑ j : Fin k, c j • w j, funext fun i ↦ ?_⟩
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (∑ j : Fin k, c j * L (w j) i) = Matrix.mulVec A (Matrix.mulVec A⁻¹ y) i := by
    simp only [c, Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]

/-- A differentiable map `F : M → (Fin k → ℝ)` is regular at `x` if and only if the exterior
product `dF₀ ∧ ⋯ ∧ dF_{k-1}` is nonzero at `x`. -/
theorem isRegularPoint_iff_wedgeOneForms_ne_zero {k : ℕ} {F : M → Fin k → ℝ} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, Fin k → ℝ) F x) :
    TauCeti.IsRegularPoint I 𝓘(ℝ, Fin k → ℝ) F x ↔
      wedgeOneForms k (fun i ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I (F · i))) x ≠
        0 := by
  rw [TauCeti.isRegularPoint_iff]
  have hentry : ∀ (v : Fin k → TangentSpace I x) (i j : Fin k),
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I (F · i)) x ![v j] =
        mfderiv I 𝓘(ℝ, Fin k → ℝ) F x (v j) i := by
    intro v i j
    have h1 := mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := I) (F · i) x (v j)
    have h2 := mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply (I := I) F x (v j)
    rw [NormedSpace.fromTangentSpace_apply] at h1 h2
    rw [TauCeti.mextDeriv_ofFunction_apply, ← h1, ← h2]
    exact DFunLike.congr_fun (TauCeti.mvfderiv_apply hF i) (v j)
  constructor
  · intro hsurj hzero
    have hsurj' : ∀ j : Fin k,
        ∃ v : TangentSpace I x, mfderiv I 𝓘(ℝ, Fin k → ℝ) F x v = Pi.single j (1 : ℝ) :=
      fun j ↦ hsurj (Pi.single j (1 : ℝ))
    choose v hv using hsurj'
    have hval : (wedgeOneForms k
        (fun i ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I (F · i))) x) v = 0 :=
      DFunLike.congr_fun hzero v
    rw [wedgeOneForms_apply_eq_det] at hval
    have hmat : (fun i j : Fin k ↦
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I (F · i)) x ![v j]) =
        (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext i j
      rw [hentry v i j, hv j, Pi.single_apply, Matrix.one_apply]
    rw [hmat, Matrix.det_one] at hval
    exact one_ne_zero hval
  · intro hne
    have hex : ∃ v : Fin k → TangentSpace I x,
        wedgeOneForms k (fun i ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I (F · i))) x v ≠
          0 := by
      by_contra hall
      push Not at hall
      exact hne (DFunLike.coe_injective (funext hall))
    obtain ⟨v, hv⟩ := hex
    rw [wedgeOneForms_apply_eq_det] at hv
    simp_rw [hentry v] at hv
    exact surjective_of_det_ne_zero (mfderiv I 𝓘(ℝ, Fin k → ℝ) F x) v hv

/-- If the last `1`-form in a `(k + 1)`-tuple is a linear combination of the first `k` forms at
`x`, then their wedge product vanishes at `x`. -/
theorem wedgeOneForms_eq_zero_of_last_eq_sum (k : ℕ)
    (α : Fin (k + 1) → TauCeti.RoughForm I M ℝ 1) (x : M) (c : Fin k → ℝ)
    (h : α (Fin.last k) x = ∑ i : Fin k, c i • α i.castSucc x) :
    wedgeOneForms (k + 1) α x = 0 := by
  apply DFunLike.coe_injective
  funext v
  change (wedgeOneForms (k + 1) α x) v = 0
  rw [wedgeOneForms_apply_eq_det]
  let M₀ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦ α i x ![v j]
  have hrow : M₀ (Fin.last k) = ∑ i : Fin k, c i • M₀ i.castSucc := by
    ext j
    simp only [M₀, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h,
      sum_apply, smul_apply]
  change M₀.det = 0
  let c' : Fin (k + 1) → ℝ := Fin.lastCases 0 c
  have hsum : (∑ i : Fin (k + 1), c' i • M₀ i) = M₀ (Fin.last k) := by
    rw [Fin.sum_univ_castSucc]
    simp [c', hrow]
  have hdet := Matrix.det_updateRow_sum M₀ (Fin.last k) c'
  rw [hsum, Matrix.updateRow_eq_self] at hdet
  simpa [c'] using hdet

end WedgeForms

section PolynomialDeterminants

private lemma finset_prod_coeff_of_lt {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (b : ι → ℕ) (hb : ∀ i ∈ s, ∀ k, b i < k → (f i).coeff k = 0) :
    (∀ k, (∑ i ∈ s, b i) < k → (∏ i ∈ s, f i).coeff k = 0) ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (f i).coeff (b i) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [Finset.sum_empty] at hk
      simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
    · simp
  | cons a s ha ih =>
    have hbs : ∀ i ∈ s, ∀ k, b i < k → (f i).coeff k = 0 := fun i hi ↦
      hb i (Finset.mem_cons_of_mem hi)
    obtain ⟨ih_lt, ih_eq⟩ := ih hbs
    have hba : ∀ k, b a < k → (f a).coeff k = 0 := hb a (Finset.mem_cons_self a s)
    rw [Finset.prod_cons, Finset.sum_cons]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : b a < p.1
      · rw [hba p.1 h1, zero_mul]
      · have h2 : (∑ i ∈ s, b i) < p.2 := by omega
        rw [ih_lt p.2 h2, mul_zero]
    · rw [Polynomial.coeff_mul, Finset.prod_cons, ← ih_eq]
      refine Finset.sum_eq_single (b a, ∑ i ∈ s, b i) (fun p hp hne ↦ ?_) (fun hn ↦ ?_)
      · rw [Finset.mem_antidiagonal] at hp
        rcases lt_trichotomy p.1 (b a) with hlt | heq | hgt
        · have h2 : (∑ i ∈ s, b i) < p.2 := by omega
          rw [ih_lt p.2 h2, mul_zero]
        · exfalso
          apply hne
          ext <;> simp [heq]
          omega
        · rw [hba p.1 hgt, zero_mul]
      · exfalso
        exact hn (Finset.mem_antidiagonal.2 rfl)

/-- Weighted leading-coefficient extraction for determinants of polynomial matrices. If each entry
`M i j` has degree at most `r i + c j`, then the coefficient of `det M` in degree
`∑ i, r i + ∑ j, c j` equals the determinant of the leading coefficient matrix
`(M i j).coeff (r i + c j)`. -/
theorem det_weighted_lead_eq (m : ℕ) (r c : Fin m → ℕ)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℝ))
    (hdeg : ∀ i j k, r i + c j < k → (M i j).coeff k = 0) :
    (M.det).coeff (∑ i, r i + ∑ j, c j) =
      (Matrix.of fun i j ↦ (M i j).coeff (r i + c j)).det := by
  set D : ℕ := ∑ i, r i + ∑ j, c j
  have hcoeff_sum : ∀ (s : Finset (Equiv.Perm (Fin m))) (f : Equiv.Perm (Fin m) → Polynomial ℝ),
      (∑ σ ∈ s, f σ).coeff D = ∑ σ ∈ s, (f σ).coeff D := fun s f ↦ by
    induction s using Finset.cons_induction <;> simp [*]
  rw [Matrix.det_apply', Matrix.det_apply', hcoeff_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hC : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) =
      Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
  rw [hC, Polynomial.coeff_C_mul]
  congr 1
  have hprod := (finset_prod_coeff_of_lt Finset.univ (fun i ↦ M (σ i) i)
    (fun i ↦ r (σ i) + c i) (fun i _ k hk ↦ hdeg (σ i) i k hk)).2
  have hsum_eq : (∑ i : Fin m, (r (σ i) + c i)) = D := by
    rw [Finset.sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv σ _ r fun _ ↦ rfl
  rw [hsum_eq] at hprod
  simpa using hprod

/-- If the weighted leading-coefficient matrix of a polynomial matrix `M` has nonzero determinant,
then `det (M.map (eval t)) ≠ 0` for some `t : ℝ`. -/
theorem exists_eval_det_ne_zero_of_weighted_lead_det_ne_zero (m : ℕ) (r c : Fin m → ℕ)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℝ))
    (hdeg : ∀ i j k, r i + c j < k → (M i j).coeff k = 0)
    (hdet : (Matrix.of fun i j ↦ (M i j).coeff (r i + c j)).det ≠ 0) :
    ∃ t : ℝ, (M.map (Polynomial.evalRingHom t)).det ≠ 0 := by
  have hne : M.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← det_weighted_lead_eq m r c M hdeg, h0, Polynomial.coeff_zero]
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset M.det.roots.toFinset
  have ht_eval : Polynomial.eval t M.det ≠ 0 :=
    (Polynomial.mem_roots hne).not.1 (by simpa using ht)
  refine ⟨t, ?_⟩
  change ((Polynomial.evalRingHom t).mapMatrix M).det ≠ 0
  rwa [← RingHom.map_det, Polynomial.coe_evalRingHom]

end PolynomialDeterminants

section AnalyticDensity

/-- **Analytic density of regular loci.** Let `F₀ : E → (Fin k → ℝ)` be real-analytic on an open
subset `Ω ⊆ E`, and suppose `Ω` is covered by open preconnected subsets `C a ⊆ Ω` on each of which
some fixed `k`-frame `w : Fin k → E` yields a nonvanishing Jacobian minor `det (DF₀(z₀) w_j)_i ≠ 0`
at some point `z₀ ∈ C a`. Then the regular points of `F := F₀|_Ω` are dense in `Ω`. -/
theorem dense_setOf_isRegularPoint_of_analytic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (Ω : TopologicalSpace.Opens E) (F₀ : E → Fin k → ℝ)
    (hF₀ : ContDiffOn ℝ ω F₀ Ω) (F : Ω → Fin k → ℝ) (hF : ∀ z : Ω, F z = F₀ z.val)
    (w : Fin k → E) {ι : Type*} (C : ι → Set E)
    (hC_open : ∀ a, IsOpen (C a)) (hC_conn : ∀ a, IsPreconnected (C a))
    (hC_sub : ∀ a, C a ⊆ Ω) (hC_cov : (Ω : Set E) ⊆ ⋃ a, C a)
    (hdet : ∀ a, ∃ z₀ ∈ C a, Matrix.det (fun i j ↦ fderiv ℝ F₀ z₀ (w j) i) ≠ 0) :
    Dense {z : Ω | TauCeti.IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) F z} := by
  let g : E → ℝ := fun z ↦ Matrix.det (fun i j ↦ fderiv ℝ F₀ z (w j) i)
  have han : AnalyticOnNhd ℝ F₀ Ω := Ω.isOpen.analyticOn_iff_analyticOnNhd.1 hF₀.analyticOn
  have hg_an : AnalyticOnNhd ℝ g Ω := by
    have hfd : AnalyticOnNhd ℝ (fderiv ℝ F₀) Ω :=
      Ω.isOpen.analyticOn_iff_analyticOnNhd.1 (hF₀.fderiv_of_isOpen Ω.isOpen le_rfl).analyticOn
    have hentry : ∀ i j : Fin k, AnalyticOnNhd ℝ (fun z ↦ fderiv ℝ F₀ z (w j) i) Ω := by
      intro i j z hz
      let L : (E →L[ℝ] (Fin k → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).comp
          (ContinuousLinearMap.apply ℝ (Fin k → ℝ) (w j))
      exact (L.analyticAt _).comp (hfd z hz)
    intro z hz
    have hg_eq : g = fun y ↦ ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, fderiv ℝ F₀ y (w i) (σ i) := by
      ext y
      change (Matrix.of fun i j ↦ fderiv ℝ F₀ y (w j) i).det = _
      rw [Matrix.det_apply']
      simp
    rw [hg_eq]
    refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
    exact (analyticAt_const (𝕜 := ℝ)).mul
      (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hentry (σ i) i z hz)
  have hsub : {z : Ω | g z.val ≠ 0} ⊆
      {z : Ω | TauCeti.IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) F z} := by
    intro z hz
    rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff]
    have hFfun : F = F₀ ∘ Subtype.val := funext hF
    have hF₀d : DifferentiableAt ℝ F₀ z.val := (han z.val z.property).differentiableAt
    have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) F z : TangentSpace 𝓘(ℝ, E) z → Fin k → ℝ) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F₀ z.val)).symm ∘
          (fderiv ℝ F₀ z.val) ∘ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) z) := by
      ext v
      rw [hFfun, mfderiv_comp z hF₀d.mdifferentiableAt
        ((contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)),
        TauCeti.Manifold.mfderiv_subtype_val, mfderiv_eq_fderiv]
      rfl
    rw [hcomp]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F₀ z.val)).symm.surjective.comp
      ((surjective_of_det_ne_zero (fderiv ℝ F₀ z.val) w hz).comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) z).surjective)
  refine Dense.mono hsub ?_
  rw [dense_iff_inter_open]
  intro U hU ⟨z₁, hz₁⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hC_cov z₁.property)
  let V : Set E := Subtype.val '' U
  have hV_open : IsOpen V := Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hU
  have hVC_ne : (V ∩ C a).Nonempty := ⟨z₁.val, ⟨z₁, hz₁, rfl⟩, ha⟩
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hg_zero_VC : ∀ x ∈ V ∩ C a, g x = 0 := by
    rintro x ⟨⟨z, hzU, rfl⟩, _⟩
    by_contra hgz
    exact (Set.eq_empty_iff_forall_notMem.1 hdisj) z ⟨hzU, hgz⟩
  obtain ⟨z₂, hz₂⟩ := hVC_ne
  have hev : g =ᶠ[𝓝 z₂] 0 := by
    filter_upwards [(hV_open.inter (hC_open a)).mem_nhds hz₂] with x hx
    exact hg_zero_VC x hx
  have hg_zero_Ca := (hg_an.mono (hC_sub a)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (hC_conn a) hz₂.2 hev
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hdet a
  exact hz₀_ne (hg_zero_Ca hz₀_mem)

end AnalyticDensity

end ExteriorAndAnalytic

/-! ### Concrete witnesses in three degrees of freedom -/

section Witnesses

private lemma dense_compl_hyperplane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) : Dense {z : E | L z ≠ 0} := by
  obtain ⟨u, hu⟩ : ∃ u : E, L u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hL (ContinuousLinearMap.ext hall)
  have hu_norm : ‖u‖ ≠ 0 := fun h0 ↦ hu (by rw [norm_eq_zero.1 h0, map_zero])
  rw [Metric.dense_iff]
  intro z ε hε
  by_cases hz : L z = 0
  · refine ⟨z + (ε / (2 * ‖u‖)) • u, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      calc (ε / (2 * ‖u‖)) * ‖u‖ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    · rw [Set.mem_ofPred_eq, map_add, map_smul, hz, zero_add, smul_eq_mul]
      exact mul_ne_zero (div_ne_zero hε.ne' (mul_ne_zero two_ne_zero hu_norm)) hu
  · exact ⟨z, Metric.mem_ball_self hε, hz⟩

private lemma hasFDerivAt_threeDim_kinetic
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (∑ i : Fin 3, (y.2.ofLp i) ^ 2) / 2)
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod (innerSL ℝ z.2)) z := by
  let V := EuclideanSpace ℝ (Fin 3)
  have hHeq : (fun y : V × V ↦ (∑ i : Fin 3, (y.2.ofLp i) ^ 2) / 2) =
      fun y : V × V ↦ ∑ i : Fin 3, (y.2.ofLp i * y.2.ofLp i) * (1 / 2 : ℝ) := by
    ext y
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hHeq]
  have hpi : HasFDerivAt (fun y : V × V ↦ ∑ i : Fin 3, (y.2.ofLp i * y.2.ofLp i) * (1 / 2 : ℝ))
      (∑ i : Fin 3, z.2.ofLp i •
        ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V))) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi : HasFDerivAt (fun y : V × V ↦ y.2.ofLp i)
        ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V)) z :=
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt
    refine ((hi.mul hi).mul_const (1 / 2 : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    PiLp.proj_apply, smul_eq_mul, map_zero, ContinuousLinearMap.coprod_apply, zero_apply,
    coe_innerSL_apply, zero_add, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hasFDerivAt_threeDim_mom (i : Fin 3)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ y.2.ofLp i)
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod
        (innerSL ℝ (EuclideanSpace.single i 1))) z := by
  let V := EuclideanSpace ℝ (Fin 3)
  refine (((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left, zero_add]
  rw [EuclideanSpace.inner_single_left]
  simp

/-- **Concrete 3D maximally superintegrable system.** On `ℝ³ × ℝ³` with standard symplectic form,
the free-particle Hamiltonian `H(q, p) = ‖p‖² / 2` admits the 3 involutive linear momenta
`F = (p₀, p₁, p₂)` and 2 independent angular momentum components
`G = (q₀ p₁ - q₁ p₀, q₁ p₂ - q₂ p₁)`, achieving `3 + 2 = 5 = 6 - 1` independent first integrals. -/
theorem exists_isMaximallySuperintegrable_threeDim :
    ∃ (H : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
      (F : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
      (G : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin 2 → ℝ),
      IsMaximallySuperintegrable
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).constSmooth H F G := by
  let V := EuclideanSpace ℝ (Fin 3)
  let σ := (TauCeti.stdSymplecticForm (V := V)).constSmooth
  let H : V × V → ℝ := fun z ↦ (∑ i : Fin 3, (z.2.ofLp i) ^ 2) / 2
  let F : V × V → Fin 3 → ℝ := fun z i ↦ z.2.ofLp i
  let G : V × V → Fin 2 → ℝ := fun z a ↦
    if a = 0 then z.1.ofLp 0 * z.2.ofLp 1 - z.1.ofLp 1 * z.2.ofLp 0
    else z.1.ofLp 1 * z.2.ofLp 2 - z.1.ofLp 2 * z.2.ofLp 1
  have hcoord₁ : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : V × V ↦ z.1.ofLp i) := fun i ↦
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ V V)).contDiff
  have hcoord₂ : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : V × V ↦ z.2.ofLp i) := fun i ↦
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V)).contDiff
  have hdG₀ : ∀ z : V × V, HasFDerivAt (G · 0)
      ((innerSL ℝ (z.2.ofLp 1 • EuclideanSpace.single (0 : Fin 3) 1 -
          z.2.ofLp 0 • EuclideanSpace.single (1 : Fin 3) 1)).coprod
        (innerSL ℝ (z.1.ofLp 0 • EuclideanSpace.single (1 : Fin 3) 1 -
          z.1.ofLp 1 • EuclideanSpace.single (0 : Fin 3) 1))) z := by
    intro z
    have h01 := (((EuclideanSpace.proj (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ V V)).hasFDerivAt (x := z)).mul
      (((EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt (x := z))
    have h10 := (((EuclideanSpace.proj (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ V V)).hasFDerivAt (x := z)).mul
      (((EuclideanSpace.proj (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt (x := z))
    refine (h01.sub h10).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [ContinuousLinearMap.coprod_apply, inner_sub_left, inner_smul_left,
      innerSL_apply_apply]
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp
    ring
  have hdG₁ : ∀ z : V × V, HasFDerivAt (G · 1)
      ((innerSL ℝ (z.2.ofLp 2 • EuclideanSpace.single (1 : Fin 3) 1 -
          z.2.ofLp 1 • EuclideanSpace.single (2 : Fin 3) 1)).coprod
        (innerSL ℝ (z.1.ofLp 1 • EuclideanSpace.single (2 : Fin 3) 1 -
          z.1.ofLp 2 • EuclideanSpace.single (1 : Fin 3) 1))) z := by
    intro z
    have h12 := (((EuclideanSpace.proj (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ V V)).hasFDerivAt (x := z)).mul
      (((EuclideanSpace.proj (2 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt (x := z))
    have h21 := (((EuclideanSpace.proj (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ V V)).hasFDerivAt (x := z)).mul
      (((EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ V V)).hasFDerivAt (x := z))
    refine (h12.sub h21).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [ContinuousLinearMap.coprod_apply, inner_sub_left, inner_smul_left,
      innerSL_apply_apply]
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp
    ring
  refine ⟨H, F, G, {
    integrable := {
      contMDiff := contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i ↦ hcoord₂ i)
      poissonBracket_eq_zero := fun i j z ↦ by
        rw [TauCeti.SymplecticForm.poissonBracket_constSmooth,
          TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_threeDim_mom i z)
            (hasFDerivAt_threeDim_mom j z)]
        simp
      dense_setOf_isRegularPoint := by
        refine dense_univ.mono fun z _ ↦ ?_
        rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff_surjective_fderiv]
        intro y
        refine ⟨(0, WithLp.toLp 2 y), funext fun i ↦ ?_⟩
        have hFL : F = ContinuousLinearMap.pi
            fun i : Fin 3 ↦ (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V) := rfl
        rw [hFL, ContinuousLinearMap.fderiv]
        simp
      two_mul_card_eq_finrank := by
        simp
    }
    contMDiff_hamiltonian := by
      rw [contMDiff_iff_contDiff]
      exact ContDiff.div_const (ContDiff.sum fun i _ ↦ (hcoord₂ i).pow 2) 2
    isFirstIntegral_involutive := fun i ↦ by
      rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
      intro z
      rw [TauCeti.SymplecticForm.poissonBracket_constSmooth,
        TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_threeDim_mom i z)
          (hasFDerivAt_threeDim_kinetic z)]
      simp
    contMDiff_additional := by
      rw [contMDiff_iff_contDiff, contDiff_pi]
      intro a
      fin_cases a
      · exact ((hcoord₁ 0).mul (hcoord₂ 1)).sub ((hcoord₁ 1).mul (hcoord₂ 0))
      · exact ((hcoord₁ 1).mul (hcoord₂ 2)).sub ((hcoord₁ 2).mul (hcoord₂ 1))
    isFirstIntegral_additional := fun a ↦ by
      rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
      fin_cases a <;> intro z <;> dsimp
      · rw [TauCeti.SymplecticForm.poissonBracket_constSmooth,
          TauCeti.stdSymplecticForm_poissonBracket (hdG₀ z) (hasFDerivAt_threeDim_kinetic z)]
        simp only [inner_zero_right, sub_zero, inner_sub_left, inner_smul_left]
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
        ring
      · rw [TauCeti.SymplecticForm.poissonBracket_constSmooth,
          TauCeti.stdSymplecticForm_poissonBracket (hdG₁ z) (hasFDerivAt_threeDim_kinetic z)]
        simp only [inner_zero_right, sub_zero, inner_sub_left, inner_smul_left]
        rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
        ring
    dense_setOf_isRegularPoint := by
      let L₀ : V × V →L[ℝ] ℝ :=
        (EuclideanSpace.proj (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ V V)
      have hL₀ : L₀ ≠ 0 := by
        intro h0
        have hv := DFunLike.congr_fun h0 (0, EuclideanSpace.single (1 : Fin 3) 1)
        simp [L₀] at hv
      refine (dense_compl_hyperplane L₀ hL₀).mono fun z hz ↦ ?_
      rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff_surjective_fderiv]
      have hp1 : z.2.ofLp 1 ≠ 0 := hz
      have hdiff : ∀ s : Fin 3 ⊕ Fin 2, DifferentiableAt ℝ (fun y ↦ joinIntegrals F G y s) z := by
        rintro (i | a)
        · exact (hasFDerivAt_threeDim_mom i z).differentiableAt
        · fin_cases a
          · exact (hdG₀ z).differentiableAt
          · exact (hdG₁ z).differentiableAt
      have hpi : fderiv ℝ (joinIntegrals F G) z =
          ContinuousLinearMap.pi fun s ↦ fderiv ℝ (fun y ↦ joinIntegrals F G y s) z :=
        fderiv_pi hdiff
      intro target
      let y : Fin 3 → ℝ := fun i ↦ target (Sum.inl i)
      let w₀ : ℝ := target (Sum.inr 0)
      let w₁ : ℝ := target (Sum.inr 1)
      let dq : V := WithLp.toLp 2 ![
        (w₀ - z.1.ofLp 0 * y 1 + z.1.ofLp 1 * y 0) / z.2.ofLp 1,
        0,
        -(w₁ - z.1.ofLp 1 * y 2 + z.1.ofLp 2 * y 1) / z.2.ofLp 1]
      let dp : V := WithLp.toLp 2 y
      refine ⟨(dq, dp), funext fun s ↦ ?_⟩
      rw [hpi, ContinuousLinearMap.pi_apply]
      rcases s with i | a
      · have hFi : (fun y ↦ joinIntegrals F G y (Sum.inl i)) = fun y : V × V ↦ y.2.ofLp i := rfl
        rw [hFi, (hasFDerivAt_threeDim_mom i z).fderiv]
        simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left, zero_add]
        rw [EuclideanSpace.inner_single_left]
        simp [dp, y]
      · fin_cases a <;> dsimp
        · rw [(hdG₀ z).fderiv]
          simp only [ContinuousLinearMap.coprod_apply, inner_sub_left, inner_smul_left,
            innerSL_apply_apply]
          rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
            EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
          simp [dq, dp, w₀, y]
          field_simp
          ring
        · rw [(hdG₁ z).fderiv]
          simp only [ContinuousLinearMap.coprod_apply, inner_sub_left, inner_smul_left,
            innerSL_apply_apply]
          rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
            EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
          simp [dq, dp, w₁, y]
          field_simp
          ring
    card_additional_pos := by simp
    card_sum_eq := by simp
  }⟩

/-- **Sharpness counterexample: functional dependence breaks superintegrability.**
Adding the functionally dependent Hamiltonian `H = (p₀² + p₁² + p₂²) / 2` to the linear momenta
`F = (p₀, p₁, p₂)` preserves smoothness and first-integral invariance, yet makes the regular locus
of `(F, H)` empty, so the system fails `IsSuperintegrable`. -/
theorem exists_not_isSuperintegrable_of_dependent :
    ∃ (H : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ)
      (F : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
      (G : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → Fin 1 → ℝ),
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).constSmooth.IsIntegrableSystem F ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ H ∧
      (∀ i, (TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ (Fin 3))).constSmooth.IsFirstIntegral H (F · i)) ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, Fin 1 → ℝ) ∞ G ∧
      (∀ a, (TauCeti.stdSymplecticForm
        (V := EuclideanSpace ℝ (Fin 3))).constSmooth.IsFirstIntegral H (G · a)) ∧
      ¬ IsSuperintegrable
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).constSmooth H F G := by
  let V := EuclideanSpace ℝ (Fin 3)
  let σ := (TauCeti.stdSymplecticForm (V := V)).constSmooth
  let H : V × V → ℝ := fun z ↦ (∑ i : Fin 3, (z.2.ofLp i) ^ 2) / 2
  let F : V × V → Fin 3 → ℝ := fun z i ↦ z.2.ofLp i
  let G : V × V → Fin 1 → ℝ := fun z _ ↦ H z
  have hcoord₂ : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : V × V ↦ z.2.ofLp i) := fun i ↦
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V)).contDiff
  have hH_smooth : ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ) ∞ H :=
    contMDiff_iff_contDiff.2 (ContDiff.div_const (ContDiff.sum fun i _ ↦ (hcoord₂ i).pow 2) 2)
  refine ⟨H, F, G, ?_, hH_smooth, ?_, ?_, ?_, ?_⟩
  · exact {
      contMDiff := contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i ↦ hcoord₂ i)
      poissonBracket_eq_zero := fun i j z ↦ by
        rw [TauCeti.SymplecticForm.poissonBracket_constSmooth,
          TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_threeDim_mom i z)
            (hasFDerivAt_threeDim_mom j z)]
        simp
      dense_setOf_isRegularPoint := by
        refine dense_univ.mono fun z _ ↦ ?_
        rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff_surjective_fderiv]
        intro y
        refine ⟨(0, WithLp.toLp 2 y), funext fun i ↦ ?_⟩
        have hFL : F = ContinuousLinearMap.pi
            fun i : Fin 3 ↦ (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ V V) := rfl
        rw [hFL, ContinuousLinearMap.fderiv]
        simp
      two_mul_card_eq_finrank := by
        simp
    }
  · intro i
    rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
    intro z
    rw [TauCeti.SymplecticForm.poissonBracket_constSmooth,
      TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_threeDim_mom i z)
        (hasFDerivAt_threeDim_kinetic z)]
    simp
  · exact contMDiff_pi_module_iff.2 fun _ ↦ hH_smooth
  · intro a
    rw [TauCeti.SmoothTwoForm.isFirstIntegral_iff]
    intro z
    exact TauCeti.SmoothTwoForm.poissonBracket_self σ H z
  · intro hsup
    have hne : ({z : V × V | TauCeti.IsRegularPoint 𝓘(ℝ, V × V)
        𝓘(ℝ, Fin 3 ⊕ Fin 1 → ℝ) (joinIntegrals F G) z}).Nonempty :=
      hsup.dense_setOf_isRegularPoint.nonempty
    obtain ⟨z, hz⟩ := hne
    rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff_surjective_fderiv] at hz
    have hdiff : ∀ s : Fin 3 ⊕ Fin 1, DifferentiableAt ℝ (fun y ↦ joinIntegrals F G y s) z := by
      rintro (i | _)
      · exact (hasFDerivAt_threeDim_mom i z).differentiableAt
      · exact (hasFDerivAt_threeDim_kinetic z).differentiableAt
    let target : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    obtain ⟨v, hv⟩ := hz target
    have hpi_app : ∀ s, fderiv ℝ (joinIntegrals F G) z v s =
        fderiv ℝ (fun y ↦ joinIntegrals F G y s) z v := fun s ↦ by
      rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
    have hdep : fderiv ℝ (joinIntegrals F G) z v (Sum.inr 0) =
        ∑ i : Fin 3, z.2.ofLp i * fderiv ℝ (joinIntegrals F G) z v (Sum.inl i) := by
      rw [hpi_app (Sum.inr 0)]
      have hG0 : (fun y ↦ joinIntegrals F G y (Sum.inr 0)) =
          fun y : V × V ↦ (∑ i : Fin 3, (y.2.ofLp i) ^ 2) / 2 := rfl
      rw [hG0, (hasFDerivAt_threeDim_kinetic z).fderiv]
      simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
        inner_zero_left, zero_add, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpi_app (Sum.inl i)]
      have hFi : (fun y ↦ joinIntegrals F G y (Sum.inl i)) = fun y : V × V ↦ y.2.ofLp i := rfl
      rw [hFi, (hasFDerivAt_threeDim_mom i z).fderiv]
      simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left, zero_add]
      rw [EuclideanSpace.inner_single_left]
      simp only [conj_trivial, one_mul]
      exact mul_comm _ _
    have h0 : ∀ i : Fin 3, fderiv ℝ (joinIntegrals F G) z v (Sum.inl i) = 0 := fun i ↦ by
      simpa [target] using congrFun hv (Sum.inl i)
    have h1 : fderiv ℝ (joinIntegrals F G) z v (Sum.inr 0) = 1 := by
      simpa [target] using congrFun hv (Sum.inr 0)
    simp only [h0, mul_zero, Finset.sum_const_zero] at hdep
    exact one_ne_zero (h1.symm.trans hdep)

end Witnesses

end Dynamics
