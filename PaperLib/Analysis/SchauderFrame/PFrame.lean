module

public import PaperLib.Analysis.SchauderFrame.Approximate

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Indexed Approximate Frames and the Banach `p`-Frame Hierarchy

Explicit frame-operator interfaces for sequential and arbitrary-index unconditional approximate
Schauder frames, together with the four-level Banach `p`-frame hierarchy over
`lp (fun _ : ι ↦ 𝕜) p` (`1 ≤ p ≤ ∞`).

## Main declarations

* Explicit frame-operator and indexed approximate frames (`NormedSpace`):
  `IsApproxSchauderFrameWith`, `isApproxSchauderFrameWith_def`, `isApproxSchauderFrameWith_iff`,
  `isApproxSchauderFrameWith_iff_tendsto_sum`, `isApproxSchauderFrame_iff_exists_with`,
  `isApproxSchauderFrameWith_refl_iff`, `IsSchauderFrame.isApproxSchauderFrameWith_refl`,
  `IsApproxSchauderFrameWith.isSchauderFrame_symm_left`,
  `IsApproxSchauderFrameWith.isSchauderFrame_dual_symm_right`,
  `IsApproxSchauderFrameWith.map_equiv`, `IsApproxSchauderFrameWith.unique`,
  `IsApproxSchauderFrame.frameEquiv`, `IsApproxSchauderFrame.frameEquiv_spec`,
  `IsApproxSchauderFrame.frameEquiv_eq`, `IsUnconditionalApproxFrameWith`,
  `IsUnconditionalApproxFrame`, `isUnconditionalApproxFrame_nat_iff`,
  `isUnconditionalApproxFrameWith_comp_equiv_iff`, `isUnconditionalApproxFrame_comp_equiv_iff`,
  `IsUnconditionalApproxFrameWith.isApproxSchauderFrameWith_comp_equiv`,
  `IsUnconditionalApproxFrame.isApproxSchauderFrame_comp_equiv`,
  `IsUnconditionalApproxFrameWith.unique`, `IsUnconditionalApproxFrame.frameEquiv`,
  `IsUnconditionalApproxFrame.frameEquiv_spec`, `IsUnconditionalApproxFrame.frameEquiv_eq`.
* Banach `p`-frame hierarchy (`NormedSpace`):
  `IsPApproxBessel`, `IsPApproxSchauderFrame`, `IsPApproxRieszBasis`, `IsPOrthonormalBasis`,
  `IsPApproxBessel.analysisCLM`, `IsPApproxBessel.synthesisCLM`,
  `isPApproxSchauderFrame_iff_exists_cle_eq_comp`, `isPApproxSchauderFrame_iff_bijective_comp`,
  `IsPOrthonormalBasis.isPApproxRieszBasis`, `IsPApproxRieszBasis.isPApproxSchauderFrame`,
  `IsPApproxSchauderFrame.isPApproxBessel`, `IsPApproxRieszBasis.synthesis_single`,
  `IsPApproxRieszBasis.vec_ne_zero`, `IsPOrthonormalBasis.symm_single`,
  `IsPOrthonormalBasis.symm_single_one`, `IsPOrthonormalBasis.biorthogonal`,
  `IsPOrthonormalBasis.norm_eq_one`, `IsPOrthonormalBasis.hasSum`,
  `isPApproxRieszBasis_iff_isPApproxSchauderFrame_and_injective`,
  `isPApproxRieszBasis_iff_isPApproxSchauderFrame_and_surjective`,
  `isPApproxRieszBasis_iff_bijective_comp`.
* Separating witnesses (`NormedSpace`):
  `isPOrthonormalBasis_lp`, `isPApproxRieszBasis_lp_two_smul`,
  `isUnconditionalApproxFrameWith_lp_two_smul`, `not_isPOrthonormalBasis_lp_two_smul`,
  `isPApproxSchauderFrame_and_not_isPApproxRieszBasis_lp_prepend_zero`, `isPApproxBessel_zero`,
  `not_isPApproxSchauderFrame_zero`.

## References

* K. Mahesh Krishna, *The $(abc,pqr)$-problem for Approximate Schauder Frames for Banach
  Spaces*, arXiv:2201.04421 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace NormedSpace

/-! ### 1. Explicit frame operators for sequential approximate Schauder frames -/

section SequentialApproxFrameWith

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A pair `(a, bDual)` is an *approximate Schauder frame* of `E` *with frame operator*
`S : E ≃L[𝕜] E` if `schauderFramePartialSum 𝕜 a bDual n x` converges to `S x` for every `x : E`. -/
def IsApproxSchauderFrameWith (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) (S : E ≃L[𝕜] E) : Prop :=
  ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x))

variable {𝕜} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} {S : E ≃L[𝕜] E}

lemma isApproxSchauderFrameWith_def : IsApproxSchauderFrameWith 𝕜 a bDual S ↔
    ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) := Iff.rfl

@[simp, grind =] lemma isApproxSchauderFrameWith_iff : IsApproxSchauderFrameWith 𝕜 a bDual S ↔
    ∀ x : E, Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) := Iff.rfl

/-- Summation formulation of `IsApproxSchauderFrameWith` expanding `schauderFramePartialSum`. -/
theorem isApproxSchauderFrameWith_iff_tendsto_sum : IsApproxSchauderFrameWith 𝕜 a bDual S ↔
    ∀ x : E, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, bDual k x • a k) atTop (𝓝 (S x)) := by
  simp only [isApproxSchauderFrameWith_def, schauderFramePartialSum_apply]

lemma IsApproxSchauderFrameWith.tendsto_partialSum (hf : IsApproxSchauderFrameWith 𝕜 a bDual S)
    (x : E) : Tendsto (fun n ↦ schauderFramePartialSum 𝕜 a bDual n x) atTop (𝓝 (S x)) := hf x

lemma IsApproxSchauderFrameWith.tendsto (hf : IsApproxSchauderFrameWith 𝕜 a bDual S) (x : E) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, bDual k x • a k) atTop (𝓝 (S x)) :=
  isApproxSchauderFrameWith_iff_tendsto_sum.mp hf x

lemma IsApproxSchauderFrameWith.isApproxSchauderFrame
    (hf : IsApproxSchauderFrameWith 𝕜 a bDual S) : IsApproxSchauderFrame 𝕜 a bDual :=
  isApproxSchauderFrame_def.mpr ⟨S, hf⟩

/-- Equivalence between `IsApproxSchauderFrame` and existence of `S` satisfying
`IsApproxSchauderFrameWith`. -/
theorem isApproxSchauderFrame_iff_exists_with : IsApproxSchauderFrame 𝕜 a bDual ↔
    ∃ S : E ≃L[𝕜] E, IsApproxSchauderFrameWith 𝕜 a bDual S := isApproxSchauderFrame_def

/-- The canonical frame operator `E ≃L[𝕜] E` associated to an approximate Schauder frame. -/
noncomputable def IsApproxSchauderFrame.frameEquiv (hf : IsApproxSchauderFrame 𝕜 a bDual) :
    E ≃L[𝕜] E := (isApproxSchauderFrame_iff_exists_with.mp hf).choose

/-- `frameEquiv` witnesses `IsApproxSchauderFrameWith`. -/
theorem IsApproxSchauderFrame.frameEquiv_spec (hf : IsApproxSchauderFrame 𝕜 a bDual) :
    IsApproxSchauderFrameWith 𝕜 a bDual hf.frameEquiv :=
  (isApproxSchauderFrame_iff_exists_with.mp hf).choose_spec

/-- An approximate Schauder frame with identity frame operator is precisely a Schauder frame. -/
theorem isApproxSchauderFrameWith_refl_iff :
    IsApproxSchauderFrameWith 𝕜 a bDual (.refl 𝕜 E) ↔ IsSchauderFrame 𝕜 a bDual := by
  simp only [isApproxSchauderFrameWith_iff_tendsto_sum, isSchauderFrame_iff,
    ContinuousLinearEquiv.refl_apply]

/-- Every Schauder frame is an approximate Schauder frame with identity frame operator. -/
theorem IsSchauderFrame.isApproxSchauderFrameWith_refl (hf : IsSchauderFrame 𝕜 a bDual) :
    IsApproxSchauderFrameWith 𝕜 a bDual (.refl 𝕜 E) := isApproxSchauderFrameWith_refl_iff.mpr hf

/-- Canonical left dual Schauder frame `(S⁻¹ ∘ a, bDual)` of an approximate Schauder frame. -/
theorem IsApproxSchauderFrameWith.isSchauderFrame_symm_left
    (hf : IsApproxSchauderFrameWith 𝕜 a bDual S) :
    IsSchauderFrame 𝕜 (fun n ↦ S.symm (a n)) bDual :=
  (isSchauderFrame_map_symm_of_tendsto S hf.tendsto).1

/-- Canonical right dual Schauder frame `(a, dualPrecompCLE S⁻¹ ∘ bDual)`. -/
theorem IsApproxSchauderFrameWith.isSchauderFrame_dual_symm_right
    (hf : IsApproxSchauderFrameWith 𝕜 a bDual S) :
    IsSchauderFrame 𝕜 a (fun n ↦ dualPrecompCLE S.symm (bDual n)) := by
  simpa only [dualPrecompCLE_apply] using (isSchauderFrame_map_symm_of_tendsto S hf.tendsto).2

/-- Transporting `IsApproxSchauderFrameWith` along `T : E ≃L[𝕜] F`. -/
theorem IsApproxSchauderFrameWith.map_equiv {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (hf : IsApproxSchauderFrameWith 𝕜 a bDual S) (T : E ≃L[𝕜] F) :
    IsApproxSchauderFrameWith 𝕜 (fun n ↦ T (a n)) (fun n ↦ dualPrecompCLE T.symm (bDual n))
      ((T.symm.trans S).trans T) :=
  isApproxSchauderFrameWith_iff_tendsto_sum.mpr fun y ↦ by
    have hfun : (fun n ↦ T (∑ k ∈ Finset.range n, bDual k (T.symm y) • a k)) =
        fun n ↦ ∑ k ∈ Finset.range n, dualPrecompCLE T.symm (bDual k) y • T (a k) := by
      ext n; simp [map_sum, map_smul]
    simpa only [Function.comp_def, hfun, ContinuousLinearEquiv.trans_apply] using
      (T.continuous.tendsto (S (T.symm y))).comp (hf.tendsto (T.symm y))

end SequentialApproxFrameWith

section SequentialApproxUnique

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [T2Space E] {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- In a Hausdorff space, the frame operator of an approximate Schauder frame is unique. -/
theorem IsApproxSchauderFrameWith.unique {S₁ S₂ : E ≃L[𝕜] E}
    (h₁ : IsApproxSchauderFrameWith 𝕜 a bDual S₁) (h₂ : IsApproxSchauderFrameWith 𝕜 a bDual S₂) :
    S₁ = S₂ := eq_of_tendsto_schauderFramePartialSum h₁ h₂

/-- Uniqueness characterization of `IsApproxSchauderFrame.frameEquiv`. -/
theorem IsApproxSchauderFrame.frameEquiv_eq (hf : IsApproxSchauderFrame 𝕜 a bDual)
    {S : E ≃L[𝕜] E} (hS : IsApproxSchauderFrameWith 𝕜 a bDual S) :
    hf.frameEquiv = S := hf.frameEquiv_spec.unique hS

end SequentialApproxUnique

/-! ### 2. Arbitrary-index unconditional approximate frames -/

section UnconditionalApproxFrame

variable (𝕜 : Type*) {E ι : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A family `(a, bDual)` indexed by `ι` is an *unconditional approximate frame* of `E` *with frame
operator* `S : E ≃L[𝕜] E` if `fun i ↦ bDual i x • a i` has unconditional sum `S x` for every
`x : E`. -/
def IsUnconditionalApproxFrameWith (a : ι → E) (bDual : ι → StrongDual 𝕜 E)
    (S : E ≃L[𝕜] E) : Prop :=
  ∀ x : E, HasSum (fun i : ι ↦ bDual i x • a i) (S x)

/-- A family `(a, bDual)` indexed by `ι` is an *unconditional approximate frame* of `E` if there
exists `S : E ≃L[𝕜] E` such that `IsUnconditionalApproxFrameWith 𝕜 a bDual S`. -/
def IsUnconditionalApproxFrame (a : ι → E) (bDual : ι → StrongDual 𝕜 E) : Prop :=
  ∃ S : E ≃L[𝕜] E, IsUnconditionalApproxFrameWith 𝕜 a bDual S

variable {𝕜} {a : ι → E} {bDual : ι → StrongDual 𝕜 E} {S : E ≃L[𝕜] E}

lemma isUnconditionalApproxFrameWith_def :
    IsUnconditionalApproxFrameWith 𝕜 a bDual S ↔
      ∀ x : E, HasSum (fun i : ι ↦ bDual i x • a i) (S x) := Iff.rfl

@[simp, grind =] lemma isUnconditionalApproxFrameWith_iff :
    IsUnconditionalApproxFrameWith 𝕜 a bDual S ↔
      ∀ x : E, HasSum (fun i : ι ↦ bDual i x • a i) (S x) := Iff.rfl

lemma IsUnconditionalApproxFrameWith.hasSum
    (hf : IsUnconditionalApproxFrameWith 𝕜 a bDual S) (x : E) :
    HasSum (fun i : ι ↦ bDual i x • a i) (S x) := hf x

lemma IsUnconditionalApproxFrameWith.summable
    (hf : IsUnconditionalApproxFrameWith 𝕜 a bDual S) (x : E) :
    Summable (fun i : ι ↦ bDual i x • a i) := ⟨S x, hf x⟩

lemma IsUnconditionalApproxFrameWith.isUnconditionalApproxFrame
    (hf : IsUnconditionalApproxFrameWith 𝕜 a bDual S) :
    IsUnconditionalApproxFrame 𝕜 a bDual := ⟨S, hf⟩

lemma isUnconditionalApproxFrame_def : IsUnconditionalApproxFrame 𝕜 a bDual ↔
    ∃ S : E ≃L[𝕜] E, IsUnconditionalApproxFrameWith 𝕜 a bDual S := Iff.rfl

@[simp, grind =] lemma isUnconditionalApproxFrame_iff :
    IsUnconditionalApproxFrame 𝕜 a bDual ↔
      ∃ S : E ≃L[𝕜] E, IsUnconditionalApproxFrameWith 𝕜 a bDual S := Iff.rfl

/-- Canonical left dual unconditional expansion `fun i ↦ bDual i x • S⁻¹ (a i)` to `x`. -/
theorem IsUnconditionalApproxFrameWith.hasSum_symm_left
    (hf : IsUnconditionalApproxFrameWith 𝕜 a bDual S) (x : E) :
    HasSum (fun i : ι ↦ bDual i x • S.symm (a i)) x := by
  simpa [Function.comp_def, map_smul] using (hf x).map S.symm.toLinearMap S.symm.continuous

/-- Canonical right dual unconditional expansion `fun i ↦ dualPrecompCLE S⁻¹ (bDual i) x • a i`. -/
theorem IsUnconditionalApproxFrameWith.hasSum_dual_symm_right
    (hf : IsUnconditionalApproxFrameWith 𝕜 a bDual S) (x : E) :
    HasSum (fun i : ι ↦ dualPrecompCLE S.symm (bDual i) x • a i) x := by
  simpa only [dualPrecompCLE_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using hf (S.symm x)

/-- Reindexing invariance of `IsUnconditionalApproxFrameWith` along `e : ι' ≃ ι`. -/
theorem isUnconditionalApproxFrameWith_comp_equiv_iff {ι' : Type*} (e : ι' ≃ ι) :
    IsUnconditionalApproxFrameWith 𝕜 (a ∘ e) (bDual ∘ e) S ↔
      IsUnconditionalApproxFrameWith 𝕜 a bDual S :=
  forall_congr' fun x ↦ e.hasSum_iff (f := fun i ↦ bDual i x • a i)

/-- Reindexing invariance of `IsUnconditionalApproxFrame` along `e : ι' ≃ ι`. -/
theorem isUnconditionalApproxFrame_comp_equiv_iff {ι' : Type*} (e : ι' ≃ ι) :
    IsUnconditionalApproxFrame 𝕜 (a ∘ e) (bDual ∘ e) ↔
      IsUnconditionalApproxFrame 𝕜 a bDual :=
  exists_congr fun _ ↦ isUnconditionalApproxFrameWith_comp_equiv_iff e

/-- The canonical frame operator `E ≃L[𝕜] E` of an unconditional approximate frame. -/
noncomputable def IsUnconditionalApproxFrame.frameEquiv
    (hf : IsUnconditionalApproxFrame 𝕜 a bDual) : E ≃L[𝕜] E := hf.choose

/-- `frameEquiv` witnesses `IsUnconditionalApproxFrameWith`. -/
theorem IsUnconditionalApproxFrame.frameEquiv_spec
    (hf : IsUnconditionalApproxFrame 𝕜 a bDual) :
    IsUnconditionalApproxFrameWith 𝕜 a bDual hf.frameEquiv := hf.choose_spec

end UnconditionalApproxFrame

section UnconditionalApproxNatAndEnum

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over `ℕ`, `IsUnconditionalApproxFrame` coincides with `IsUnconditionalApproxSchauderFrame`. -/
theorem isUnconditionalApproxFrame_nat_iff {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} :
    IsUnconditionalApproxFrame 𝕜 a bDual ↔ IsUnconditionalApproxSchauderFrame 𝕜 a bDual :=
  isUnconditionalApproxSchauderFrame_def.symm

/-- Over `ℕ`, `.refl 𝕜 E` unconditional approximate frames are `IsUnconditionalSchauderFrame`. -/
theorem isUnconditionalApproxFrameWith_refl_iff {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} :
    IsUnconditionalApproxFrameWith 𝕜 a bDual (.refl 𝕜 E) ↔
      IsUnconditionalSchauderFrame 𝕜 a bDual := by
  simp only [isUnconditionalApproxFrameWith_def, isUnconditionalSchauderFrame_iff,
    ContinuousLinearEquiv.refl_apply]

/-- Over `ℕ`, `IsUnconditionalApproxFrameWith` implies `IsApproxSchauderFrameWith`. -/
theorem IsUnconditionalApproxFrameWith.isApproxSchauderFrameWith {a : ℕ → E}
    {bDual : ℕ → StrongDual 𝕜 E} {S : E ≃L[𝕜] E}
    (hf : IsUnconditionalApproxFrameWith 𝕜 a bDual S) :
    IsApproxSchauderFrameWith 𝕜 a bDual S :=
  isApproxSchauderFrameWith_iff_tendsto_sum.mpr fun x ↦ (hf x).tendsto_sum_nat

/-- Along `e : ℕ ≃ ι`, `IsUnconditionalApproxFrameWith` yields sequential convergence. -/
theorem IsUnconditionalApproxFrameWith.isApproxSchauderFrameWith_comp_equiv {a : ι → E}
    {bDual : ι → StrongDual 𝕜 E} {S : E ≃L[𝕜] E}
    (hf : IsUnconditionalApproxFrameWith 𝕜 a bDual S) (e : ℕ ≃ ι) :
    IsApproxSchauderFrameWith 𝕜 (a ∘ e) (bDual ∘ e) S :=
  ((isUnconditionalApproxFrameWith_comp_equiv_iff e).mpr hf).isApproxSchauderFrameWith

/-- Along `e : ℕ ≃ ι`, `IsUnconditionalApproxFrame` induces `IsApproxSchauderFrame`. -/
theorem IsUnconditionalApproxFrame.isApproxSchauderFrame_comp_equiv {a : ι → E}
    {bDual : ι → StrongDual 𝕜 E} (hf : IsUnconditionalApproxFrame 𝕜 a bDual) (e : ℕ ≃ ι) :
    IsApproxSchauderFrame 𝕜 (a ∘ e) (bDual ∘ e) :=
  let ⟨_, hS⟩ := hf; (hS.isApproxSchauderFrameWith_comp_equiv e).isApproxSchauderFrame

end UnconditionalApproxNatAndEnum

section UnconditionalApproxUnique

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [T2Space E] {a : ι → E} {bDual : ι → StrongDual 𝕜 E}

/-- In a Hausdorff space, the unconditional approximate frame operator is unique. -/
theorem IsUnconditionalApproxFrameWith.unique {S₁ S₂ : E ≃L[𝕜] E}
    (h₁ : IsUnconditionalApproxFrameWith 𝕜 a bDual S₁)
    (h₂ : IsUnconditionalApproxFrameWith 𝕜 a bDual S₂) : S₁ = S₂ :=
  DFunLike.ext S₁ S₂ fun x ↦ (h₁ x).unique (h₂ x)

/-- Uniqueness characterization of `IsUnconditionalApproxFrame.frameEquiv`. -/
theorem IsUnconditionalApproxFrame.frameEquiv_eq
    (hf : IsUnconditionalApproxFrame 𝕜 a bDual) {S : E ≃L[𝕜] E}
    (hS : IsUnconditionalApproxFrameWith 𝕜 a bDual S) :
    hf.frameEquiv = S := hf.frameEquiv_spec.unique hS

end UnconditionalApproxUnique

/-! ### 3. Banach `p`-frame hierarchy over `lp (fun _ : ι ↦ 𝕜) p` -/

section PFrameHierarchy

variable (𝕜 : Type*) {E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A pair `(a, bDual)` is a *`p`-approximate Bessel pair* of `E` if `x ↦ (bDual i x)ᵢ` defines a
bounded linear analysis map `Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p` and `∑ c i • a i` converges
unconditionally to a bounded linear synthesis map `T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E`. -/
def IsPApproxBessel (a : ι → E) (bDual : ι → StrongDual 𝕜 E) : Prop :=
  (∃ Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p, ∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
    (∃ T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E,
      ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c))

/-- A pair `(a, bDual)` is a *`p`-approximate Schauder frame* of `E` if it is both a `p`-approximate
Bessel pair and an unconditional approximate frame of `E`. -/
def IsPApproxSchauderFrame (a : ι → E) (bDual : ι → StrongDual 𝕜 E) : Prop :=
  IsPApproxBessel 𝕜 p a bDual ∧ IsUnconditionalApproxFrame 𝕜 a bDual

/-- A pair `(a, bDual)` is a *`p`-approximate Riesz basis* of `E` if both its `ℓᵖ`-analysis map and
its `ℓᵖ`-synthesis map are continuous linear equivalences between `E` and `lp (fun _ : ι ↦ 𝕜) p`. -/
def IsPApproxRieszBasis (a : ι → E) (bDual : ι → StrongDual 𝕜 E) : Prop :=
  (∃ Θ : E ≃L[𝕜] lp (fun _ : ι ↦ 𝕜) p, ∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
    (∃ T : lp (fun _ : ι ↦ 𝕜) p ≃L[𝕜] E,
      ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c))

/-- A pair `(a, bDual)` is a *`p`-orthonormal basis* of `E` if there exists a linear isometric
equivalence `Θ : E ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p` whose coordinates are `bDual` and whose inverse
synthesizes `c ↦ ∑ c i • a i` unconditionally. -/
def IsPOrthonormalBasis (a : ι → E) (bDual : ι → StrongDual 𝕜 E) : Prop :=
  ∃ Θ : E ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p, (∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
    ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (Θ.symm c)

variable {𝕜 p} {a : ι → E} {bDual : ι → StrongDual 𝕜 E}

lemma isPApproxBessel_def : IsPApproxBessel 𝕜 p a bDual ↔
    (∃ Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p, ∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
      ∃ T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E,
        ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c) := Iff.rfl

@[simp, grind =] lemma isPApproxBessel_iff : IsPApproxBessel 𝕜 p a bDual ↔
    (∃ Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p, ∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
      ∃ T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E,
        ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c) := Iff.rfl

lemma isPApproxSchauderFrame_def : IsPApproxSchauderFrame 𝕜 p a bDual ↔
    IsPApproxBessel 𝕜 p a bDual ∧ IsUnconditionalApproxFrame 𝕜 a bDual := Iff.rfl

@[simp, grind =] lemma isPApproxSchauderFrame_iff : IsPApproxSchauderFrame 𝕜 p a bDual ↔
    IsPApproxBessel 𝕜 p a bDual ∧ IsUnconditionalApproxFrame 𝕜 a bDual := Iff.rfl

lemma isPApproxRieszBasis_def : IsPApproxRieszBasis 𝕜 p a bDual ↔
    (∃ Θ : E ≃L[𝕜] lp (fun _ : ι ↦ 𝕜) p, ∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
      ∃ T : lp (fun _ : ι ↦ 𝕜) p ≃L[𝕜] E,
        ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c) := Iff.rfl

@[simp, grind =] lemma isPApproxRieszBasis_iff : IsPApproxRieszBasis 𝕜 p a bDual ↔
    (∃ Θ : E ≃L[𝕜] lp (fun _ : ι ↦ 𝕜) p, ∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
      ∃ T : lp (fun _ : ι ↦ 𝕜) p ≃L[𝕜] E,
        ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c) := Iff.rfl

lemma isPOrthonormalBasis_def : IsPOrthonormalBasis 𝕜 p a bDual ↔
    ∃ Θ : E ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p, (∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
      ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (Θ.symm c) := Iff.rfl

@[simp, grind =] lemma isPOrthonormalBasis_iff : IsPOrthonormalBasis 𝕜 p a bDual ↔
    ∃ Θ : E ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p, (∀ (x : E) (i : ι), Θ x i = bDual i x) ∧
      ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (Θ.symm c) := Iff.rfl

/-- The canonical bounded `ℓᵖ`-analysis operator `E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p`. -/
noncomputable def IsPApproxBessel.analysisCLM (h : IsPApproxBessel 𝕜 p a bDual) :
    E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p := h.1.choose

@[simp, grind =] lemma IsPApproxBessel.analysisCLM_apply (h : IsPApproxBessel 𝕜 p a bDual)
    (x : E) (i : ι) : h.analysisCLM x i = bDual i x := h.1.choose_spec x i

/-- Uniqueness of the bounded `ℓᵖ`-analysis operator. -/
theorem IsPApproxBessel.analysisCLM_eq (h : IsPApproxBessel 𝕜 p a bDual)
    {Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p} (hΘ : ∀ (x : E) (i : ι), Θ x i = bDual i x) :
    h.analysisCLM = Θ := by ext x i; exact (h.analysisCLM_apply x i).trans (hΘ x i).symm

/-- The canonical bounded `ℓᵖ`-synthesis operator `lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E`. -/
noncomputable def IsPApproxBessel.synthesisCLM (h : IsPApproxBessel 𝕜 p a bDual) :
    lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E := h.2.choose

/-- `synthesisCLM c` is the unconditional sum of `i ↦ c i • a i`. -/
theorem IsPApproxBessel.hasSum_synthesisCLM (h : IsPApproxBessel 𝕜 p a bDual)
    (c : lp (fun _ : ι ↦ 𝕜) p) :
    HasSum (fun i : ι ↦ c i • a i) (h.synthesisCLM c) := h.2.choose_spec c

/-- Uniqueness of the bounded `ℓᵖ`-synthesis operator. -/
theorem IsPApproxBessel.synthesisCLM_eq (h : IsPApproxBessel 𝕜 p a bDual)
    {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c)) :
    h.synthesisCLM = T :=
  ContinuousLinearMap.ext fun c ↦ (h.hasSum_synthesisCLM c).unique (hT c)

private lemma hasSum_comp_of_pApproxBessel {Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p}
    (hΘ : ∀ (x : E) (i : ι), Θ x i = bDual i x) {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c)) (x : E) :
    HasSum (fun i : ι ↦ bDual i x • a i) (T (Θ x)) := by
  simpa only [hΘ x] using hT (Θ x)

/-- `h.synthesisCLM (h.analysisCLM x)` is the unconditional sum of `i ↦ bDual i x • a i`. -/
theorem IsPApproxBessel.hasSum_synthesisCLM_analysisCLM (h : IsPApproxBessel 𝕜 p a bDual)
    (x : E) : HasSum (fun i : ι ↦ bDual i x • a i) (h.synthesisCLM (h.analysisCLM x)) :=
  hasSum_comp_of_pApproxBessel h.analysisCLM_apply h.hasSum_synthesisCLM x

/-- Operator characterization of `IsPApproxSchauderFrame`: given `(Θ, T)` witnessing
`IsPApproxBessel`, `(a, bDual)` is a `p`-approximate Schauder frame iff `T ∘L Θ` comes from a
continuous linear equivalence `S : E ≃L[𝕜] E`. -/
theorem isPApproxSchauderFrame_iff_exists_cle_eq_comp {Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p}
    (hΘ : ∀ (x : E) (i : ι), Θ x i = bDual i x) {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c)) :
    IsPApproxSchauderFrame 𝕜 p a bDual ↔
      ∃ S : E ≃L[𝕜] E, S.toContinuousLinearMap = T.comp Θ := by
  have hB : IsPApproxBessel 𝕜 p a bDual := ⟨⟨Θ, hΘ⟩, ⟨T, hT⟩⟩
  refine ⟨fun ⟨_, S, hS⟩ ↦ ⟨S, ContinuousLinearMap.ext fun x ↦
    (hS x).unique (hasSum_comp_of_pApproxBessel hΘ hT x)⟩, fun ⟨S, hS⟩ ↦ ⟨hB, S, fun x ↦ ?_⟩⟩
  have hSx : S x = T (Θ x) := DFunLike.congr_fun hS x
  rw [hSx]; exact hasSum_comp_of_pApproxBessel hΘ hT x

/-- On a Banach space `E`, given `(Θ, T)` witnessing `IsPApproxBessel`, `(a, bDual)` is a
`p`-approximate Schauder frame iff `T ∘L Θ` is bijective. -/
theorem isPApproxSchauderFrame_iff_bijective_comp [CompleteSpace E]
    {Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p} (hΘ : ∀ (x : E) (i : ι), Θ x i = bDual i x)
    {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c)) :
    IsPApproxSchauderFrame 𝕜 p a bDual ↔ Function.Bijective (T.comp Θ) := by
  rw [isPApproxSchauderFrame_iff_exists_cle_eq_comp hΘ hT]
  refine ⟨fun ⟨S, hS⟩ ↦ hS ▸ S.bijective, fun hbij ↦ ?_⟩
  exact ⟨ContinuousLinearEquiv.ofBijective (T.comp Θ) (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- Every `p`-orthonormal basis is a `p`-approximate Riesz basis. -/
theorem IsPOrthonormalBasis.isPApproxRieszBasis (hf : IsPOrthonormalBasis 𝕜 p a bDual) :
    IsPApproxRieszBasis 𝕜 p a bDual :=
  let ⟨Θ, hΘ, hsyn⟩ := hf; ⟨⟨Θ.toContinuousLinearEquiv, hΘ⟩, ⟨Θ.symm.toContinuousLinearEquiv, hsyn⟩⟩

/-- Every `p`-approximate Riesz basis is a `p`-approximate Schauder frame. -/
theorem IsPApproxRieszBasis.isPApproxSchauderFrame (hf : IsPApproxRieszBasis 𝕜 p a bDual) :
    IsPApproxSchauderFrame 𝕜 p a bDual := by
  obtain ⟨⟨Θ, hΘ⟩, ⟨T, hT⟩⟩ := hf
  refine ⟨⟨⟨Θ.toContinuousLinearMap, hΘ⟩, ⟨T.toContinuousLinearMap, hT⟩⟩, Θ.trans T, fun x ↦ ?_⟩
  simpa only [ContinuousLinearEquiv.trans_apply, hΘ x] using hT (Θ x)

/-- Every `p`-approximate Schauder frame is a `p`-approximate Bessel pair. -/
theorem IsPApproxSchauderFrame.isPApproxBessel (hf : IsPApproxSchauderFrame 𝕜 p a bDual) :
    IsPApproxBessel 𝕜 p a bDual := hf.1

/-- In any `p`-approximate Riesz basis, `T (lp.single p j c) = c • a j`. -/
theorem IsPApproxRieszBasis.synthesis_single [DecidableEq ι] {T : lp (fun _ : ι ↦ 𝕜) p ≃L[𝕜] E}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c)) (j : ι) (c : 𝕜) :
    T (lp.single p j c) = c • a j := (hT (lp.single p j c)).unique <| by
  simpa [lp.single_apply] using
    hasSum_single j (f := fun i : ι ↦ (lp.single (E := fun _ : ι ↦ 𝕜) p j c i) • a i)
      fun i hij ↦ by simp [lp.single_apply, hij]

/-- Every primal vector of a `p`-approximate Riesz basis is nonzero. -/
theorem IsPApproxRieszBasis.vec_ne_zero (hf : IsPApproxRieszBasis 𝕜 p a bDual) (j : ι) :
    a j ≠ 0 := by
  classical
  obtain ⟨_, T, hT⟩ := hf
  have h1 := IsPApproxRieszBasis.synthesis_single hT j (1 : 𝕜)
  rw [one_smul] at h1; intro haj; rw [haj] at h1
  have hsingle0 : lp.single (E := fun _ : ι ↦ 𝕜) p j (1 : 𝕜) = 0 :=
    T.injective (h1.trans T.map_zero.symm)
  exact one_ne_zero (by simpa using congrArg (fun v : lp (fun _ : ι ↦ 𝕜) p ↦ v j) hsingle0 :
    (1 : 𝕜) = 0)

/-- In a `p`-orthonormal basis witnessed by `Θ`, `Θ.symm (lp.single p j c) = c • a j`. -/
theorem IsPOrthonormalBasis.symm_single [DecidableEq ι] {Θ : E ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p}
    (hsyn : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (Θ.symm c))
    (j : ι) (c : 𝕜) : Θ.symm (lp.single p j c) = c • a j :=
  IsPApproxRieszBasis.synthesis_single (T := Θ.symm.toContinuousLinearEquiv) hsyn j c

/-- Specializing `symm_single` to `c = 1` gives `Θ.symm (lp.single p j 1) = a j`. -/
theorem IsPOrthonormalBasis.symm_single_one [DecidableEq ι] {Θ : E ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) p}
    (hsyn : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (Θ.symm c)) (j : ι) :
    Θ.symm (lp.single p j 1) = a j := by simpa using IsPOrthonormalBasis.symm_single hsyn j (1 : 𝕜)

/-- Biorthogonality of a `p`-orthonormal basis: `bDual i (a j) = if i = j then 1 else 0`. -/
theorem IsPOrthonormalBasis.biorthogonal [DecidableEq ι] (hf : IsPOrthonormalBasis 𝕜 p a bDual)
    (i j : ι) : bDual i (a j) = if i = j then 1 else 0 := by
  obtain ⟨Θ, hΘ, hsyn⟩ := hf
  have hΘa : Θ (a j) = lp.single p j (1 : 𝕜) := by
    rw [← IsPOrthonormalBasis.symm_single_one hsyn j, Θ.apply_symm_apply]
  rw [← hΘ (a j) i, hΘa, lp.single_apply, Pi.single_apply]

/-- Every primal vector of a `p`-orthonormal basis has unit norm `‖a j‖ = 1`. -/
theorem IsPOrthonormalBasis.norm_eq_one (hf : IsPOrthonormalBasis 𝕜 p a bDual) (j : ι) :
    ‖a j‖ = 1 := by
  classical
  obtain ⟨Θ, _, hsyn⟩ := hf
  rw [← IsPOrthonormalBasis.symm_single_one hsyn j, Θ.symm.norm_map,
    lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one]

/-- Every `p`-orthonormal basis yields `HasSum (fun i ↦ bDual i x • a i) x` for all `x : E`. -/
theorem IsPOrthonormalBasis.hasSum (hf : IsPOrthonormalBasis 𝕜 p a bDual) (x : E) :
    HasSum (fun i : ι ↦ bDual i x • a i) x := by
  obtain ⟨Θ, hΘ, hsyn⟩ := hf; simpa only [hΘ x, Θ.symm_apply_apply] using hsyn (Θ x)

end PFrameHierarchy

section PApproxRieszBasisEquivalence

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ι → E} {bDual : ι → StrongDual 𝕜 E}

/-- **Injective-synthesis characterization of `p`-approximate Riesz bases**: given `(Θ, T)`
witnessing `IsPApproxBessel` on a Banach space `E`, `(a, bDual)` is a `p`-approximate Riesz basis
iff it is a `p`-approximate Schauder frame and `T` is injective. -/
theorem isPApproxRieszBasis_iff_isPApproxSchauderFrame_and_injective
    {Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p} (hΘ : ∀ (x : E) (i : ι), Θ x i = bDual i x)
    {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c)) :
    IsPApproxRieszBasis 𝕜 p a bDual ↔ IsPApproxSchauderFrame 𝕜 p a bDual ∧ Function.Injective T :=
  by
  have hB : IsPApproxBessel 𝕜 p a bDual := ⟨⟨Θ, hΘ⟩, ⟨T, hT⟩⟩
  refine ⟨fun hR ↦ ⟨hR.isPApproxSchauderFrame, ?_⟩, fun ⟨hF, hinjT⟩ ↦ ?_⟩
  · obtain ⟨_, T', hT'⟩ := hR
    have heq : T = T'.toContinuousLinearMap :=
      (hB.synthesisCLM_eq hT).symm.trans (hB.synthesisCLM_eq (T := T'.toContinuousLinearMap) hT')
    exact heq ▸ T'.injective
  · have hbij := (isPApproxSchauderFrame_iff_bijective_comp hΘ hT).mp hF
    have hsurjT : Function.Surjective T := fun y ↦ let ⟨x, hx⟩ := hbij.surjective y; ⟨Θ x, hx⟩
    have hinjΘ : Function.Injective Θ := fun x₁ x₂ h ↦ hbij.injective (congrArg T h)
    have hsurjΘ : Function.Surjective Θ := fun c ↦
      let ⟨x, hx⟩ := hbij.surjective (T c); ⟨x, hinjT hx⟩
    exact ⟨⟨.ofBijective Θ (LinearMap.ker_eq_bot.mpr hinjΘ) (LinearMap.range_eq_top.mpr hsurjΘ),
      hΘ⟩, ⟨.ofBijective T (LinearMap.ker_eq_bot.mpr hinjT) (LinearMap.range_eq_top.mpr hsurjT),
      hT⟩⟩

/-- **Surjective-analysis characterization of `p`-approximate Riesz bases**: given `(Θ, T)`
witnessing `IsPApproxBessel` on a Banach space `E`, `(a, bDual)` is a `p`-approximate Riesz basis
iff it is a `p`-approximate Schauder frame and `Θ` is surjective. -/
theorem isPApproxRieszBasis_iff_isPApproxSchauderFrame_and_surjective
    {Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p} (hΘ : ∀ (x : E) (i : ι), Θ x i = bDual i x)
    {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c)) :
    IsPApproxRieszBasis 𝕜 p a bDual ↔
      IsPApproxSchauderFrame 𝕜 p a bDual ∧ Function.Surjective Θ := by
  rw [isPApproxRieszBasis_iff_isPApproxSchauderFrame_and_injective hΘ hT]
  refine and_congr_right fun hF ↦ ?_
  have hbij := (isPApproxSchauderFrame_iff_bijective_comp hΘ hT).mp hF
  refine ⟨fun hinjT c ↦ let ⟨x, hx⟩ := hbij.surjective (T c); ⟨x, hinjT hx⟩,
    fun hsurjΘ c₁ c₂ hTc ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := hsurjΘ c₁; obtain ⟨x₂, rfl⟩ := hsurjΘ c₂
  exact congrArg Θ (hbij.injective hTc)

/-- **Two-sided composition characterization of `p`-approximate Riesz bases**: given `(Θ, T)`
witnessing `IsPApproxBessel` on a Banach space `E`, `(a, bDual)` is a `p`-approximate Riesz basis
iff both `T ∘L Θ` and `Θ ∘L T` are bijective. -/
theorem isPApproxRieszBasis_iff_bijective_comp
    {Θ : E →L[𝕜] lp (fun _ : ι ↦ 𝕜) p} (hΘ : ∀ (x : E) (i : ι), Θ x i = bDual i x)
    {T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] E}
    (hT : ∀ c : lp (fun _ : ι ↦ 𝕜) p, HasSum (fun i : ι ↦ c i • a i) (T c)) :
    IsPApproxRieszBasis 𝕜 p a bDual ↔
      Function.Bijective (T.comp Θ) ∧ Function.Bijective (Θ.comp T) := by
  have hB : IsPApproxBessel 𝕜 p a bDual := ⟨⟨Θ, hΘ⟩, ⟨T, hT⟩⟩
  refine ⟨fun hR ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨⟨Θ', hΘ'⟩, ⟨T', hT'⟩⟩ := hR
    have heqΘ : Θ = Θ'.toContinuousLinearMap :=
      (hB.analysisCLM_eq hΘ).symm.trans (hB.analysisCLM_eq (Θ := Θ'.toContinuousLinearMap) hΘ')
    have heqT : T = T'.toContinuousLinearMap :=
      (hB.synthesisCLM_eq hT).symm.trans (hB.synthesisCLM_eq (T := T'.toContinuousLinearMap) hT')
    rw [heqΘ, heqT]; exact ⟨T'.bijective.comp Θ'.bijective, Θ'.bijective.comp T'.bijective⟩
  · rw [isPApproxRieszBasis_iff_isPApproxSchauderFrame_and_injective hΘ hT,
      isPApproxSchauderFrame_iff_bijective_comp hΘ hT]
    exact ⟨h1, fun c₁ c₂ hc ↦ h2.injective (congrArg Θ hc)⟩

end PApproxRieszBasisEquivalence

section PFrameWitnesses

/-- Positive witness: for `1 ≤ p < ∞`, canonical coordinate vectors and evaluation functionals on
`lp (fun _ : ℕ ↦ 𝕜) p` form a `p`-orthonormal basis. -/
theorem isPOrthonormalBasis_lp (𝕜 : Type*) [NontriviallyNormedField 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsPOrthonormalBasis 𝕜 p (fun n : ℕ ↦ lp.single p n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n) := by
  refine ⟨LinearIsometryEquiv.refl 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p), fun _ _ ↦ rfl, fun c ↦ ?_⟩
  change HasSum (fun i : ℕ ↦ c i • lp.single (E := fun _ : ℕ ↦ 𝕜) p i (1 : 𝕜)) c
  simpa only [← lp.single_smul, smul_eq_mul, mul_one] using lp.hasSum_single hp c

/-- Positive separating witness: for `1 ≤ p < ∞` over `ℝ` or `ℂ`, `2`-scaled coordinate vectors on
`lp (fun _ : ℕ ↦ 𝕜) p` form a `p`-approximate Riesz basis. -/
theorem isPApproxRieszBasis_lp_two_smul (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) : IsPApproxRieszBasis 𝕜 p (fun n : ℕ ↦ lp.single p n (2 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n) := by
  refine ⟨⟨.refl 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p), fun _ _ ↦ rfl⟩,
    ⟨.smulLeft (Units.mk0 (2 : 𝕜) two_ne_zero), fun c ↦ ?_⟩⟩
  have hterm : (fun n : ℕ ↦ c n • lp.single (E := fun _ : ℕ ↦ 𝕜) p n (2 : 𝕜)) =
      fun n : ℕ ↦ (2 : 𝕜) • lp.single (E := fun _ : ℕ ↦ 𝕜) p n (c n) := by
    ext n i; simp [lp.single_apply, Pi.single_apply, mul_comm]
  rw [hterm]; simpa [Units.smul_def] using (lp.hasSum_single hp c).const_smul (2 : 𝕜)

/-- The `2`-scaled coordinate pair on `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`) has frame operator
`2 • id`. -/
theorem isUnconditionalApproxFrameWith_lp_two_smul (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsUnconditionalApproxFrameWith 𝕜 (fun n : ℕ ↦ lp.single p n (2 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n) (.smulLeft (Units.mk0 (2 : 𝕜) two_ne_zero)) :=
  fun x ↦ by
    have hterm : (fun n : ℕ ↦ (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n x) •
        lp.single (E := fun _ : ℕ ↦ 𝕜) p n (2 : 𝕜)) =
        fun n : ℕ ↦ (2 : 𝕜) • lp.single (E := fun _ : ℕ ↦ 𝕜) p n (x n) := by
      ext n i; simp [lp.evalCLM_apply, lp.single_apply, Pi.single_apply, mul_comm]
    rw [hterm]; simpa [Units.smul_def] using (lp.hasSum_single hp x).const_smul (2 : 𝕜)

/-- Negative separating witness: the `2`-scaled coordinate pair on `lp` is not `p`-orthonormal. -/
theorem not_isPOrthonormalBasis_lp_two_smul (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ IsPOrthonormalBasis 𝕜 p (fun n : ℕ ↦ lp.single p n (2 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n) := by
  intro hf; have hnorm := hf.norm_eq_one 0
  rw [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p))] at hnorm
  have h2 : ‖(2 : 𝕜)‖ = 2 := by simp
  linarith

/-- Separating witness (`IsPApproxSchauderFrame` vs `IsPApproxRieszBasis`): prepending `(0, 0)` at
`0` to the coordinate basis of `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`) gives a `p`-ASF that is not a
`p`-approximate Riesz basis. -/
theorem isPApproxSchauderFrame_and_not_isPApproxRieszBasis_lp_prepend_zero (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let a : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun | 0 => 0 | n + 1 => lp.single p n (1 : 𝕜)
    let bDual : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
      fun | 0 => 0 | n + 1 => lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n
    IsPApproxSchauderFrame 𝕜 p a bDual ∧ ¬ IsPApproxRieszBasis 𝕜 p a bDual := by
  intro a bDual
  have hppos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  let shiftR (x : lp (fun _ : ℕ ↦ 𝕜) p) : ℕ → 𝕜 := fun | 0 => 0 | n + 1 => x n
  have hmemR (x : lp (fun _ : ℕ ↦ 𝕜) p) : Memℓp (shiftR x) p :=
    memℓp_gen ((summable_nat_add_iff 1).mp ((lp.memℓp x).summable hppos))
  let Θlin : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    { toFun := fun x ↦ ⟨shiftR x, hmemR x⟩
      map_add' := fun x y ↦ lp.ext (funext fun k ↦ by
        rw [FunLike.coe_add, Pi.add_apply]; cases k <;> simp [shiftR])
      map_smul' := fun c x ↦ lp.ext (funext fun k ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply]; cases k <;> simp [shiftR]) }
  have hΘnorm (x : lp (fun _ : ℕ ↦ 𝕜) p) : ‖Θlin x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]; have h1 := lp.norm_rpow_eq_tsum hppos (Θlin x)
    rw [((lp.memℓp (Θlin x)).summable hppos).tsum_eq_zero_add] at h1
    have h0 : ‖(Θlin x) 0‖ ^ p.toReal = 0 := by
      change ‖(0 : 𝕜)‖ ^ p.toReal = 0; rw [norm_zero, Real.zero_rpow hppos.ne']
    have htail : (fun n : ℕ ↦ ‖(Θlin x) (n + 1)‖ ^ p.toReal) = fun n : ℕ ↦ ‖x n‖ ^ p.toReal := rfl
    rw [h0, zero_add, htail, ← lp.norm_rpow_eq_tsum hppos x] at h1
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hppos).mp h1.le
  have hmemL (c : lp (fun _ : ℕ ↦ 𝕜) p) : Memℓp (fun n : ℕ ↦ c (n + 1)) p :=
    memℓp_gen ((summable_nat_add_iff 1).mpr ((lp.memℓp c).summable hppos))
  let Tlin : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    { toFun := fun c ↦ ⟨fun n ↦ c (n + 1), hmemL c⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hTnorm (c : lp (fun _ : ℕ ↦ 𝕜) p) : ‖Tlin c‖ ≤ 1 * ‖c‖ := by
    rw [one_mul]; have h1 := lp.norm_rpow_eq_tsum hppos (Tlin c)
    have h2 := lp.norm_rpow_eq_tsum hppos c
    rw [((lp.memℓp c).summable hppos).tsum_eq_zero_add] at h2
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hppos).mp
      (by rw [h1, h2]; exact le_add_of_nonneg_left (by positivity))
  have hTsyn (c : lp (fun _ : ℕ ↦ 𝕜) p) : HasSum (fun k : ℕ ↦ c k • a k) (Tlin c) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, a, smul_zero, sub_zero]
    have hfun : (fun k : ℕ ↦ c (k + 1) • lp.single (E := fun _ : ℕ ↦ 𝕜) p k (1 : 𝕜)) =
        fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) p k ((Tlin c) k) := by
      ext k i; simp [lp.single_apply, Pi.single_apply]; rfl
    rw [hfun]; exact lp.hasSum_single hp (Tlin c)
  have hΘapp (y : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ) :
      (Θlin.mkContinuous 1 hΘnorm y) k = bDual k y := by cases k <;> rfl
  refine ⟨⟨⟨⟨Θlin.mkContinuous 1 hΘnorm, hΘapp⟩, ⟨Tlin.mkContinuous 1 hTnorm, hTsyn⟩⟩,
    .refl 𝕜 _, fun x ↦ ?_⟩, fun hR ↦ hR.vec_ne_zero 0 rfl⟩
  have hTx : (Tlin.mkContinuous 1 hTnorm) ((Θlin.mkContinuous 1 hΘnorm) x) = x := by ext n; rfl
  simpa only [ContinuousLinearEquiv.refl_apply, hTx] using
    hasSum_comp_of_pApproxBessel hΘapp (T := Tlin.mkContinuous 1 hTnorm) hTsyn x

/-- Positive witness: `(0, 0)` is a `p`-approximate Bessel pair on any normed space. -/
theorem isPApproxBessel_zero (𝕜 : Type*) {E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsPApproxBessel 𝕜 p (0 : ι → E) (0 : ι → StrongDual 𝕜 E) :=
  ⟨⟨0, fun _ _ ↦ rfl⟩, ⟨0, fun _ ↦ by simp⟩⟩

/-- Negative witness: on any nontrivial normed space, `(0, 0)` is not a `p`-ASF. -/
theorem not_isPApproxSchauderFrame_zero (𝕜 : Type*) {E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ IsPApproxSchauderFrame 𝕜 p (0 : ι → E) (0 : ι → StrongDual 𝕜 E) := by
  rintro ⟨_, S, hS⟩; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h0 : S x = 0 := (by simpa using hS x : HasSum (fun _ : ι ↦ (0 : E)) (S x)).unique hasSum_zero
  exact hx (S.injective (h0.trans S.map_zero.symm))

end PFrameWitnesses

end NormedSpace
