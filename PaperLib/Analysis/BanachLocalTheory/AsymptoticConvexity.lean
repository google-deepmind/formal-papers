module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Asymptotic Uniform Convexity, Power-Type Moduli, and Asymptotic Midpoint Uniform Convexity

This module defines the one-sided asymptotic uniform convexity moduli (`aucModulus`,
`weakStarAucModulus`), the symmetric asymptotic midpoint uniform convexity moduli (`amucModulus`,
`weakStarAmucModulus`), and the totalization-free predicates (`IsAUC`, `IsAMUC`, `IsWeakStarAUC`,
`IsPWeakStarAUC`, `IsWeakStarAMUC`, `IsUKKStar`, `IsSymmetricUKKStar`) on normed spaces and
continuous dual spaces over `[RCLike 𝕜]` under standard Lean axioms.

To avoid artifacts from empty-infimum conventions on finite-dimensional spaces, all asymptotic
convexity predicates are formulated directly in quantifier form over closed (or weak$^*$-closed)
finite-codimensional subspaces, and proved equivalent to strict positivity (or power-type lower
bounds) of the corresponding moduli whenever `¬ FiniteDimensional 𝕜 X`. Unconditional structural
implications, finite-dimensional base cases, linear upper modulus bounds, Hilbert-space
`2`-`AUC^*` non-vacuity on `ℓ₂(ℕ, ℝ)`, and sharpness on `ℓ₁(ℕ, ℝ)` are established.

## Main declarations

- `AsymptoticConvexity.cofSubspaces`, `AsymptoticConvexity.weakStarCofSubspaces`,
  `AsymptoticConvexity.kerInterSubspace`, `AsymptoticConvexity.weakStarKerInterSubspace`:
  closed and weak$^*$-closed finite-codimensional subspace families and kernel intersections.
- `AsymptoticConvexity.aucModulusAt`, `AsymptoticConvexity.aucModulus`,
  `AsymptoticConvexity.IsAUC`, `AsymptoticConvexity.amucModulusAt`,
  `AsymptoticConvexity.amucModulus`, `AsymptoticConvexity.IsAMUC`: norm `AUC` and `AMUC` moduli
  and predicates.
- `AsymptoticConvexity.weakStarAucModulusAt`, `AsymptoticConvexity.weakStarAucModulus`,
  `AsymptoticConvexity.IsWeakStarAUC`, `AsymptoticConvexity.IsPWeakStarAUC`,
  `AsymptoticConvexity.weakStarAmucModulusAt`, `AsymptoticConvexity.weakStarAmucModulus`,
  `AsymptoticConvexity.IsWeakStarAMUC`: weak$^*$ `AUC^*`, `p`-`AUC^*`, and `AMUC^*` moduli and
  predicates.
- `AsymptoticConvexity.IsUKKStar`, `AsymptoticConvexity.IsSymmetricUKKStar`:
  weak$^*$ uniform Kadec--Klee and symmetric weak$^*$ uniform Kadec--Klee properties.
- `AsymptoticConvexity.isAUC_iff_modulus_pos`, `AsymptoticConvexity.isAMUC_iff_modulus_pos`,
  `AsymptoticConvexity.isWeakStarAUC_iff_modulus_pos`,
  `AsymptoticConvexity.isPWeakStarAUC_iff_modulus_ge`,
  `AsymptoticConvexity.isWeakStarAMUC_iff_modulus_pos`,
  `AsymptoticConvexity.IsPWeakStarAUC.isWeakStarAUC`,
  `AsymptoticConvexity.weakStarAucModulus_le_self`: modulus characterizations, implications, and
  upper bound.
- `AsymptoticConvexity.isPWeakStarAUC_lp_two`, `AsymptoticConvexity.isWeakStarAUC_lp_two`,
  `AsymptoticConvexity.not_isWeakStarAMUC_lp_one`: `2`-`AUC^*` on `ℓ₂(ℕ, ℝ)` and `ℓ₁(ℕ, ℝ)`
  sharpness.

## References

* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace AsymptoticConvexity

section Subspaces

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The collection of norm-closed `𝕜`-linear subspaces of `X` of finite codimension. -/
def cofSubspaces : Set (Submodule 𝕜 X) :=
  {Y | IsClosed (Y : Set X) ∧ FiniteDimensional 𝕜 (X ⧸ Y)}

/-- Definitional characterization of `AsymptoticConvexity.cofSubspaces`. -/
theorem mem_cofSubspaces_iff {Y : Submodule 𝕜 X} :
    Y ∈ cofSubspaces 𝕜 X ↔ IsClosed (Y : Set X) ∧ FiniteDimensional 𝕜 (X ⧸ Y) := Iff.rfl

/-- The collection of weak$^*$-closed `𝕜`-linear subspaces of `StrongDual 𝕜 X` of finite
codimension. -/
def weakStarCofSubspaces : Set (Submodule 𝕜 (StrongDual 𝕜 X)) :=
  {Z | IsClosed ((StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) '' (Z : Set (StrongDual 𝕜 X))) ∧
    FiniteDimensional 𝕜 (StrongDual 𝕜 X ⧸ Z)}

/-- Definitional characterization of `AsymptoticConvexity.weakStarCofSubspaces`. -/
theorem mem_weakStarCofSubspaces_iff {Z : Submodule 𝕜 (StrongDual 𝕜 X)} :
    Z ∈ weakStarCofSubspaces 𝕜 X ↔
      IsClosed ((StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) '' (Z : Set (StrongDual 𝕜 X))) ∧
        FiniteDimensional 𝕜 (StrongDual 𝕜 X ⧸ Z) := Iff.rfl

/-- Intersection of kernels of a finite family of continuous linear functionals on `X`. -/
def kerInterSubspace {m : ℕ} (f : Fin m → StrongDual 𝕜 X) : Submodule 𝕜 X :=
  ⨅ i : Fin m, LinearMap.ker (f i).toLinearMap

/-- Intersection of weak$^*$-continuous evaluation kernels of a finite family of vectors in `X`. -/
def weakStarKerInterSubspace {m : ℕ} (x : Fin m → X) : Submodule 𝕜 (StrongDual 𝕜 X) :=
  ⨅ i : Fin m, LinearMap.ker (ContinuousLinearMap.apply 𝕜 𝕜 (x i)).toLinearMap

/-- The whole space `⊤` belongs to `cofSubspaces 𝕜 X`. -/
theorem top_mem_cofSubspaces : (⊤ : Submodule 𝕜 X) ∈ cofSubspaces 𝕜 X := by
  refine ⟨isClosed_univ, ?_⟩
  have : Subsingleton (X ⧸ (⊤ : Submodule 𝕜 X)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  infer_instance

/-- The whole dual space `⊤` belongs to `weakStarCofSubspaces 𝕜 X`. -/
theorem top_mem_weakStarCofSubspaces :
    (⊤ : Submodule 𝕜 (StrongDual 𝕜 X)) ∈ weakStarCofSubspaces 𝕜 X := by
  refine ⟨?_, ?_⟩
  · have hrange : (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) ''
        ((⊤ : Submodule 𝕜 (StrongDual 𝕜 X)) : Set (StrongDual 𝕜 X)) = Set.univ := by
      ext w
      exact ⟨fun _ ↦ trivial,
        fun _ ↦ ⟨WeakDual.toStrongDual w, trivial, WeakDual.toWeakDual_toStrongDual w⟩⟩
    exact hrange ▸ isClosed_univ
  · have : Subsingleton (StrongDual 𝕜 X ⧸ (⊤ : Submodule 𝕜 (StrongDual 𝕜 X))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance

/-- On a finite-dimensional space `X`, the zero subspace `⊥` belongs to `cofSubspaces 𝕜 X`. -/
theorem bot_mem_cofSubspaces [FiniteDimensional 𝕜 X] :
    (⊥ : Submodule 𝕜 X) ∈ cofSubspaces 𝕜 X := by
  refine ⟨?_, inferInstance⟩
  have heq : ((⊥ : Submodule 𝕜 X) : Set X) = {(0 : X)} := by ext x; simp
  exact heq ▸ isClosed_singleton

/-- On a finite-dimensional space `X`, the zero dual subspace `⊥` belongs to
`weakStarCofSubspaces 𝕜 X`. -/
theorem bot_mem_weakStarCofSubspaces [FiniteDimensional 𝕜 X] :
    (⊥ : Submodule 𝕜 (StrongDual 𝕜 X)) ∈ weakStarCofSubspaces 𝕜 X := by
  refine ⟨?_, inferInstance⟩
  have heq : (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) ''
      ((⊥ : Submodule 𝕜 (StrongDual 𝕜 X)) : Set (StrongDual 𝕜 X)) =
      ⋂ x : X, {w : WeakDual 𝕜 X | w x = 0} := by
    ext w
    simp only [mem_image, SetLike.mem_coe, Submodule.mem_bot, exists_eq_left, map_zero,
      mem_iInter, mem_ofPred_eq]
    exact ⟨fun hw x ↦ by rw [← hw]; rfl, fun hw ↦ DFunLike.ext _ _ fun x ↦ (hw x).symm⟩
  exact heq ▸ isClosed_iInter fun x ↦
    isClosed_eq (WeakDual.continuous_eval continuous_id x) continuous_const

/-- Membership characterization for `AsymptoticConvexity.kerInterSubspace`. -/
@[simp]
theorem mem_kerInterSubspace_iff {m : ℕ} (f : Fin m → StrongDual 𝕜 X) (v : X) :
    v ∈ kerInterSubspace 𝕜 X f ↔ ∀ i : Fin m, f i v = 0 := by
  simp [kerInterSubspace, Submodule.mem_iInf]

/-- Membership characterization for `AsymptoticConvexity.weakStarKerInterSubspace`. -/
@[simp]
theorem mem_weakStarKerInterSubspace_iff {m : ℕ} (x : Fin m → X) (φ : StrongDual 𝕜 X) :
    φ ∈ weakStarKerInterSubspace 𝕜 X x ↔ ∀ i : Fin m, φ (x i) = 0 := by
  simp [weakStarKerInterSubspace, Submodule.mem_iInf]

private lemma finiteDimensional_quotient_iInf_ker {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    {m : ℕ} (φ : Fin m → E →ₗ[𝕜] 𝕜) :
    FiniteDimensional 𝕜 (E ⧸ (⨅ i : Fin m, LinearMap.ker (φ i))) := by
  let Φ : E →ₗ[𝕜] (Fin m → 𝕜) := LinearMap.pi φ
  have hker : (⨅ i : Fin m, LinearMap.ker (φ i)) ≤ LinearMap.ker Φ := fun x hx ↦ by
    rw [LinearMap.mem_ker]; ext i; rw [Submodule.mem_iInf] at hx; exact LinearMap.mem_ker.mp (hx i)
  let qMap : (E ⧸ (⨅ i : Fin m, LinearMap.ker (φ i))) →ₗ[𝕜] (Fin m → 𝕜) :=
    Submodule.liftQ _ Φ hker
  have hinj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ]
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.mem_ker] at hy
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_iInf]
    exact fun i ↦ LinearMap.mem_ker.mpr (congrFun hy i)
  exact FiniteDimensional.of_injective qMap hinj

/-- Every finite intersection of kernels of continuous linear functionals belongs to
`cofSubspaces 𝕜 X`. -/
theorem kerInterSubspace_mem_cofSubspaces {m : ℕ} (f : Fin m → StrongDual 𝕜 X) :
    kerInterSubspace 𝕜 X f ∈ cofSubspaces 𝕜 X := by
  refine ⟨?_, finiteDimensional_quotient_iInf_ker 𝕜 (fun i ↦ (f i).toLinearMap)⟩
  have heq : (kerInterSubspace 𝕜 X f : Set X) = ⋂ i : Fin m, (f i) ⁻¹' {(0 : 𝕜)} := by ext x; simp
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_singleton.preimage (f i).continuous

/-- Every finite intersection of predual evaluation kernels belongs to
`weakStarCofSubspaces 𝕜 X`. -/
theorem weakStarKerInterSubspace_mem_weakStarCofSubspaces {m : ℕ} (x : Fin m → X) :
    weakStarKerInterSubspace 𝕜 X x ∈ weakStarCofSubspaces 𝕜 X := by
  refine ⟨?_, finiteDimensional_quotient_iInf_ker 𝕜
    (fun i ↦ (ContinuousLinearMap.apply 𝕜 𝕜 (x i)).toLinearMap)⟩
  have heq : (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) ''
      (weakStarKerInterSubspace 𝕜 X x : Set (StrongDual 𝕜 X)) =
      ⋂ i : Fin m, {w : WeakDual 𝕜 X | w (x i) = 0} := by
    ext w
    simp only [mem_image, SetLike.mem_coe, mem_weakStarKerInterSubspace_iff, mem_iInter,
      mem_ofPred_eq]
    refine ⟨fun ⟨z, hz, hw⟩ i ↦ hw ▸ hz i,
      fun hw ↦ ⟨WeakDual.toStrongDual w, fun i ↦ ?_, WeakDual.toWeakDual_toStrongDual w⟩⟩
    rw [WeakDual.coe_toStrongDual]; exact hw i
  exact heq ▸ isClosed_iInter fun i ↦
    isClosed_eq (WeakDual.continuous_eval continuous_id (x i)) continuous_const

/-- Every weak$^*$-closed finite-codimensional subspace of `StrongDual 𝕜 X` is also norm-closed
of finite codimension. -/
theorem weakStarCofSubspaces_subset_cofSubspaces :
    weakStarCofSubspaces 𝕜 X ⊆ cofSubspaces 𝕜 (StrongDual 𝕜 X) := by
  intro Z hZ
  refine ⟨?_, hZ.2⟩
  have hpre : (Z : Set (StrongDual 𝕜 X)) = (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) ⁻¹'
      ((StrongDual.toWeakDual (𝕜 := 𝕜) (E := X)) '' (Z : Set (StrongDual 𝕜 X))) := by ext z; simp
  exact hpre ▸ hZ.1.preimage NormedSpace.Dual.toWeakDual_continuous

/-- Any subspace in `cofSubspaces 𝕜 E` is nontrivial when `E` is infinite-dimensional. -/
theorem nontrivial_of_mem_cofSubspaces {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {Y : Submodule 𝕜 E} (hY : Y ∈ cofSubspaces 𝕜 E) :
    Nontrivial Y := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hbot : Y = ⊥ := Submodule.eq_bot_of_subsingleton
  subst hbot
  have : FiniteDimensional 𝕜 (E ⧸ (⊥ : Submodule 𝕜 E)) := hY.2
  exact hinf (Module.Finite.equiv (Submodule.quotEquivOfEqBot ⊥ rfl))

/-- Existence of a unit vector in any subspace `Y ∈ cofSubspaces 𝕜 E` when `E` is
infinite-dimensional. -/
theorem exists_unit_mem_of_mem_cofSubspaces {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) {Y : Submodule 𝕜 E} (hY : Y ∈ cofSubspaces 𝕜 E) :
    ∃ y : Y, ‖(y : E)‖ = 1 := by
  have : Nontrivial Y := nontrivial_of_mem_cofSubspaces 𝕜 hinf hY
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  have hv_norm : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.mpr (ZeroMemClass.coe_eq_zero.not.mpr hv)
  exact ⟨(‖(v : E)‖⁻¹ : 𝕜) • v, by simp [norm_smul, inv_mul_cancel₀ hv_norm]⟩

end Subspaces

/-- If a normed space `X` over `𝕜` is infinite-dimensional, then its continuous dual
`StrongDual 𝕜 X` is also infinite-dimensional. -/
theorem not_finiteDimensional_strongDual_of_not_finiteDimensional {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hinf : ¬ FiniteDimensional 𝕜 X) : ¬ FiniteDimensional 𝕜 (StrongDual 𝕜 X) := by
  intro hfin
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := inferInstance
  exact hinf (FiniteDimensional.of_injective
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).toLinearMap
    (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)).injective)

section ModuliDefs

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Local norm modulus of asymptotic uniform convexity `δ̄_X(t, x)` at `x` and scale `t`. -/
def aucModulusAt (t : ℝ) (x : X) : ℝ :=
  ⨆ Y : cofSubspaces 𝕜 X, ⨅ y : {y : Y.val // ‖(y : X)‖ = 1}, (‖x + (t : 𝕜) • (y : X)‖ - 1)

/-- Norm modulus of asymptotic uniform convexity `δ̄_X(t)` at scale `t`. -/
def aucModulus (t : ℝ) : ℝ := ⨅ x : {x : X // ‖x‖ = 1}, aucModulusAt 𝕜 X t x

/-- A normed space `X` is asymptotically uniformly convex (`AUC`) if for every `t > 0` there
exists `δ > 0` such that every unit vector `x ∈ X` admits `Y ∈ cofSubspaces 𝕜 X` with
`1 + δ ≤ ‖x + t • y‖` for all unit vectors `y ∈ Y`. -/
def IsAUC : Prop :=
  ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 →
    ∃ Y ∈ cofSubspaces 𝕜 X, ∀ y : Y, ‖(y : X)‖ = 1 → 1 + δ ≤ ‖x + (t : 𝕜) • (y : X)‖

/-- Local norm modulus of asymptotic midpoint uniform convexity `δ̂_X(t, x)` at `x` and
scale `t`. -/
def amucModulusAt (t : ℝ) (x : X) : ℝ :=
  ⨆ Y : cofSubspaces 𝕜 X, ⨅ y : {y : Y.val // ‖(y : X)‖ = 1},
    (max ‖x + (t : 𝕜) • (y : X)‖ ‖x - (t : 𝕜) • (y : X)‖ - 1)

/-- Norm modulus of asymptotic midpoint uniform convexity `δ̂_X(t)` at scale `t`. -/
def amucModulus (t : ℝ) : ℝ := ⨅ x : {x : X // ‖x‖ = 1}, amucModulusAt 𝕜 X t x

/-- A normed space `X` is asymptotically midpoint uniformly convex (`AMUC`) if for every `t > 0`
there exists `δ > 0` such that every unit vector `x ∈ X` admits `Y ∈ cofSubspaces 𝕜 X` with
`1 + δ ≤ max ‖x + t • y‖ ‖x - t • y‖` for all unit vectors `y ∈ Y`. -/
def IsAMUC : Prop :=
  ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 →
    ∃ Y ∈ cofSubspaces 𝕜 X, ∀ y : Y, ‖(y : X)‖ = 1 →
      1 + δ ≤ max ‖x + (t : 𝕜) • (y : X)‖ ‖x - (t : 𝕜) • (y : X)‖

/-- Local weak$^*$ modulus of asymptotic uniform convexity `δ̄^*_X(t, x^*)` at `x^*` and
scale `t`. -/
def weakStarAucModulusAt (t : ℝ) (xStar : StrongDual 𝕜 X) : ℝ :=
  ⨆ Z : weakStarCofSubspaces 𝕜 X, ⨅ zStar : {z : Z.val // ‖(z : StrongDual 𝕜 X)‖ = 1},
    (‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ - 1)

/-- Weak$^*$ modulus of asymptotic uniform convexity `δ̄^*_X(t)` at scale `t`. -/
def weakStarAucModulus (t : ℝ) : ℝ :=
  ⨅ xStar : {xStar : StrongDual 𝕜 X // ‖xStar‖ = 1}, weakStarAucModulusAt 𝕜 X t xStar

/-- The continuous dual `StrongDual 𝕜 X` is weak$^*$ asymptotically uniformly convex (`AUC^*`) if
for every `t > 0` there exists `δ > 0` such that every unit functional `x^* ∈ StrongDual 𝕜 X`
admits `Z ∈ weakStarCofSubspaces 𝕜 X` with `1 + δ ≤ ‖x^* + t • z^*‖` for all unit functionals
`z^* ∈ Z`. -/
def IsWeakStarAUC : Prop :=
  ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
    ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
      1 + δ ≤ ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖

/-- Local weak$^*$ modulus of asymptotic midpoint uniform convexity `δ̂^*_X(t, x^*)` at `x^*`
and scale `t`. -/
def weakStarAmucModulusAt (t : ℝ) (xStar : StrongDual 𝕜 X) : ℝ :=
  ⨆ Z : weakStarCofSubspaces 𝕜 X, ⨅ zStar : {z : Z.val // ‖(z : StrongDual 𝕜 X)‖ = 1},
    (max ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖
      ‖xStar - (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ - 1)

/-- Weak$^*$ modulus of asymptotic midpoint uniform convexity `δ̂^*_X(t)` at scale `t`. -/
def weakStarAmucModulus (t : ℝ) : ℝ :=
  ⨅ xStar : {xStar : StrongDual 𝕜 X // ‖xStar‖ = 1}, weakStarAmucModulusAt 𝕜 X t xStar

/-- The continuous dual `StrongDual 𝕜 X` is weak$^*$ asymptotically midpoint uniformly convex
(`AMUC^*`) if for every `t > 0` there exists `δ > 0` such that every unit functional
`x^* ∈ StrongDual 𝕜 X` admits `Z ∈ weakStarCofSubspaces 𝕜 X` with
`1 + δ ≤ max ‖x^* + t • z^*‖ ‖x^* - t • z^*‖` for all unit functionals `z^* ∈ Z`. -/
def IsWeakStarAMUC : Prop :=
  ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
    ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
      1 + δ ≤ max ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖
        ‖xStar - (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖

/-- Weak$^*$ uniform Kadec--Klee property (`UKK^*`) on `StrongDual 𝕜 X`: for every `ε > 0` there
exists `Δ > 0` such that every `x^*` in the closed dual unit ball with `1 - Δ < ‖x^*‖` admits a
weak$^*$ neighborhood `V` whose trace on the closed dual unit ball has norm diameter at most `ε`. -/
def IsUKKStar : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Δ : ℝ, 0 < Δ ∧ ∀ xStar ∈ closedBall (0 : StrongDual 𝕜 X) 1, 1 - Δ < ‖xStar‖ →
    ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) xStar),
      ∀ uStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1,
      ∀ vStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1,
        ‖uStar - vStar‖ ≤ ε

/-- Symmetric weak$^*$ uniform Kadec--Klee property (`symmetric UKK^*`). -/
def IsSymmetricUKKStar : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Δ : ℝ, 0 < Δ ∧ ∀ xStar ∈ closedBall (0 : StrongDual 𝕜 X) 1, 1 - Δ < ‖xStar‖ →
    ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) xStar),
      ∀ yStar : StrongDual 𝕜 X, ε ≤ ‖yStar‖ →
        xStar + yStar ∉ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1 ∨
        xStar - yStar ∉ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1

end ModuliDefs

/-- Power-type `p`-weak$^*$ asymptotic uniform convexity (`p`-`AUC^*`): `1 ≤ p` and there exists
`c > 0` such that for all `t ∈ (0, 1]` and every unit functional `x^* ∈ StrongDual 𝕜 X`, some
`Z ∈ weakStarCofSubspaces 𝕜 X` satisfies `1 + c * t ^ p ≤ ‖x^* + t • z^*‖` for all unit
functionals `z^* ∈ Z`. -/
def IsPWeakStarAUC (𝕜 : Type*) (p : ℝ) (X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  1 ≤ p ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
    ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
      1 + c * t ^ p ≤ ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖

private lemma bddBelow_sphere_sub_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (Y : Submodule 𝕜 E) (f : E → ℝ) (hf : ∀ y : E, 0 ≤ f y) :
    BddBelow (Set.range fun y : {y : Y // ‖(y : E)‖ = 1} ↦ f (y : E) - 1) := by
  refine ⟨-1, ?_⟩; rintro _ ⟨y, rfl⟩; linarith [hf (y : E)]

private lemma bddAbove_cofSubspaces_iInf {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (S : Set (Submodule 𝕜 E)) (f : E → ℝ) (hf0 : ∀ y : E, 0 ≤ f y) {C : ℝ}
    (hf1 : ∀ y : E, ‖y‖ = 1 → f y ≤ C) :
    BddAbove (Set.range fun Y : S ↦ ⨅ y : {y : Y.val // ‖(y : E)‖ = 1}, (f (y : E) - 1)) := by
  refine ⟨max 0 (C - 1), ?_⟩
  rintro _ ⟨Y, rfl⟩
  by_cases hne : Nonempty {y : Y.val // ‖(y : E)‖ = 1}
  · obtain ⟨y₀⟩ := hne
    exact (ciInf_le (bddBelow_sphere_sub_one Y.val f hf0) y₀).trans
      ((sub_le_sub_right (hf1 (y₀ : E) y₀.property) 1).trans (le_max_right _ _))
  · have : IsEmpty {y : Y.val // ‖(y : E)‖ = 1} := not_nonempty_iff.mp hne
    dsimp only; rw [Real.iInf_of_isEmpty]; exact le_max_left _ _

private lemma norm_add_smul_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x z : E) (t : ℝ) (hz : ‖z‖ = 1) :
    ‖x + (t : 𝕜) • z‖ ≤ ‖x‖ + |t| := by
  calc ‖x + (t : 𝕜) • z‖ ≤ ‖x‖ + ‖(t : 𝕜) • z‖ := norm_add_le _ _
    _ = ‖x‖ + |t| := by rw [norm_smul, RCLike.norm_ofReal, hz, mul_one]

private lemma norm_sub_smul_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x z : E) (t : ℝ) (hz : ‖z‖ = 1) :
    ‖x - (t : 𝕜) • z‖ ≤ ‖x‖ + |t| := by
  calc ‖x - (t : 𝕜) • z‖ ≤ ‖x‖ + ‖(t : 𝕜) • z‖ := norm_sub_le _ _
    _ = ‖x‖ + |t| := by rw [norm_smul, RCLike.norm_ofReal, hz, mul_one]

private lemma bddBelow_modAt_range {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set (Submodule 𝕜 E)} (hS_ne : S.Nonempty)
    (g : E → E → ℝ) (hg0 : ∀ x y : E, 0 ≤ g x y) {C : ℝ}
    (hg1 : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → g x y ≤ C) :
    BddBelow (Set.range fun u : {u : E // ‖u‖ = 1} ↦
      ⨆ Y : S, ⨅ y : {y : Y.val // ‖(y : E)‖ = 1}, (g u.val (y : E) - 1)) := by
  obtain ⟨Y₀, hY₀⟩ := hS_ne
  refine ⟨-1, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hle_u := le_ciSup (bddAbove_cofSubspaces_iInf S (g u.val) (hg0 u.val)
    (fun y hy ↦ hg1 u.val y u.property hy)) ⟨Y₀, hY₀⟩
  by_cases hne_y : Nonempty {y : Y₀ // ‖(y : E)‖ = 1}
  · exact (le_ciInf fun y ↦ by linarith [hg0 u.val (y : E)]).trans hle_u
  · have : IsEmpty {y : Y₀ // ‖(y : E)‖ = 1} := not_nonempty_iff.mp hne_y
    dsimp only at hle_u; rw [Real.iInf_of_isEmpty] at hle_u; linarith

private lemma le_modInfSup_of_forall {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinfE : ¬ FiniteDimensional 𝕜 E)
    {S : Set (Submodule 𝕜 E)} (hS_sub : S ⊆ cofSubspaces 𝕜 E)
    (g : E → E → ℝ) (hg0 : ∀ x y : E, 0 ≤ g x y) {C : ℝ}
    (hg1 : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → g x y ≤ C) {b : ℝ}
    (hbound : ∀ x : E, ‖x‖ = 1 → ∃ Y ∈ S, ∀ y : Y, ‖(y : E)‖ = 1 → 1 + b ≤ g x (y : E)) :
    b ≤ ⨅ x : {x : E // ‖x‖ = 1},
      ⨆ Y : S, ⨅ y : {y : Y.val // ‖(y : E)‖ = 1}, (g x.val (y : E) - 1) := by
  obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_mem_cofSubspaces 𝕜 hinfE (top_mem_cofSubspaces 𝕜 E)
  have : Nonempty {x : E // ‖x‖ = 1} := ⟨⟨(u₀ : E), hu₀⟩⟩
  refine le_ciInf fun x ↦ ?_
  obtain ⟨Y, hY, hy_bound⟩ := hbound x.val x.property
  obtain ⟨y₀, hy₀⟩ := exists_unit_mem_of_mem_cofSubspaces 𝕜 hinfE (hS_sub hY)
  have : Nonempty {y : Y // ‖(y : E)‖ = 1} := ⟨⟨y₀, hy₀⟩⟩
  have hinf_y : b ≤ ⨅ y : {y : Y // ‖(y : E)‖ = 1}, (g x.val (y : E) - 1) :=
    le_ciInf fun y ↦ by linarith [hy_bound y.val y.property]
  exact hinf_y.trans (le_ciSup (bddAbove_cofSubspaces_iInf S (g x.val) (hg0 x.val)
    (fun y hy ↦ hg1 x.val y x.property hy)) ⟨Y, hY⟩)

private lemma exists_mem_of_lt_modInfSup {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set (Submodule 𝕜 E)} (hS_ne : S.Nonempty)
    (g : E → E → ℝ) (hg0 : ∀ x y : E, 0 ≤ g x y) {C : ℝ}
    (hg1 : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → g x y ≤ C) {b : ℝ}
    (hlt : b < ⨅ x : {x : E // ‖x‖ = 1},
      ⨆ Y : S, ⨅ y : {y : Y.val // ‖(y : E)‖ = 1}, (g x.val (y : E) - 1)) :
    ∀ x : E, ‖x‖ = 1 → ∃ Y ∈ S, ∀ y : Y, ‖(y : E)‖ = 1 → 1 + b ≤ g x (y : E) := by
  intro x hx
  have : Nonempty S := hS_ne.to_subtype
  have hlt_x := hlt.trans_le (ciInf_le (bddBelow_modAt_range hS_ne g hg0 hg1) ⟨x, hx⟩)
  obtain ⟨Y, hY_lt⟩ := exists_lt_of_lt_ciSup hlt_x
  refine ⟨Y.val, Y.property, fun y hy ↦ ?_⟩
  linarith [ciInf_le (bddBelow_sphere_sub_one Y.val (g x) (hg0 x)) ⟨y, hy⟩]

private lemma exists_pos_iff_modInfSup_pos {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinfE : ¬ FiniteDimensional 𝕜 E)
    {S : Set (Submodule 𝕜 E)} (hS_ne : S.Nonempty) (hS_sub : S ⊆ cofSubspaces 𝕜 E)
    (g : E → E → ℝ) (hg0 : ∀ x y : E, 0 ≤ g x y) {C : ℝ}
    (hg1 : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → g x y ≤ C) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ = 1 → ∃ Y ∈ S, ∀ y : Y, ‖(y : E)‖ = 1 → 1 + δ ≤ g x (y : E)) ↔
      0 < ⨅ x : {x : E // ‖x‖ = 1},
        ⨆ Y : S, ⨅ y : {y : Y.val // ‖(y : E)‖ = 1}, (g x.val (y : E) - 1) :=
  ⟨fun ⟨_, hδ, hb⟩ ↦ hδ.trans_le (le_modInfSup_of_forall hinfE hS_sub g hg0 hg1 hb),
    fun hpos ↦ ⟨_, half_pos hpos,
      exists_mem_of_lt_modInfSup hS_ne g hg0 hg1 (half_lt_self hpos)⟩⟩

section ModuliAPI

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem isAUC_def : IsAUC 𝕜 X ↔ ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 →
    ∃ Y ∈ cofSubspaces 𝕜 X, ∀ y : Y, ‖(y : X)‖ = 1 → 1 + δ ≤ ‖x + (t : 𝕜) • (y : X)‖ := Iff.rfl

@[simp] theorem isAUC_iff : IsAUC 𝕜 X ↔ ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 →
    ∃ Y ∈ cofSubspaces 𝕜 X, ∀ y : Y, ‖(y : X)‖ = 1 → 1 + δ ≤ ‖x + (t : 𝕜) • (y : X)‖ := Iff.rfl

theorem isAMUC_def : IsAMUC 𝕜 X ↔ ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 →
    ∃ Y ∈ cofSubspaces 𝕜 X, ∀ y : Y, ‖(y : X)‖ = 1 →
      1 + δ ≤ max ‖x + (t : 𝕜) • (y : X)‖ ‖x - (t : 𝕜) • (y : X)‖ := Iff.rfl

@[simp] theorem isAMUC_iff : IsAMUC 𝕜 X ↔ ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ = 1 →
    ∃ Y ∈ cofSubspaces 𝕜 X, ∀ y : Y, ‖(y : X)‖ = 1 →
      1 + δ ≤ max ‖x + (t : 𝕜) • (y : X)‖ ‖x - (t : 𝕜) • (y : X)‖ := Iff.rfl

theorem isWeakStarAUC_def : IsWeakStarAUC 𝕜 X ↔
    ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
        1 + δ ≤ ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ := Iff.rfl

@[simp] theorem isWeakStarAUC_iff : IsWeakStarAUC 𝕜 X ↔
    ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
        1 + δ ≤ ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ := Iff.rfl

theorem isPWeakStarAUC_def {p : ℝ} : IsPWeakStarAUC 𝕜 p X ↔
    1 ≤ p ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
        1 + c * t ^ p ≤ ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ := Iff.rfl

@[simp] theorem isPWeakStarAUC_iff {p : ℝ} : IsPWeakStarAUC 𝕜 p X ↔
    1 ≤ p ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
        1 + c * t ^ p ≤ ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ := Iff.rfl

theorem isWeakStarAMUC_def : IsWeakStarAMUC 𝕜 X ↔
    ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
        1 + δ ≤ max ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖
          ‖xStar - (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ := Iff.rfl

@[simp] theorem isWeakStarAMUC_iff : IsWeakStarAMUC 𝕜 X ↔
    ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ xStar : StrongDual 𝕜 X, ‖xStar‖ = 1 →
      ∃ Z ∈ weakStarCofSubspaces 𝕜 X, ∀ zStar : Z, ‖(zStar : StrongDual 𝕜 X)‖ = 1 →
        1 + δ ≤ max ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖
          ‖xStar - (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ := Iff.rfl

theorem isUKKStar_def : IsUKKStar 𝕜 X ↔ ∀ ε : ℝ, 0 < ε → ∃ Δ : ℝ, 0 < Δ ∧
    ∀ xStar ∈ closedBall (0 : StrongDual 𝕜 X) 1, 1 - Δ < ‖xStar‖ →
      ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) xStar),
        ∀ uStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1,
        ∀ vStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1,
          ‖uStar - vStar‖ ≤ ε := Iff.rfl

@[simp] theorem isUKKStar_iff : IsUKKStar 𝕜 X ↔ ∀ ε : ℝ, 0 < ε → ∃ Δ : ℝ, 0 < Δ ∧
    ∀ xStar ∈ closedBall (0 : StrongDual 𝕜 X) 1, 1 - Δ < ‖xStar‖ →
      ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) xStar),
        ∀ uStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1,
        ∀ vStar ∈ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1,
          ‖uStar - vStar‖ ≤ ε := Iff.rfl

theorem isSymmetricUKKStar_def : IsSymmetricUKKStar 𝕜 X ↔ ∀ ε : ℝ, 0 < ε → ∃ Δ : ℝ, 0 < Δ ∧
    ∀ xStar ∈ closedBall (0 : StrongDual 𝕜 X) 1, 1 - Δ < ‖xStar‖ →
      ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) xStar),
        ∀ yStar : StrongDual 𝕜 X, ε ≤ ‖yStar‖ →
          xStar + yStar ∉ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1 ∨
          xStar - yStar ∉ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1 :=
  Iff.rfl

@[simp] theorem isSymmetricUKKStar_iff :
    IsSymmetricUKKStar 𝕜 X ↔ ∀ ε : ℝ, 0 < ε → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ xStar ∈ closedBall (0 : StrongDual 𝕜 X) 1, 1 - Δ < ‖xStar‖ →
        ∃ V ∈ 𝓝 (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) xStar),
          ∀ yStar : StrongDual 𝕜 X, ε ≤ ‖yStar‖ →
            xStar + yStar ∉ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1 ∨
            xStar - yStar ∉ (StrongDual.toWeakDual (𝕜 := 𝕜) (E := X) ⁻¹' V) ∩ closedBall 0 1 :=
  Iff.rfl

/-- On an infinite-dimensional normed space `X`, `IsAUC 𝕜 X` is equivalent to `0 < aucModulus 𝕜 X t`
for every `t > 0`. -/
theorem isAUC_iff_modulus_pos (hinf : ¬ FiniteDimensional 𝕜 X) :
    IsAUC 𝕜 X ↔ ∀ t : ℝ, 0 < t → 0 < aucModulus 𝕜 X t :=
  forall_congr' fun t ↦ imp_congr_right fun _ ↦
    exists_pos_iff_modInfSup_pos hinf ⟨⊤, top_mem_cofSubspaces 𝕜 X⟩ Subset.rfl
      (fun x y ↦ ‖x + (t : 𝕜) • y‖) (fun _ _ ↦ norm_nonneg _)
      (C := 1 + |t|) (fun x y hx hy ↦ hx ▸ norm_add_smul_le x y t hy)

/-- On an infinite-dimensional normed space `X`, `IsAMUC 𝕜 X` is equivalent to
`0 < amucModulus 𝕜 X t` for every `t > 0`. -/
theorem isAMUC_iff_modulus_pos (hinf : ¬ FiniteDimensional 𝕜 X) :
    IsAMUC 𝕜 X ↔ ∀ t : ℝ, 0 < t → 0 < amucModulus 𝕜 X t :=
  forall_congr' fun t ↦ imp_congr_right fun _ ↦
    exists_pos_iff_modInfSup_pos hinf ⟨⊤, top_mem_cofSubspaces 𝕜 X⟩ Subset.rfl
      (fun x y ↦ max ‖x + (t : 𝕜) • y‖ ‖x - (t : 𝕜) • y‖)
      (fun _ _ ↦ le_max_of_le_left (norm_nonneg _)) (C := 1 + |t|)
      (fun x y hx hy ↦ hx ▸ max_le (norm_add_smul_le x y t hy) (norm_sub_smul_le x y t hy))

/-- On an infinite-dimensional normed space `X`, `IsWeakStarAUC 𝕜 X` is equivalent to
`0 < weakStarAucModulus 𝕜 X t` for every `t > 0`. -/
theorem isWeakStarAUC_iff_modulus_pos (hinf : ¬ FiniteDimensional 𝕜 X) :
    IsWeakStarAUC 𝕜 X ↔ ∀ t : ℝ, 0 < t → 0 < weakStarAucModulus 𝕜 X t :=
  forall_congr' fun t ↦ imp_congr_right fun _ ↦
    exists_pos_iff_modInfSup_pos (not_finiteDimensional_strongDual_of_not_finiteDimensional hinf)
      ⟨⊤, top_mem_weakStarCofSubspaces 𝕜 X⟩ (weakStarCofSubspaces_subset_cofSubspaces 𝕜 X)
      (fun x y ↦ ‖x + (t : 𝕜) • y‖) (fun _ _ ↦ norm_nonneg _)
      (C := 1 + |t|) (fun x y hx hy ↦ hx ▸ norm_add_smul_le x y t hy)

/-- On an infinite-dimensional normed space `X`, `IsPWeakStarAUC 𝕜 p X` is equivalent to `1 ≤ p`
together with a power-type lower bound `c * t ^ p ≤ weakStarAucModulus 𝕜 X t` on `(0, 1]`. -/
theorem isPWeakStarAUC_iff_modulus_ge (hinf : ¬ FiniteDimensional 𝕜 X) {p : ℝ} :
    IsPWeakStarAUC 𝕜 p X ↔
      1 ≤ p ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → c * t ^ p ≤ weakStarAucModulus 𝕜 X t := by
  have hinf_dual := not_finiteDimensional_strongDual_of_not_finiteDimensional hinf
  constructor
  · rintro ⟨hp, c, hc, hbound⟩
    exact ⟨hp, c, hc, fun t ht ht1 ↦ le_modInfSup_of_forall hinf_dual
      (weakStarCofSubspaces_subset_cofSubspaces 𝕜 X) (fun x y ↦ ‖x + (t : 𝕜) • y‖)
      (fun _ _ ↦ norm_nonneg _) (C := 1 + |t|)
      (fun x y hx hy ↦ hx ▸ norm_add_smul_le x y t hy) (hbound t ht ht1)⟩
  · rintro ⟨hp, c, hc, hmod⟩
    refine ⟨hp, c / 2, half_pos hc, fun t ht ht1 ↦ ?_⟩
    have hlt := (mul_lt_mul_of_pos_right (half_lt_self hc)
      (Real.rpow_pos_of_pos ht p)).trans_le (hmod t ht ht1)
    exact exists_mem_of_lt_modInfSup ⟨⊤, top_mem_weakStarCofSubspaces 𝕜 X⟩
      (fun x y ↦ ‖x + (t : 𝕜) • y‖) (fun _ _ ↦ norm_nonneg _)
      (C := 1 + |t|) (fun x y hx hy ↦ hx ▸ norm_add_smul_le x y t hy) hlt

/-- On an infinite-dimensional normed space `X`, `IsWeakStarAMUC 𝕜 X` is equivalent to
`0 < weakStarAmucModulus 𝕜 X t` for every `t > 0`. -/
theorem isWeakStarAMUC_iff_modulus_pos (hinf : ¬ FiniteDimensional 𝕜 X) :
    IsWeakStarAMUC 𝕜 X ↔ ∀ t : ℝ, 0 < t → 0 < weakStarAmucModulus 𝕜 X t :=
  forall_congr' fun t ↦ imp_congr_right fun _ ↦
    exists_pos_iff_modInfSup_pos (not_finiteDimensional_strongDual_of_not_finiteDimensional hinf)
      ⟨⊤, top_mem_weakStarCofSubspaces 𝕜 X⟩ (weakStarCofSubspaces_subset_cofSubspaces 𝕜 X)
      (fun x y ↦ max ‖x + (t : 𝕜) • y‖ ‖x - (t : 𝕜) • y‖)
      (fun _ _ ↦ le_max_of_le_left (norm_nonneg _)) (C := 1 + |t|)
      (fun x y hx hy ↦ hx ▸ max_le (norm_add_smul_le x y t hy) (norm_sub_smul_le x y t hy))

/-- Power-type `p`-`AUC^*` implies `AUC^*` for every normed space `X`. -/
theorem IsPWeakStarAUC.isWeakStarAUC {p : ℝ} (h : IsPWeakStarAUC 𝕜 p X) : IsWeakStarAUC 𝕜 X := by
  obtain ⟨_, c, hc, hbound⟩ := h
  intro t ht
  by_cases ht1 : t ≤ 1
  · exact ⟨c * t ^ p, mul_pos hc (Real.rpow_pos_of_pos ht p), hbound t ht ht1⟩
  · have ht_gt1 : 1 < t := lt_of_not_ge ht1
    refine ⟨c, hc, fun xStar hxStar ↦ ?_⟩
    obtain ⟨Z, hZ, hz⟩ := hbound 1 zero_lt_one le_rfl xStar hxStar
    refine ⟨Z, hZ, fun zStar hzStar ↦ ?_⟩
    have hz1 := hz zStar hzStar
    rw [Real.one_rpow, mul_one, RCLike.ofReal_one, one_smul] at hz1
    let z : StrongDual 𝕜 X := (zStar : StrongDual 𝕜 X)
    have hdecomp : (t : 𝕜) • (xStar + z) =
        ((t - 1 : ℝ) : 𝕜) • xStar + (xStar + (t : 𝕜) • z) := by
      rw [smul_add, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]; abel
    have hlhs : t * (1 + c) ≤ ‖(t : 𝕜) • (xStar + z)‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hz1 ht.le
    have hrhs : ‖(t : 𝕜) • (xStar + z)‖ ≤ (t - 1) + ‖xStar + (t : 𝕜) • z‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (sub_pos.mpr ht_gt1), hxStar, mul_one]
    nlinarith

/-- Every `AUC` normed space is `AMUC`. -/
theorem isAUC_to_isAMUC (h : IsAUC 𝕜 X) : IsAMUC 𝕜 X := fun t ht ↦
  let ⟨δ, hδ, hx⟩ := h t ht
  ⟨δ, hδ, fun x hx1 ↦ let ⟨Y, hY, hy⟩ := hx x hx1
    ⟨Y, hY, fun y hy1 ↦ (hy y hy1).trans (le_max_left _ _)⟩⟩

/-- Every `AUC^*` dual space is `AMUC^*`. -/
theorem isWeakStarAUC_to_isWeakStarAMUC (h : IsWeakStarAUC 𝕜 X) : IsWeakStarAMUC 𝕜 X :=
  fun t ht ↦ let ⟨δ, hδ, hx⟩ := h t ht
    ⟨δ, hδ, fun xStar hx1 ↦ let ⟨Z, hZ, hz⟩ := hx xStar hx1
      ⟨Z, hZ, fun zStar hz1 ↦ (hz zStar hz1).trans (le_max_left _ _)⟩⟩

/-- If `StrongDual 𝕜 X` is `AUC^*`, then it is `AUC` in the dual norm topology. -/
theorem isWeakStarAUC_to_isAUC_dual (h : IsWeakStarAUC 𝕜 X) : IsAUC 𝕜 (StrongDual 𝕜 X) :=
  fun t ht ↦ let ⟨δ, hδ, hx⟩ := h t ht
    ⟨δ, hδ, fun xStar hx1 ↦ let ⟨Z, hZ, hz⟩ := hx xStar hx1
      ⟨Z, weakStarCofSubspaces_subset_cofSubspaces 𝕜 X hZ, hz⟩⟩

/-- If `StrongDual 𝕜 X` is `AMUC^*`, then it is `AMUC` in the dual norm topology. -/
theorem isWeakStarAMUC_to_isAMUC_dual (h : IsWeakStarAMUC 𝕜 X) : IsAMUC 𝕜 (StrongDual 𝕜 X) :=
  fun t ht ↦ let ⟨δ, hδ, hx⟩ := h t ht
    ⟨δ, hδ, fun xStar hx1 ↦ let ⟨Z, hZ, hz⟩ := hx xStar hx1
      ⟨Z, weakStarCofSubspaces_subset_cofSubspaces 𝕜 X hZ, hz⟩⟩

/-- Every dual space satisfying `IsUKKStar` also satisfies `IsSymmetricUKKStar`. -/
theorem IsUKKStar.isSymmetricUKKStar (h : IsUKKStar 𝕜 X) : IsSymmetricUKKStar 𝕜 X := by
  intro ε hε
  obtain ⟨Δ, hΔ, hx⟩ := h ε hε
  refine ⟨Δ, hΔ, fun xStar hx_ball hx_gt ↦ ?_⟩
  obtain ⟨V, hV, huv⟩ := hx xStar hx_ball hx_gt
  refine ⟨V, hV, fun yStar hyStar ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hdiam := huv (xStar + yStar) hnot.1 (xStar - yStar) hnot.2
  have hdiff : (xStar + yStar) - (xStar - yStar) = (2 : 𝕜) • yStar := by rw [two_smul]; abel
  rw [hdiff, norm_smul, RCLike.norm_ofNat] at hdiam; linarith

/-- Every finite-dimensional normed space is `AUC`. -/
theorem isAUC_of_finiteDimensional [FiniteDimensional 𝕜 X] : IsAUC 𝕜 X := fun _ _ ↦
  ⟨1, zero_lt_one, fun _ _ ↦ ⟨⊥, bot_mem_cofSubspaces 𝕜 X, fun y hy ↦ by
    rw [(Submodule.mem_bot 𝕜).mp y.property, norm_zero] at hy; exact absurd hy zero_ne_one⟩⟩

/-- Every finite-dimensional normed space is `AMUC`. -/
theorem isAMUC_of_finiteDimensional [FiniteDimensional 𝕜 X] : IsAMUC 𝕜 X :=
  isAUC_to_isAMUC isAUC_of_finiteDimensional

/-- Every finite-dimensional normed space is `1`-`AUC^*`. -/
theorem isPWeakStarAUC_one_of_finiteDimensional [FiniteDimensional 𝕜 X] :
    IsPWeakStarAUC 𝕜 1 X :=
  ⟨le_rfl, 1, zero_lt_one, fun _ _ _ _ _ ↦ ⟨⊥, bot_mem_weakStarCofSubspaces 𝕜 X, fun zStar hz ↦ by
    rw [(Submodule.mem_bot 𝕜).mp zStar.property, norm_zero] at hz; exact absurd hz zero_ne_one⟩⟩

/-- Every finite-dimensional normed space has `AUC^*` dual. -/
theorem isWeakStarAUC_of_finiteDimensional [FiniteDimensional 𝕜 X] : IsWeakStarAUC 𝕜 X :=
  isPWeakStarAUC_one_of_finiteDimensional.isWeakStarAUC

/-- Every finite-dimensional normed space has `AMUC^*` dual. -/
theorem isWeakStarAMUC_of_finiteDimensional [FiniteDimensional 𝕜 X] : IsWeakStarAMUC 𝕜 X :=
  isWeakStarAUC_to_isWeakStarAMUC isWeakStarAUC_of_finiteDimensional

/-- Linear upper bound `δ̄^*_X(t) ≤ t` for `t ≥ 0` on any infinite-dimensional normed space `X`. -/
theorem weakStarAucModulus_le_self (hinf : ¬ FiniteDimensional 𝕜 X) {t : ℝ} (ht : 0 ≤ t) :
    weakStarAucModulus 𝕜 X t ≤ t := by
  have hinf_dual := not_finiteDimensional_strongDual_of_not_finiteDimensional hinf
  obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_mem_cofSubspaces 𝕜 hinf_dual
    (top_mem_cofSubspaces 𝕜 (StrongDual 𝕜 X))
  let x₀ : {u : StrongDual 𝕜 X // ‖u‖ = 1} := ⟨(u₀ : StrongDual 𝕜 X), hu₀⟩
  have hbdd_lo : BddBelow (Set.range fun u : {u : StrongDual 𝕜 X // ‖u‖ = 1} ↦
      weakStarAucModulusAt 𝕜 X t u) :=
    bddBelow_modAt_range ⟨⊤, top_mem_weakStarCofSubspaces 𝕜 X⟩
      (fun x y ↦ ‖x + (t : 𝕜) • y‖) (fun _ _ ↦ norm_nonneg _)
      (C := 1 + |t|) (fun x y hx hy ↦ hx ▸ norm_add_smul_le x y t hy)
  refine (ciInf_le hbdd_lo x₀).trans ?_
  have : Nonempty (weakStarCofSubspaces 𝕜 X) := ⟨⟨⊤, top_mem_weakStarCofSubspaces 𝕜 X⟩⟩
  refine ciSup_le fun Z ↦ ?_
  obtain ⟨z₀, hz₀⟩ := exists_unit_mem_of_mem_cofSubspaces 𝕜 hinf_dual
    (weakStarCofSubspaces_subset_cofSubspaces 𝕜 X Z.property)
  have hle_z := ciInf_le (bddBelow_sphere_sub_one Z.val
    (fun z ↦ ‖(x₀ : StrongDual 𝕜 X) + (t : 𝕜) • z‖) (fun _ ↦ norm_nonneg _)) ⟨z₀, hz₀⟩
  have htri := norm_add_smul_le (𝕜 := 𝕜) (x₀ : StrongDual 𝕜 X) (z₀ : StrongDual 𝕜 X) t hz₀
  rw [x₀.property, abs_of_nonneg ht] at htri; linarith

end ModuliAPI

section ModuliBounds

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Pointwise comparison `δ̄^*_X(t, x^*) ≤ δ̂^*_X(t, x^*)`. -/
theorem weakStarAucModulusAt_le_weakStarAmucModulusAt (t : ℝ) (xStar : StrongDual 𝕜 X) :
    weakStarAucModulusAt 𝕜 X t xStar ≤ weakStarAmucModulusAt 𝕜 X t xStar := by
  have : Nonempty (weakStarCofSubspaces 𝕜 X) := ⟨⟨⊤, top_mem_weakStarCofSubspaces 𝕜 X⟩⟩
  refine ciSup_le fun Z ↦ ?_
  have hinner :
      (⨅ zStar : {z : Z.val // ‖(z : StrongDual 𝕜 X)‖ = 1},
        (‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ - 1)) ≤
      (⨅ zStar : {z : Z.val // ‖(z : StrongDual 𝕜 X)‖ = 1},
        (max ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖
          ‖xStar - (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ - 1)) := by
    by_cases hne : Nonempty {z : Z.val // ‖(z : StrongDual 𝕜 X)‖ = 1}
    · exact le_ciInf fun zStar ↦ (ciInf_le (bddBelow_sphere_sub_one Z.val
        (fun z ↦ ‖xStar + (t : 𝕜) • z‖) fun _ ↦ norm_nonneg _) zStar).trans
        (sub_le_sub_right (le_max_left _ _) 1)
    · have : IsEmpty {z : Z.val // ‖(z : StrongDual 𝕜 X)‖ = 1} := not_nonempty_iff.mp hne
      simp
  exact hinner.trans (le_ciSup (bddAbove_cofSubspaces_iInf (weakStarCofSubspaces 𝕜 X)
    (fun z ↦ max ‖xStar + (t : 𝕜) • z‖ ‖xStar - (t : 𝕜) • z‖)
    (fun _ ↦ le_max_of_le_left (norm_nonneg _))
    (fun z hz ↦ max_le (norm_add_smul_le xStar z t hz) (norm_sub_smul_le xStar z t hz))) Z)

/-- Nonnegativity of `weakStarAmucModulusAt` on the unit sphere of `StrongDual 𝕜 X`. -/
theorem nonneg_weakStarAmucModulusAt (t : ℝ) {xStar : StrongDual 𝕜 X} (hx : ‖xStar‖ = 1) :
    0 ≤ weakStarAmucModulusAt 𝕜 X t xStar := by
  suffices h : ∀ η : ℝ, 0 < η → η < 1 → 0 ≤ weakStarAmucModulusAt 𝕜 X t xStar + η from
    le_of_forall_pos_le_add fun η hη ↦ if hη1 : η < 1 then h η hη hη1 else
      by linarith [h (1 / 2) (by norm_num) (by norm_num)]
  intro η hη hη1
  have hex : ∃ x : X, ‖x‖ ≤ 1 ∧ 1 - η < ‖xStar x‖ := by
    by_contra hall; push Not at hall
    have hle : ‖xStar‖ ≤ 1 - η := ContinuousLinearMap.opNorm_le_bound xStar (by linarith) fun x ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hunit : ‖(‖x‖⁻¹ : 𝕜) • x‖ ≤ 1 := by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
        have h1 := hall ((‖x‖⁻¹ : 𝕜) • x) hunit
        rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hxpos] at h1
        rw [mul_comm]; exact (inv_mul_le_iff₀ hxpos).mp h1
    linarith
  obtain ⟨x, hx_le, hx_gt⟩ := hex
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero, norm_zero] at hx_gt; linarith
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let u : X := (‖x‖⁻¹ : 𝕜) • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_norm_pos,
      inv_mul_cancel₀ hx_norm_pos.ne']
  have hu_eval : 1 - η ≤ ‖xStar u‖ := by
    refine le_of_mul_le_mul_left ?_ hx_norm_pos
    have heq : ‖x‖ * ‖xStar u‖ = ‖xStar x‖ := by
      dsimp only [u]; rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hx_norm_pos, ← mul_assoc, mul_inv_cancel₀ hx_norm_pos.ne', one_mul]
    rw [heq]; nlinarith
  let Z₀ : weakStarCofSubspaces 𝕜 X :=
    ⟨weakStarKerInterSubspace 𝕜 X ![u], weakStarKerInterSubspace_mem_weakStarCofSubspaces 𝕜 X ![u]⟩
  have hsup := le_ciSup (bddAbove_cofSubspaces_iInf (weakStarCofSubspaces 𝕜 X)
    (fun z ↦ max ‖xStar + (t : 𝕜) • z‖ ‖xStar - (t : 𝕜) • z‖)
    (fun _ ↦ le_max_of_le_left (norm_nonneg _))
    (fun z hz ↦ max_le (norm_add_smul_le xStar z t hz) (norm_sub_smul_le xStar z t hz))) Z₀
  change _ ≤ weakStarAmucModulusAt 𝕜 X t xStar at hsup
  by_cases hne : Nonempty {z : Z₀.val // ‖(z : StrongDual 𝕜 X)‖ = 1}
  · have h1 : -η ≤ ⨅ zStar : {z : Z₀.val // ‖(z : StrongDual 𝕜 X)‖ = 1},
        (max ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖
          ‖xStar - (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ - 1) := le_ciInf fun zStar ↦ by
      have hz0 : (zStar : StrongDual 𝕜 X) u = 0 :=
        (mem_weakStarKerInterSubspace_iff 𝕜 X ![u] _).mp zStar.val.property 0
      have hnorm1 : 1 - η ≤ ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ := by
        calc 1 - η ≤ ‖xStar u‖ := hu_eval
          _ = ‖(xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)) u‖ := by simp [hz0]
          _ ≤ ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ * ‖u‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖ := by rw [hu_norm, mul_one]
      linarith [le_max_left ‖xStar + (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖
        ‖xStar - (t : 𝕜) • (zStar : StrongDual 𝕜 X)‖]
    linarith
  · have : IsEmpty {z : Z₀.val // ‖(z : StrongDual 𝕜 X)‖ = 1} := not_nonempty_iff.mp hne
    rw [Real.iInf_of_isEmpty] at hsup; linarith

/-- Nonnegativity of `weakStarAmucModulus` for any `t : ℝ`. -/
theorem nonneg_weakStarAmucModulus (t : ℝ) : 0 ≤ weakStarAmucModulus 𝕜 X t := by
  by_cases hne : Nonempty {xStar : StrongDual 𝕜 X // ‖xStar‖ = 1}
  · exact le_ciInf fun xStar ↦ nonneg_weakStarAmucModulusAt 𝕜 X t xStar.property
  · have : IsEmpty {xStar : StrongDual 𝕜 X // ‖xStar‖ = 1} := not_nonempty_iff.mp hne
    rw [weakStarAmucModulus, Real.iInf_of_isEmpty]

/-- Global comparison `δ̄^*_X(t) ≤ δ̂^*_X(t)` for every `t : ℝ`. -/
theorem weakStarAucModulus_le_weakStarAmucModulus (t : ℝ) :
    weakStarAucModulus 𝕜 X t ≤ weakStarAmucModulus 𝕜 X t := by
  by_cases hne : Nonempty {xStar : StrongDual 𝕜 X // ‖xStar‖ = 1}
  · refine le_ciInf fun xStar ↦ (ciInf_le (bddBelow_modAt_range
      ⟨⊤, top_mem_weakStarCofSubspaces 𝕜 X⟩ (fun x y ↦ ‖x + (t : 𝕜) • y‖)
      (fun _ _ ↦ norm_nonneg _) (C := 1 + |t|)
      (fun x y hx hy ↦ hx ▸ norm_add_smul_le x y t hy)) xStar).trans
      (weakStarAucModulusAt_le_weakStarAmucModulusAt 𝕜 X t xStar)
  · have : IsEmpty {xStar : StrongDual 𝕜 X // ‖xStar‖ = 1} := not_nonempty_iff.mp hne
    simp [weakStarAucModulus, weakStarAmucModulus]

/-- Because weak$^*$-closed finite-codimensional subspaces of `StrongDual 𝕜 X` are norm-closed,
`δ̂^*_X(t) ≤ δ̂_{X^*}(t)`. -/
theorem weakStarAmucModulus_le_amucModulus_dual (t : ℝ) :
    weakStarAmucModulus 𝕜 X t ≤ amucModulus 𝕜 (StrongDual 𝕜 X) t := by
  by_cases hne : Nonempty {xStar : StrongDual 𝕜 X // ‖xStar‖ = 1}
  · refine le_ciInf fun xStar ↦ (ciInf_le ⟨0, by
      rintro _ ⟨u, rfl⟩; exact nonneg_weakStarAmucModulusAt 𝕜 X t u.property⟩ xStar).trans ?_
    have : Nonempty (weakStarCofSubspaces 𝕜 X) := ⟨⟨⊤, top_mem_weakStarCofSubspaces 𝕜 X⟩⟩
    exact ciSup_le fun Z ↦ le_ciSup (bddAbove_cofSubspaces_iInf
      (cofSubspaces 𝕜 (StrongDual 𝕜 X))
      (fun z ↦ max ‖(xStar : StrongDual 𝕜 X) + (t : 𝕜) • z‖
        ‖(xStar : StrongDual 𝕜 X) - (t : 𝕜) • z‖)
      (fun _ ↦ le_max_of_le_left (norm_nonneg _))
      (fun z hz ↦ max_le (norm_add_smul_le (xStar : StrongDual 𝕜 X) z t hz)
        (norm_sub_smul_le (xStar : StrongDual 𝕜 X) z t hz)))
      ⟨Z.val, weakStarCofSubspaces_subset_cofSubspaces 𝕜 X Z.property⟩
  · have : IsEmpty {xStar : StrongDual 𝕜 X // ‖xStar‖ = 1} := not_nonempty_iff.mp hne
    simp [weakStarAmucModulus, amucModulus]

end ModuliBounds

section Witnesses

private def lpTwoBasis (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n 1

private lemma exists_weakStarCofSubspace_lp_two {t : ℝ} (ht : 0 < t)
    (xStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (hxStar : ‖xStar‖ = 1) :
    ∃ Z ∈ weakStarCofSubspaces ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
      ∀ zStar : Z, ‖(zStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))‖ = 1 →
        1 + (Real.sqrt (1 + t ^ 2) - 1) / 2 ≤
          ‖xStar + t • (zStar : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))‖ := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  have h1 : (1 : ℝ) < Real.sqrt (1 + t ^ 2) :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by nlinarith))
  let v : E := (InnerProductSpace.toDual ℝ E).symm xStar
  have hv_norm : ‖v‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hxStar]
  have hxStar_eq : xStar = InnerProductSpace.toDual ℝ E v :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply xStar).symm
  set η : ℝ := min (1 / 2) ((Real.sqrt (1 + t ^ 2) - 1) / (8 * (1 + t)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hsumm : Summable fun i : ℕ ↦ ‖v i‖ ^ (2 : ℝ≥0∞).toReal :=
    (memℓp_gen_iff (by norm_num)).mp v.memℓp
  have htends : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ‖v i‖ ^ (2 : ℕ)) atTop
      (𝓝 (∑' i : ℕ, ‖v i‖ ^ (2 : ℕ))) := by simpa using hsumm.hasSum.tendsto_sum_nat
  have htsum_eq : ∑' i : ℕ, ‖v i‖ ^ (2 : ℕ) = 1 := by
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) v
    simp only [hv_norm, Real.one_rpow, ENNReal.toReal_ofNat] at h2
    exact_mod_cast h2.symm
  rw [htsum_eq, Metric.tendsto_atTop] at htends
  obtain ⟨N, hN⟩ := htends (η ^ 2) (sq_pos_of_pos hη_pos)
  refine ⟨weakStarKerInterSubspace ℝ E (fun i : Fin N ↦ lpTwoBasis i.val),
    weakStarKerInterSubspace_mem_weakStarCofSubspaces ℝ E _, fun zStar hz_norm ↦ ?_⟩
  let w : E := (InnerProductSpace.toDual ℝ E).symm zStar
  have hw_norm : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hz_norm]
  have hzStar_eq : (zStar : StrongDual ℝ E) = InnerProductSpace.toDual ℝ E w :=
    ((InnerProductSpace.toDual ℝ E).apply_symm_apply zStar).symm
  have hw_zero : ∀ i < N, w i = 0 := fun i hi ↦ by
    have hi0 := (mem_weakStarKerInterSubspace_iff ℝ E _ _).mp zStar.property ⟨i, hi⟩
    rw [hzStar_eq, InnerProductSpace.toDual_apply_apply, lpTwoBasis, lp.inner_single_right] at hi0
    simpa using hi0
  let v_head : E := ∑ i ∈ Finset.range N, lp.single 2 i (v i)
  let v_tail : E := v - v_head
  have hv_tail_norm_sq : ‖v_tail‖ ^ 2 < η ^ 2 := by
    have hsub := lp.norm_sub_norm_compl_sub_single (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      v (Finset.range N)
    simp only [ENNReal.toReal_ofNat, hv_norm] at hsub; norm_num at hsub
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    simp only [Real.norm_eq_abs, sq_abs] at hdist
    change ‖v - ∑ i ∈ Finset.range N, lp.single 2 i (v i)‖ ^ 2 < η ^ 2
    linarith
  have hv_tail_norm : ‖v_tail‖ ≤ η := by nlinarith [norm_nonneg v_tail]
  have hv_head_ge : 1 - η ≤ ‖v_head‖ := by
    have htri : ‖v‖ ≤ ‖v_head‖ + ‖v_tail‖ := by simpa [v_tail] using norm_le_insert' v v_head
    linarith
  have horth : inner ℝ v_head w = 0 := by
    dsimp only [v_head]; rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [lp.inner_single_left, hw_zero i (Finset.mem_range.mp hi)]
    simp
  have hpyth : ‖v_head + t • w‖ ^ 2 = ‖v_head‖ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul,
      hw_norm, Real.norm_of_nonneg ht.le, mul_one]
  have hhead_add_ge : Real.sqrt ((1 - η) ^ 2 + t ^ 2) ≤ ‖v_head + t • w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hpyth]
    have : η ≤ 1 / 2 := min_le_left _ _; exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_diff : Real.sqrt (1 + t ^ 2) - 2 * η ≤ Real.sqrt ((1 - η) ^ 2 + t ^ 2) := by
    have hsq1 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt ((1 - η) ^ 2 + t ^ 2) ^ 2 = (1 - η) ^ 2 + t ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [h1.le, Real.sqrt_nonneg ((1 - η) ^ 2 + t ^ 2)]
  have hnorm_vw : Real.sqrt (1 + t ^ 2) - 3 * η ≤ ‖v + t • w‖ := by
    have hsplit : v_head + t • w = (v + t • w) - v_tail := by dsimp only [v_tail]; abel
    linarith [hsplit ▸ norm_sub_le (v + t • w) v_tail]
  have hdual_norm : ‖xStar + t • (zStar : StrongDual ℝ E)‖ = ‖v + t • w‖ := by
    rw [hxStar_eq, hzStar_eq, ← map_smul, ← map_add, LinearIsometryEquiv.norm_map]
  have h3η : 3 * η ≤ (Real.sqrt (1 + t ^ 2) - 1) / 2 := by
    have hη2 : η ≤ (Real.sqrt (1 + t ^ 2) - 1) / (8 * (1 + t)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith : 0 < 8 * (1 + t))] at hη2; nlinarith [hη_pos.le]
  linarith

/-- The infinite-dimensional Hilbert space `ℓ₂(ℕ, ℝ)` satisfies power-type `2`-`AUC^*`,
establishing non-vacuity of `IsPWeakStarAUC` on infinite-dimensional spaces. -/
theorem isPWeakStarAUC_lp_two : IsPWeakStarAUC ℝ 2 (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  refine ⟨by norm_num, (Real.sqrt 2 - 1) / 2, by linarith, fun t ht ht1 xStar hxStar ↦ ?_⟩
  obtain ⟨Z, hZ, hz⟩ := exists_weakStarCofSubspace_lp_two ht xStar hxStar
  refine ⟨Z, hZ, fun zStar hzStar ↦ ?_⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hquad : (Real.sqrt 2 - 1) / 2 * t ^ (2 : ℝ) ≤ (Real.sqrt (1 + t ^ 2) - 1) / 2 := by
    rw [Real.rpow_ofNat]
    have hle_sqrt : Real.sqrt (1 + t ^ 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith)
    have hge1 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqt : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hprod2 : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by nlinarith
    have hprodt : (Real.sqrt (1 + t ^ 2) - 1) * (Real.sqrt (1 + t ^ 2) + 1) = t ^ 2 := by nlinarith
    have hmul_le : (Real.sqrt 2 - 1) * t ^ 2 ≤ Real.sqrt (1 + t ^ 2) - 1 := by
      have hle_mul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith : Real.sqrt (1 + t ^ 2) + 1 ≤ Real.sqrt 2 + 1)
          (by linarith : 0 ≤ Real.sqrt (1 + t ^ 2) - 1))
        (by linarith : 0 ≤ Real.sqrt 2 - 1)
      nlinarith
    linarith
  linarith [hz zStar hzStar]

/-- The infinite-dimensional Hilbert space `ℓ₂(ℕ, ℝ)` has `AUC^*` (and hence `AMUC^*`) dual,
establishing non-vacuity of `IsWeakStarAUC` and `IsWeakStarAMUC` on infinite-dimensional
spaces. -/
theorem isWeakStarAUC_lp_two : IsWeakStarAUC ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  isPWeakStarAUC_lp_two.isWeakStarAUC

/-- Sharpness witness: `ℓ₁(ℕ, ℝ)` fails `AMUC^*` (and hence `AUC^*`) because its dual
`ℓ₁(ℕ, ℝ)^* ≅ ℓ∞(ℕ, ℝ)` contains weak$^*$-null unit perturbations `e_n^*` satisfying
`‖e_0^* ± e_n^*‖ = 1` for all `n ≥ 1`. -/
theorem not_isWeakStarAMUC_lp_one : ¬ IsWeakStarAMUC ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hamuc
  let E := lp (fun _ : ℕ ↦ ℝ) 1
  let eStar : ℕ → StrongDual ℝ E := fun n ↦ LinearMap.mkContinuous
    { toFun := fun x : E ↦ x n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x n)
  have heStar_apply (n : ℕ) (x : E) : eStar n x = x n := rfl
  have heStar_norm (n : ℕ) : ‖eStar n‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, heStar_apply]; exact lp.norm_apply_le_norm (by norm_num) x n
    · have h1 := ContinuousLinearMap.le_opNorm (eStar n) (lp.single 1 n (1 : ℝ))
      rw [heStar_apply, lp.single_apply_self, lp.norm_single (by norm_num)] at h1; simpa using h1
  obtain ⟨δ, hδ_pos, hx⟩ := hamuc 1 zero_lt_one
  obtain ⟨Z, hZ, hz⟩ := hx (eStar 0) (heStar_norm 0)
  let d : ℕ := Module.finrank ℝ (StrongDual ℝ E ⧸ Z)
  let q : Fin (d + 1) → (StrongDual ℝ E ⧸ Z) := fun k ↦ Submodule.Quotient.mk (eStar (k.val + 1))
  have hnot_li : ¬ LinearIndependent ℝ q := fun hli ↦ by
    have := hZ.2; have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, d] at hcard; omega
  obtain ⟨g, hsum_q, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  let z₀ : StrongDual ℝ E := ∑ k : Fin (d + 1), g k • eStar (k.val + 1)
  have hz₀_mem : z₀ ∈ Z := by
    dsimp only [z₀]; rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simp_rw [map_smul, Submodule.mkQ_apply]; exact hsum_q
  have hz₀_single (k : Fin (d + 1)) : z₀ (lp.single 1 (k.val + 1) 1) = g k := by
    dsimp only [z₀]; rw [sum_apply, Finset.sum_eq_single k]
    · rw [smul_apply, heStar_apply, lp.single_apply_self, smul_eq_mul, mul_one]
    · intro j _ hne; rw [smul_apply, heStar_apply, lp.single_apply_ne, smul_eq_mul, mul_zero]
      exact fun heq ↦ hne (Fin.ext (by omega))
    · exact fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem
  have hz₀_ne : z₀ ≠ 0 := fun hzero ↦ hk₀ <| by
    have hval := congrArg (fun f : StrongDual ℝ E ↦ f (lp.single 1 (k₀.val + 1) 1)) hzero
    rwa [hz₀_single k₀, zero_apply] at hval
  have hz₀_norm_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  let zStar : StrongDual ℝ E := ‖z₀‖⁻¹ • z₀
  have hzStar_mem : zStar ∈ Z := Z.smul_mem _ hz₀_mem
  have hzStar_norm : ‖zStar‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz₀_norm_pos.le),
      inv_mul_cancel₀ hz₀_norm_pos.ne']
  have hcoeff_le (k : Fin (d + 1)) : |‖z₀‖⁻¹ * g k| ≤ 1 := by
    have hle_op := ContinuousLinearMap.le_opNorm z₀ (lp.single 1 (k.val + 1) 1)
    rw [lp.norm_single (by norm_num), norm_one, mul_one, hz₀_single k, Real.norm_eq_abs] at hle_op
    rw [abs_mul, abs_of_pos (inv_pos.mpr hz₀_norm_pos)]
    exact (mul_le_mul_of_nonneg_left hle_op (inv_nonneg.mpr hz₀_norm_pos.le)).trans_eq
      (inv_mul_cancel₀ hz₀_norm_pos.ne')
  have hbranch_le (s : ℝ) (hs : |s| = 1) : ‖eStar 0 + s • zStar‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, add_apply, smul_apply, smul_apply, heStar_apply, Real.norm_eq_abs,
      smul_eq_mul, smul_eq_mul]
    have hsum_z₀ : z₀ x = ∑ k : Fin (d + 1), g k * x (k.val + 1) := by
      dsimp only [z₀]; rw [sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_apply, heStar_apply, smul_eq_mul]
    rw [hsum_z₀]
    have hterm_le : |x 0 + s * (‖z₀‖⁻¹ * ∑ k : Fin (d + 1), g k * x (k.val + 1))| ≤
        |x 0| + ∑ k : Fin (d + 1), |x (k.val + 1)| := by
      calc |x 0 + s * (‖z₀‖⁻¹ * ∑ k : Fin (d + 1), g k * x (k.val + 1))|
          ≤ |x 0| + |s * (‖z₀‖⁻¹ * ∑ k : Fin (d + 1), g k * x (k.val + 1))| := abs_add_le _ _
        _ = |x 0| + |∑ k : Fin (d + 1), (‖z₀‖⁻¹ * g k) * x (k.val + 1)| := by
            rw [abs_mul, hs, one_mul, Finset.mul_sum]; congr 2
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ |x 0| + ∑ k : Fin (d + 1), |(‖z₀‖⁻¹ * g k) * x (k.val + 1)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ |x 0| + ∑ k : Fin (d + 1), |x (k.val + 1)| := add_le_add le_rfl
            (Finset.sum_le_sum fun k _ ↦ by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hcoeff_le k))
    let S : Finset ℕ := insert 0 ((Finset.univ : Finset (Fin (d + 1))).image fun k ↦ k.val + 1)
    have hS_sum : ∑ n ∈ S, ‖x n‖ = |x 0| + ∑ k : Fin (d + 1), |x (k.val + 1)| := by
      dsimp only [S]; rw [Finset.sum_insert (by simp), Finset.sum_image]
      · simp [Real.norm_eq_abs]
      · exact fun a _ b _ hab ↦ Fin.ext (by omega)
    have hsumm1 : Summable fun n : ℕ ↦ ‖x n‖ ^ (1 : ℝ≥0∞).toReal :=
      (memℓp_gen_iff (by norm_num)).mp x.memℓp
    simp only [ENNReal.toReal_one, Real.rpow_one] at hsumm1
    have hnorm_x : ∑' n : ℕ, ‖x n‖ = ‖x‖ := by
      simpa using (lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x).symm
    calc |x 0 + s * (‖z₀‖⁻¹ * ∑ k : Fin (d + 1), g k * x (k.val + 1))|
        ≤ ∑ n ∈ S, ‖x n‖ := by linarith
      _ ≤ ∑' n : ℕ, ‖x n‖ := hsumm1.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)
      _ = ‖x‖ := hnorm_x
  have hpos1 : ‖eStar 0 + zStar‖ ≤ 1 := by simpa using hbranch_le 1 (by norm_num)
  have hneg1 : ‖eStar 0 - zStar‖ ≤ 1 := by
    simpa [sub_eq_add_neg] using hbranch_le (-1) (by norm_num)
  have hmax_ge := hz ⟨zStar, hzStar_mem⟩ hzStar_norm
  simp only [RCLike.ofReal_one, one_smul] at hmax_ge
  linarith [max_le hpos1 hneg1]

end Witnesses

end AsymptoticConvexity

end
