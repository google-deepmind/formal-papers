module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Complex and Sesquilinear Lax--Milgram Theory and Gårding--Fredholm Alternatives

Coercive Lax--Milgram theory, compact-perturbation Fredholm alternatives, Gårding--Fredholm
solvability, physics/PDE-order sesquilinear Riesz operators, and coupled product-Hilbert Gårding
estimates over any `[RCLike 𝕜]` Hilbert space (unifying `ℝ` and `ℂ`).

## Main declarations

* `ContinuousLinearMap.IsSesqCoercive`: uniform coercivity `c * ‖v‖ ^ 2 ≤ RCLike.re (B v v)` for
  bounded sesquilinear forms `B : V →L⋆[𝕜] V →L[𝕜] 𝕜`, bridging to `IsCoercive` over `ℝ`.
* `ContinuousLinearMap.IsSesqCoercive.continuousLinearEquivOfBilin`,
  `ContinuousLinearMap.IsSesqCoercive.solutionOfInner`,
  `ContinuousLinearMap.IsSesqCoercive.solutionOfFunctional`,
  `ContinuousLinearMap.IsSesqCoercive.existsUnique_forall_eq`: complex/`RCLike` Lax--Milgram
  equivalence and unique variational solvability.
* `ContinuousLinearMap.sesqAdjoint`: Hermitian adjoint `B*(u, v) = conj (B v u)` of a bounded
  sesquilinear form, representing `(continuousLinearMapOfBilin B).adjoint`.
* `ContinuousLinearMap.IsSesqCoercive.formPerturbationOperator`,
  `ContinuousLinearMap.IsSesqCoercive.isCompactOperator_formPerturbationOperator`,
  `ContinuousLinearMap.IsSesqCoercive.fredholmAlternative_formPerturbation`: compact form
  perturbation operator representing `(u, v) ↦ ⟪J u, J v⟫_𝕜` relative to a coercive form.
* `InnerProductSpace.isFredholm_continuousLinearMapOfBilin_of_garding`,
  `InnerProductSpace.index_continuousLinearMapOfBilin_eq_zero_of_garding`,
  `InnerProductSpace.exists_forall_apply_eq_iff_of_garding`,
  `InnerProductSpace.finiteDimensional_ker_of_garding`,
  `InnerProductSpace.finrank_ker_sesqAdjoint_eq_finrank_ker_of_garding`,
  `InnerProductSpace.existsUnique_forall_apply_eq_of_garding`,
  `InnerProductSpace.continuousLinearEquivOfGarding`: Gårding--Fredholm theory for bounded
  sesquilinear forms `V →L⋆[𝕜] V →L[𝕜] 𝕜` under compact-perturbation Gårding inequalities.
* `ContinuousLinearMap.rieszOpOfSesq`,
  `InnerProductSpace.isFredholm_rieszOpOfSesq_of_garding`,
  `InnerProductSpace.index_rieszOpOfSesq_eq_zero_of_garding`,
  `InnerProductSpace.exists_forall_apply_eq_iff_of_garding_conjLinear`,
  `InnerProductSpace.existsUnique_forall_apply_eq_of_garding_conjLinear`,
  `InnerProductSpace.continuousLinearEquivOfGardingConjLinear`: physics/PDE-order sesquilinear
  forms `A : V →L[𝕜] V →L⋆[𝕜] 𝕜` (linear in the first slot, conjugate-linear in the second) with
  `⟪v, rieszOpOfSesq A u⟫_𝕜 = A u v` and Fredholm index zero under Gårding's inequality.
* `InnerProductSpace.garding_coupled_prod_of_bound`: coupled
  product-Hilbert `WithLp 2 (V₁ × V₂)` Gårding combination lemma for block variational systems.
* `InnerProductSpace.exists_isSesqCoercive_nonHermitian_complex`,
  `InnerProductSpace.exists_garding_not_isSesqCoercive_equiv_complex`,
  `InnerProductSpace.exists_garding_nontrivial_ker_complex`: nontrivial positive and negative
  witnesses on `ℂ` and `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

section SesqCoerciveBasic

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A bounded sesquilinear form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜` is *coercive* if there exists `c > 0`
such that `c * ‖v‖ ^ 2 ≤ RCLike.re (B v v)` for every `v : V`. -/
def IsSesqCoercive (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖v‖ ^ 2 ≤ RCLike.re (B v v)

/-- Unfolding characterization of `ContinuousLinearMap.IsSesqCoercive`. -/
theorem isSesqCoercive_iff {B : V →L⋆[𝕜] V →L[𝕜] 𝕜} :
    B.IsSesqCoercive ↔ ∃ c : ℝ, 0 < c ∧ ∀ v : V, c * ‖v‖ ^ 2 ≤ RCLike.re (B v v) :=
  Iff.rfl

/-- Over `ℝ`, sesquilinear coercivity coincides with Mathlib's `IsCoercive`. -/
theorem isSesqCoercive_real_iff_isCoercive {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} :
    B.IsSesqCoercive ↔ IsCoercive B := by
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [RCLike.re_to_real, sq, mul_assoc]

/-- The diagonal real part of a coercive sesquilinear form is nonnegative. -/
theorem IsSesqCoercive.re_apply_self_nonneg {B : V →L⋆[𝕜] V →L[𝕜] 𝕜} (hB : B.IsSesqCoercive)
    (v : V) : 0 ≤ RCLike.re (B v v) := by
  obtain ⟨c, hc, hle⟩ := hB
  exact (mul_nonneg hc.le (sq_nonneg ‖v‖)).trans (hle v)

/-- Scaling a coercive sesquilinear form by a positive real scalar preserves coercivity. -/
theorem IsSesqCoercive.smul_ofReal {B : V →L⋆[𝕜] V →L[𝕜] 𝕜} (hB : B.IsSesqCoercive)
    {a : ℝ} (ha : 0 < a) : ((a : 𝕜) • B).IsSesqCoercive := by
  obtain ⟨c, hc, hle⟩ := hB
  refine ⟨a * c, mul_pos ha hc, fun v ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul, RCLike.re_ofReal_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle v) ha.le

/-- Adding a form with nonnegative diagonal real part preserves coercivity. -/
theorem IsSesqCoercive.add_nonneg_re {B B' : V →L⋆[𝕜] V →L[𝕜] 𝕜} (hB : B.IsSesqCoercive)
    (hB' : ∀ v : V, 0 ≤ RCLike.re (B' v v)) : (B + B').IsSesqCoercive := by
  obtain ⟨c, hc, hle⟩ := hB
  refine ⟨c, hc, fun v ↦ ?_⟩
  simp only [add_apply, map_add]
  linarith [hle v, hB' v]

/-- The sum of two coercive sesquilinear forms is coercive. -/
theorem IsSesqCoercive.add {B₁ B₂ : V →L⋆[𝕜] V →L[𝕜] 𝕜} (hB₁ : B₁.IsSesqCoercive)
    (hB₂ : B₂.IsSesqCoercive) : (B₁ + B₂).IsSesqCoercive :=
  hB₁.add_nonneg_re hB₂.re_apply_self_nonneg

/-- Pulling back a coercive sesquilinear form along a continuous linear equivalence preserves
coercivity. -/
theorem IsSesqCoercive.bilinearComp_equiv {W : Type*} [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
    {B : V →L⋆[𝕜] V →L[𝕜] 𝕜} (hB : B.IsSesqCoercive) (e : W ≃L[𝕜] V) :
    (B.bilinearComp (e : W →L[𝕜] V) (e : W →L[𝕜] V)).IsSesqCoercive := by
  obtain ⟨c, hc, hle⟩ := hB
  set M : ℝ := ‖(e.symm : V →L[𝕜] W)‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨c / M ^ 2, div_pos hc (sq_pos_of_pos hM), fun w ↦ ?_⟩
  have hw : ‖w‖ ≤ M * ‖e w‖ := by
    have h1 : ‖w‖ = ‖e.symm (e w)‖ := by rw [e.symm_apply_apply]
    rw [h1]
    exact (e.symm : V →L[𝕜] W).le_opNorm (e w) |>.trans (by nlinarith [norm_nonneg (e w)])
  have hw2 : ‖w‖ ^ 2 ≤ M ^ 2 * ‖e w‖ ^ 2 := by
    nlinarith [hw, norm_nonneg w, norm_nonneg (e w)]
  rw [bilinearComp_apply, ContinuousLinearEquiv.coe_coe]
  calc
    c / M ^ 2 * ‖w‖ ^ 2 ≤ c / M ^ 2 * (M ^ 2 * ‖e w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hw2 (div_nonneg hc.le (sq_nonneg M))
    _ = c * ‖e w‖ ^ 2 := by field_simp
    _ ≤ RCLike.re (B (e w) (e w)) := hle (e w)

end SesqCoerciveBasic

section ComplexLaxMilgram

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

namespace IsSesqCoercive

/-- A coercive sesquilinear form has an invertible Fréchet--Riesz operator. -/
theorem isUnit_continuousLinearMapOfBilin (hB : B.IsSesqCoercive) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin B) := by
  obtain ⟨c, hc, hle⟩ := hB
  exact isUnit_of_coercive (InnerProductSpace.continuousLinearMapOfBilin B) hc fun v ↦ by
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
    exact hle v

/-- **Complex / `RCLike` Lax--Milgram equivalence**: for a coercive bounded sesquilinear form
`B : V →L⋆[𝕜] V →L[𝕜] 𝕜` on a Hilbert space `V`, its Fréchet--Riesz operator is a continuous
linear equivalence `V ≃L[𝕜] V`. -/
def continuousLinearEquivOfBilin (hB : B.IsSesqCoercive) : V ≃L[𝕜] V :=
  ContinuousLinearEquiv.ofBijective (InnerProductSpace.continuousLinearMapOfBilin B)
    (LinearMap.ker_eq_bot.mpr (isUnit_iff_bijective.mp hB.isUnit_continuousLinearMapOfBilin).1)
    (LinearMap.range_eq_top.mpr (isUnit_iff_bijective.mp hB.isUnit_continuousLinearMapOfBilin).2)

/-- The underlying continuous linear map of the Lax--Milgram equivalence is the Fréchet--Riesz
operator `InnerProductSpace.continuousLinearMapOfBilin B`. -/
@[simp, grind =]
theorem toContinuousLinearMap_continuousLinearEquivOfBilin (hB : B.IsSesqCoercive) :
    (hB.continuousLinearEquivOfBilin : V →L[𝕜] V) =
      InnerProductSpace.continuousLinearMapOfBilin B :=
  rfl

/-- Defining inner-product identity of the Lax--Milgram equivalence. -/
@[simp, grind =]
theorem continuousLinearEquivOfBilin_apply (hB : B.IsSesqCoercive) (v w : V) :
    ⟪hB.continuousLinearEquivOfBilin v, w⟫_𝕜 = B v w :=
  InnerProductSpace.continuousLinearMapOfBilin_apply B v w

/-- Uniqueness characterization of `continuousLinearEquivOfBilin`. -/
theorem unique_continuousLinearEquivOfBilin (hB : B.IsSesqCoercive) {v f : V}
    (hf : ∀ w : V, ⟪f, w⟫_𝕜 = B v w) : f = hB.continuousLinearEquivOfBilin v :=
  InnerProductSpace.unique_continuousLinearMapOfBilin B hf

/-- The Lax--Milgram solution operator for represented forcing functionals `v ↦ ⟪F, v⟫_𝕜`. -/
def solutionOfInner (hB : B.IsSesqCoercive) : V →L[𝕜] V :=
  hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap

/-- Unfolding identity for `solutionOfInner`. -/
theorem solutionOfInner_def (hB : B.IsSesqCoercive) :
    hB.solutionOfInner = hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem continuousLinearEquivOfBilin_solutionOfInner (hB : B.IsSesqCoercive) (F : V) :
    hB.continuousLinearEquivOfBilin (hB.solutionOfInner F) = F :=
  hB.continuousLinearEquivOfBilin.apply_symm_apply F

@[simp, grind =]
theorem solutionOfInner_continuousLinearEquivOfBilin (hB : B.IsSesqCoercive) (u : V) :
    hB.solutionOfInner (hB.continuousLinearEquivOfBilin u) = u :=
  hB.continuousLinearEquivOfBilin.symm_apply_apply u

/-- The represented-forcing Lax--Milgram solution satisfies `B (solutionOfInner F) v = ⟪F, v⟫_𝕜`. -/
@[simp, grind =]
theorem apply_solutionOfInner_eq_inner (hB : B.IsSesqCoercive) (F v : V) :
    B (hB.solutionOfInner F) v = ⟪F, v⟫_𝕜 := by
  rw [← hB.continuousLinearEquivOfBilin_apply, continuousLinearEquivOfBilin_solutionOfInner]

/-- Uniqueness of the solution to `∀ v, B u v = ⟪F, v⟫_𝕜`. -/
theorem eq_solutionOfInner (hB : B.IsSesqCoercive) {F u : V} (hu : ∀ v : V, B u v = ⟪F, v⟫_𝕜) :
    u = hB.solutionOfInner F := by
  rw [solutionOfInner_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.eq_symm_apply]
  exact (hB.unique_continuousLinearEquivOfBilin fun v ↦ (hu v).symm).symm

/-- **Complex / `RCLike` Lax--Milgram theorem (represented forcing)**: for every `F : V` there is a
unique `u : V` with `B u v = ⟪F, v⟫_𝕜` for all `v : V`. -/
theorem existsUnique_forall_eq_inner (hB : B.IsSesqCoercive) (F : V) :
    ∃! u : V, ∀ v : V, B u v = ⟪F, v⟫_𝕜 :=
  ⟨hB.solutionOfInner F, hB.apply_solutionOfInner_eq_inner F,
    fun _ hu ↦ hB.eq_solutionOfInner hu⟩

/-- The Lax--Milgram solution map `StrongDual 𝕜 V →L⋆[𝕜] V` sending a continuous linear functional
`ℓ` to the unique `u` with `∀ v, B u v = ℓ v`. Because `B` is conjugate-linear in its first
argument, this solution map is conjugate-linear. -/
def solutionOfFunctional (hB : B.IsSesqCoercive) : StrongDual 𝕜 V →L⋆[𝕜] V :=
  hB.solutionOfInner.comp
    (InnerProductSpace.toDual 𝕜 V).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation of `solutionOfFunctional` via the Fréchet--Riesz representative. -/
theorem solutionOfFunctional_apply (hB : B.IsSesqCoercive) (ℓ : StrongDual 𝕜 V) :
    hB.solutionOfFunctional ℓ = hB.solutionOfInner ((InnerProductSpace.toDual 𝕜 V).symm ℓ) :=
  rfl

@[simp, grind =]
theorem solutionOfFunctional_toDual (hB : B.IsSesqCoercive) (F : V) :
    hB.solutionOfFunctional (InnerProductSpace.toDual 𝕜 V F) = hB.solutionOfInner F := by
  simp [solutionOfFunctional_apply]

/-- The Lax--Milgram solution satisfies `B (solutionOfFunctional ℓ) v = ℓ v` for every `v`. -/
@[simp, grind =]
theorem apply_solutionOfFunctional_eq (hB : B.IsSesqCoercive) (ℓ : StrongDual 𝕜 V) (v : V) :
    B (hB.solutionOfFunctional ℓ) v = ℓ v := by
  rw [solutionOfFunctional_apply, apply_solutionOfInner_eq_inner,
    InnerProductSpace.toDual_symm_apply]

/-- Uniqueness of the solution to `∀ v, B u v = ℓ v`. -/
theorem eq_solutionOfFunctional (hB : B.IsSesqCoercive) {ℓ : StrongDual 𝕜 V} {u : V}
    (hu : ∀ v : V, B u v = ℓ v) : u = hB.solutionOfFunctional ℓ := by
  rw [solutionOfFunctional_apply]
  exact hB.eq_solutionOfInner fun v ↦ by rw [hu, InnerProductSpace.toDual_symm_apply]

/-- Quantitative Lax--Milgram a priori stability estimate: if `c * ‖v‖ ^ 2 ≤ Re (B v v)` with
`0 < c`, then `c * ‖solutionOfFunctional ℓ‖ ≤ ‖ℓ‖`. -/
theorem mul_norm_solutionOfFunctional_apply_le (hB : B.IsSesqCoercive) {c : ℝ}
    (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ RCLike.re (B v v)) (ℓ : StrongDual 𝕜 V) :
    c * ‖hB.solutionOfFunctional ℓ‖ ≤ ‖ℓ‖ := by
  have h1 := mul_norm_le_norm_apply_of_coercive
    (InnerProductSpace.continuousLinearMapOfBilin B)
    (fun v ↦ by rw [InnerProductSpace.continuousLinearMapOfBilin_apply]; exact hcoer v)
    (hB.solutionOfFunctional ℓ)
  have h2 : InnerProductSpace.continuousLinearMapOfBilin B (hB.solutionOfFunctional ℓ) =
      (InnerProductSpace.toDual 𝕜 V).symm ℓ := by
    rw [← toContinuousLinearMap_continuousLinearEquivOfBilin hB,
      ContinuousLinearEquiv.coe_coe, solutionOfFunctional_apply,
      continuousLinearEquivOfBilin_solutionOfInner]
  rw [h2, LinearIsometryEquiv.norm_map] at h1
  exact h1

/-- Divided form of the Lax--Milgram a priori bound: `‖solutionOfFunctional ℓ‖ ≤ ‖ℓ‖ / c`
whenever `0 < c` is a coercivity constant for `B`. -/
theorem norm_solutionOfFunctional_apply_le (hB : B.IsSesqCoercive) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ v : V, c * ‖v‖ ^ 2 ≤ RCLike.re (B v v)) (ℓ : StrongDual 𝕜 V) :
    ‖hB.solutionOfFunctional ℓ‖ ≤ ‖ℓ‖ / c :=
  (le_div_iff₀' hc).mpr (hB.mul_norm_solutionOfFunctional_apply_le hcoer ℓ)

/-- **Complex / `RCLike` Lax--Milgram theorem**: if `B : V →L⋆[𝕜] V →L[𝕜] 𝕜` is coercive on a
Hilbert space `V`, then for every `ℓ : StrongDual 𝕜 V` there is a unique `u : V` such that
`B u v = ℓ v` for every `v : V`. -/
theorem existsUnique_forall_eq (hB : B.IsSesqCoercive) (ℓ : StrongDual 𝕜 V) :
    ∃! u : V, ∀ v : V, B u v = ℓ v :=
  ⟨hB.solutionOfFunctional ℓ, hB.apply_solutionOfFunctional_eq ℓ,
    fun _ hu ↦ hB.eq_solutionOfFunctional hu⟩

end IsSesqCoercive

end ComplexLaxMilgram

section SesqAdjoint

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The Hermitian adjoint of a bounded sesquilinear form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜`, defined by
`B.sesqAdjoint u v = starRingEnd 𝕜 (B v u)`. Over `ℝ` this coincides with `B.flip`. -/
def sesqAdjoint (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) : V →L⋆[𝕜] V →L[𝕜] 𝕜 :=
  (compSL V 𝕜 𝕜 (starRingEnd 𝕜) (starRingEnd 𝕜)
    (starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap).comp B.flip

/-- Evaluation of the Hermitian adjoint sesquilinear form. -/
@[simp, grind =]
theorem sesqAdjoint_apply (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) (u v : V) :
    B.sesqAdjoint u v = starRingEnd 𝕜 (B v u) :=
  rfl

/-- Taking the Hermitian adjoint of a sesquilinear form twice returns the original form. -/
@[simp, grind =]
theorem sesqAdjoint_sesqAdjoint (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) :
    B.sesqAdjoint.sesqAdjoint = B := by
  ext u v
  simp

/-- Membership in the kernel of `B.sesqAdjoint` means `∀ v, B v w = 0`. -/
theorem mem_ker_sesqAdjoint_iff (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) (w : V) :
    w ∈ B.sesqAdjoint.ker ↔ ∀ v : V, B v w = 0 := by
  rw [LinearMap.mem_ker, coe_coe, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [sesqAdjoint_apply, zero_apply, map_eq_zero]

/-- Kernel-vanishing characterization `B.sesqAdjoint w = 0 ↔ ∀ v, B v w = 0`. -/
@[simp]
theorem sesqAdjoint_eq_zero_iff (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) (w : V) :
    B.sesqAdjoint w = 0 ↔ ∀ v : V, B v w = 0 := by
  simpa [LinearMap.mem_ker, coe_coe] using mem_ker_sesqAdjoint_iff B w

end SesqAdjoint

section FormPerturbation

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

namespace IsSesqCoercive

/-- The continuous linear operator representing `(u, v) ↦ ⟪J u, J v⟫_𝕜` relative to a coercive
sesquilinear form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜`. Because `solutionOfFunctional` and
`(toSesqForm J).comp J` are both conjugate-linear, their composition is `𝕜`-linear. -/
def formPerturbationOperator (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) : V →L[𝕜] V :=
  hB.solutionOfFunctional.comp ((toSesqForm J).comp J)

/-- Evaluation of `formPerturbationOperator` via `solutionOfFunctional`. -/
theorem formPerturbationOperator_apply (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (u : V) :
    hB.formPerturbationOperator J u = hB.solutionOfFunctional (toSesqForm J (J u)) :=
  rfl

/-- Defining variational identity of the form perturbation operator:
`B (hB.formPerturbationOperator J u) v = ⟪J u, J v⟫_𝕜`. -/
@[simp, grind =]
theorem apply_formPerturbationOperator (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) (u v : V) :
    B (hB.formPerturbationOperator J u) v = ⟪J u, J v⟫_𝕜 := by
  simp only [formPerturbationOperator_apply, apply_solutionOfFunctional_eq,
    toSesqForm_apply_coe, comp_apply, innerSL_apply_apply]

/-- If `J : V →L[𝕜] H` is a compact operator, then so is `hB.formPerturbationOperator J`. -/
theorem isCompactOperator_formPerturbationOperator (hB : B.IsSesqCoercive) {J : V →L[𝕜] H}
    (hJ : IsCompactOperator J) : IsCompactOperator (hB.formPerturbationOperator J) := by
  rw [formPerturbationOperator]
  exact (hJ.clm_comp (toSesqForm J)).clm_comp hB.solutionOfFunctional

/-- Operator-equation reformulation of the compactly perturbed sesquilinear problem for a
represented forcing vector `F`. Note that `κ : 𝕜` conjugates under the first slot of `B`. -/
theorem one_sub_smul_formPerturbationOperator_apply_eq_iff (hB : B.IsSesqCoercive)
    (J : V →L[𝕜] H) (κ : 𝕜) (F u : V) :
    (1 - κ • hB.formPerturbationOperator J : V →L[𝕜] V) u = hB.solutionOfInner F ↔
      ∀ v : V, B u v - starRingEnd 𝕜 κ * ⟪J u, J v⟫_𝕜 = ⟪F, v⟫_𝕜 := by
  constructor
  · intro hu v
    have h := congrArg (fun w ↦ B w v) hu
    simpa only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smulₛₗ, smul_eq_mul,
      apply_formPerturbationOperator, apply_solutionOfInner_eq_inner] using h
  · intro hu
    refine hB.eq_solutionOfInner fun v ↦ ?_
    simpa only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smulₛₗ, smul_eq_mul,
      apply_formPerturbationOperator] using hu v

/-- Operator-equation reformulation of the compactly perturbed sesquilinear problem for an
arbitrary continuous linear functional `ℓ : StrongDual 𝕜 V`. -/
theorem one_sub_smul_formPerturbationOperator_apply_eq_iff_functional (hB : B.IsSesqCoercive)
    (J : V →L[𝕜] H) (κ : 𝕜) (ℓ : StrongDual 𝕜 V) (u : V) :
    (1 - κ • hB.formPerturbationOperator J : V →L[𝕜] V) u = hB.solutionOfFunctional ℓ ↔
      ∀ v : V, B u v - starRingEnd 𝕜 κ * ⟪J u, J v⟫_𝕜 = ℓ v := by
  rw [solutionOfFunctional_apply, one_sub_smul_formPerturbationOperator_apply_eq_iff]
  simp only [InnerProductSpace.toDual_symm_apply]

/-- **Complex / `RCLike` variational Fredholm alternative** for a compact perturbation of a
coercive sesquilinear form: either the homogeneous problem `B u v - conj κ * ⟪J u, J v⟫_𝕜 = 0` has
a nonzero solution, or every continuous linear functional `ℓ` admits a unique solution. -/
theorem fredholmAlternative_formPerturbation (hB : B.IsSesqCoercive) {J : V →L[𝕜] H}
    (hJ : IsCompactOperator J) (κ : 𝕜) :
    (∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v - starRingEnd 𝕜 κ * ⟪J u, J v⟫_𝕜 = 0) ∨
      ∀ ℓ : StrongDual 𝕜 V, ∃! u : V,
        ∀ v : V, B u v - starRingEnd 𝕜 κ * ⟪J u, J v⟫_𝕜 = ℓ v := by
  let K : V →L[𝕜] V := κ • hB.formPerturbationOperator J
  have hK : IsCompactOperator K := (hB.isCompactOperator_formPerturbationOperator hJ).smul κ
  rcases hK.hasEigenvalue_or_mem_resolventSet one_ne_zero with heigen | hresolvent
  · left
    obtain ⟨u, hu⟩ := heigen.exists_hasEigenvector
    refine ⟨u, hu.2, ?_⟩
    simpa using (hB.one_sub_smul_formPerturbationOperator_apply_eq_iff J κ 0 u).mp (by
      have hKu : (κ • hB.formPerturbationOperator J) u = u := by
        simpa only [K, one_smul, coe_coe] using hu.apply_eq_smul
      rw [sub_apply, one_apply_eq_self, hKu, sub_self, map_zero])
  · right
    have hunit : IsUnit (1 - K : V →L[𝕜] V) := by
      simpa only [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, one_smul]
        using hresolvent
    have hbij : Function.Bijective (1 - K : V →L[𝕜] V) := isUnit_iff_bijective.mp hunit
    intro ℓ
    obtain ⟨u, hu, hunique⟩ := hbij.existsUnique (hB.solutionOfFunctional ℓ)
    refine ⟨u, ?_, fun y hy ↦ hunique y ?_⟩
    · exact (hB.one_sub_smul_formPerturbationOperator_apply_eq_iff_functional J κ ℓ u).mp <| by
        simpa only [K] using hu
    · exact (hB.one_sub_smul_formPerturbationOperator_apply_eq_iff_functional J κ ℓ y).mpr hy

end IsSesqCoercive

end FormPerturbation

end ContinuousLinearMap

namespace InnerProductSpace

section ComplexGarding

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Over any `[RCLike 𝕜]`, the Hilbert adjoint of the Fréchet--Riesz operator of a sesquilinear
form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜` is the Fréchet--Riesz operator of `B.sesqAdjoint`. -/
@[simp]
theorem adjoint_continuousLinearMapOfBilin_sesq [CompleteSpace V] (B : V →L⋆[𝕜] V →L[𝕜] 𝕜) :
    (continuousLinearMapOfBilin B).adjoint = continuousLinearMapOfBilin B.sesqAdjoint := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun w v ↦ ?_).symm
  rw [continuousLinearMapOfBilin_apply, ← inner_conj_symm, continuousLinearMapOfBilin_apply,
    ContinuousLinearMap.sesqAdjoint_apply]

/-- Gårding's inequality `C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2` says that the shifted
sesquilinear form `B + (β : 𝕜) • ((toSesqForm J).comp J)` is coercive. -/
theorem isSesqCoercive_add_smul_toSesqForm_comp_of_garding {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}
    {J : V →L[𝕜] H} {C₀ β : ℝ} (hC₀ : 0 < C₀)
    (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2) :
    (B + (β : 𝕜) • ((ContinuousLinearMap.toSesqForm J).comp J)).IsSesqCoercive := by
  refine ⟨C₀, hC₀, fun w ↦ ?_⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe,
    innerSL_apply_apply, smul_eq_mul, map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  exact hB w

variable [CompleteSpace V] {B : V →L⋆[𝕜] V →L[𝕜] 𝕜} {J : V →L[𝕜] H} {C₀ β : ℝ}

/-- Factorization of `continuousLinearMapOfBilin B` as the Lax--Milgram equivalence of the shifted
coercive form composed with `1 - (β : 𝕜) • K`. -/
private theorem continuousLinearMapOfBilin_eq_comp_of_garding (hC₀ : 0 < C₀)
    (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2) :
    continuousLinearMapOfBilin B =
      ((isSesqCoercive_add_smul_toSesqForm_comp_of_garding hC₀ hB).continuousLinearEquivOfBilin :
          V →L[𝕜] V).comp
        (1 - (β : 𝕜) •
          (isSesqCoercive_add_smul_toSesqForm_comp_of_garding hC₀ hB).formPerturbationOperator J)
      := by
  ext1 u
  refine ext_inner_right 𝕜 fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.IsSesqCoercive.continuousLinearEquivOfBilin_apply,
    continuousLinearMapOfBilin_apply]
  simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smulₛₗ,
    RCLike.conj_ofReal, ContinuousLinearMap.IsSesqCoercive.apply_formPerturbationOperator]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **The Fréchet--Riesz operator of a sesquilinear Gårding form is Fredholm.** -/
theorem isFredholm_continuousLinearMapOfBilin_of_garding (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2) :
    (continuousLinearMapOfBilin B).IsFredholm := by
  rw [continuousLinearMapOfBilin_eq_comp_of_garding hC₀ hB]
  exact ContinuousLinearMap.isFredholm_equiv_comp.mpr <| TauCeti.isFredholm_one_sub <|
    ((isSesqCoercive_add_smul_toSesqForm_comp_of_garding hC₀ hB
      |>.isCompactOperator_formPerturbationOperator hJ).smul (β : 𝕜))

/-- **The Fréchet--Riesz operator of a sesquilinear Gårding form has Fredholm index zero.** -/
theorem index_continuousLinearMapOfBilin_eq_zero_of_garding (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2) :
    (continuousLinearMapOfBilin B).index = 0 := by
  rw [continuousLinearMapOfBilin_eq_comp_of_garding hC₀ hB,
    ContinuousLinearMap.index_equiv_comp]
  exact ContinuousLinearMap.index_one_sub_eq_zero <|
    ((isSesqCoercive_add_smul_toSesqForm_comp_of_garding hC₀ hB
      |>.isCompactOperator_formPerturbationOperator hJ).smul (β : 𝕜))

/-- **Compatibility condition for a sesquilinear Gårding form**: `∀ v, B u v = ℓ v` has a solution
`u : V` if and only if `ℓ` vanishes on the adjoint kernel `{w | ∀ v, B v w = 0}`. -/
theorem exists_forall_apply_eq_iff_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2) (ℓ : StrongDual 𝕜 V) :
    (∃ u : V, ∀ v : V, B u v = ℓ v) ↔ ∀ w : V, (∀ v : V, B v w = 0) → ℓ w = 0 := by
  refine ⟨fun ⟨u, hu⟩ w hw ↦ (hu w).symm.trans (hw u), fun hℓ ↦ ?_⟩
  set R := (continuousLinearMapOfBilin B).range
  have : CompleteSpace R :=
    (isFredholm_continuousLinearMapOfBilin_of_garding hJ hC₀ hB).isClosed_range.completeSpace_coe
  have hmem : (toDual 𝕜 V).symm ℓ ∈ R := by
    rw [← R.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro w hw
    rw [← inner_conj_symm, toDual_symm_apply]
    have h0 : ℓ w = 0 := hℓ w fun v ↦ by
      rw [← continuousLinearMapOfBilin_apply, ← inner_conj_symm]
      have hvw : ⟪w, continuousLinearMapOfBilin B v⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal' R w).mp hw _ ⟨v, rfl⟩
      rw [hvw, map_zero]
    rw [h0, map_zero]
  obtain ⟨u, hu⟩ := hmem
  rw [ContinuousLinearMap.coe_coe] at hu
  refine ⟨u, fun v ↦ ?_⟩
  rw [← continuousLinearMapOfBilin_apply, hu, toDual_symm_apply]

/-- **The kernel of a sesquilinear Gårding form is finite dimensional.** -/
theorem finiteDimensional_ker_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2) :
    FiniteDimensional 𝕜 B.ker := by
  have := (isFredholm_continuousLinearMapOfBilin_of_garding hJ hC₀ hB).finite_ker
  rwa [← ker_continuousLinearMapOfBilin]

/-- **Equal kernel and adjoint-kernel dimension for a sesquilinear Gårding form.** -/
theorem finrank_ker_sesqAdjoint_eq_finrank_ker_of_garding (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2) :
    finrank 𝕜 B.sesqAdjoint.ker = finrank 𝕜 B.ker := by
  have hT := isFredholm_continuousLinearMapOfBilin_of_garding hJ hC₀ hB
  have := hT.finite_ker
  have := hT.finite_coker
  have hindex := (continuousLinearMapOfBilin B).index_eq_finrank_sub
  rw [index_continuousLinearMapOfBilin_eq_zero_of_garding hJ hC₀ hB, LinearEquiv.finrank_eq
    ((continuousLinearMapOfBilin B).cokerEquivKerAdjoint hT.isClosed_range).toLinearEquiv]
    at hindex
  rw [← ker_continuousLinearMapOfBilin B, ← ker_continuousLinearMapOfBilin B.sesqAdjoint,
    ← adjoint_continuousLinearMapOfBilin_sesq]
  omega

/-- The Fréchet--Riesz operator of a Gårding form with trivial kernel is invertible. -/
theorem isInvertible_continuousLinearMapOfBilin_of_garding (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, B u v = 0) → u = 0) :
    (continuousLinearMapOfBilin B).IsInvertible :=
  (isFredholm_continuousLinearMapOfBilin_of_garding hJ hC₀ hB).isInvertible_of_index_eq_zero
    (index_continuousLinearMapOfBilin_eq_zero_of_garding hJ hC₀ hB) <| .inl <| by
      rw [ker_continuousLinearMapOfBilin]
      exact (Submodule.eq_bot_iff _).mpr fun u hu ↦ hker u fun v ↦ by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
        rw [hu, zero_apply]

/-- **Continuous linear equivalence induced by a sesquilinear Gårding form with trivial kernel**:
upgrades `continuousLinearMapOfBilin B` to `V ≃L[𝕜] V` without assuming coercivity. -/
def continuousLinearEquivOfGarding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, B u v = 0) → u = 0) : V ≃L[𝕜] V :=
  have hbij := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp
    (isInvertible_continuousLinearMapOfBilin_of_garding hJ hC₀ hB hker)
  ContinuousLinearEquiv.ofBijective (continuousLinearMapOfBilin B)
    (LinearMap.ker_eq_bot.mpr hbij.2.1) (LinearMap.range_eq_top.mpr hbij.2.2)

/-- The underlying continuous linear map of `continuousLinearEquivOfGarding` is
`continuousLinearMapOfBilin B`. -/
@[simp, grind =]
theorem toContinuousLinearMap_continuousLinearEquivOfGarding (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, B u v = 0) → u = 0) :
    (continuousLinearEquivOfGarding hJ hC₀ hB hker : V →L[𝕜] V) =
      continuousLinearMapOfBilin B :=
  rfl

/-- Defining inner-product identity of `continuousLinearEquivOfGarding`. -/
@[simp, grind =]
theorem continuousLinearEquivOfGarding_apply (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, B u v = 0) → u = 0) (u v : V) :
    ⟪continuousLinearEquivOfGarding hJ hC₀ hB hker u, v⟫_𝕜 = B u v :=
  continuousLinearMapOfBilin_apply B u v

/-- The inverse of `continuousLinearEquivOfGarding` solves `B (e.symm F) v = ⟪F, v⟫_𝕜`. -/
@[simp, grind =]
theorem apply_symm_continuousLinearEquivOfGarding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, B u v = 0) → u = 0) (F v : V) :
    B ((continuousLinearEquivOfGarding hJ hC₀ hB hker).symm F) v = ⟪F, v⟫_𝕜 := by
  rw [← continuousLinearEquivOfGarding_apply hJ hC₀ hB hker,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Unique solvability of a sesquilinear Gårding form with trivial kernel**: if `B` satisfies
Gårding's inequality with compact `J` and `∀ v, B u v = 0` implies `u = 0`, then every continuous
linear functional `ℓ : StrongDual 𝕜 V` admits a unique solution `u` with `∀ v, B u v = ℓ v`. -/
theorem existsUnique_forall_apply_eq_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hB : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, B u v = 0) → u = 0) (ℓ : StrongDual 𝕜 V) :
    ∃! u : V, ∀ v : V, B u v = ℓ v := by
  let e := continuousLinearEquivOfGarding hJ hC₀ hB hker
  refine ⟨e.symm ((toDual 𝕜 V).symm ℓ), fun v ↦ ?_, fun y hy ↦ sub_eq_zero.mp <| hker _ fun v ↦ ?_⟩
  · rw [apply_symm_continuousLinearEquivOfGarding, toDual_symm_apply]
  · rw [map_sub, sub_apply, hy v, apply_symm_continuousLinearEquivOfGarding,
      toDual_symm_apply, sub_self]

end ComplexGarding

end InnerProductSpace

namespace ContinuousLinearMap

section PDEOrderSesq

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V]

/-- The Riesz representation operator of a physics/PDE-order sesquilinear form
`A : V →L[𝕜] V →L⋆[𝕜] 𝕜` (linear in the first slot, conjugate-linear in the second). It is
defined as `(continuousLinearMapOfBilin A.flip).adjoint` and characterized by
`⟪v, rieszOpOfSesq A u⟫_𝕜 = A u v`, matching physics notation `⟨W u, v⟩`. -/
def rieszOpOfSesq (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) : V →L[𝕜] V :=
  (InnerProductSpace.continuousLinearMapOfBilin A.flip).adjoint

/-- Unfolding identity for `rieszOpOfSesq`. -/
theorem rieszOpOfSesq_def (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) :
    rieszOpOfSesq A = (InnerProductSpace.continuousLinearMapOfBilin A.flip).adjoint :=
  rfl

/-- Defining inner-product identity for a physics/PDE-order sesquilinear form:
`⟪v, rieszOpOfSesq A u⟫_𝕜 = A u v`. -/
@[simp, grind =]
theorem inner_rieszOpOfSesq_apply (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (u v : V) :
    ⟪v, rieszOpOfSesq A u⟫_𝕜 = A u v := by
  rw [rieszOpOfSesq_def, adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply,
    flip_apply]

/-- The adjoint of `rieszOpOfSesq A` is `continuousLinearMapOfBilin A.flip`. -/
@[simp, grind =]
theorem adjoint_rieszOpOfSesq (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) :
    (rieszOpOfSesq A).adjoint = InnerProductSpace.continuousLinearMapOfBilin A.flip :=
  adjoint_adjoint _

/-- Uniqueness characterization of `rieszOpOfSesq A u`. -/
theorem unique_rieszOpOfSesq (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) {u f : V}
    (hf : ∀ v : V, ⟪v, f⟫_𝕜 = A u v) : f = rieszOpOfSesq A u :=
  ext_inner_left 𝕜 fun v ↦ (hf v).trans (inner_rieszOpOfSesq_apply A u v).symm

/-- The kernel of `rieszOpOfSesq A` coincides with the kernel of `A`. -/
@[simp, grind =]
theorem ker_rieszOpOfSesq (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) : (rieszOpOfSesq A).ker = A.ker := by
  ext u
  rw [LinearMap.mem_ker, coe_coe, LinearMap.mem_ker, coe_coe, ContinuousLinearMap.ext_iff]
  constructor
  · intro hu v
    rw [← inner_rieszOpOfSesq_apply, hu, inner_zero_right, zero_apply]
  · intro hu
    refine ext_inner_left 𝕜 fun v ↦ ?_
    rw [inner_rieszOpOfSesq_apply, inner_zero_right]
    exact hu v

/-- The Riesz operator `rieszOpOfSesq A` is Fredholm if and only if
`continuousLinearMapOfBilin A.flip` is Fredholm. -/
theorem isFredholm_rieszOpOfSesq_iff (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) :
    (rieszOpOfSesq A).IsFredholm ↔
      (InnerProductSpace.continuousLinearMapOfBilin A.flip).IsFredholm := by
  rw [rieszOpOfSesq_def, TauCeti.isFredholm_adjoint_iff]

/-- The conjugate-linear Riesz representative of a continuous conjugate-linear functional
`φ : V →L⋆[𝕜] 𝕜`: the unique `f : V` satisfying `⟪v, f⟫_𝕜 = φ v` for all `v : V`. -/
def conjDualRep (φ : V →L⋆[𝕜] 𝕜) : V :=
  (InnerProductSpace.toDual 𝕜 V).symm
    ((starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap.comp φ)

/-- Defining inner-product identity of `conjDualRep`: `⟪v, conjDualRep φ⟫_𝕜 = φ v`. -/
@[simp, grind =]
theorem inner_conjDualRep (φ : V →L⋆[𝕜] 𝕜) (v : V) : ⟪v, conjDualRep φ⟫_𝕜 = φ v := by
  rw [conjDualRep, ← inner_conj_symm, InnerProductSpace.toDual_symm_apply, comp_apply,
    ContinuousLinearEquiv.coe_coe, starL_apply, RCLike.star_def, starRingEnd_self_apply]

/-- Norm identity for the conjugate-linear Riesz representative. -/
@[simp]
theorem norm_conjDualRep (φ : V →L⋆[𝕜] 𝕜) : ‖conjDualRep φ‖ = ‖φ‖ := by
  rw [conjDualRep, LinearIsometryEquiv.norm_map]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg φ) fun v ↦ ?_
    rw [comp_apply, ContinuousLinearEquiv.coe_coe, starL_apply, norm_star]
    exact φ.le_opNorm v
  · refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have h := ((starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap.comp φ).le_opNorm v
    rwa [comp_apply, ContinuousLinearEquiv.coe_coe, starL_apply, norm_star] at h

end PDEOrderSesq

end ContinuousLinearMap

namespace InnerProductSpace

section PDEOrderGarding

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {C₀ β : ℝ}

/-- **Fredholm property for physics/PDE-order Gårding forms**: if `A : V →L[𝕜] V →L⋆[𝕜] 𝕜`
satisfies `C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2` with `0 < C₀` and compact `J`, then
`rieszOpOfSesq A` is Fredholm. -/
theorem isFredholm_rieszOpOfSesq_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2) :
    (ContinuousLinearMap.rieszOpOfSesq A).IsFredholm :=
  (ContinuousLinearMap.isFredholm_rieszOpOfSesq_iff A).mpr <|
    isFredholm_continuousLinearMapOfBilin_of_garding hJ hC₀ fun w ↦ by
      rw [ContinuousLinearMap.flip_apply]; exact hA w

/-- **Fredholm index zero for physics/PDE-order Gårding forms.** -/
theorem index_rieszOpOfSesq_eq_zero_of_garding (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2) :
    (ContinuousLinearMap.rieszOpOfSesq A).index = 0 := by
  have hflip : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A.flip w w) + β * ‖J w‖ ^ 2 := fun w ↦ by
    rw [ContinuousLinearMap.flip_apply]; exact hA w
  rw [ContinuousLinearMap.rieszOpOfSesq_def,
    ContinuousLinearMap.index_adjoint _
      (isFredholm_continuousLinearMapOfBilin_of_garding hJ hC₀ hflip),
    index_continuousLinearMapOfBilin_eq_zero_of_garding hJ hC₀ hflip, neg_zero]

/-- **The kernel of a physics/PDE-order Gårding form is finite dimensional.** -/
theorem finiteDimensional_ker_of_garding_conjLinear (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2) :
    FiniteDimensional 𝕜 A.ker := by
  have := (isFredholm_rieszOpOfSesq_of_garding hJ hC₀ hA).finite_ker
  rwa [← ContinuousLinearMap.ker_rieszOpOfSesq A]

/-- **Compatibility condition for a physics/PDE-order Gårding form**: for any continuous
conjugate-linear functional `φ : V →L⋆[𝕜] 𝕜`, `∀ v, A u v = φ v` has a solution `u : V` if and
only if `φ` vanishes on `{w | ∀ v, A v w = 0}`. -/
theorem exists_forall_apply_eq_iff_of_garding_conjLinear (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2) (φ : V →L⋆[𝕜] 𝕜) :
    (∃ u : V, ∀ v : V, A u v = φ v) ↔ ∀ w : V, (∀ v : V, A v w = 0) → φ w = 0 := by
  refine ⟨fun ⟨u, hu⟩ w hw ↦ (hu w).symm.trans (hw u), fun hφ ↦ ?_⟩
  set R := (ContinuousLinearMap.rieszOpOfSesq A).range
  have : CompleteSpace R :=
    (isFredholm_rieszOpOfSesq_of_garding hJ hC₀ hA).isClosed_range.completeSpace_coe
  have hmem : ContinuousLinearMap.conjDualRep φ ∈ R := by
    rw [← R.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro w hw
    rw [ContinuousLinearMap.inner_conjDualRep]
    refine hφ w fun v ↦ ?_
    rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply]
    exact (Submodule.mem_orthogonal' R w).mp hw _ ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hmem
  rw [ContinuousLinearMap.coe_coe] at hu
  refine ⟨u, fun v ↦ ?_⟩
  rw [← ContinuousLinearMap.inner_rieszOpOfSesq_apply, hu, ContinuousLinearMap.inner_conjDualRep]

/-- **Continuous linear equivalence induced by a physics/PDE-order Gårding form with trivial
kernel**: upgrades `rieszOpOfSesq A` to `V ≃L[𝕜] V`. -/
def continuousLinearEquivOfGardingConjLinear (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0) : V ≃L[𝕜] V :=
  have hinv : (ContinuousLinearMap.rieszOpOfSesq A).IsInvertible :=
    (isFredholm_rieszOpOfSesq_of_garding hJ hC₀ hA).isInvertible_of_index_eq_zero
      (index_rieszOpOfSesq_eq_zero_of_garding hJ hC₀ hA) <| .inl <| by
        rw [ContinuousLinearMap.ker_rieszOpOfSesq]
        exact (Submodule.eq_bot_iff _).mpr fun u hu ↦ hker u fun v ↦ by
          rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
          rw [hu, zero_apply]
  have hbij := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp hinv
  ContinuousLinearEquiv.ofBijective (ContinuousLinearMap.rieszOpOfSesq A)
    (LinearMap.ker_eq_bot.mpr hbij.2.1) (LinearMap.range_eq_top.mpr hbij.2.2)

/-- Defining inner-product identity of `continuousLinearEquivOfGardingConjLinear`. -/
@[simp, grind =]
theorem inner_continuousLinearEquivOfGardingConjLinear_apply (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0) (u v : V) :
    ⟪v, continuousLinearEquivOfGardingConjLinear hJ hC₀ hA hker u⟫_𝕜 = A u v :=
  ContinuousLinearMap.inner_rieszOpOfSesq_apply A u v

/-- **Unique solvability of a physics/PDE-order Gårding form with trivial kernel**: for every
continuous conjugate-linear functional `φ : V →L⋆[𝕜] 𝕜`, there exists a unique `u : V` with
`∀ v, A u v = φ v`. -/
theorem existsUnique_forall_apply_eq_of_garding_conjLinear (hJ : IsCompactOperator J)
    (hC₀ : 0 < C₀) (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0) (φ : V →L⋆[𝕜] 𝕜) :
    ∃! u : V, ∀ v : V, A u v = φ v := by
  let e := continuousLinearEquivOfGardingConjLinear hJ hC₀ hA hker
  refine ⟨e.symm (ContinuousLinearMap.conjDualRep φ), fun v ↦ ?_,
    fun y hy ↦ sub_eq_zero.mp <| hker _ fun v ↦ ?_⟩
  · rw [← inner_continuousLinearEquivOfGardingConjLinear_apply hJ hC₀ hA hker,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.inner_conjDualRep]
  · rw [map_sub, sub_apply, hy v,
      ← inner_continuousLinearEquivOfGardingConjLinear_apply hJ hC₀ hA hker,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.inner_conjDualRep, sub_self]

end PDEOrderGarding

end InnerProductSpace

section CoupledProductGarding

namespace InnerProductSpace

variable {𝕜 V₁ V₂ H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂]
  [SeminormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [SeminormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- **Coupled product-Hilbert Gårding combination lemma**: given diagonal Gårding bounds on `V₁`
and `V₂` with constants `C₁, C₂ > 0` and compact maps `J₁ : V₁ →L[𝕜] H₁`, `J₂ : V₂ →L[𝕜] H₂`, any
coupled form `q : WithLp 2 (V₁ × V₂) → 𝕜` whose diagonal real part dominates
`Re (q₁ w.fst) + Re (q₂ w.snd)` up to a small principal-norm error `ε * ‖w‖ ^ 2`
(`ε < min C₁ C₂`) and a compact cross-term `M * ‖J₁ w.fst‖ * ‖J₂ w.snd‖` satisfies a Gårding
inequality on `WithLp 2 (V₁ × V₂)` with positive constant `min C₁ C₂ - ε` and compact map
`J₁.withLpProdMap 2 J₂`. -/
theorem garding_coupled_prod_of_bound
    {q₁ : V₁ → 𝕜} {q₂ : V₂ → 𝕜} {q : WithLp 2 (V₁ × V₂) → 𝕜}
    {J₁ : V₁ →L[𝕜] H₁} {J₂ : V₂ →L[𝕜] H₂} {C₁ C₂ β₁ β₂ ε M : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : ε < min C₁ C₂) (hM : 0 ≤ M)
    (hq₁ : ∀ u : V₁, C₁ * ‖u‖ ^ 2 ≤ RCLike.re (q₁ u) + β₁ * ‖J₁ u‖ ^ 2)
    (hq₂ : ∀ v : V₂, C₂ * ‖v‖ ^ 2 ≤ RCLike.re (q₂ v) + β₂ * ‖J₂ v‖ ^ 2)
    (hcouple : ∀ w : WithLp 2 (V₁ × V₂),
      RCLike.re (q₁ w.fst) + RCLike.re (q₂ w.snd) ≤
        RCLike.re (q w) + ε * ‖w‖ ^ 2 + M * ‖J₁ w.fst‖ * ‖J₂ w.snd‖) :
    0 < min C₁ C₂ - ε ∧
      ∀ w : WithLp 2 (V₁ × V₂),
        (min C₁ C₂ - ε) * ‖w‖ ^ 2 ≤
          RCLike.re (q w) + (max β₁ β₂ + M / 2) * ‖(J₁.withLpProdMap 2 J₂) w‖ ^ 2 := by
  refine ⟨sub_pos.mpr hε, fun w ↦ ?_⟩
  have hnorm : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
  have hJnorm : ‖(J₁.withLpProdMap 2 J₂) w‖ ^ 2 = ‖J₁ w.fst‖ ^ 2 + ‖J₂ w.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ContinuousLinearMap.withLpProdMap_apply]
    simp
  have hC : min C₁ C₂ * ‖w‖ ^ 2 ≤ C₁ * ‖w.fst‖ ^ 2 + C₂ * ‖w.snd‖ ^ 2 := by
    rw [hnorm, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) (sq_nonneg ‖w.fst‖))
      (mul_le_mul_of_nonneg_right (min_le_right C₁ C₂) (sq_nonneg ‖w.snd‖))
  have hβ : β₁ * ‖J₁ w.fst‖ ^ 2 + β₂ * ‖J₂ w.snd‖ ^ 2 ≤
      max β₁ β₂ * (‖J₁ w.fst‖ ^ 2 + ‖J₂ w.snd‖ ^ 2) := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left β₁ β₂) (sq_nonneg ‖J₁ w.fst‖))
      (mul_le_mul_of_nonneg_right (le_max_right β₁ β₂) (sq_nonneg ‖J₂ w.snd‖))
  have hyoung : M * ‖J₁ w.fst‖ * ‖J₂ w.snd‖ ≤
      (M / 2) * (‖J₁ w.fst‖ ^ 2 + ‖J₂ w.snd‖ ^ 2) := by
    have hsq : 0 ≤ (‖J₁ w.fst‖ - ‖J₂ w.snd‖) ^ 2 := sq_nonneg _
    nlinarith [hM, hsq]
  have h1 := hq₁ w.fst
  have h2 := hq₂ w.snd
  have hc := hcouple w
  have hmin : 0 < min C₁ C₂ := lt_min hC₁ hC₂
  rw [hJnorm]
  nlinarith

end InnerProductSpace

end CoupledProductGarding

section Witnesses

namespace InnerProductSpace

/-- Active positive Lax--Milgram witness on `ℂ`: the non-Hermitian sesquilinear form
`(u, v) ↦ (1 + I) * conj u * v` is coercive with constant `1` and satisfies `B ≠ B.sesqAdjoint`. -/
theorem exists_isSesqCoercive_nonHermitian_complex :
    ∃ B : ℂ →L⋆[ℂ] ℂ →L[ℂ] ℂ, B.IsSesqCoercive ∧ B ≠ B.sesqAdjoint := by
  let B : ℂ →L⋆[ℂ] ℂ →L[ℂ] ℂ := (1 + Complex.I) • innerSL ℂ
  refine ⟨B, ⟨1, one_pos, fun z ↦ ?_⟩, fun h ↦ ?_⟩
  · have hBzz : RCLike.re (B z z) = ‖z‖ ^ 2 := by
      have h1 : B z z = (1 + Complex.I) * ⟪z, z⟫_ℂ := rfl
      rw [h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, mul_comm, RCLike.re_ofReal_mul]
      change ‖z‖ ^ 2 * (1 + Complex.I).re = ‖z‖ ^ 2
      simp
    rw [hBzz, one_mul]
  · have h1 := DFunLike.congr_fun (DFunLike.congr_fun h 1) 1
    have hL : B 1 1 = 1 + Complex.I := by
      simp [B, innerSL_apply_apply]
    have hR : B.sesqAdjoint 1 1 = 1 - Complex.I := by
      rw [ContinuousLinearMap.sesqAdjoint_apply, hL, map_add, map_one, Complex.conj_I,
        sub_eq_add_neg]
    rw [hL, hR] at h1
    have him := congrArg Complex.im h1
    simp at him
    linarith

/-- Active positive Gårding witness on `EuclideanSpace ℂ (Fin 2)`: the indefinite form
`B u v = -conj (u 0) * v 0 + conj (u 1) * v 1` is NOT coercive (`¬ B.IsSesqCoercive`), yet
satisfies Gårding's inequality with compact `J = id` (`C₀ = 1`, `β = 2`) and has trivial kernel,
so `continuousLinearEquivOfGarding` produces a continuous linear equivalence. -/
theorem exists_garding_not_isSesqCoercive_equiv_complex :
    ∃ B : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ,
      ¬ B.IsSesqCoercive ∧
        (∀ w, (1 : ℝ) * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + (2 : ℝ) * ‖w‖ ^ 2) ∧
        (∀ u, (∀ v, B u v = 0) → u = 0) := by
  let p₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  let B : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    -(ContinuousLinearMap.toSesqForm p₀).comp p₀ + (ContinuousLinearMap.toSesqForm p₁).comp p₁
  have hBapply (u v : EuclideanSpace ℂ (Fin 2)) :
      B u v = -⟪u.ofLp 0, v.ofLp 0⟫_ℂ + ⟪u.ofLp 1, v.ofLp 1⟫_ℂ := by
    simp only [B, p₀, p₁, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply]
    rfl
  have hBself (w : EuclideanSpace ℂ (Fin 2)) :
      RCLike.re (B w w) = -(‖w.ofLp 0‖ ^ 2) + ‖w.ofLp 1‖ ^ 2 := by
    rw [hBapply w w, map_add, map_neg, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have hnorm (w : EuclideanSpace ℂ (Fin 2)) : ‖w‖ ^ 2 = ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro ⟨c, hc, hle⟩
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hce := hle e₀
    rw [hnorm, hBself] at hce
    simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, norm_zero] at hce
    linarith
  · intro w
    rw [hnorm, hBself]
    linarith [sq_nonneg ‖w.ofLp 0‖, sq_nonneg ‖w.ofLp 1‖]
  · intro u hu
    have h0 := hu (WithLp.toLp 2 ![1, 0])
    have h1 := hu (WithLp.toLp 2 ![0, 1])
    rw [hBapply] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_right, add_zero,
      zero_add, neg_zero] at h0 h1
    have hu0 : u.ofLp 0 = 0 := by
      have h' : ⟪u.ofLp 0, (1 : ℂ)⟫_ℂ = 0 := neg_eq_zero.mp h0
      simpa [RCLike.inner_apply] using h'
    have hu1 : u.ofLp 1 = 0 := by
      simpa [RCLike.inner_apply] using h1
    ext i
    fin_cases i
    · exact hu0
    · exact hu1

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: the rank-one projection form
`B u v = conj (u 1) * v 1` satisfies Gårding's inequality with compact `J = id` (`C₀ = 1`, `β = 1`)
and has nontrivial kernel, separating compatible functionals from an unsolvable functional `ℓ`. -/
theorem exists_garding_nontrivial_ker_complex :
    ∃ (B : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)
      (ℓ : StrongDual ℂ (EuclideanSpace ℂ (Fin 2))),
      (∀ w, (1 : ℝ) * ‖w‖ ^ 2 ≤ RCLike.re (B w w) + (1 : ℝ) * ‖w‖ ^ 2) ∧
      B.ker ≠ ⊥ ∧ ¬ ∃ u, ∀ v, B u v = ℓ v := by
  let p₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  let B : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    (ContinuousLinearMap.toSesqForm p₁).comp p₁
  refine ⟨B, p₀, ?_, ?_, ?_⟩
  · intro w
    have hB : RCLike.re (B w w) = ‖w.ofLp 1‖ ^ 2 := by
      change RCLike.re ⟪w.ofLp 1, w.ofLp 1⟫_ℂ = ‖w.ofLp 1‖ ^ 2
      exact inner_self_eq_norm_sq _
    rw [hB]
    linarith [sq_nonneg ‖w.ofLp 1‖]
  · intro hbot
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hmem : e₀ ∈ B.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      ext v
      simp [B, p₁, e₀]
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) hmem
    simp [e₀] at h0
  · rintro ⟨u, hu⟩
    have h0 := hu (WithLp.toLp 2 ![1, 0])
    simp [B, p₀, p₁] at h0

end InnerProductSpace

end Witnesses
