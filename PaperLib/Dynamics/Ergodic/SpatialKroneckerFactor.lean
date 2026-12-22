/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import PaperLib.Dynamics.Ergodic.AbelianKronecker
public import PaperLib.Topology.Algebra.Group.DenseGroupRotation

import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Spatial Kronecker Factors and Factor Conditional Expectations

This module develops the spatial realization of the Kronecker factor for ergodic measure-preserving
actions of topological additive abelian groups on probability spaces with separable $L^2$, together
with triviality of symmetric `Circle`-valued $2$-cocycles, character span density and orthogonality
on compact abelian groups, and `[0, 1]`-valued factor conditional expectations via Radon–Nikodym
differentiation. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.spatialEigenvalueSubgroup`: the subgroup of continuous characters
  `χ : PontryaginDual (Multiplicative G)` admitting a nonzero joint $L^2(\mu)$ Koopman
  eigenfunction.
* `MeasureTheory.factorCondExp`: conditional expectation of a `[0, 1]`-valued observable onto a
  measure-preserving factor, defined via the clamped Radon–Nikodym derivative of the pushforward
  density measure.

## Main results

* `MeasureTheory.exists_mul_inv_eq_of_isSymmCocycle_circle`: every symmetric `Circle`-valued
  $2$-cocycle on a commutative group is a coboundary, proved via the central extension on
  `Circle × Λ` and divisibility of `UnitAddCircle`.
* `MeasureTheory.countable_spatialEigenvalueSubgroup`,
  `MeasureTheory.exists_mul_circle_eigenfunctions`,
  `MeasureTheory.exists_spatialKroneckerFactor`: countability of `spatialEigenvalueSubgroup` on
  separable $L^2$, existence of a.e. multiplicative `Circle`-valued eigenfunctions, and spatial
  realization of the Kronecker factor as a dense-range rotation on `DiscreteDual Λ`.
* `MeasureTheory.continuousMap_span_dense_in_C`, `MeasureTheory.integral_haarCharacterCMap`:
  uniform density of continuous character spans in `C(K, ℂ)` and character orthogonality on
  `addHaarProb K`.
* `MeasureTheory.measurable_factorCondExp`, `MeasureTheory.factorCondExp_mem_Icc`,
  `MeasureTheory.integral_factorCondExp_mul`, `MeasureTheory.integral_factorCondExp`,
  `MeasureTheory.memLp_ofReal_factorCondExp`, `MeasureTheory.sub_factorCondExp_mem_orthogonal`:
  measurability, `[0, 1]` bounds, integral preservation, and orthogonal-projection characterization
  of `factorCondExp`.
* `MeasureTheory.ergodic_add_right_zmodTwo`,
  `MeasureTheory.signChar_mem_spatialEigenvalueSubgroup_zmodTwo`,
  `MeasureTheory.nontrivial_discreteDual_spatialEigenvalueSubgroup_zmodTwo`,
  `MeasureTheory.not_ergodic_id_zmodTwo`,
  `MeasureTheory.factorCondExp_indicator_one_zmodTwo_unit`: concrete `[Nontrivial]` and sharpness
  witnesses on `ZMod 2`.

## References

* M. Einsiedler and T. Ward, *Ergodic Theory*, Graduate Texts in Mathematics **259**, Springer,
  London, 2011, `doi:10.1007/978-0-85729-021-2`.
* E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs **101**,
  American Mathematical Society, Providence, RI, 2003, `doi:10.1090/surv/101`.
* B. Host and B. Kra, *Nilpotent Structures in Ergodic Theory*, Mathematical Surveys and
  Monographs **236**, American Mathematical Society, Providence, RI, 2018,
  `doi:10.1090/surv/236`.
* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).

## Tags

ergodic theory, Kronecker factor, Pontryagin dual, 2-cocycle, conditional expectation, Radon-Nikodym
-/

public section

noncomputable section

open Filter Finset Function Set TopologicalAddGroup TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise symmDiff Topology

namespace MeasureTheory

/-! ### 1. Symmetric 2-Cocycle Triviality in `Circle` -/

section SymmCocycle

private structure CircleCocycleExt {Λ : Type*} [CommGroup Λ] (c : Λ → Λ → Circle)
    (hsym : ∀ a b, c a b = c b a) (hcoc : ∀ a b d, c a b * c (a * b) d = c a (b * d) * c b d)
    where
  z : Circle
  a : Λ

@[ext]
private lemma CircleCocycleExt.ext {Λ : Type*} [CommGroup Λ] {c : Λ → Λ → Circle}
    {hsym : ∀ a b, c a b = c b a} {hcoc : ∀ a b d, c a b * c (a * b) d = c a (b * d) * c b d}
    {x y : CircleCocycleExt c hsym hcoc} (hz : x.z = y.z) (ha : x.a = y.a) : x = y := by
  cases x; cases y; cases hz; cases ha; rfl

private lemma symmCocycle_one_eq {Λ : Type*} [CommGroup Λ] (c : Λ → Λ → Circle)
    (hcoc : ∀ a b d, c a b * c (a * b) d = c a (b * d) * c b d) (b : Λ) : c 1 b = c 1 1 := by
  have h := hcoc 1 1 b; rw [one_mul, one_mul] at h; exact (mul_right_cancel h).symm

private instance {Λ : Type*} [CommGroup Λ] (c : Λ → Λ → Circle) (hsym : ∀ a b, c a b = c b a)
    (hcoc : ∀ a b d, c a b * c (a * b) d = c a (b * d) * c b d) :
    CommGroup (CircleCocycleExt c hsym hcoc) where
  mul x y := ⟨x.z * y.z * c x.a y.a, x.a * y.a⟩
  one := ⟨(c 1 1)⁻¹, 1⟩
  inv x := ⟨x.z⁻¹ * (c x.a x.a⁻¹)⁻¹ * (c 1 1)⁻¹, x.a⁻¹⟩
  mul_assoc x y w := CircleCocycleExt.ext (by
    change x.z * y.z * c x.a y.a * w.z * c (x.a * y.a) w.a =
      x.z * (y.z * w.z * c y.a w.a) * c x.a (y.a * w.a)
    calc x.z * y.z * c x.a y.a * w.z * c (x.a * y.a) w.a
        = x.z * y.z * w.z * (c x.a y.a * c (x.a * y.a) w.a) := by ac_rfl
      _ = x.z * y.z * w.z * (c x.a (y.a * w.a) * c y.a w.a) := by rw [hcoc]
      _ = x.z * (y.z * w.z * c y.a w.a) * c x.a (y.a * w.a) := by ac_rfl)
    (mul_assoc x.a y.a w.a)
  one_mul x := CircleCocycleExt.ext (by
    change (c 1 1)⁻¹ * x.z * c 1 x.a = x.z
    rw [symmCocycle_one_eq c hcoc x.a, mul_comm ((c 1 1)⁻¹) x.z, mul_assoc, inv_mul_cancel,
      mul_one]) (one_mul x.a)
  mul_one x := CircleCocycleExt.ext (by
    change x.z * (c 1 1)⁻¹ * c x.a 1 = x.z
    rw [hsym x.a 1, symmCocycle_one_eq c hcoc x.a, mul_assoc, inv_mul_cancel, mul_one])
    (mul_one x.a)
  inv_mul_cancel x := CircleCocycleExt.ext (by
    change x.z⁻¹ * (c x.a x.a⁻¹)⁻¹ * (c 1 1)⁻¹ * x.z * c x.a⁻¹ x.a = (c 1 1)⁻¹
    rw [hsym x.a⁻¹ x.a]
    calc x.z⁻¹ * (c x.a x.a⁻¹)⁻¹ * (c 1 1)⁻¹ * x.z * c x.a x.a⁻¹
        = (x.z⁻¹ * x.z) * ((c x.a x.a⁻¹)⁻¹ * c x.a x.a⁻¹) * (c 1 1)⁻¹ := by ac_rfl
      _ = (c 1 1)⁻¹ := by rw [inv_mul_cancel, inv_mul_cancel, mul_one, one_mul])
    (inv_mul_cancel x.a)
  mul_comm x y := CircleCocycleExt.ext (by
    change x.z * y.z * c x.a y.a = y.z * x.z * c y.a x.a
    rw [hsym x.a y.a, mul_comm x.z y.z]) (mul_comm x.a y.a)

/-- **Triviality of symmetric `Circle`-valued $2$-cocycles**: every symmetric $2$-cocycle
`c : Λ → Λ → Circle` on a commutative group `Λ` splits as
`c a b = α (a * b) * (α a)⁻¹ * (α b)⁻¹` for some `α : Λ → Circle`, proved via the central group
extension on `Circle × Λ` and divisibility of `UnitAddCircle`. -/
theorem exists_mul_inv_eq_of_isSymmCocycle_circle {Λ : Type*} [CommGroup Λ]
    (c : Λ → Λ → Circle) (hsym : ∀ a b, c a b = c b a)
    (hcoc : ∀ a b d, c a b * c (a * b) d = c a (b * d) * c b d) :
    ∃ α : Λ → Circle, ∀ a b, c a b = α (a * b) * (α a)⁻¹ * (α b)⁻¹ := by
  -- Step 1: Embed `Circle` into the abelian central extension `CircleCocycleExt`.
  let ι : Circle →* CircleCocycleExt c hsym hcoc :=
    { toFun := fun z ↦ ⟨z * (c 1 1)⁻¹, 1⟩
      map_one' := CircleCocycleExt.ext (one_mul _) rfl
      map_mul' := fun z₁ z₂ ↦ CircleCocycleExt.ext (by
        change (z₁ * z₂) * (c 1 1)⁻¹ = (z₁ * (c 1 1)⁻¹) * (z₂ * (c 1 1)⁻¹) * c 1 1
        calc z₁ * z₂ * (c 1 1)⁻¹ = z₁ * z₂ * (c 1 1)⁻¹ * ((c 1 1)⁻¹ * c 1 1) := by
              rw [inv_mul_cancel, mul_one]
          _ = z₁ * (c 1 1)⁻¹ * (z₂ * (c 1 1)⁻¹) * c 1 1 := by ac_rfl) (one_mul 1).symm }
  have hι_inj : Injective ι := fun _ _ h ↦ mul_right_cancel (congrArg CircleCocycleExt.z h)
  -- Step 2: Retract the extension onto `Circle` via divisibility of `UnitAddCircle`.
  let fAdd : Additive Circle →+ Additive (CircleCocycleExt c hsym hcoc) :=
    { toFun := fun x ↦ Additive.ofMul (ι (Additive.toMul x))
      map_zero' := by change Additive.ofMul (ι 1) = 0; rw [map_one]; rfl
      map_add' := fun x y ↦ by
        change Additive.ofMul (ι (Additive.toMul x * Additive.toMul y)) = _
        rw [map_mul]; rfl }
  have hf_inj : Injective fAdd :=
    fun _ _ h ↦ Additive.toMul.injective (hι_inj (Additive.ofMul.injective h))
  let χAdd : Additive Circle →+ UnitAddCircle :=
    unitAddCircleEquivAdditiveCircle.symm.toAddMonoidHom
  obtain ⟨ψAdd, hψAdd⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hf_inj χAdd
  let r : CircleCocycleExt c hsym hcoc →* Circle :=
    { toFun := fun x ↦ Additive.toMul (unitAddCircleEquivAdditiveCircle (ψAdd (Additive.ofMul x)))
      map_one' := by
        change Additive.toMul (unitAddCircleEquivAdditiveCircle (ψAdd 0)) = 1
        rw [map_zero, map_zero]; rfl
      map_mul' := fun x y ↦ by
        change Additive.toMul (unitAddCircleEquivAdditiveCircle
          (ψAdd (Additive.ofMul x + Additive.ofMul y))) = _
        rw [map_add, map_add]; rfl }
  have hr_ι (z : Circle) : r (ι z) = z := by
    have hcomp : ψAdd (fAdd (Additive.ofMul z)) = χAdd (Additive.ofMul z) :=
      DFunLike.congr_fun hψAdd (Additive.ofMul z)
    change Additive.toMul (unitAddCircleEquivAdditiveCircle (ψAdd (fAdd (Additive.ofMul z)))) = z
    rw [hcomp]
    exact congrArg Additive.toMul
      (unitAddCircleEquivAdditiveCircle.apply_symm_apply (Additive.ofMul z))
  -- Step 3: Set `α a := (r ⟨1, a⟩)⁻¹` and verify the coboundary identity.
  let α : Λ → Circle := fun a ↦ (r ⟨1, a⟩)⁻¹
  refine ⟨α, fun a b ↦ ?_⟩
  have hprod : (⟨1, a⟩ : CircleCocycleExt c hsym hcoc) * ⟨1, b⟩ = ι (c a b) * ⟨1, a * b⟩ :=
    CircleCocycleExt.ext (by
      change 1 * 1 * c a b = (c a b * (c 1 1)⁻¹) * 1 * c 1 (a * b)
      rw [symmCocycle_one_eq c hcoc (a * b), one_mul, one_mul, mul_one, mul_assoc, inv_mul_cancel,
        mul_one]) (by change a * b = 1 * (a * b); rw [one_mul])
  have hr_eq : r ⟨1, a⟩ * r ⟨1, b⟩ = c a b * r ⟨1, a * b⟩ := by
    rw [← map_mul, hprod, map_mul, hr_ι]
  dsimp only [α]
  calc c a b
      = (c a b * r ⟨1, a * b⟩) * (r ⟨1, a * b⟩)⁻¹ := by rw [mul_assoc, mul_inv_cancel, mul_one]
    _ = (r ⟨1, a⟩ * r ⟨1, b⟩) * (r ⟨1, a * b⟩)⁻¹ := by rw [← hr_eq]
    _ = (r ⟨1, a * b⟩)⁻¹ * (r ⟨1, a⟩)⁻¹⁻¹ * (r ⟨1, b⟩)⁻¹⁻¹ := by rw [inv_inv, inv_inv]; ac_rfl

end SymmCocycle

/-! ### 2. Spatial Kronecker Factor Realization -/

section ErgodicHelpers

private lemma integral_comp_mp {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)]

end ErgodicHelpers

section SpatialKronecker

/-- The **spatial eigenvalue subgroup** of an ergodic `G`-action `T` on a probability space
`(X, μ)`, consisting of all continuous characters `χ : PontryaginDual (Multiplicative G)`
admitting a nonzero `L²(μ)` joint eigenfunction for `Lp.compMeasurePreserving (T g)`.
Alias for `MeasureTheory.abelianEigenvalueSubgroup`. -/
abbrev spatialEigenvalueSubgroup := @abelianEigenvalueSubgroup

/-- Definitional unfolding of `MeasureTheory.spatialEigenvalueSubgroup`. -/
theorem spatialEigenvalueSubgroup_def {G X : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) :
    (spatialEigenvalueSubgroup T hT_mp hT_erg : Set (PontryaginDual (Multiplicative G))) =
      {χ | ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧ ∀ g : G,
        Lp.compMeasurePreserving (T g) (hT_mp g) v = (χ (Multiplicative.ofAdd g) : ℂ) • v} := by
  simpa only [koopmanOp_def, Lp.compMeasurePreservingₗᵢ_apply] using
    abelianEigenvalueSubgroup_def T hT_mp hT_erg

/-- Membership characterization for `MeasureTheory.spatialEigenvalueSubgroup`. -/
theorem mem_spatialEigenvalueSubgroup_iff {G X : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : G → X → X} {hT_mp : ∀ g, MeasurePreserving (T g) μ μ}
    {hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1} {χ : PontryaginDual (Multiplicative G)} :
    χ ∈ spatialEigenvalueSubgroup T hT_mp hT_erg ↔ ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧
      ∀ g : G, Lp.compMeasurePreserving (T g) (hT_mp g) v =
        (χ (Multiplicative.ofAdd g) : ℂ) • v := by
  simpa only [koopmanOp_def, Lp.compMeasurePreservingₗᵢ_apply] using
    mem_abelianEigenvalueSubgroup_iff (T := T) (hT_mp := hT_mp) (hT_erg := hT_erg) (χ := χ)

/-- On a probability space with separable `Lp ℂ 2 μ`, `spatialEigenvalueSubgroup` is countable. -/
theorem countable_spatialEigenvalueSubgroup {G X : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [SeparableSpace (Lp ℂ 2 μ)]
    {T : G → X → X} (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) : Countable (spatialEigenvalueSubgroup T hT_mp hT_erg) :=
  countable_abelianEigenvalueSubgroup hT_mp hT_erg

/-- **Multiplicative unit-modulus eigenfunctions**: for an ergodic measure-preserving `G`-action on
a probability space `(X, μ)`, there exists a family `e : Λ → X → Circle` on
`Λ := spatialEigenvalueSubgroup T hT_mp hT_erg` of measurable `Circle`-valued eigenfunctions that is
multiplicative and unital almost everywhere. -/
theorem exists_mul_circle_eigenfunctions {G X : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) :
    ∃ e : spatialEigenvalueSubgroup T hT_mp hT_erg → X → Circle,
      (∀ χ, Measurable (e χ)) ∧
      (∀ χ g, ∀ᵐ x ∂μ, e χ (T g x) = χ.val (Multiplicative.ofAdd g) * e χ x) ∧
      (∀ χ₁ χ₂, ∀ᵐ x ∂μ, e (χ₁ * χ₂) x = e χ₁ x * e χ₂ x) ∧ (∀ᵐ x ∂μ, e 1 x = 1) := by
  classical
  let Λ := spatialEigenvalueSubgroup T hT_mp hT_erg
  -- Step 1: Choose unit `L²` eigenvectors and measurable `Circle`-valued representatives `e₀ χ`.
  have hunit (χ : Λ) : ∃ w : Lp ℂ 2 μ, ‖w‖ = 1 ∧
      ∀ g : G, Lp.compMeasurePreserving (T g) (hT_mp g) w =
        (χ.val (Multiplicative.ofAdd g) : ℂ) • w := by
    obtain ⟨v, hv0, hv⟩ := mem_spatialEigenvalueSubgroup_iff.mp χ.property
    refine ⟨(‖v‖ : ℂ)⁻¹ • v, ?_, fun g ↦ ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    · rw [← Lp.compMeasurePreservingₗᵢ_apply ℂ (hT_mp g), map_smul,
        Lp.compMeasurePreservingₗᵢ_apply ℂ (hT_mp g), hv g, smul_comm]
  choose w hw_norm hw_eig using hunit
  let f : Λ → X → ℂ := fun χ ↦ (Lp.aestronglyMeasurable (w χ)).mk (w χ)
  have hf_meas (χ : Λ) : Measurable (f χ) :=
    (Lp.aestronglyMeasurable (w χ)).stronglyMeasurable_mk.measurable
  have hf_ae (χ : Λ) : (w χ : X → ℂ) =ᵐ[μ] f χ := (Lp.aestronglyMeasurable (w χ)).ae_eq_mk
  have hf_norm (χ : Λ) : ∀ᵐ x ∂μ, ‖f χ x‖ = 1 :=
    (ae_norm_eq_norm_of_koopman_eigenvector hT_mp hT_erg fun g ↦ by
      rw [koopmanOp_def, Lp.compMeasurePreservingₗᵢ_apply]; exact hw_eig χ g).mp
      ((hf_ae χ).mono fun x hfx hn ↦ by rw [← hfx, hn, hw_norm χ])
  let e₀ : Λ → X → Circle := fun χ x ↦
    if h : ‖f χ x‖ = 1 then ⟨f χ x, mem_sphere_zero_iff_norm.mpr h⟩ else 1
  have he₀_meas (χ : Λ) : Measurable (e₀ χ) := by
    have hcoe : (fun x ↦ (e₀ χ x : ℂ)) = fun x ↦ if ‖f χ x‖ = 1 then f χ x else 1 :=
      funext fun x ↦ by by_cases hx : ‖f χ x‖ = 1 <;> simp [e₀, hx]
    rw [Circle.measurable_iff, hcoe]
    exact Measurable.ite ((hf_meas χ).norm (measurableSet_singleton 1)) (hf_meas χ) measurable_const
  have he₀_ae (χ : Λ) : (fun x ↦ (e₀ χ x : ℂ)) =ᵐ[μ] f χ :=
    (hf_norm χ).mono fun x hx ↦ by
      change ((if h : ‖f χ x‖ = 1 then ⟨f χ x, mem_sphere_zero_iff_norm.mpr h⟩ else (1 : Circle) :
        Circle) : ℂ) = f χ x
      simp [hx]
  have he₀_eig (χ : Λ) (g : G) : ∀ᵐ x ∂μ, e₀ χ (T g x) =
      χ.val (Multiplicative.ofAdd g) * e₀ χ x := by
    filter_upwards [he₀_ae χ, (hT_mp g).quasiMeasurePreserving.ae_eq_comp (he₀_ae χ),
      hf_ae χ, (hT_mp g).quasiMeasurePreserving.ae_eq_comp (hf_ae χ),
      (Lp.coeFn_compMeasurePreserving (w χ) (hT_mp g)).symm.trans
        (hw_eig χ g ▸ Lp.coeFn_smul _ (w χ))] with x hx1 hxg hf1 hfg hcomp
    apply Circle.coe_injective
    dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hxg hfg hcomp
    rw [Circle.coe_mul, hxg, hx1, ← hfg, ← hf1, hcomp]
  -- Step 2: Extract the symmetric `Circle`-valued $2$-cocycle obstructing multiplicativity.
  have hex_c (χ₁ χ₂ : Λ) : ∃ c : Circle, ∀ᵐ x ∂μ, e₀ χ₁ x * e₀ χ₂ x = c * e₀ (χ₁ * χ₂) x := by
    let q : X → Circle := fun x ↦ e₀ χ₁ x * e₀ χ₂ x * (e₀ (χ₁ * χ₂) x)⁻¹
    have hq_meas : Measurable q := ((he₀_meas χ₁).mul (he₀_meas χ₂)).mul (he₀_meas (χ₁ * χ₂)).inv
    have hq_inv (g : G) : q ∘ T g =ᵐ[μ] q := by
      filter_upwards [he₀_eig χ₁ g, he₀_eig χ₂ g, he₀_eig (χ₁ * χ₂) g] with x h1 h2 h12
      dsimp only [Function.comp_apply, q]; rw [h1, h2, h12]
      change (χ₁.val (Multiplicative.ofAdd g) * e₀ χ₁ x) *
          (χ₂.val (Multiplicative.ofAdd g) * e₀ χ₂ x) *
          ((χ₁.val (Multiplicative.ofAdd g) * χ₂.val (Multiplicative.ofAdd g)) *
            e₀ (χ₁ * χ₂) x)⁻¹ = _
      rw [mul_inv, mul_inv]
      calc _ = (χ₁.val (Multiplicative.ofAdd g) * (χ₁.val (Multiplicative.ofAdd g))⁻¹) *
            (χ₂.val (Multiplicative.ofAdd g) * (χ₂.val (Multiplicative.ofAdd g))⁻¹) *
            (e₀ χ₁ x * e₀ χ₂ x * (e₀ (χ₁ * χ₂) x)⁻¹) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    obtain ⟨c, hc⟩ :=
      ae_eq_const_of_forall_comp_ae_eq hT_mp hT_erg hq_meas.aestronglyMeasurable hq_inv
    refine ⟨c, hc.mono fun x hx ↦ ?_⟩
    calc e₀ χ₁ x * e₀ χ₂ x = q x * e₀ (χ₁ * χ₂) x := by
          dsimp only [q]; rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = c * e₀ (χ₁ * χ₂) x := by rw [show q x = c from hx]
  choose c hc using hex_c
  have hsym (χ₁ χ₂ : Λ) : c χ₁ χ₂ = c χ₂ χ₁ := by
    obtain ⟨x, hx1, hx2⟩ := ((hc χ₁ χ₂).and (hc χ₂ χ₁)).exists
    exact mul_right_cancel (calc c χ₁ χ₂ * e₀ (χ₁ * χ₂) x = e₀ χ₁ x * e₀ χ₂ x := hx1.symm
      _ = e₀ χ₂ x * e₀ χ₁ x := mul_comm _ _
      _ = c χ₂ χ₁ * e₀ (χ₂ * χ₁) x := hx2
      _ = c χ₂ χ₁ * e₀ (χ₁ * χ₂) x := by rw [mul_comm χ₂ χ₁])
  have hcoc (χ₁ χ₂ χ₃ : Λ) : c χ₁ χ₂ * c (χ₁ * χ₂) χ₃ = c χ₁ (χ₂ * χ₃) * c χ₂ χ₃ := by
    obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ :=
      ((((hc χ₁ χ₂).and (hc (χ₁ * χ₂) χ₃)).and (hc χ₂ χ₃)).and (hc χ₁ (χ₂ * χ₃))).exists
    apply mul_right_cancel (b := e₀ (χ₁ * (χ₂ * χ₃)) x)
    calc (c χ₁ χ₂ * c (χ₁ * χ₂) χ₃) * e₀ (χ₁ * (χ₂ * χ₃)) x
        = c χ₁ χ₂ * (c (χ₁ * χ₂) χ₃ * e₀ ((χ₁ * χ₂) * χ₃) x) := by
          rw [mul_assoc χ₁ χ₂ χ₃]; ac_rfl
      _ = c χ₁ χ₂ * (e₀ (χ₁ * χ₂) x * e₀ χ₃ x) := by rw [hx2]
      _ = (c χ₁ χ₂ * e₀ (χ₁ * χ₂) x) * e₀ χ₃ x := by ac_rfl
      _ = (e₀ χ₁ x * e₀ χ₂ x) * e₀ χ₃ x := by rw [hx1]
      _ = e₀ χ₁ x * (c χ₂ χ₃ * e₀ (χ₂ * χ₃) x) := by rw [mul_assoc, hx3]
      _ = c χ₂ χ₃ * (e₀ χ₁ x * e₀ (χ₂ * χ₃) x) := by ac_rfl
      _ = c χ₂ χ₃ * (c χ₁ (χ₂ * χ₃) * e₀ (χ₁ * (χ₂ * χ₃)) x) := by rw [hx4]
      _ = (c χ₁ (χ₂ * χ₃) * c χ₂ χ₃) * e₀ (χ₁ * (χ₂ * χ₃)) x := by ac_rfl
  -- Step 3: Split `c` via `exists_mul_inv_eq_of_isSymmCocycle_circle` and rescale `e₀`.
  obtain ⟨α, hα⟩ := exists_mul_inv_eq_of_isSymmCocycle_circle c hsym hcoc
  let e : Λ → X → Circle := fun χ x ↦ α χ * e₀ χ x
  have hmul_e (χ₁ χ₂ : Λ) : ∀ᵐ x ∂μ, e (χ₁ * χ₂) x = e χ₁ x * e χ₂ x := by
    filter_upwards [hc χ₁ χ₂] with x hx
    dsimp only [e]
    calc α (χ₁ * χ₂) * e₀ (χ₁ * χ₂) x
        = α (χ₁ * χ₂) * (α χ₁ * (α χ₁)⁻¹) * (α χ₂ * (α χ₂)⁻¹) * e₀ (χ₁ * χ₂) x := by
          rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
      _ = (α χ₁ * α χ₂) * ((α (χ₁ * χ₂) * (α χ₁)⁻¹ * (α χ₂)⁻¹) * e₀ (χ₁ * χ₂) x) := by ac_rfl
      _ = (α χ₁ * e₀ χ₁ x) * (α χ₂ * e₀ χ₂ x) := by rw [← hα χ₁ χ₂, ← hx]; ac_rfl
  refine ⟨e, fun χ ↦ measurable_const.mul (he₀_meas χ), fun χ g ↦ ?_, hmul_e, ?_⟩
  · filter_upwards [he₀_eig χ g] with x hx; dsimp only [e]; rw [hx]; ac_rfl
  · filter_upwards [hmul_e 1 1] with x hx
    rw [one_mul] at hx; simpa [mul_assoc] using (congrArg (· * (e 1 x)⁻¹) hx).symm

/-- Density of the linear span of continuous characters `haarCharacterCMap` in `C(K, ℂ)` via
Peter–Weyl character separation and Stone–Weierstrass. -/
theorem continuousMap_span_dense_in_C {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] :
    (Submodule.span ℂ
      (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ)))
      ).topologicalClosure = ⊤ := by
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range (haarCharacterCMap : _ → C(K, ℂ)))
      star_mem' := by
        change Algebra.adjoin ℂ (Set.range haarCharacterCMap) ≤
          star (Algebra.adjoin ℂ (Set.range haarCharacterCMap))
        exact Algebra.adjoin_le fun _ ⟨γ, hγ⟩ ↦ hγ ▸ Algebra.subset_adjoin ⟨γ⁻¹,
          ContinuousMap.ext fun z ↦ by
            simp [haarCharacterCMap_apply, ← Circle.coe_inv_eq_conj]⟩ }
  have hA_span : Subalgebra.toSubmodule A.toSubalgebra =
      Submodule.span ℂ (Set.range (haarCharacterCMap : _ → C(K, ℂ))) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Subset.trans (fun x hx ↦ ?_) Submodule.subset_span
    refine Submonoid.closure_induction (fun _ ↦ id)
      ⟨1, ContinuousMap.ext fun z ↦ by simp [haarCharacterCMap_apply]⟩ ?_ hx
    rintro _ _ _ _ ⟨γ₁, rfl⟩ ⟨γ₂, rfl⟩
    exact ⟨γ₁ * γ₂, ContinuousMap.ext fun z ↦ by simp [haarCharacterCMap_apply, Circle.coe_mul]⟩
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun z₁ z₂ hne ↦ by
      have _ : T1Space (Multiplicative K) := inferInstanceAs (T1Space K)
      obtain ⟨χ, hχ⟩ := TopologicalGroup.exists_character_apply_ne_of_compactSpace
        (show Multiplicative.ofAdd z₁ ≠ Multiplicative.ofAdd z₂ from
          fun heq ↦ hne (Multiplicative.ofAdd.injective heq))
      let γ : PontryaginDual (Multiplicative K) := χ
      exact ⟨haarCharacterCMap γ, ⟨haarCharacterCMap γ, Algebra.subset_adjoin ⟨γ, rfl⟩, rfl⟩,
        fun heq ↦ hχ (Circle.coe_injective (by
          rw [haarCharacterCMap_apply, haarCharacterCMap_apply] at heq; exact heq))⟩
  ext f; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hmem : f ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hA_dense]; exact trivial
  change f ∈ closure (Subalgebra.toSubmodule A.toSubalgebra : Set C(K, ℂ)) at hmem
  rwa [hA_span] at hmem

/-- Character orthogonality integral on `addHaarProb K`: `∫ z, γ z = if γ = 1 then 1 else 0`. -/
theorem integral_haarCharacterCMap {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (γ : PontryaginDual (Multiplicative K)) :
    ∫ z, (γ (Multiplicative.ofAdd z) : ℂ) ∂(addHaarProb K) =
      @ite ℂ (γ = 1) (Classical.propDecidable _) 1 0 := by
  classical
  have heq : ∫ z, (γ (Multiplicative.ofAdd z) : ℂ) ∂(addHaarProb K) =
      star (haarFourierCoeff (haarCharacterCMap (1 : PontryaginDual (Multiplicative K))) γ) := by
    rw [haarFourierCoeff_def, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [haarCharacterCMap_apply, PontryaginDual.one_apply, Circle.coe_one, map_mul,
      map_one, one_mul, ← RCLike.star_def, star_star]
  rw [heq]; by_cases hγ : γ = 1
  · subst hγ; simp [haarFourierCoeff_char_self]
  · simp [hγ, haarFourierCoeff_char_of_ne (Ne.symm hγ)]

private lemma eq_addHaarProb_of_integral_char_eq {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsProbabilityMeasure μ] [μ.Regular]
    (hchar : ∀ γ : PontryaginDual (Multiplicative K),
      ∫ z, (γ (Multiplicative.ofAdd z) : ℂ) ∂μ =
        ∫ z, (γ (Multiplicative.ofAdd z) : ℂ) ∂(addHaarProb K)) : μ = addHaarProb K := by
  -- Step 1: Agree on finite linear combinations of continuous characters.
  have hspan : ∀ f ∈ Submodule.span ℂ
      (Set.range (haarCharacterCMap : PontryaginDual (Multiplicative K) → C(K, ℂ))),
      ∫ z, f z ∂μ = ∫ z, f z ∂(addHaarProb K) := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨γ, rfl⟩; simpa [haarCharacterCMap_apply] using hchar γ
    | zero => simp
    | add x y _ _ hx hy =>
      change ∫ z, (x z + y z) ∂μ = ∫ z, (x z + y z) ∂(addHaarProb K)
      rw [integral_add (x.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
        integral_add (x.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), hx, hy]
    | smul c x _ hx =>
      change ∫ z, (c • x z) ∂μ = ∫ z, (c • x z) ∂(addHaarProb K)
      rw [integral_smul, integral_smul, hx]
  -- Step 2: Extend equality to all of `C(K, ℂ)` by uniform approximation.
  have hcont (f : C(K, ℂ)) : ∫ z, f z ∂μ = ∫ z, f z ∂(addHaarProb K) := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have hmem : f ∈ closure (Submodule.span ℂ (Set.range (haarCharacterCMap :
        PontryaginDual (Multiplicative K) → C(K, ℂ))) : Set C(K, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, continuousMap_span_dense_in_C (K := K)]
      exact Submodule.mem_top
    obtain ⟨p, hp, hp_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hp_dist
    have hbound (ρ : Measure K) [IsProbabilityMeasure ρ] :
        ‖∫ z, f z ∂ρ - ∫ z, p z ∂ρ‖ ≤ ‖f - p‖ := by
      rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (p.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
        (ae_of_all _ fun z ↦ (f - p).norm_coe_le_norm z)).trans_eq (by simp))
    have h1 := hbound μ; have h2 := hbound (addHaarProb K)
    rw [hspan p hp] at h1
    calc dist (∫ z, f z ∂μ) (∫ z, f z ∂(addHaarProb K))
        ≤ dist (∫ z, f z ∂μ) (∫ z, p z ∂(addHaarProb K)) +
            dist (∫ z, p z ∂(addHaarProb K)) (∫ z, f z ∂(addHaarProb K)) := dist_triangle _ _ _
      _ = ‖∫ z, f z ∂μ - ∫ z, p z ∂(addHaarProb K)‖ +
            ‖∫ z, f z ∂(addHaarProb K) - ∫ z, p z ∂(addHaarProb K)‖ := by
          rw [dist_comm (∫ z, p z ∂(addHaarProb K)), dist_eq_norm, dist_eq_norm]
      _ ≤ ‖f - p‖ + ‖f - p‖ := add_le_add h1 h2
      _ ≤ ε := by linarith
  -- Step 3: Conclude `μ = addHaarProb K` via Riesz–Markov–Kakutani uniqueness.
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have hre := congrArg Complex.re
    (hcont ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩)
  change (∫ z, (f z : ℂ) ∂μ).re = (∫ z, (f z : ℂ) ∂(addHaarProb K)).re at hre
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- **Spatial Kronecker factor realization**: for an ergodic measure-preserving action `T` of a
topological abelian group `G` on a probability space `(X, μ)` with `[SeparableSpace (Lp ℂ 2 μ)]`,
setting `Λ := spatialEigenvalueSubgroup T hT_mp hT_erg`, there exists a measurable factor map
`π : X → DiscreteDual Λ` that pushes `μ` forward to `addHaarProb (DiscreteDual Λ)`, intertwines
`T g` with translation by `evalToDual Λ g` almost everywhere for each `g : G`, and has
`Lp.compMeasurePreservingₗᵢ ℂ π hπ_mp` range equal to the closed span of all joint Koopman
eigenvectors. -/
theorem exists_spatialKroneckerFactor {G X : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [SeparableSpace (Lp ℂ 2 μ)]
    {T : G → X → X} (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) :
    let Λ := spatialEigenvalueSubgroup T hT_mp hT_erg
    ∃ (π : X → DiscreteDual Λ)
      (hπ_mp : MeasurePreserving π μ (addHaarProb (DiscreteDual Λ))),
      Countable Λ ∧ Measurable π ∧
      (∀ g : G, ∀ᵐ x ∂μ, π (T g x) = π x + evalToDual Λ g) ∧
      LinearMap.range (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ π hπ_mp).toLinearMap =
        (Submodule.span ℂ {v : Lp ℂ 2 μ | ∃ χ : PontryaginDual (Multiplicative G),
          ∀ g : G, Lp.compMeasurePreserving (T g) (hT_mp g) v =
            (χ (Multiplicative.ofAdd g) : ℂ) • v}).topologicalClosure := by
  classical
  -- Step 1: Extract multiplicative eigenfunctions and their full-measure locus `S₀`.
  let Λ := spatialEigenvalueSubgroup T hT_mp hT_erg
  have hΛ_count : Countable Λ := countable_spatialEigenvalueSubgroup hT_mp hT_erg
  obtain ⟨e, he_meas, he_eig, he_mul, he_one⟩ := exists_mul_circle_eigenfunctions hT_mp hT_erg
  let S₀ : Set X :=
    {x : X | e 1 x = 1} ∩ ⋂ χ₁ : Λ, ⋂ χ₂ : Λ, {x : X | e (χ₁ * χ₂) x = e χ₁ x * e χ₂ x}
  have hS₀_meas : MeasurableSet S₀ := by
    refine (MeasurableSet.preimage (measurableSet_singleton 1) (he_meas 1)).inter ?_
    exact MeasurableSet.iInter fun χ₁ ↦ MeasurableSet.iInter fun χ₂ ↦
      measurableSet_eq_fun (he_meas (χ₁ * χ₂)) ((he_meas χ₁).mul (he_meas χ₂))
  have hS₀_ae : ∀ᵐ x ∂μ, x ∈ S₀ := by
    rw [ae_iff]; change μ S₀ᶜ = 0
    rw [show S₀ᶜ = {x : X | e 1 x ≠ 1} ∪
        ⋃ χ₁ : Λ, ⋃ χ₂ : Λ, {x : X | e (χ₁ * χ₂) x ≠ e χ₁ x * e χ₂ x} by ext x; simp [S₀]]
    exact measure_union_null (ae_iff.mp he_one) (measure_iUnion_null fun χ₁ ↦
      measure_iUnion_null fun χ₂ ↦ ae_iff.mp (he_mul χ₁ χ₂))
  -- Step 2: Assemble the measurable factor map `π : X → DiscreteDual Λ`.
  let π : X → DiscreteDual Λ := fun x ↦
    if hx : x ∈ S₀ then DiscreteDual.mk
      { toFun := fun χ ↦ e χ x
        map_one' := hx.1
        map_mul' := fun χ₁ χ₂ ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hx.2 χ₁) χ₂ }
    else 0
  have hπ_eval (χ : Λ) (x : X) : π x χ = if x ∈ S₀ then e χ x else 1 := by
    by_cases hx : x ∈ S₀ <;> simp [π, hx, DiscreteDual.mk_apply, DiscreteDual.zero_apply]
  have hπ_meas : Measurable π := by
    have hce := DiscreteDual.isClosedEmbedding_coeFn (Λ := Λ)
    have hme := hce.isEmbedding.measurableEmbedding hce.isClosed_range.measurableSet
    rw [← hme.measurable_comp_iff, measurable_pi_iff]
    intro χ
    change Measurable fun x ↦ π x χ
    rw [show (fun x ↦ π x χ) = fun x ↦ if x ∈ S₀ then e χ x else 1 from funext (hπ_eval χ)]
    exact Measurable.ite hS₀_meas (he_meas χ) measurable_const
  -- Step 3: Identify `Measure.map π μ` with `addHaarProb (DiscreteDual Λ)` via characters.
  have hπ_map_eq : Measure.map π μ = addHaarProb (DiscreteDual Λ) := by
    have _ : IsProbabilityMeasure (Measure.map π μ) :=
      ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have _ : (Measure.map π μ).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    refine eq_addHaarProb_of_integral_char_eq fun γ ↦ ?_
    obtain ⟨χ, rfl⟩ := surjective_evalChar Λ γ
    have h_ae : (fun x ↦ ((evalChar Λ χ (Multiplicative.ofAdd (π x)) : Circle) : ℂ)) =ᵐ[μ]
        fun x ↦ ((e χ x : Circle) : ℂ) := hS₀_ae.mono fun x hx ↦
      congrArg (fun z : Circle ↦ (z : ℂ)) (by
        rw [evalChar_apply, toAdd_ofAdd, hπ_eval χ x,
          ite_eq_left_iff.mpr (fun h ↦ absurd hx h)])
    have hint_char : Continuous (fun z : DiscreteDual Λ ↦
        ((evalChar Λ χ (Multiplicative.ofAdd z) : Circle) : ℂ)) := by
      rw [show (fun z : DiscreteDual Λ ↦ ((evalChar Λ χ (Multiplicative.ofAdd z) : Circle) : ℂ)) =
        haarCharacterCMap (evalChar Λ χ) from funext fun z ↦ (haarCharacterCMap_apply _ z).symm]
      exact (haarCharacterCMap (evalChar Λ χ)).continuous
    have hL : ∫ z, ((evalChar Λ χ (Multiplicative.ofAdd z) : Circle) : ℂ) ∂(Measure.map π μ) =
        ∫ x, ((e χ x : Circle) : ℂ) ∂μ := by
      rw [integral_map hπ_meas.aemeasurable hint_char.aestronglyMeasurable]
      exact integral_congr_ae h_ae
    rw [hL, integral_haarCharacterCMap]
    by_cases hχ : χ = 1
    · subst hχ; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (evalChar_one Λ) h)]
      have h1_ae : (fun x ↦ ((e 1 x : Circle) : ℂ)) =ᵐ[μ] fun _ ↦ (1 : ℂ) :=
        he_one.mono fun x hx ↦ by dsimp only; rw [hx, Circle.coe_one]
      rw [integral_congr_ae h1_ae, integral_const, probReal_univ, one_smul]
    · have heval_ne : evalChar Λ χ ≠ 1 :=
        fun h ↦ hχ ((injective_evalChar Λ) (h.trans (evalChar_one Λ).symm))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heval_ne)]
      have hne1 : χ.val ≠ 1 := fun h ↦ hχ (Subtype.ext h)
      obtain ⟨g, hg⟩ : ∃ g : G, χ.val (Multiplicative.ofAdd g) ≠ 1 := by
        by_contra! hall; exact hne1 (PontryaginDual.ext fun g ↦ hall g.toAdd)
      have hshift : ∫ x, ((e χ x : Circle) : ℂ) ∂μ =
          (χ.val (Multiplicative.ofAdd g) : ℂ) * ∫ x, ((e χ x : Circle) : ℂ) ∂μ := by
        calc ∫ x, ((e χ x : Circle) : ℂ) ∂μ
            = ∫ x, ((e χ (T g x) : Circle) : ℂ) ∂μ :=
              (integral_comp_mp (hT_mp g)
                (Circle.measurable_coe.comp (he_meas χ)).aestronglyMeasurable).symm
          _ = ∫ x, (χ.val (Multiplicative.ofAdd g) : ℂ) * ((e χ x : Circle) : ℂ) ∂μ :=
              integral_congr_ae ((he_eig χ g).mono fun x hx ↦ by
                dsimp only; rw [hx, Circle.coe_mul])
          _ = _ := integral_const_mul _ _
      exact (mul_eq_zero.mp (by linear_combination -hshift :
        ((χ.val (Multiplicative.ofAdd g) : ℂ) - 1) * ∫ x, ((e χ x : Circle) : ℂ) ∂μ =
            0)).resolve_left
        (sub_ne_zero.mpr fun h ↦ hg (Circle.coe_injective (by simpa using h)))
  have hπ_mp : MeasurePreserving π μ (addHaarProb (DiscreteDual Λ)) := ⟨hπ_meas, hπ_map_eq⟩
  -- Step 4: Verify almost-everywhere `G`-equivariance of `π`.
  have hπ_equivar (g : G) : ∀ᵐ x ∂μ, π (T g x) = π x + evalToDual Λ g := by
    have he_all : ∀ᵐ x ∂μ, ∀ χ : Λ, e χ (T g x) = χ.val (Multiplicative.ofAdd g) * e χ x :=
      ae_all_iff.mpr fun χ ↦ he_eig χ g
    filter_upwards [hS₀_ae, (hT_mp g).quasiMeasurePreserving.ae hS₀_ae, he_all] with x hx hgx hge
    refine DiscreteDual.ext fun χ ↦ ?_
    rw [DiscreteDual.add_apply, evalToDual_apply, hπ_eval χ (T g x),
      ite_eq_left_iff.mpr (fun h ↦ absurd hgx h), hπ_eval χ x,
      ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hge χ, mul_comm]
  -- Step 5: Show that the pullback range equals the closed span of joint Koopman eigenvectors.
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ π hπ_mp
  let K_sub := LinearMap.range U.toLinearMap
  let E_sub : Submodule ℂ (Lp ℂ 2 μ) := (Submodule.span ℂ
    {v : Lp ℂ 2 μ | ∃ χ : PontryaginDual (Multiplicative G), ∀ g : G,
      Lp.compMeasurePreserving (T g) (hT_mp g) v = (χ (Multiplicative.ofAdd g) : ℂ) • v}
    ).topologicalClosure
  have hK_closed : IsClosed (K_sub : Set (Lp ℂ 2 μ)) := by
    change IsClosed (Set.range U); exact U.isometry.isClosedEmbedding.isClosed_range
  have he_mem (χ : Λ) : MemLp (fun x ↦ ((e χ x : Circle) : ℂ)) 2 μ :=
    MemLp.of_bound (Circle.measurable_coe.comp (he_meas χ)).aestronglyMeasurable 1
      (ae_of_all μ fun x ↦ by rw [Circle.norm_coe])
  have he_Lp_eq (χ : Λ) : U (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ)) =
      (he_mem χ).toLp (fun x ↦ ((e χ x : Circle) : ℂ)) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ)) hπ_mp,
      hπ_mp.quasiMeasurePreserving.ae_eq_comp (coeFn_haarCharacterBasis (evalChar Λ χ)),
      hS₀_ae, (he_mem χ).coeFn_toLp] with x h1 h2 hxS h4
    have h1' : (U (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ)) : X → ℂ) x =
        (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ)) (π x) := h1
    have h2' : (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ)) (π x) =
        haarCharacterCMap (evalChar Λ χ) (π x) := h2
    have h_ev : ((π x χ : Circle) : ℂ) = ((e χ x : Circle) : ℂ) :=
      congrArg (fun z : Circle ↦ (z : ℂ))
        (by rw [hπ_eval χ x, ite_eq_left_iff.mpr (fun h ↦ absurd hxS h)])
    rw [h1', h2', haarCharacterCMap_apply, evalChar_apply, toAdd_ofAdd, h_ev, h4]
  have he_Lp_eig (χ : Λ) (g : G) :
      Lp.compMeasurePreserving (T g) (hT_mp g)
          (U (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ))) =
        (χ.val (Multiplicative.ofAdd g) : ℂ) •
          U (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ)) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (U (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ))) (hT_mp g),
      (hT_mp g).quasiMeasurePreserving.ae_eq_comp ((he_Lp_eq χ).symm ▸ (he_mem χ).coeFn_toLp),
      Lp.coeFn_smul (χ.val (Multiplicative.ofAdd g) : ℂ)
        (U (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ χ))),
      (he_Lp_eq χ).symm ▸ (he_mem χ).coeFn_toLp, he_eig χ g] with x h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, h5, Circle.coe_mul]
  have hrange_eq : K_sub = E_sub := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      have hf_cl : f ∈ closure (Submodule.span ℂ
          (Set.range (haarCharacterBasis (DiscreteDual Λ))) :
          Set (Lp ℂ 2 (addHaarProb (DiscreteDual Λ)))) := by
        rw [← Submodule.topologicalClosure_coe, (haarCharacterBasis (DiscreteDual Λ)).dense_span]
        exact Submodule.mem_top
      have himg : U.toContinuousLinearMap ''
          (Submodule.span ℂ (Set.range (haarCharacterBasis (DiscreteDual Λ))) :
            Set (Lp ℂ 2 (addHaarProb (DiscreteDual Λ)))) ⊆ (E_sub : Set (Lp ℂ 2 μ)) := by
        rintro _ ⟨w, hw, rfl⟩
        induction hw using Submodule.span_induction with
        | mem _ hmem =>
          rcases hmem with ⟨γ, rfl⟩; obtain ⟨χ, rfl⟩ := surjective_evalChar Λ γ
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ.val, he_Lp_eig χ⟩)
        | zero => simp [E_sub.zero_mem]
        | add a b _ _ ha hb =>
          change U.toContinuousLinearMap (a + b) ∈ E_sub; rw [map_add]; exact E_sub.add_mem ha hb
        | smul c a _ ha =>
          change U.toContinuousLinearMap (c • a) ∈ E_sub; rw [map_smul]; exact E_sub.smul_mem c ha
      exact (Submodule.isClosed_topologicalClosure _).closure_subset_iff.mpr himg
        (image_closure_subset_closure_image U.toContinuousLinearMap.continuous ⟨f, hf_cl, rfl⟩)
    · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hK_closed
      rintro v ⟨χ, hv⟩
      by_cases hv0 : v = 0
      · rw [hv0]; exact K_sub.zero_mem
      · let ξ : Λ := ⟨χ, mem_spatialEigenvalueSubgroup_iff.mpr ⟨v, hv0, hv⟩⟩
        have hne0 : U (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ξ)) ≠ 0 := fun h0 ↦ by
          have hnorm := U.norm_map (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ξ))
          rw [h0, norm_zero] at hnorm
          linarith [(haarCharacterBasis (DiscreteDual Λ)).orthonormal.1 (evalChar Λ ξ)]
        obtain ⟨c, hc⟩ := exists_smul_of_koopman_eigenvector hT_mp hT_erg hne0
          (fun g ↦ by rw [koopmanOp_def, Lp.compMeasurePreservingₗᵢ_apply]; exact he_Lp_eig ξ g)
          (fun g ↦ by rw [koopmanOp_def, Lp.compMeasurePreservingₗᵢ_apply]; exact hv g)
        rw [hc]; exact ⟨c • haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ξ), map_smul U c _⟩
  exact ⟨π, hπ_mp, hΛ_count, hπ_meas, hπ_equivar, hrange_eq⟩

end SpatialKronecker

/-! ### 3. Factor Conditional Expectation -/

section FactorCondExp

variable {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]

/-- Conditional expectation of a `[0, 1]`-valued function `f : X → ℝ` onto a factor space `(K, ν)`
along `π : X → K`, defined via the Radon–Nikodym derivative of
`Measure.map π (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))` with respect to `ν`, clamped to
`[0, 1]`. -/
def factorCondExp (π : X → K) (μ : Measure X) (ν : Measure K) (f : X → ℝ) (z : K) : ℝ :=
  min 1 ((Measure.map π (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))).rnDeriv ν z).toReal

/-- Definitional unfolding of `MeasureTheory.factorCondExp`. -/
theorem factorCondExp_def (π : X → K) (μ : Measure X) (ν : Measure K) (f : X → ℝ) (z : K) :
    factorCondExp π μ ν f z =
      min 1 ((Measure.map π (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))).rnDeriv ν z).toReal :=
  by rw [factorCondExp]

/-- `factorCondExp π μ ν f` is measurable. -/
@[fun_prop]
theorem measurable_factorCondExp (π : X → K) (μ : Measure X) (ν : Measure K) (f : X → ℝ) :
    Measurable (factorCondExp π μ ν f) := by
  rw [show factorCondExp π μ ν f = fun z ↦
    min 1 ((Measure.map π (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))).rnDeriv ν z).toReal
    from funext (factorCondExp_def π μ ν f)]
  exact measurable_const.min (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))

/-- `factorCondExp π μ ν f` is everywhere nonnegative. -/
@[simp]
theorem factorCondExp_nonneg (π : X → K) (μ : Measure X) (ν : Measure K) (f : X → ℝ) (z : K) :
    0 ≤ factorCondExp π μ ν f z := by
  rw [factorCondExp_def]; exact le_min zero_le_one ENNReal.toReal_nonneg

/-- `factorCondExp π μ ν f` is everywhere at most `1`. -/
@[simp]
theorem factorCondExp_le_one (π : X → K) (μ : Measure X) (ν : Measure K) (f : X → ℝ) (z : K) :
    factorCondExp π μ ν f z ≤ 1 := by
  rw [factorCondExp_def]; exact min_le_left _ _

/-- `factorCondExp π μ ν f` takes values everywhere in `Set.Icc 0 1`. -/
theorem factorCondExp_mem_Icc (π : X → K) (μ : Measure X) (ν : Measure K) (f : X → ℝ) (z : K) :
    factorCondExp π μ ν f z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨factorCondExp_nonneg π μ ν f z, factorCondExp_le_one π μ ν f z⟩

private lemma withDensity_ofReal_le_self {μ : Measure X} {f : X → ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≤ μ := by
  have h1 : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≤ μ.withDensity 1 :=
    withDensity_mono (ae_of_all μ fun x ↦ ENNReal.ofReal_le_one.mpr (hf_mem x).2)
  rwa [withDensity_one] at h1

private lemma factorCondExp_ae_eq_rnDeriv {μ : Measure X} {ν : Measure K}
    [IsFiniteMeasure ν] {π : X → K} (hπ : MeasurePreserving π μ ν)
    {f : X → ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    factorCondExp π μ ν f =ᵐ[ν] fun z ↦
      ((Measure.map π (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))).rnDeriv ν z).toReal := by
  have hle : Measure.map π (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ≤ ν := by
    rw [← hπ.map_eq]; exact Measure.map_mono (withDensity_ofReal_le_self hf_mem) hπ.measurable
  filter_upwards [Measure.rnDeriv_le_one_of_le hle] with z hz
  have hz1 : (Measure.map π (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))).rnDeriv ν z ≤ 1 := hz
  rw [factorCondExp_def, min_eq_right (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hz1)]

/-- Integration against any `ν`-integrable `h : K → ℂ` is preserved by `factorCondExp π μ ν f`. -/
theorem integral_factorCondExp_mul {μ : Measure X} {ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : X → K} (hπ : MeasurePreserving π μ ν)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {h : K → ℂ} (hh : Integrable h ν) :
    ∫ z, (factorCondExp π μ ν f z : ℂ) * h z ∂ν = ∫ x, (f x : ℂ) * h (π x) ∂μ := by
  let μf := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hle : Measure.map π μf ≤ ν := by
    rw [← hπ.map_eq]; exact Measure.map_mono (withDensity_ofReal_le_self hf_mem) hπ.measurable
  have _ : IsFiniteMeasure μf := isFiniteMeasure_of_le μ (withDensity_ofReal_le_self hf_mem)
  have _ : IsFiniteMeasure (Measure.map π μf) := isFiniteMeasure_of_le ν hle
  have hae : (fun z ↦ (factorCondExp π μ ν f z : ℂ) * h z) =ᵐ[ν]
      fun z ↦ ((Measure.map π μf).rnDeriv ν z).toReal • h z :=
    (factorCondExp_ae_eq_rnDeriv hπ hf_mem).mono fun z hz ↦ by
      dsimp only; rw [hz, Complex.real_smul]
  rw [integral_congr_ae hae, integral_rnDeriv_smul (Measure.absolutelyContinuous_of_le hle),
    integral_map hπ.measurable.aemeasurable (hh.mono_measure hle).aestronglyMeasurable]
  change ∫ x, h (π x) ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp hf_meas) (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all μ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hf_mem x).1, Complex.real_smul])

/-- `factorCondExp π μ ν f` preserves the total integral:
`∫ z, factorCondExp π μ ν f z ∂ν = ∫ x, f x ∂μ`. -/
theorem integral_factorCondExp {μ : Measure X} {ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : X → K} (hπ : MeasurePreserving π μ ν)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z, factorCondExp π μ ν f z ∂ν = ∫ x, f x ∂μ := by
  have hC := integral_factorCondExp_mul hπ hf_meas hf_mem (h := fun _ ↦ (1 : ℂ))
    (integrable_const (1 : ℂ))
  have hre := congrArg Complex.re hC
  simpa [integral_complex_ofReal] using hre

/-- Membership of `z ↦ (factorCondExp π μ ν f z : ℂ)` in `Lp ℂ 2 ν` on a finite measure space. -/
theorem memLp_ofReal_factorCondExp (π : X → K) (μ : Measure X) (ν : Measure K)
    [IsFiniteMeasure ν] (f : X → ℝ) :
    MemLp (fun z ↦ (factorCondExp π μ ν f z : ℂ)) 2 ν :=
  MemLp.of_bound
    (Complex.measurable_ofReal.comp (measurable_factorCondExp π μ ν f)).aestronglyMeasurable 1
    (ae_of_all ν fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (factorCondExp_nonneg π μ ν f z)]
      exact factorCondExp_le_one π μ ν f z)

/-- **Orthogonal projection property of `factorCondExp`**: if `uf, v : Lp ℂ 2 μ` represent
`x ↦ (f x : ℂ)` and `x ↦ (factorCondExp π μ ν f (π x) : ℂ)` respectively, then `uf - v` is
orthogonal to the range of `Lp.compMeasurePreservingₗᵢ ℂ π hπ`. -/
theorem sub_factorCondExp_mem_orthogonal {μ : Measure X} {ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : X → K} (hπ : MeasurePreserving π μ ν)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {uf v : Lp ℂ 2 μ} (huf : ⇑uf =ᵐ[μ] fun x ↦ (f x : ℂ))
    (hv : ⇑v =ᵐ[μ] fun x ↦ (factorCondExp π μ ν f (π x) : ℂ)) :
    uf - v ∈
      (LinearMap.range (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ π hπ).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨w₀, rfl⟩
  change ⟪Lp.compMeasurePreserving π hπ w₀, uf - v⟫_ℂ = 0
  rw [inner_sub_right, sub_eq_zero]
  have hw₀_int : Integrable (fun z ↦ star (w₀ z)) ν :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp ((Lp.memLp w₀).integrable one_le_two)
  have h1 : ⟪Lp.compMeasurePreserving π hπ w₀, uf⟫_ℂ = ∫ x, (f x : ℂ) * star (w₀ (π x)) ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving w₀ hπ, huf] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx1
    rw [hx1, hx2, RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  have h2 : ⟪Lp.compMeasurePreserving π hπ w₀, v⟫_ℂ =
      ∫ z, (factorCondExp π μ ν f z : ℂ) * star (w₀ z) ∂ν := by
    have haesm : AEStronglyMeasurable (fun z ↦ (factorCondExp π μ ν f z : ℂ) * star (w₀ z)) ν :=
      (Complex.measurable_ofReal.comp (measurable_factorCondExp π μ ν f)
        ).aestronglyMeasurable.mul hw₀_int.aestronglyMeasurable
    rw [L2.inner_def, ← integral_comp_mp hπ haesm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving w₀ hπ, hv] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx1
    rw [hx1, hx2, RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  rw [h1, h2]; exact (integral_factorCondExp_mul hπ hf_meas hf_mem hw₀_int).symm

end FactorCondExp

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `ZMod 2` -/

section ZModTwoWitnesses

/-- The right-translation action `fun g x ↦ x + g` of `ZMod 2` on `(ZMod 2, addHaarProb (ZMod 2))`
is measure-preserving and ergodic. -/
theorem ergodic_add_right_zmodTwo :
    (∀ g : ZMod 2, MeasurePreserving (fun x : ZMod 2 ↦ x + g)
      (addHaarProb (ZMod 2)) (addHaarProb (ZMod 2))) ∧
    (∀ E : Set (ZMod 2), MeasurableSet E →
      (∀ g : ZMod 2, addHaarProb (ZMod 2) (((fun x : ZMod 2 ↦ x + g) ⁻¹' E) ∆ E) = 0) →
      addHaarProb (ZMod 2) E = 0 ∨ addHaarProb (ZMod 2) E = 1) := by
  refine ⟨fun g ↦ measurePreserving_add_right (addHaarProb (ZMod 2)) g, fun E _ hE ↦ ?_⟩
  have h1 := hE 1
  have h01 : (0 : ZMod 2) ∈ E ↔ (1 : ZMod 2) ∈ E := by
    by_contra hne
    have hmem : (0 : ZMod 2) ∈ ((fun x : ZMod 2 ↦ x + 1) ⁻¹' E) ∆ E := by
      by_cases h0 : (0 : ZMod 2) ∈ E
      · have h1n : (1 : ZMod 2) ∉ E := fun h ↦ hne ⟨fun _ ↦ h, fun _ ↦ h0⟩
        exact Or.inr ⟨h0, by simpa using h1n⟩
      · have h1y : (1 : ZMod 2) ∈ E := by
          by_contra h1n; exact hne ⟨fun h ↦ absurd h h0, fun h ↦ absurd h h1n⟩
        exact Or.inl ⟨by simpa using h1y, h0⟩
    have hle := measure_mono (μ := addHaarProb (ZMod 2)) (Set.singleton_subset_iff.mpr hmem)
    rw [h1, addHaarProb_singleton_zmodTwo, nonpos_iff_eq_zero] at hle; norm_num at hle
  by_cases h0 : (0 : ZMod 2) ∈ E
  · right
    have huniv : E = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      fin_cases x
      · exact h0
      · exact h01.mp h0
    rw [huniv, measure_univ]
  · left
    have hempty : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ↦ by
      fin_cases x
      · exact h0
      · exact fun h1E ↦ h0 (h01.mpr h1E)
    rw [hempty, measure_empty]

/-- Positive `[Nontrivial]` witness: `signCharZModTwo` belongs to `spatialEigenvalueSubgroup` for
the ergodic translation action on `ZMod 2`. -/
theorem signChar_mem_spatialEigenvalueSubgroup_zmodTwo :
    signCharZModTwo ∈ spatialEigenvalueSubgroup (fun (g x : ZMod 2) ↦ x + g)
      ergodic_add_right_zmodTwo.1 ergodic_add_right_zmodTwo.2 := by
  rw [mem_spatialEigenvalueSubgroup_iff]
  let v := ContinuousMap.toLp 2 (addHaarProb (ZMod 2)) ℂ (haarCharacterCMap signCharZModTwo)
  refine ⟨v, fun hv0 ↦ ?_, fun g ↦ Lp.ext ?_⟩
  · have hnorm := (haarCharacterBasis (ZMod 2)).orthonormal.1 signCharZModTwo
    rw [haarCharacterBasis_apply] at hnorm; change ‖v‖ = 1 at hnorm
    rw [hv0, norm_zero] at hnorm; norm_num at hnorm
  · filter_upwards [Lp.coeFn_compMeasurePreserving v (ergodic_add_right_zmodTwo.1 g),
      (ergodic_add_right_zmodTwo.1 g).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb (ZMod 2))
          (haarCharacterCMap signCharZModTwo)),
      Lp.coeFn_smul (signCharZModTwo (Multiplicative.ofAdd g) : ℂ) v,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb (ZMod 2))
        (haarCharacterCMap signCharZModTwo)]
      with x h1 h2 h3 h4
    dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, haarCharacterCMap_apply, haarCharacterCMap_apply, add_comm,
      ofAdd_add, map_mul, Circle.coe_mul, mul_comm]

/-- Positive `[Nontrivial]` spatial Kronecker factor witness: `DiscreteDual` of the eigenvalue
subgroup for the ergodic translation action on `ZMod 2` is nontrivial. -/
theorem nontrivial_discreteDual_spatialEigenvalueSubgroup_zmodTwo :
    Nontrivial (DiscreteDual (spatialEigenvalueSubgroup (fun (g x : ZMod 2) ↦ x + g)
      ergodic_add_right_zmodTwo.1 ergodic_add_right_zmodTwo.2)) := by
  have _ : Nontrivial (spatialEigenvalueSubgroup (fun (g x : ZMod 2) ↦ x + g)
      ergodic_add_right_zmodTwo.1 ergodic_add_right_zmodTwo.2) :=
    ⟨⟨⟨signCharZModTwo, signChar_mem_spatialEigenvalueSubgroup_zmodTwo⟩, 1,
      fun h ↦ signCharZModTwo_ne_one (congrArg Subtype.val h)⟩⟩
  infer_instance

/-- Negative ergodicity witness on `ZMod 2`: the trivial action `fun _ x ↦ x` on
`(ZMod 2, addHaarProb (ZMod 2))` fails ergodicity because `{0}` is invariant of measure `1 / 2`. -/
theorem not_ergodic_id_zmodTwo :
    ¬ (∀ E : Set (ZMod 2), MeasurableSet E →
      (∀ g : ZMod 2,
        addHaarProb (ZMod 2) (((fun (_ : ZMod 2) (x : ZMod 2) ↦ x) g ⁻¹' E) ∆ E) = 0) →
      addHaarProb (ZMod 2) E = 0 ∨ addHaarProb (ZMod 2) E = 1) := by
  intro herg
  rcases herg {(0 : ZMod 2)} (MeasurableSet.singleton 0) (fun _ ↦ by simp) with h | h <;>
    · rw [addHaarProb_singleton_zmodTwo] at h; norm_num at h

/-- Concrete `[Nontrivial]` witness for `factorCondExp`: collapsing `ZMod 2` with
`addHaarProb (ZMod 2)` onto `Unit` with `Measure.dirac ()` averages `{(1 : ZMod 2)}.indicator 1`
to `1 / 2`. -/
theorem factorCondExp_indicator_one_zmodTwo_unit :
    factorCondExp (fun _ : ZMod 2 ↦ ()) (addHaarProb (ZMod 2)) (Measure.dirac ())
      (({(1 : ZMod 2)} : Set (ZMod 2)).indicator (1 : ZMod 2 → ℝ)) () = 1 / 2 := by
  have hmp : MeasurePreserving (fun _ : ZMod 2 ↦ ()) (addHaarProb (ZMod 2)) (Measure.dirac ()) :=
    ⟨measurable_const, by
      ext s hs; rw [Measure.map_apply measurable_const hs]; by_cases h : () ∈ s <;> simp [h]⟩
  have h1 : ∀ x : ZMod 2,
      (({(1 : ZMod 2)} : Set (ZMod 2)).indicator (1 : ZMod 2 → ℝ)) x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ by by_cases hx : x = 1 <;> simp [hx]
  have hmeas : Measurable (({(1 : ZMod 2)} : Set (ZMod 2)).indicator (1 : ZMod 2 → ℝ)) :=
    measurable_one.indicator (MeasurableSet.singleton 1)
  have hint := integral_factorCondExp hmp hmeas h1
  rw [integral_dirac, integral_indicator_one (MeasurableSet.singleton 1),
    measureReal_def, addHaarProb_singleton_zmodTwo] at hint
  simpa using hint

end ZModTwoWitnesses

end MeasureTheory

end
