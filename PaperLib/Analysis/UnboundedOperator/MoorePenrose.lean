/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.UnboundedOperator.ClosedRange
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Moore–Penrose Pseudoinverse of Closed Densely Defined Unbounded Operators

This module develops the Moore–Penrose generalized inverse `T.moorePenrose : H₂ →ₗ.[𝕜] H₁` for a
closed, densely defined partial linear map `T : H₁ →ₗ.[𝕜] H₂` between Hilbert spaces over any
`RCLike` scalar field `𝕜` (covering both `ℝ` and `ℂ`).

For a closed operator `T : H₁ →ₗ.[𝕜] H₂`, the kernel `T.ker` is a closed subspace of `H₁`, so the
domain splits orthogonally as `T.domain = T.ker ⊔ T.carrier` where `T.carrier := T.domain ⊓ T.kerᗮ`.
Restricting `T` to `T.carrier` yields a linear bijection
`T.carrierEquivRange : T.carrier ≃ₗ[𝕜] PaperLib.LinearPMap.range T`.
When `T` is closed and densely defined, its Moore–Penrose pseudoinverse `T.moorePenrose` is defined
on the dense subspace `PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ ≤ H₂` by
projecting onto `PaperLib.LinearPMap.range T` along `(PaperLib.LinearPMap.range T)ᗮ` (via
`(PaperLib.LinearPMap.range T).topologicalClosure.starProjection`) and applying
`(T.carrierEquivRange hT).symm`.

## Main declarations

* `LinearPMap.carrier`, `LinearPMap.carrier_def`, `LinearPMap.mem_carrier`,
  `LinearPMap.carrier_le_domain`, `LinearPMap.carrier_le_ker_orthogonal`,
  `LinearPMap.disjoint_ker_carrier`, `LinearPMap.sup_ker_carrier_eq_domain`,
  `LinearPMap.orthogonal_carrier_eq_ker`,
  `LinearPMap.topologicalClosure_carrier_eq_orthogonal_ker`: the reduced domain carrier
  `D(T) ⊓ ker(T)ᗮ` and orthogonal decomposition `D(T) = ker(T) ⊔ (D(T) ⊓ ker(T)ᗮ)`.
* `LinearPMap.carrierEquivRange`, `LinearPMap.carrierEquivRange_apply`,
  `LinearPMap.apply_carrierEquivRange_symm`, `LinearPMap.carrierEquivRange_symm_apply_eq`: linear
  isomorphism from `D(T) ⊓ ker(T)ᗮ` onto `ran(T)` for closed `T`.
* `LinearPMap.starProjection_topologicalClosure_range_mem_range`, `LinearPMap.moorePenrose`,
  `LinearPMap.moorePenrose_eq_bot_of_not`, `LinearPMap.moorePenrose_domain_eq`,
  `LinearPMap.mem_moorePenrose_domain_iff`, `LinearPMap.dense_moorePenrose_domain`,
  `LinearPMap.moorePenrose_apply_mem_carrier`, `LinearPMap.moorePenrose_apply_mem_domain`,
  `LinearPMap.moorePenrose_apply_of_mem_orthogonal_range`,
  `LinearPMap.moorePenrose_apply_apply_mem_carrier`: definition on `ran(T) ⊔ ran(T)ᗮ` and basic
  evaluation laws.
* `LinearPMap.apply_moorePenrose_eq_starProjection`, `LinearPMap.apply_moorePenrose_of_mem_range`,
  `LinearPMap.moorePenrose_apply_apply`, `LinearPMap.moorePenrose_apply_apply_moorePenrose`,
  `LinearPMap.ker_moorePenrose_eq`, `LinearPMap.range_moorePenrose_eq`,
  `LinearPMap.eq_moorePenrose_of_domain_eq`: defining projection equations, kernel and range
  identifications, and uniqueness characterization.
* `LinearPMap.mem_moorePenrose_graph_iff`, `LinearPMap.isClosed_moorePenrose`,
  `LinearPMap.moorePenrose_moorePenrose`, `LinearPMap.mem_adjoint_moorePenrose_domain_iff`,
  `LinearPMap.adjoint_moorePenrose_apply_adjoint`,
  `LinearPMap.adjoint_moorePenrose_apply_of_mem_ker`, `LinearPMap.moorePenrose_adjoint`:
  closedness of `T⁺`, involutivity `(T⁺)⁺ = T`, and adjoint commutation `(T†)⁺ = (T⁺)†`.
* `LinearPMap.moorePenrose_domain_eq_top_of_isClosed_range`, `LinearPMap.moorePenroseCLM`,
  `LinearPMap.moorePenroseCLM_apply`, `LinearPMap.moorePenroseCLM_toPMap_top`,
  `LinearPMap.moorePenrose_eq_toPMap_top_of_isClosed_range_of_ker_eq_bot`,
  `LinearPMap.moorePenrose_eq_toPMap_top_of_bijective`, `LinearPMap.toPMap_top_moorePenrose_eq`:
  boundedness when `ran(T)` is closed and coincidence with two-sided bounded inverses and
  `ContinuousLinearMap.moorePenrose`.
* `LinearPMap.isLeastSquares_moorePenrose`, `LinearPMap.norm_moorePenrose_le_of_isLeastSquares`,
  `LinearPMap.eq_moorePenrose_of_isLeastSquares_of_norm_le`: minimal-norm least-squares
  characterization of `T⁺ y` for `y ∈ ran(T) ⊔ ran(T)ᗮ`.
* `LinearPMap.exists_moorePenrose_rankOne_euclideanSpace`: nontrivial witness on
  `EuclideanSpace 𝕜 (Fin 2)`.

## References

* A. Ben-Israel, T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  CMS Books in Mathematics, Springer (2003), Chapter 9.
* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer (1996),
  Section 2.1.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Chapter 5.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 1.
* S. H. Kulkarni, G. Ramesh, *Spectral representation of absolutely minimum attaining unbounded
  normal operators*, arXiv:2201.11556 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace LinearPMap

section OrthogonalHelpers

private lemma submodule_inf_orthogonal_eq_bot {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E) :
    K ⊓ Kᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx.1 hx.2)

private lemma submodule_orthogonal_sup_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (U V : Submodule 𝕜 E) :
    (U ⊔ V)ᗮ = Uᗮ ⊓ Vᗮ := by
  ext w
  simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
  refine ⟨fun hw ↦ ⟨fun u hu ↦ hw u (Submodule.mem_sup_left hu),
      fun v hv ↦ hw v (Submodule.mem_sup_right hv)⟩, ?_⟩
  rintro ⟨hwU, hwV⟩ z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  rw [inner_add_left, hwU u hu, hwV v hv, add_zero]

private lemma submodule_orthogonal_top_eq_bot {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    (⊤ : Submodule 𝕜 E)ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp (hx x Submodule.mem_top)

private lemma submodule_orthogonal_bot_eq_top {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    (⊥ : Submodule 𝕜 E)ᗮ = ⊤ := by
  rw [eq_top_iff]
  intro x _ y hy
  rw [(Submodule.mem_bot 𝕜).mp hy, inner_zero_left]

private lemma starProjection_eq_zero_of_mem_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] {y : E} (hy : y ∈ Kᗮ) :
    K.starProjection y = 0 :=
  Submodule.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa only [sub_zero] using hy)

private lemma mem_orthogonal_of_starProjection_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] {y : E} (hy : K.starProjection y = 0) :
    y ∈ Kᗮ := by
  have h := K.sub_starProjection_mem_orthogonal y
  rwa [hy, sub_zero] at h

end OrthogonalHelpers

/-! ### Orthogonal domain carrier and bijection onto the range -/

section Carrier

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [AddCommGroup H₂] [Module 𝕜 H₂]

/-- The reduced domain carrier `D(T) ⊓ ker(T)ᗮ` of a partial linear map `T : H₁ →ₗ.[𝕜] H₂`. -/
def carrier (T : H₁ →ₗ.[𝕜] H₂) : Submodule 𝕜 H₁ :=
  T.domain ⊓ T.kerᗮ

/-- Definitional unfolding of `LinearPMap.carrier`. -/
theorem carrier_def (T : H₁ →ₗ.[𝕜] H₂) : T.carrier = T.domain ⊓ T.kerᗮ :=
  rfl

/-- Membership in `T.carrier` means lying in both `T.domain` and `T.kerᗮ`. -/
@[simp, grind =]
theorem mem_carrier {T : H₁ →ₗ.[𝕜] H₂} {x : H₁} :
    x ∈ T.carrier ↔ x ∈ T.domain ∧ x ∈ T.kerᗮ :=
  Submodule.mem_inf

/-- The reduced carrier `T.carrier` is contained in `T.domain`. -/
theorem carrier_le_domain (T : H₁ →ₗ.[𝕜] H₂) : T.carrier ≤ T.domain :=
  inf_le_left

/-- The reduced carrier `T.carrier` is contained in `T.kerᗮ`. -/
theorem carrier_le_ker_orthogonal (T : H₁ →ₗ.[𝕜] H₂) : T.carrier ≤ T.kerᗮ :=
  inf_le_right

/-- The kernel `T.ker` and the reduced carrier `T.carrier` are disjoint. -/
theorem disjoint_ker_carrier (T : H₁ →ₗ.[𝕜] H₂) : Disjoint T.ker T.carrier := by
  rw [Submodule.disjoint_def]
  intro x hxker hxcar
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxker hxcar.2)

end Carrier

section ClosedCarrier

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- For a closed partial linear map `T : H₁ →ₗ.[𝕜] H₂`, the domain decomposes orthogonally as
`T.ker ⊔ T.carrier = T.domain`. -/
theorem sup_ker_carrier_eq_domain {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) :
    T.ker ⊔ T.carrier = T.domain := by
  refine le_antisymm (sup_le ker_le_domain (carrier_le_domain T)) fun x hx ↦ ?_
  have : CompleteSpace T.ker := hT.isClosed_ker.completeSpace_coe
  let u : H₁ := T.ker.starProjection x
  let v : H₁ := x - u
  have hu : u ∈ T.ker := T.ker.starProjection_apply_mem x
  have hv_dom : v ∈ T.domain := T.domain.sub_mem hx (ker_le_domain hu)
  have hv_orth : v ∈ T.kerᗮ := T.ker.sub_starProjection_mem_orthogonal x
  have hv : v ∈ T.carrier := ⟨hv_dom, hv_orth⟩
  have hsum : u + v = x := add_sub_cancel u x
  rw [← hsum]
  exact Submodule.add_mem_sup hu hv

/-- For a closed densely defined operator `T : H₁ →ₗ.[𝕜] H₂`, the orthogonal complement of
`T.carrier` equals `T.ker`. -/
theorem orthogonal_carrier_eq_ker {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.carrierᗮ = T.ker := by
  have : CompleteSpace T.ker := hcl.isClosed_ker.completeSpace_coe
  refine le_antisymm ?_ ?_
  · intro z hz
    let u : H₁ := T.ker.starProjection z
    let w : H₁ := z - u
    have hu_ker : u ∈ T.ker := T.ker.starProjection_apply_mem z
    have hu_car_orth : u ∈ T.carrierᗮ := by
      have hsub : T.ker ≤ T.carrierᗮ := by
        rw [← T.ker.orthogonal_orthogonal]
        exact Submodule.orthogonal_le (carrier_le_ker_orthogonal T)
      exact hsub hu_ker
    have hw_car_orth : w ∈ T.carrierᗮ := T.carrierᗮ.sub_mem hz hu_car_orth
    have hw_ker_orth : w ∈ T.kerᗮ := T.ker.sub_starProjection_mem_orthogonal z
    have hw_dom_orth : w ∈ T.domainᗮ := by
      rw [← sup_ker_carrier_eq_domain hcl, submodule_orthogonal_sup_eq]
      exact ⟨hw_ker_orth, hw_car_orth⟩
    have hdom_orth_bot : T.domainᗮ = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.mp
        (Submodule.dense_iff_topologicalClosure_eq_top.mp hd)
    have hw0 : w = 0 := by rwa [hdom_orth_bot, Submodule.mem_bot] at hw_dom_orth
    have hzu : z = u := sub_eq_zero.mp hw0
    rwa [hzu]
  · rw [← T.ker.orthogonal_orthogonal]
    exact Submodule.orthogonal_le (carrier_le_ker_orthogonal T)

/-- For a closed densely defined operator `T : H₁ →ₗ.[𝕜] H₂`, the topological closure of
`T.carrier` equals `T.kerᗮ`. -/
theorem topologicalClosure_carrier_eq_orthogonal_ker {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.carrier.topologicalClosure = T.kerᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_carrier_eq_ker hcl hd]

/-- Restricting a closed partial linear map `T : H₁ →ₗ.[𝕜] H₂` to `T.carrier = T.domain ⊓ T.kerᗮ`
gives a linear isomorphism `T.carrier ≃ₗ[𝕜] PaperLib.LinearPMap.range T`. -/
def carrierEquivRange {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) :
    T.carrier ≃ₗ[𝕜] PaperLib.LinearPMap.range T :=
  LinearEquiv.ofBijective
    { toFun := fun (x : T.carrier) ↦
        ⟨T ⟨(x : H₁), x.property.1⟩, PaperLib.LinearPMap.apply_mem_range T ⟨(x : H₁), x.property.1⟩⟩
      map_add' := fun (x y : T.carrier) ↦
        Subtype.ext (map_add T ⟨(x : H₁), x.property.1⟩ ⟨(y : H₁), y.property.1⟩)
      map_smul' := fun c (x : T.carrier) ↦ Subtype.ext (map_smul T c ⟨(x : H₁), x.property.1⟩) }
    ⟨fun (x y : T.carrier) hxy ↦ by
      have hdiff0 : T ⟨(x : H₁) - (y : H₁), T.domain.sub_mem x.property.1 y.property.1⟩ = 0 := by
        have hsub : (⟨(x : H₁) - (y : H₁), T.domain.sub_mem x.property.1 y.property.1⟩ : T.domain) =
            ⟨(x : H₁), x.property.1⟩ - ⟨(y : H₁), y.property.1⟩ := rfl
        rw [hsub, map_sub, sub_eq_zero]
        exact congrArg Subtype.val hxy
      have hker : (x : H₁) - (y : H₁) ∈ T.ker :=
        mem_ker_iff.mpr ⟨⟨(x : H₁) -
            (y : H₁), T.domain.sub_mem x.property.1 y.property.1⟩, rfl, hdiff0⟩
      have hcar : (x : H₁) - (y : H₁) ∈ T.carrier := T.carrier.sub_mem x.property y.property
      have h0 : (x : H₁) - (y : H₁) = 0 :=
        Submodule.disjoint_def.mp (disjoint_ker_carrier T) ((x : H₁) - (y : H₁)) hker hcar
      exact Subtype.ext (sub_eq_zero.mp h0),
     fun (y : PaperLib.LinearPMap.range T) ↦ by
      obtain ⟨x, hx⟩ := PaperLib.LinearPMap.mem_range.mp y.property
      have hx_sup : (x : H₁) ∈ T.ker ⊔ T.carrier := by
        rw [sup_ker_carrier_eq_domain hT]; exact x.property
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx_sup
      have hu0 : T ⟨u, ker_le_domain hu⟩ = 0 := coe_mem_ker_iff.mp hu
      have hx_split : x = ⟨u, ker_le_domain hu⟩ + ⟨v, hv.1⟩ := Subtype.ext huv.symm
      refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
      change T ⟨v, hv.1⟩ = (y : H₂)
      rw [← hx, hx_split, map_add, hu0, zero_add]⟩

/-- Evaluation of `T.carrierEquivRange hT` agrees with `T`. -/
@[simp, grind =]
theorem carrierEquivRange_apply {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (x : T.carrier) :
    (T.carrierEquivRange hT x : H₂) = T ⟨(x : H₁), x.property.1⟩ :=
  rfl

/-- Applying `T` to `(T.carrierEquivRange hT).symm y` recovers `(y : H₂)`. -/
@[simp, grind =]
theorem apply_carrierEquivRange_symm {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed)
    (y : PaperLib.LinearPMap.range T) :
    T ⟨((T.carrierEquivRange hT).symm y : H₁), ((T.carrierEquivRange hT).symm y).property.1⟩ =
      (y : H₂) := by
  rw [← carrierEquivRange_apply hT]
  exact congrArg Subtype.val ((T.carrierEquivRange hT).apply_symm_apply y)

/-- Left-inverse property of `(T.carrierEquivRange hT).symm` on `T.carrier`. -/
@[simp, grind =]
theorem carrierEquivRange_symm_apply_eq {T : H₁ →ₗ.[𝕜] H₂} (hT : T.IsClosed) (x : T.carrier) :
    (T.carrierEquivRange hT).symm ⟨T ⟨(x : H₁), x.property.1⟩, PaperLib.LinearPMap.apply_mem_range
        T _⟩ =
      x := by
  have h : (⟨T ⟨(x : H₁), x.property.1⟩, PaperLib.LinearPMap.apply_mem_range T _⟩ :
      PaperLib.LinearPMap.range T) = T.carrierEquivRange hT x :=
    Subtype.ext (carrierEquivRange_apply hT x).symm
  rw [h]
  exact (T.carrierEquivRange hT).symm_apply_apply x

end ClosedCarrier

/-! ### Definition and basic properties of the unbounded Moore–Penrose inverse -/

section MoorePenroseDef

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

private lemma orthogonal_topologicalClosure_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] (K : Submodule 𝕜 E) :
    K.topologicalClosureᗮ = Kᗮ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Kᗮ.orthogonal_orthogonal]

omit [CompleteSpace H₁] in
/-- For any `y ∈ PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ`, the orthogonal
projection of `y` onto `(PaperLib.LinearPMap.range T).topologicalClosure` lies in
`PaperLib.LinearPMap.range T`. -/
theorem starProjection_topologicalClosure_range_mem_range {T : H₁ →ₗ.[𝕜] H₂}
    {y : H₂} (hy : y ∈ PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ) :
    (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y ∈
      PaperLib.LinearPMap.range T := by
  obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
  have hz_clos : z ∈ (PaperLib.LinearPMap.range T).topologicalClosureᗮ := by
    rwa [orthogonal_topologicalClosure_eq]
  have hproj : (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (r + z) = r :=
    Submodule.eq_starProjection_of_mem_orthogonal'
      ((PaperLib.LinearPMap.range T).le_topologicalClosure hr) hz_clos rfl
  rw [hproj]
  exact hr

/-- The **Moore–Penrose pseudoinverse** `T.moorePenrose : H₂ →ₗ.[𝕜] H₁` of a closed, densely
defined partial linear map `T : H₁ →ₗ.[𝕜] H₂` between Hilbert spaces, defined on
`PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ` by orthogonal projection onto
`PaperLib.LinearPMap.range T` followed by `(T.carrierEquivRange hT).symm` (and defaulting to `⊥`
when `T` is not closed and densely defined). -/
def moorePenrose (T : H₁ →ₗ.[𝕜] H₂) : H₂ →ₗ.[𝕜] H₁ :=
  @dite _ (T.IsClosed ∧ Dense (T.domain : Set H₁)) (Classical.propDecidable _)
    (fun h ↦
      let projRange :
          (PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ : Submodule 𝕜 H₂) →ₗ[𝕜]
            PaperLib.LinearPMap.range T :=
        ((PaperLib.LinearPMap.range T).topologicalClosure.starProjection.toLinearMap.domRestrict
          (PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ)).codRestrict
            (PaperLib.LinearPMap.range T)
          fun y ↦ starProjection_topologicalClosure_range_mem_range y.property
      { domain := PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ
        toFun := T.carrier.subtype ∘ₗ ((T.carrierEquivRange h.1).symm.toLinearMap ∘ₗ projRange) })
    (fun _ ↦ ⊥)

/-- Outside the closed densely defined case, `T.moorePenrose` defaults to `⊥`. -/
theorem moorePenrose_eq_bot_of_not {T : H₁ →ₗ.[𝕜] H₂}
    (h : ¬(T.IsClosed ∧ Dense (T.domain : Set H₁))) : T.moorePenrose = ⊥ := by
  simp [moorePenrose, h]

/-- For a closed densely defined operator `T : H₁ →ₗ.[𝕜] H₂`, the domain of `T.moorePenrose` is
`PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ`. -/
theorem moorePenrose_domain_eq {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.moorePenrose.domain = PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ := by
  simp [moorePenrose, hcl, hd]

/-- Membership criterion for the domain of `T.moorePenrose` when `T` is closed and densely
defined. -/
theorem mem_moorePenrose_domain_iff {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {y : H₂} :
    y ∈ T.moorePenrose.domain ↔
      y ∈ PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ := by
  rw [moorePenrose_domain_eq hcl hd]

private lemma moorePenrose_apply_eq_aux {T : H₁ →ₗ.[𝕜] H₂}
    (h : T.IsClosed ∧ Dense (T.domain : Set H₁)) (y : T.moorePenrose.domain) :
    T.moorePenrose y =
      ((T.carrierEquivRange h.1).symm
        ⟨(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂),
          starProjection_topologicalClosure_range_mem_range
            ((mem_moorePenrose_domain_iff h.1 h.2).mp y.property)⟩ : T.carrier) := by
  have hgen : ∀ (S : H₂ →ₗ.[𝕜] H₁)
      (hS : S =
        { domain := PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ
          toFun := T.carrier.subtype ∘ₗ ((T.carrierEquivRange h.1).symm.toLinearMap ∘ₗ
            ((PaperLib.LinearPMap.range T).topologicalClosure.starProjection.toLinearMap.domRestrict
              (PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ)).codRestrict
                (PaperLib.LinearPMap.range T)
              fun z ↦ starProjection_topologicalClosure_range_mem_range z.property) })
      (y : S.domain),
      S y = ((T.carrierEquivRange h.1).symm
        ⟨(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂),
          starProjection_topologicalClosure_range_mem_range (hS ▸ y.property)⟩ : T.carrier) := by
    rintro S rfl y
    rfl
  exact hgen T.moorePenrose (by simp [moorePenrose, h]) y

/-- For a closed densely defined operator `T : H₁ →ₗ.[𝕜] H₂`, the domain of `T.moorePenrose` is
dense in `H₂`. -/
theorem dense_moorePenrose_domain {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : Dense (T.moorePenrose.domain : Set H₂) := by
  rw [moorePenrose_domain_eq hcl hd, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, submodule_orthogonal_sup_eq]
  exact submodule_inf_orthogonal_eq_bot (PaperLib.LinearPMap.range T)ᗮ

/-- Every value `T.moorePenrose y` (`y : T.moorePenrose.domain`) lies in
`T.carrier = D(T) ⊓ ker(T)ᗮ`. -/
theorem moorePenrose_apply_mem_carrier (T : H₁ →ₗ.[𝕜] H₂) (y : T.moorePenrose.domain) :
    T.moorePenrose y ∈ T.carrier := by
  by_cases h : T.IsClosed ∧ Dense (T.domain : Set H₁)
  · rw [moorePenrose_apply_eq_aux h y]
    exact Subtype.coe_prop _
  · have hbot : T.moorePenrose = ⊥ := moorePenrose_eq_bot_of_not h
    have hdom_bot : T.moorePenrose.domain = ⊥ := by rw [hbot]; rfl
    have hy0 : y = 0 := by
      have hy' : (y : H₂) ∈ (⊥ : Submodule 𝕜 H₂) := by rw [← hdom_bot]; exact y.property
      exact Subtype.ext ((Submodule.mem_bot 𝕜).mp hy')
    rw [hy0, map_zero]
    exact T.carrier.zero_mem

/-- Every value `T.moorePenrose y` (`y : T.moorePenrose.domain`) lies in `T.domain`. -/
@[simp]
theorem moorePenrose_apply_mem_domain (T : H₁ →ₗ.[𝕜] H₂) (y : T.moorePenrose.domain) :
    T.moorePenrose y ∈ T.domain :=
  T.carrier_le_domain (T.moorePenrose_apply_mem_carrier y)

/-- `T.moorePenrose` vanishes on `(PaperLib.LinearPMap.range T)ᗮ`. -/
theorem moorePenrose_apply_of_mem_orthogonal_range {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {y : H₂} (hyD : y ∈ T.moorePenrose.domain)
    (hy : y ∈ (PaperLib.LinearPMap.range T)ᗮ) : T.moorePenrose ⟨y, hyD⟩ = 0 := by
  have hy_clos : y ∈ (PaperLib.LinearPMap.range T).topologicalClosureᗮ := by
    rwa [orthogonal_topologicalClosure_eq]
  have hproj0 : (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y = 0 :=
    starProjection_eq_zero_of_mem_orthogonal
      (PaperLib.LinearPMap.range T).topologicalClosure hy_clos
  have hsub0 : (⟨(PaperLib.LinearPMap.range T).topologicalClosure.starProjection y,
      starProjection_topologicalClosure_range_mem_range
        ((mem_moorePenrose_domain_iff hcl hd).mp hyD)⟩ : PaperLib.LinearPMap.range T) = 0 :=
    Subtype.ext hproj0
  rw [moorePenrose_apply_eq_aux ⟨hcl, hd⟩ ⟨y, hyD⟩, hsub0, LinearEquiv.map_zero,
    ZeroMemClass.coe_zero]

/-- On `T.carrier = D(T) ⊓ ker(T)ᗮ`, `T.moorePenrose (T x) = x`. -/
theorem moorePenrose_apply_apply_mem_carrier {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {x : H₁} (hx : x ∈ T.carrier)
    (hyD : T ⟨x, hx.1⟩ ∈ T.moorePenrose.domain) :
    T.moorePenrose ⟨T ⟨x, hx.1⟩, hyD⟩ = x := by
  have hproj : (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (T ⟨x, hx.1⟩) =
      T ⟨x, hx.1⟩ :=
    Submodule.starProjection_eq_self_iff.mpr
      ((PaperLib.LinearPMap.range T).le_topologicalClosure
        (PaperLib.LinearPMap.apply_mem_range T ⟨x, hx.1⟩))
  have hsub : (⟨(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (T ⟨x, hx.1⟩),
      starProjection_topologicalClosure_range_mem_range
        ((mem_moorePenrose_domain_iff hcl hd).mp hyD)⟩ : PaperLib.LinearPMap.range T) =
      ⟨T ⟨x, hx.1⟩, PaperLib.LinearPMap.apply_mem_range T ⟨x, hx.1⟩⟩ :=
    Subtype.ext hproj
  rw [moorePenrose_apply_eq_aux ⟨hcl, hd⟩ ⟨T ⟨x, hx.1⟩, hyD⟩, hsub,
    carrierEquivRange_symm_apply_eq hcl ⟨x, hx⟩]

end MoorePenroseDef

/-! ### Defining Penrose equations, kernel, range, and uniqueness -/

section EquationsAndUniqueness

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **First Moore–Penrose equation.** For every `y ∈ D(T⁺)`, `T (T⁺ y)` equals the orthogonal
projection of `y` onto `(PaperLib.LinearPMap.range T).topologicalClosure`. -/
theorem apply_moorePenrose_eq_starProjection {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : T.moorePenrose.domain) :
    T ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩ =
      (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂) := by
  have hsub : (⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩ : T.domain) =
      ⟨((T.carrierEquivRange hcl).symm
        ⟨(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂),
          starProjection_topologicalClosure_range_mem_range
            ((mem_moorePenrose_domain_iff hcl hd).mp y.property)⟩ : T.carrier),
        ((T.carrierEquivRange hcl).symm _).property.1⟩ :=
    Subtype.ext (moorePenrose_apply_eq_aux ⟨hcl, hd⟩ y)
  rw [hsub, apply_carrierEquivRange_symm hcl]

/-- On `PaperLib.LinearPMap.range T`, `T.moorePenrose` is a right inverse of `T`:
`T (T⁺ (T x)) = T x` for every `x ∈ D(T)`. -/
theorem apply_moorePenrose_of_mem_range {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.domain) (hyD : T x ∈ T.moorePenrose.domain) :
    T ⟨T.moorePenrose ⟨T x, hyD⟩, T.moorePenrose_apply_mem_domain _⟩ = T x := by
  rw [apply_moorePenrose_eq_starProjection hcl hd ⟨T x, hyD⟩,
    Submodule.starProjection_eq_self_iff.mpr
      ((PaperLib.LinearPMap.range T).le_topologicalClosure
        (PaperLib.LinearPMap.apply_mem_range T x))]

/-- **Second Moore–Penrose equation.** For every `x ∈ D(T)`, `T⁺ (T x)` equals the orthogonal
projection of `x` onto `T.kerᗮ`. -/
theorem moorePenrose_apply_apply {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (x : T.domain) (hyD : T x ∈ T.moorePenrose.domain) :
    T.moorePenrose ⟨T x, hyD⟩ = T.kerᗮ.starProjection (x : H₁) := by
  have : CompleteSpace T.ker := hcl.isClosed_ker.completeSpace_coe
  have hx_sup : (x : H₁) ∈ T.ker ⊔ T.carrier := by
    rw [sup_ker_carrier_eq_domain hcl]; exact x.property
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx_sup
  have hu0 : T ⟨u, ker_le_domain hu⟩ = 0 := coe_mem_ker_iff.mp hu
  have hx_split : x = ⟨u, ker_le_domain hu⟩ + ⟨v, hv.1⟩ := Subtype.ext huv.symm
  have hTx : T x = T ⟨v, hv.1⟩ := by
    rw [hx_split, map_add, hu0, zero_add]
  have hyD' : T ⟨v, hv.1⟩ ∈ T.moorePenrose.domain := hTx ▸ hyD
  have hproj_u : T.kerᗮ.starProjection u = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hu,
      sub_self]
  have hproj_v : T.kerᗮ.starProjection v = v :=
    Submodule.starProjection_eq_self_iff.mpr hv.2
  have hsub : (⟨T x, hyD⟩ : T.moorePenrose.domain) = ⟨T ⟨v, hv.1⟩, hyD'⟩ := Subtype.ext hTx
  rw [hsub, moorePenrose_apply_apply_mem_carrier hcl hd hv hyD', ← huv,
    T.kerᗮ.starProjection.map_add u v, hproj_u, hproj_v, zero_add]

/-- **Third Moore–Penrose equation.** For every `y ∈ D(T⁺)`, `T⁺ (T (T⁺ y)) = T⁺ y`. -/
theorem moorePenrose_apply_apply_moorePenrose {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : T.moorePenrose.domain)
    (hyD : T ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩ ∈ T.moorePenrose.domain) :
    T.moorePenrose ⟨T ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩, hyD⟩ =
      T.moorePenrose y := by
  have : CompleteSpace T.ker := hcl.isClosed_ker.completeSpace_coe
  have hproj : (T.kerᗮ.starProjection : H₁ →L[𝕜] H₁) (T.moorePenrose y) = T.moorePenrose y :=
    Submodule.starProjection_eq_self_iff.mpr (T.moorePenrose_apply_mem_carrier y).2
  rw [moorePenrose_apply_apply hcl hd ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩ hyD,
    hproj]

/-- The kernel of `T.moorePenrose` equals `(PaperLib.LinearPMap.range T)ᗮ`. -/
theorem ker_moorePenrose_eq {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    T.moorePenrose.ker = (PaperLib.LinearPMap.range T)ᗮ := by
  ext y
  rw [mem_ker_iff]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨⟨y', hyD⟩, hy_eq, h0⟩
    have hyy' : y = y' := hy_eq
    subst hyy'
    have hproj0 : (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y = 0 := by
      have hT0 : T ⟨T.moorePenrose ⟨y, hyD⟩, T.moorePenrose_apply_mem_domain _⟩ = 0 := by
        have hsub : (⟨T.moorePenrose ⟨y, hyD⟩, T.moorePenrose_apply_mem_domain _⟩ : T.domain) =
            0 := Subtype.ext h0
        rw [hsub, map_zero]
      rw [← apply_moorePenrose_eq_starProjection hcl hd ⟨y, hyD⟩, hT0]
    have hy_clos : y ∈ (PaperLib.LinearPMap.range T).topologicalClosureᗮ :=
      mem_orthogonal_of_starProjection_eq_zero
        (PaperLib.LinearPMap.range T).topologicalClosure hproj0
    rwa [orthogonal_topologicalClosure_eq] at hy_clos
  · have hyD : y ∈ T.moorePenrose.domain := by
      rw [moorePenrose_domain_eq hcl hd]; exact Submodule.mem_sup_right hy
    exact ⟨⟨y, hyD⟩, rfl, moorePenrose_apply_of_mem_orthogonal_range hcl hd hyD hy⟩

/-- The range of `T.moorePenrose` equals `T.carrier = D(T) ⊓ ker(T)ᗮ`. -/
theorem range_moorePenrose_eq {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) :
    PaperLib.LinearPMap.range T.moorePenrose = T.carrier := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · intro x hx
    obtain ⟨y, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hx
    exact T.moorePenrose_apply_mem_carrier y
  · have hyD : T ⟨x, hx.1⟩ ∈ T.moorePenrose.domain := by
      rw [moorePenrose_domain_eq hcl hd]
      exact Submodule.mem_sup_left (PaperLib.LinearPMap.apply_mem_range T ⟨x, hx.1⟩)
    exact PaperLib.LinearPMap.mem_range.mpr
      ⟨⟨T ⟨x, hx.1⟩, hyD⟩, moorePenrose_apply_apply_mem_carrier hcl hd hx hyD⟩

/-- **Uniqueness characterization of `T.moorePenrose`.** Any partial linear map `S : H₂ →ₗ.[𝕜] H₁`
with domain `PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ`, range contained in
`T.domain`, `S y ∈ T.kerᗮ`, and
`T (S y) = (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y` for all
`y ∈ S.domain` coincides with `T.moorePenrose`. -/
theorem eq_moorePenrose_of_domain_eq {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {S : H₂ →ₗ.[𝕜] H₁}
    (hdom : S.domain = PaperLib.LinearPMap.range T ⊔ (PaperLib.LinearPMap.range T)ᗮ)
    (hrng : PaperLib.LinearPMap.range S ≤ T.domain)
    (hproj : ∀ y : S.domain,
      T ⟨S y, hrng (PaperLib.LinearPMap.apply_mem_range S y)⟩ =
        (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂))
    (horth : ∀ y : S.domain, S y ∈ T.kerᗮ) :
    S = T.moorePenrose := by
  refine LinearPMap.ext (hdom.trans (moorePenrose_domain_eq hcl hd).symm) fun y hy₁ hy₂ ↦ ?_
  let d : H₁ := S ⟨y, hy₁⟩ - T.moorePenrose ⟨y, hy₂⟩
  have hd_dom : d ∈ T.domain :=
    T.domain.sub_mem (hrng (PaperLib.LinearPMap.apply_mem_range S ⟨y, hy₁⟩))
      (T.moorePenrose_apply_mem_domain ⟨y, hy₂⟩)
  have hd_ker : d ∈ T.ker := by
    refine mem_ker_iff.mpr ⟨⟨d, hd_dom⟩, rfl, ?_⟩
    have hsplit : (⟨d, hd_dom⟩ : T.domain) =
        ⟨S ⟨y, hy₁⟩, hrng (PaperLib.LinearPMap.apply_mem_range S ⟨y, hy₁⟩)⟩ -
          ⟨T.moorePenrose ⟨y, hy₂⟩, T.moorePenrose_apply_mem_domain ⟨y, hy₂⟩⟩ := rfl
    rw [hsplit, map_sub, hproj ⟨y, hy₁⟩, apply_moorePenrose_eq_starProjection hcl hd ⟨y, hy₂⟩,
      sub_self]
  have hd_orth : d ∈ T.kerᗮ :=
    T.kerᗮ.sub_mem (horth ⟨y, hy₁⟩) (T.moorePenrose_apply_mem_carrier ⟨y, hy₂⟩).2
  have hd0 : d = 0 := by
    have hmem : d ∈ T.ker ⊓ T.kerᗮ := ⟨hd_ker, hd_orth⟩
    rwa [submodule_inf_orthogonal_eq_bot T.ker, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hd0

end EquationsAndUniqueness

/-! ### Closedness, involutivity, and adjoint commutation -/

section ClosedAndAdjoint

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Graph membership characterization for `T.moorePenrose`: `(y, x) ∈ T.moorePenrose.graph` if and
only if `(x, (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y) ∈ T.graph` and
`x ∈ T.kerᗮ`. -/
theorem mem_moorePenrose_graph_iff {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (p : H₂ × H₁) :
    p ∈ T.moorePenrose.graph ↔
      (p.2, (PaperLib.LinearPMap.range T).topologicalClosure.starProjection p.1) ∈ T.graph ∧
        p.2 ∈ T.kerᗮ := by
  obtain ⟨y, x⟩ := p
  rw [mem_graph_iff, mem_graph_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨y', hyD⟩, hy_eq, hx_eq⟩
    dsimp only at hy_eq hx_eq
    have hyy' : y = y' := hy_eq.symm
    have hxx' : x = T.moorePenrose ⟨y', hyD⟩ := hx_eq.symm
    subst hyy'; subst hxx'
    refine ⟨⟨⟨T.moorePenrose ⟨y, hyD⟩, T.moorePenrose_apply_mem_domain _⟩, rfl, ?_⟩,
      (T.moorePenrose_apply_mem_carrier _).2⟩
    exact apply_moorePenrose_eq_starProjection hcl hd ⟨y, hyD⟩
  · rintro ⟨⟨⟨x', hxD⟩, hx_eq, hTx⟩, hx_orth⟩
    dsimp only at hx_eq hTx hx_orth
    have hxx' : x = x' := hx_eq.symm
    subst hxx'
    have hproj_mem : (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y ∈
        PaperLib.LinearPMap.range T := by
      rw [← hTx]; exact PaperLib.LinearPMap.apply_mem_range T ⟨x, hxD⟩
    have horth_mem : y - (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y ∈
        (PaperLib.LinearPMap.range T)ᗮ := by
      have h1 : y - (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y ∈
          (PaperLib.LinearPMap.range T).topologicalClosureᗮ :=
        (PaperLib.LinearPMap.range T).topologicalClosure.sub_starProjection_mem_orthogonal y
      rwa [orthogonal_topologicalClosure_eq] at h1
    have hyD : y ∈ T.moorePenrose.domain := by
      rw [moorePenrose_domain_eq hcl hd,
        ← add_sub_cancel ((PaperLib.LinearPMap.range T).topologicalClosure.starProjection y) y]
      exact Submodule.add_mem_sup hproj_mem horth_mem
    refine ⟨⟨y, hyD⟩, rfl, ?_⟩
    have happly : T ⟨T.moorePenrose ⟨y, hyD⟩, T.moorePenrose_apply_mem_domain _⟩ = T ⟨x, hxD⟩ := by
      rw [apply_moorePenrose_eq_starProjection hcl hd ⟨y, hyD⟩, hTx]
    have hdiff_ker : T.moorePenrose ⟨y, hyD⟩ - x ∈ T.ker := by
      refine mem_ker_iff.mpr ⟨⟨T.moorePenrose ⟨y, hyD⟩, T.moorePenrose_apply_mem_domain _⟩ -
        ⟨x, hxD⟩, rfl, ?_⟩
      rw [map_sub, happly, sub_self]
    have hdiff_orth : T.moorePenrose ⟨y, hyD⟩ - x ∈ T.kerᗮ :=
      T.kerᗮ.sub_mem (T.moorePenrose_apply_mem_carrier _).2 hx_orth
    have hdiff0 : T.moorePenrose ⟨y, hyD⟩ - x = 0 := by
      have hmem : T.moorePenrose ⟨y, hyD⟩ - x ∈ T.ker ⊓ T.kerᗮ := ⟨hdiff_ker, hdiff_orth⟩
      rwa [submodule_inf_orthogonal_eq_bot T.ker, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hdiff0

/-- The Moore–Penrose pseudoinverse `T.moorePenrose` of a closed densely defined operator `T` is
closed. -/
theorem isClosed_moorePenrose {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.moorePenrose.IsClosed := by
  rw [LinearPMap.IsClosed]
  have hset : (T.moorePenrose.graph : Set (H₂ × H₁)) =
      ((fun p : H₂ × H₁ ↦
          (p.2, (PaperLib.LinearPMap.range T).topologicalClosure.starProjection p.1)) ⁻¹'
        (T.graph : Set (H₁ × H₂))) ∩ (Prod.snd ⁻¹' (T.kerᗮ : Set H₁)) := by
    ext p
    simp only [SetLike.mem_coe, mem_moorePenrose_graph_iff hcl hd, Set.mem_inter_iff,
      Set.mem_preimage]
  rw [hset]
  exact (hcl.preimage (continuous_snd.prodMk
    ((PaperLib.LinearPMap.range T).topologicalClosure.starProjection.continuous.comp
      continuous_fst))).inter
    (T.ker.isClosed_orthogonal.preimage continuous_snd)

/-- **Involutivity of the Moore–Penrose pseudoinverse.** For every closed densely defined
operator `T : H₁ →ₗ.[𝕜] H₂`, `(T⁺)⁺ = T`. -/
theorem moorePenrose_moorePenrose {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T.moorePenrose.moorePenrose = T := by
  have hcl' : T.moorePenrose.IsClosed := isClosed_moorePenrose hcl hd
  have hd' : Dense (T.moorePenrose.domain : Set H₂) := dense_moorePenrose_domain hcl hd
  refine (eq_moorePenrose_of_domain_eq hcl' hd' ?_ ?_ ?_ ?_).symm
  · rw [range_moorePenrose_eq hcl hd, orthogonal_carrier_eq_ker hcl hd, sup_comm,
      sup_ker_carrier_eq_domain hcl]
  · rw [moorePenrose_domain_eq hcl hd]
    exact le_sup_left
  · intro x
    have hclos : (PaperLib.LinearPMap.range T.moorePenrose).topologicalClosure = T.kerᗮ := by
      rw [range_moorePenrose_eq hcl hd, topologicalClosure_carrier_eq_orthogonal_ker hcl hd]
    have hproj_eq : (PaperLib.LinearPMap.range T.moorePenrose).topologicalClosure.starProjection =
        T.kerᗮ.starProjection := by
      congr 1
    rw [moorePenrose_apply_apply hcl hd x _, hproj_eq]
  · intro x
    rw [ker_moorePenrose_eq hcl hd]
    exact Submodule.le_orthogonal_orthogonal (PaperLib.LinearPMap.range T)
      (PaperLib.LinearPMap.apply_mem_range T x)

/-- Adjoint domain characterization for `T.moorePenrose`: `x ∈ (T.moorePenrose)†.domain` if and
only if `x ∈ PaperLib.LinearPMap.range T† ⊔ T.ker`. -/
theorem mem_adjoint_moorePenrose_domain_iff {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {x : H₁} :
    x ∈ T.moorePenrose†.domain ↔ x ∈ PaperLib.LinearPMap.range T† ⊔ T.ker := by
  have : CompleteSpace T.ker := hcl.isClosed_ker.completeSpace_coe
  have hd_mp : Dense (T.moorePenrose.domain : Set H₂) := dense_moorePenrose_domain hcl hd
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · let z : H₂ := T.moorePenrose† ⟨x, hx⟩
    have hpair : ∀ v : T.domain, ⟪T.kerᗮ.starProjection x, (v : H₁)⟫_𝕜 = ⟪z, T v⟫_𝕜 := fun v ↦ by
      have hyD : T v ∈ T.moorePenrose.domain := by
        rw [moorePenrose_domain_eq hcl hd]
        exact Submodule.mem_sup_left (PaperLib.LinearPMap.apply_mem_range T v)
      calc ⟪T.kerᗮ.starProjection x, (v : H₁)⟫_𝕜
          = ⟪x, T.kerᗮ.starProjection (v : H₁)⟫_𝕜 :=
              Submodule.inner_starProjection_left_eq_right T.kerᗮ x (v : H₁)
        _ = ⟪x, T.moorePenrose ⟨T v, hyD⟩⟫_𝕜 := by rw [moorePenrose_apply_apply hcl hd v hyD]
        _ = ⟪z, T v⟫_𝕜 := (adjoint_isFormalAdjoint hd_mp ⟨x, hx⟩ ⟨T v, hyD⟩).symm
    have hzD : z ∈ T†.domain := mem_adjoint_domain_of_exists z ⟨T.kerᗮ.starProjection x, hpair⟩
    have hTadj : T† ⟨z, hzD⟩ = T.kerᗮ.starProjection x := adjoint_apply_eq hd ⟨z, hzD⟩ hpair
    have hsplit : x = T.kerᗮ.starProjection x + T.ker.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
    rw [hsplit, ← hTadj]
    exact Submodule.add_mem_sup (PaperLib.LinearPMap.apply_mem_range T† ⟨z, hzD⟩)
      (T.ker.starProjection_apply_mem x)
  · obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨g, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hu
    refine Submodule.add_mem _ ?_ ?_
    · refine mem_adjoint_domain_of_exists (T := T.moorePenrose) (T† g : H₁)
        ⟨(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (g : H₂), fun y ↦ ?_⟩
      calc ⟪(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (g : H₂), (y : H₂)⟫_𝕜
          = ⟪(g : H₂),
              (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂)⟫_𝕜 :=
              Submodule.inner_starProjection_left_eq_right
                (PaperLib.LinearPMap.range T).topologicalClosure (g : H₂) (y : H₂)
        _ = ⟪(g : H₂), T ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩⟫_𝕜 := by
              rw [apply_moorePenrose_eq_starProjection hcl hd y]
        _ = ⟪T† g, T.moorePenrose y⟫_𝕜 :=
              (adjoint_isFormalAdjoint hd g
                ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩).symm
    · refine mem_adjoint_domain_of_exists (T := T.moorePenrose) (k : H₁) ⟨(0 : H₂), fun y ↦ ?_⟩
      rw [inner_zero_left]
      exact (Submodule.inner_right_of_mem_orthogonal hk
        (T.moorePenrose_apply_mem_carrier y).2).symm

/-- On `T†.domain`, `(T.moorePenrose)† (T† g)` equals the orthogonal projection of `g` onto
`(PaperLib.LinearPMap.range T).topologicalClosure`. -/
theorem adjoint_moorePenrose_apply_adjoint {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (g : T†.domain)
    (hxD : T† g ∈ T.moorePenrose†.domain) :
    T.moorePenrose† ⟨T† g, hxD⟩ =
      (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (g : H₂) := by
  refine adjoint_apply_eq (dense_moorePenrose_domain hcl hd) ⟨T† g, hxD⟩ fun y ↦ ?_
  calc ⟪(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (g : H₂), (y : H₂)⟫_𝕜
      = ⟪(g : H₂), (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂)⟫_𝕜 :=
          Submodule.inner_starProjection_left_eq_right
            (PaperLib.LinearPMap.range T).topologicalClosure (g : H₂) (y : H₂)
    _ = ⟪(g : H₂), T ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩⟫_𝕜 := by
          rw [apply_moorePenrose_eq_starProjection hcl hd y]
    _ = ⟪T† g, T.moorePenrose y⟫_𝕜 :=
          (adjoint_isFormalAdjoint hd g
            ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩).symm

/-- On `T.ker`, `(T.moorePenrose)†` vanishes. -/
theorem adjoint_moorePenrose_apply_of_mem_ker {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {k : H₁} (hkD : k ∈ T.moorePenrose†.domain)
    (hk : k ∈ T.ker) : T.moorePenrose† ⟨k, hkD⟩ = 0 :=
  adjoint_apply_eq (dense_moorePenrose_domain hcl hd) ⟨k, hkD⟩ fun y ↦ by
    rw [inner_zero_left]
    exact (Submodule.inner_right_of_mem_orthogonal hk
      (T.moorePenrose_apply_mem_carrier y).2).symm

/-- **Adjoint commutation of the Moore–Penrose pseudoinverse.** For every closed densely defined
operator `T : H₁ →ₗ.[𝕜] H₂`, `(T†)⁺ = (T⁺)†`. -/
theorem moorePenrose_adjoint {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) : T†.moorePenrose = T.moorePenrose† := by
  have : CompleteSpace T.ker := hcl.isClosed_ker.completeSpace_coe
  have hcl_adj : T†.IsClosed := adjoint_isClosed hd
  have hd_adj : Dense (T†.domain : Set H₂) := dense_adjoint_domain hcl.isClosable
  have hd_mp : Dense (T.moorePenrose.domain : Set H₂) := dense_moorePenrose_domain hcl hd
  have hker_adj : (PaperLib.LinearPMap.range T†)ᗮ = T.ker := by
    rw [PaperLib.LinearPMap.range_def]
    exact orthogonal_range_adjoint_eq_ker hcl hd
  have hrng_adj_clos : (PaperLib.LinearPMap.range T†).topologicalClosure = T.kerᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hker_adj]
  have hproj_adj_eq : (PaperLib.LinearPMap.range T†).topologicalClosure.starProjection =
      T.kerᗮ.starProjection := by
    congr 1
  have hker_adj_orth : T†.kerᗮ = (PaperLib.LinearPMap.range T).topologicalClosure := by
    rw [PaperLib.LinearPMap.range_def]
    exact (topologicalClosure_range_eq_orthogonal_ker_adjoint hd).symm
  have hrng_le : PaperLib.LinearPMap.range T.moorePenrose† ≤ T†.domain := by
    intro w hw
    obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hw
    refine mem_adjoint_domain_of_exists (T := T) (T.moorePenrose† x : H₂)
      ⟨T.kerᗮ.starProjection (x : H₁), fun v ↦ ?_⟩
    have hyD : T v ∈ T.moorePenrose.domain := by
      rw [moorePenrose_domain_eq hcl hd]
      exact Submodule.mem_sup_left (PaperLib.LinearPMap.apply_mem_range T v)
    calc ⟪T.kerᗮ.starProjection (x : H₁), (v : H₁)⟫_𝕜
        = ⟪(x : H₁), T.kerᗮ.starProjection (v : H₁)⟫_𝕜 :=
            Submodule.inner_starProjection_left_eq_right T.kerᗮ (x : H₁) (v : H₁)
      _ = ⟪(x : H₁), T.moorePenrose ⟨T v, hyD⟩⟫_𝕜 := by rw [moorePenrose_apply_apply hcl hd v hyD]
      _ = ⟪T.moorePenrose† x, T v⟫_𝕜 := (adjoint_isFormalAdjoint hd_mp x ⟨T v, hyD⟩).symm
  refine (eq_moorePenrose_of_domain_eq hcl_adj hd_adj ?_ hrng_le ?_ ?_).symm
  · ext x
    rw [mem_adjoint_moorePenrose_domain_iff hcl hd, hker_adj]
  · intro x
    refine adjoint_apply_eq hd
      ⟨T.moorePenrose† x, hrng_le (PaperLib.LinearPMap.apply_mem_range T.moorePenrose† x)⟩
      fun v ↦ ?_
    have hyD : T v ∈ T.moorePenrose.domain := by
      rw [moorePenrose_domain_eq hcl hd]
      exact Submodule.mem_sup_left (PaperLib.LinearPMap.apply_mem_range T v)
    rw [hproj_adj_eq]
    calc ⟪T.kerᗮ.starProjection (x : H₁), (v : H₁)⟫_𝕜
        = ⟪(x : H₁), T.kerᗮ.starProjection (v : H₁)⟫_𝕜 :=
            Submodule.inner_starProjection_left_eq_right T.kerᗮ (x : H₁) (v : H₁)
      _ = ⟪(x : H₁), T.moorePenrose ⟨T v, hyD⟩⟫_𝕜 := by rw [moorePenrose_apply_apply hcl hd v hyD]
      _ = ⟪T.moorePenrose† x, T v⟫_𝕜 := (adjoint_isFormalAdjoint hd_mp x ⟨T v, hyD⟩).symm
  · intro x
    rw [hker_adj_orth, ← Submodule.orthogonal_orthogonal_eq_closure]
    intro z hz
    have hzD : z ∈ T.moorePenrose.domain := by
      rw [moorePenrose_domain_eq hcl hd]; exact Submodule.mem_sup_right hz
    have hfa := adjoint_isFormalAdjoint hd_mp x ⟨z, hzD⟩
    rw [moorePenrose_apply_of_mem_orthogonal_range hcl hd hzD hz, inner_zero_right] at hfa
    rw [← inner_conj_symm, hfa, _root_.map_zero]

end ClosedAndAdjoint

/-! ### Closed-range boundedness and inverse coincidence -/

section ClosedRangeBoundedness

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- When `T` is closed and densely defined with closed range, `T.moorePenrose` is everywhere
defined (`T.moorePenrose.domain = ⊤`). -/
theorem moorePenrose_domain_eq_top_of_isClosed_range {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (hR : _root_.IsClosed (PaperLib.LinearPMap.range T : Set H₂)) :
    T.moorePenrose.domain = ⊤ := by
  have : CompleteSpace (PaperLib.LinearPMap.range T) := hR.completeSpace_coe
  rw [moorePenrose_domain_eq hcl hd, eq_top_iff]
  intro y _
  have hsplit : (PaperLib.LinearPMap.range T).starProjection y +
      (PaperLib.LinearPMap.range T)ᗮ.starProjection y = y := by
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  rw [← hsplit]
  exact Submodule.add_mem_sup ((PaperLib.LinearPMap.range T).starProjection_apply_mem y)
    ((PaperLib.LinearPMap.range T)ᗮ.starProjection_apply_mem y)

/-- When `T` is closed and densely defined with closed range, its Moore–Penrose pseudoinverse
extends to a bounded linear operator `T.moorePenroseCLM hcl hd hR : H₂ →L[𝕜] H₁` via the closed
graph theorem. -/
def moorePenroseCLM {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed) (hd : Dense (T.domain : Set H₁))
    (hR : _root_.IsClosed (PaperLib.LinearPMap.range T : Set H₂)) : H₂ →L[𝕜] H₁ :=
  let hdom : T.moorePenrose.domain = ⊤ := moorePenrose_domain_eq_top_of_isClosed_range hcl hd hR
  let L : H₂ →ₗ[𝕜] H₁ :=
    { toFun := fun y ↦ T.moorePenrose ⟨y, by rw [hdom]; trivial⟩
      map_add' := fun y₁ y₂ ↦
        T.moorePenrose.map_add ⟨y₁, by rw [hdom]; trivial⟩ ⟨y₂, by rw [hdom]; trivial⟩
      map_smul' := fun c y ↦ T.moorePenrose.map_smul c ⟨y, by rw [hdom]; trivial⟩ }
  ContinuousLinearMap.ofIsClosedGraph (g := L) <| by
    have hgraph : (L.graph : Set (H₂ × H₁)) = (T.moorePenrose.graph : Set (H₂ × H₁)) := by
      ext ⟨y, x⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_graph_iff]
      refine ⟨fun h ↦ ⟨⟨y, by rw [hdom]; trivial⟩, rfl, h.symm⟩, ?_⟩
      rintro ⟨⟨y', hy'⟩, rfl, h⟩
      exact h.symm
    rw [hgraph]
    exact isClosed_moorePenrose hcl hd

/-- Pointwise evaluation of `T.moorePenroseCLM hcl hd hR`. -/
@[simp]
theorem moorePenroseCLM_apply {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (hR : _root_.IsClosed (PaperLib.LinearPMap.range T : Set H₂))
    (y : H₂) :
    T.moorePenroseCLM hcl hd hR y =
      T.moorePenrose ⟨y, by rw [moorePenrose_domain_eq_top_of_isClosed_range hcl hd hR]; trivial⟩ :=
  rfl

/-- Viewing `T.moorePenroseCLM hcl hd hR` as an everywhere-defined `LinearPMap` recovers
`T.moorePenrose`. -/
@[simp]
theorem moorePenroseCLM_toPMap_top {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (hR : _root_.IsClosed (PaperLib.LinearPMap.range T : Set H₂)) :
    (T.moorePenroseCLM hcl hd hR).toLinearMap.toPMap ⊤ = T.moorePenrose :=
  LinearPMap.ext (moorePenrose_domain_eq_top_of_isClosed_range hcl hd hR).symm fun _ _ _ ↦ rfl

/-- If `T` is closed and densely defined with `T.ker = ⊥` and `PaperLib.LinearPMap.range T = ⊤`,
then `T.moorePenrose` coincides with `(B.toLinearMap).toPMap ⊤` for any two-sided bounded inverse
`B : H₂ →L[𝕜] H₁` of `T`. -/
theorem moorePenrose_eq_toPMap_top_of_isClosed_range_of_ker_eq_bot {T : H₁ →ₗ.[𝕜] H₂}
    (hcl : T.IsClosed) (hd : Dense (T.domain : Set H₁)) (hker : T.ker = ⊥)
    (hrng : PaperLib.LinearPMap.range T = ⊤)
    {B : H₂ →L[𝕜] H₁} (hB_mem : ∀ y : H₂, B y ∈ T.domain)
    (hTB : ∀ y : H₂, T ⟨B y, hB_mem y⟩ = y) :
    T.moorePenrose = B.toLinearMap.toPMap ⊤ := by
  have hclos_top : (PaperLib.LinearPMap.range T).topologicalClosure = ⊤ := by
    rw [hrng, Submodule.topologicalClosure_eq_top_iff, submodule_orthogonal_top_eq_bot]
  have horth_bot : (PaperLib.LinearPMap.range T)ᗮ = ⊥ := by
    rw [hrng, submodule_orthogonal_top_eq_bot]
  have hker_orth_top : T.kerᗮ = ⊤ := by
    rw [hker]
    exact submodule_orthogonal_bot_eq_top
  refine (eq_moorePenrose_of_domain_eq hcl hd ?_ ?_ ?_ ?_).symm
  · rw [LinearMap.toPMap_domain, horth_bot, hrng, sup_bot_eq]
  · intro x hx
    obtain ⟨y, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hx
    exact hB_mem (y : H₂)
  · intro y
    have hproj_top : (PaperLib.LinearPMap.range T).topologicalClosure.starProjection =
        (⊤ : Submodule 𝕜 H₂).starProjection := by
      congr 1
    rw [hproj_top, Submodule.starProjection_top, ContinuousLinearMap.coe_id', id_eq]
    exact hTB (y : H₂)
  · intro y
    rw [hker_orth_top]
    trivial

/-- Two-sided bounded inverse coincidence for bijective closed densely defined operators: if
`T.ker = ⊥`, `PaperLib.LinearPMap.range T = ⊤`, and `B : H₂ →L[𝕜] H₁` satisfies `T (B y) = y` and
`B (T x) = x`, then `T.moorePenrose = B.toLinearMap.toPMap ⊤`. -/
theorem moorePenrose_eq_toPMap_top_of_bijective {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (hker : T.ker = ⊥) (hrng : PaperLib.LinearPMap.range T = ⊤)
    {B : H₂ →L[𝕜] H₁} (hB_mem : ∀ y : H₂, B y ∈ T.domain)
    (hTB : ∀ y : H₂, T ⟨B y, hB_mem y⟩ = y) (_hBT : ∀ x : T.domain, B (T x) = (x : H₁)) :
    T.moorePenrose = B.toLinearMap.toPMap ⊤ :=
  moorePenrose_eq_toPMap_top_of_isClosed_range_of_ker_eq_bot hcl hd hker hrng hB_mem hTB

/-- Compatibility with `ContinuousLinearMap.moorePenrose`: for a bounded linear operator
`A : H₁ →L[𝕜] H₂` with closed range, `(A.toLinearMap.toPMap ⊤).moorePenrose` agrees with
`(A.moorePenrose hA).toLinearMap.toPMap ⊤`. -/
theorem toPMap_top_moorePenrose_eq (A : H₁ →L[𝕜] H₂) (hA : _root_.IsClosed (A.range : Set H₂)) :
    (A.toLinearMap.toPMap ⊤).moorePenrose = (A.moorePenrose hA).toLinearMap.toPMap ⊤ := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  let T : H₁ →ₗ.[𝕜] H₂ := A.toLinearMap.toPMap ⊤
  have hcl : T.IsClosed := by
    rw [LinearPMap.IsClosed]
    have hgraph : (T.graph : Set (H₁ × H₂)) = {p : H₁ × H₂ | p.2 = A p.1} := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, mem_graph_iff, LinearMap.toPMap_domain, LinearMap.toPMap_apply,
        ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq, T]
      refine ⟨?_, fun h ↦ ⟨⟨x, trivial⟩, rfl, h.symm⟩⟩
      rintro ⟨⟨x', _⟩, hx, hy⟩
      have hxx' : x = x' := hx.symm
      subst hxx'
      exact hy.symm
    rw [hgraph]
    exact isClosed_eq continuous_snd (A.continuous.comp continuous_fst)
  have hd : Dense (T.domain : Set H₁) := by
    rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ
  have hrng : PaperLib.LinearPMap.range T = LinearMap.range (A : H₁ →ₗ[𝕜] H₂) := by
    rw [PaperLib.LinearPMap.toPMap_range, Submodule.map_top]
  have hker : T.ker = LinearMap.ker (A : H₁ →ₗ[𝕜] H₂) := by
    ext x
    simp only [mem_ker_iff, LinearMap.toPMap_domain, LinearMap.toPMap_apply,
      ContinuousLinearMap.coe_coe, LinearMap.mem_ker, T]
    refine ⟨?_, fun h ↦ ⟨⟨x, trivial⟩, rfl, h⟩⟩
    rintro ⟨⟨x', _⟩, hx, hy⟩
    have hxx' : x = x' := hx
    subst hxx'
    exact hy
  refine (eq_moorePenrose_of_domain_eq hcl hd ?_ ?_ ?_ ?_).symm
  · rw [LinearMap.toPMap_domain, eq_comm, eq_top_iff]
    intro y _
    have hsplit : (LinearMap.range (A : H₁ →ₗ[𝕜] H₂)).starProjection y +
        (LinearMap.range (A : H₁ →ₗ[𝕜] H₂))ᗮ.starProjection y = y := by
      rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
    rw [← hsplit, hrng]
    exact Submodule.add_mem_sup
      ((LinearMap.range (A : H₁ →ₗ[𝕜] H₂)).starProjection_apply_mem y)
      ((LinearMap.range (A : H₁ →ₗ[𝕜] H₂))ᗮ.starProjection_apply_mem y)
  · rw [LinearMap.toPMap_domain]; exact le_top
  · intro y
    have hclos : (PaperLib.LinearPMap.range T).topologicalClosure =
        LinearMap.range (A : H₁ →ₗ[𝕜] H₂) := by
      rw [hrng]; exact hA.submodule_topologicalClosure_eq
    have hproj_eq : (PaperLib.LinearPMap.range T).topologicalClosure.starProjection =
        (LinearMap.range (A : H₁ →ₗ[𝕜] H₂)).starProjection := by
      congr 1
    rw [hproj_eq]
    exact A.apply_moorePenrose_eq_starProjection hA (y : H₂)
  · intro y
    rw [hker]
    exact A.moorePenrose_apply_mem_ker_orthogonal hA (y : H₂)

end ClosedRangeBoundedness

/-! ### Minimal-norm least-squares characterization -/

section LeastSquares

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] in
private lemma norm_sub_sq_eq_add_starProjection {T : H₁ →ₗ.[𝕜] H₂} (z : T.domain) (y : H₂) :
    ‖T z - y‖ ^ 2 =
      ‖T z - (PaperLib.LinearPMap.range T).topologicalClosure.starProjection y‖ ^ 2 +
        ‖(PaperLib.LinearPMap.range T).topologicalClosure.starProjection y - y‖ ^ 2 := by
  let P := (PaperLib.LinearPMap.range T).topologicalClosure.starProjection
  have h1 : T z - P y ∈ (PaperLib.LinearPMap.range T).topologicalClosure :=
    (PaperLib.LinearPMap.range T).topologicalClosure.sub_mem
      ((PaperLib.LinearPMap.range T).le_topologicalClosure
        (PaperLib.LinearPMap.apply_mem_range T z))
      ((PaperLib.LinearPMap.range T).topologicalClosure.starProjection_apply_mem y)
  have h2 : P y - y ∈ (PaperLib.LinearPMap.range T).topologicalClosureᗮ := by
    have hsub :=
      (PaperLib.LinearPMap.range T).topologicalClosure.sub_starProjection_mem_orthogonal y
    simpa only [neg_sub] using (PaperLib.LinearPMap.range T).topologicalClosureᗮ.neg_mem hsub
  have horth : ⟪T z - P y, P y - y⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal h1 h2
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (T z - P y) (P y - y) horth
  rw [sub_add_sub_cancel] at hpyth
  simpa only [sq] using hpyth

/-- **Least-squares property.** For every `y ∈ D(T⁺)`, `T.moorePenrose y` minimizes the residual
norm `‖T z - y‖` over all `z ∈ D(T)`. -/
theorem isLeastSquares_moorePenrose {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) (y : T.moorePenrose.domain) (z : T.domain) :
    ‖T ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩ - (y : H₂)‖ ≤ ‖T z - (y : H₂)‖ := by
  have hz_pyth := norm_sub_sq_eq_add_starProjection z (y : H₂)
  rw [apply_moorePenrose_eq_starProjection hcl hd y]
  have hsq : ‖(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂) -
      (y : H₂)‖ ^ 2 ≤ ‖T z - (y : H₂)‖ ^ 2 := by
    linarith [sq_nonneg ‖T z -
      (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂)‖]
  nlinarith [norm_nonneg
      ((PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂) - (y : H₂)),
    norm_nonneg (T z - (y : H₂))]

/-- **Minimum-norm property.** For `y ∈ D(T⁺)`, every least-squares minimizer `x ∈ D(T)` of
`z ↦ ‖T z - y‖` satisfies `‖T.moorePenrose y‖ ≤ ‖(x : H₁)‖`. -/
theorem norm_moorePenrose_le_of_isLeastSquares {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {y : T.moorePenrose.domain} {x : T.domain}
    (hx : ∀ z : T.domain, ‖T x - (y : H₂)‖ ≤ ‖T z - (y : H₂)‖) :
    ‖T.moorePenrose y‖ ≤ ‖(x : H₁)‖ := by
  let x₀ : T.domain := ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩
  have hx_le := hx x₀
  have hx_pyth := norm_sub_sq_eq_add_starProjection x (y : H₂)
  have hx₀_val : T x₀ = (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂) :=
    apply_moorePenrose_eq_starProjection hcl hd y
  have hle_sq : ‖T x - (y : H₂)‖ ^ 2 ≤
      ‖(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂) -
        (y : H₂)‖ ^ 2 := by
    rw [← hx₀_val]
    nlinarith [norm_nonneg (T x - (y : H₂)), norm_nonneg (T x₀ - (y : H₂))]
  have hdiff_res0 : T x = T x₀ := by
    rw [hx₀_val]
    have h0 :
        ‖T x - (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂)‖ = 0 := by
      nlinarith [norm_nonneg
        (T x - (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂))]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hker : (x : H₁) - T.moorePenrose y ∈ T.ker := by
    refine mem_ker_iff.mpr ⟨x - x₀, rfl, ?_⟩
    rw [map_sub, hdiff_res0, sub_self]
  have horth : ⟪T.moorePenrose y, (x : H₁) - T.moorePenrose y⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal hker (T.moorePenrose_apply_mem_carrier y).2
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (T.moorePenrose y) ((x : H₁) - T.moorePenrose y) horth
  rw [add_sub_cancel] at hpyth
  have hsq : ‖T.moorePenrose y‖ ^ 2 ≤ ‖(x : H₁)‖ ^ 2 := by
    linarith [sq_nonneg ‖(x : H₁) - T.moorePenrose y‖]
  nlinarith [norm_nonneg (T.moorePenrose y), norm_nonneg (x : H₁)]

/-- **Uniqueness of the minimum-norm least-squares solution.** Any least-squares minimizer
`x ∈ D(T)` for `y ∈ D(T⁺)` with `‖(x : H₁)‖ ≤ ‖T.moorePenrose y‖` must equal `T.moorePenrose y`. -/
theorem eq_moorePenrose_of_isLeastSquares_of_norm_le {T : H₁ →ₗ.[𝕜] H₂} (hcl : T.IsClosed)
    (hd : Dense (T.domain : Set H₁)) {y : T.moorePenrose.domain} {x : T.domain}
    (hx : ∀ z : T.domain, ‖T x - (y : H₂)‖ ≤ ‖T z - (y : H₂)‖)
    (hnorm : ‖(x : H₁)‖ ≤ ‖T.moorePenrose y‖) :
    (x : H₁) = T.moorePenrose y := by
  let x₀ : T.domain := ⟨T.moorePenrose y, T.moorePenrose_apply_mem_domain y⟩
  have hx_le := hx x₀
  have hx_pyth := norm_sub_sq_eq_add_starProjection x (y : H₂)
  have hx₀_val : T x₀ = (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂) :=
    apply_moorePenrose_eq_starProjection hcl hd y
  have hle_sq : ‖T x - (y : H₂)‖ ^ 2 ≤
      ‖(PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂) -
        (y : H₂)‖ ^ 2 := by
    rw [← hx₀_val]
    nlinarith [norm_nonneg (T x - (y : H₂)), norm_nonneg (T x₀ - (y : H₂))]
  have hdiff_res0 : T x = T x₀ := by
    rw [hx₀_val]
    have h0 :
        ‖T x - (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂)‖ = 0 := by
      nlinarith [norm_nonneg
        (T x - (PaperLib.LinearPMap.range T).topologicalClosure.starProjection (y : H₂))]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hker : (x : H₁) - T.moorePenrose y ∈ T.ker := by
    refine mem_ker_iff.mpr ⟨x - x₀, rfl, ?_⟩
    rw [map_sub, hdiff_res0, sub_self]
  have horth : ⟪T.moorePenrose y, (x : H₁) - T.moorePenrose y⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal hker (T.moorePenrose_apply_mem_carrier y).2
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (T.moorePenrose y) ((x : H₁) - T.moorePenrose y) horth
  rw [add_sub_cancel] at hpyth
  have hnorm_sq : ‖(x : H₁)‖ ^ 2 ≤ ‖T.moorePenrose y‖ ^ 2 := by
    nlinarith [norm_nonneg (x : H₁), norm_nonneg (T.moorePenrose y)]
  have hsub0 : ‖(x : H₁) - T.moorePenrose y‖ = 0 := by
    nlinarith [norm_nonneg ((x : H₁) - T.moorePenrose y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub0)

end LeastSquares

/-! ### Nontrivial finite-dimensional witness on `EuclideanSpace 𝕜 (Fin 2)` -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

private def rankOneProjFinTwo :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private theorem rankOneProjFinTwo_apply_zero (x : EuclideanSpace 𝕜 (Fin 2)) :
    (rankOneProjFinTwo (𝕜 := 𝕜) x) 0 = x 0 :=
  rfl

private theorem rankOneProjFinTwo_apply_one (x : EuclideanSpace 𝕜 (Fin 2)) :
    (rankOneProjFinTwo (𝕜 := 𝕜) x) 1 = 0 :=
  rfl

private theorem finTwo_inner_eq (u v : EuclideanSpace 𝕜 (Fin 2)) :
    ⟪u, v⟫_𝕜 = star (u 0) * v 0 + star (u 1) * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply]
  ring

/-- **Nontrivial witness on `EuclideanSpace 𝕜 (Fin 2)`.** The rank-one coordinate projection
`T(x₀, x₁) = (x₀, 0)` is closed and densely defined with nontrivial kernel and proper nonzero
range, and coincides with its own Moore–Penrose pseudoinverse `T.moorePenrose = T`. -/
theorem exists_moorePenrose_rankOne_euclideanSpace :
    ∃ T : EuclideanSpace 𝕜 (Fin 2) →ₗ.[𝕜] EuclideanSpace 𝕜 (Fin 2),
      T.IsClosed ∧ Dense (T.domain : Set (EuclideanSpace 𝕜 (Fin 2))) ∧
        T.ker ≠ ⊥ ∧ PaperLib.LinearPMap.range T ≠ ⊥ ∧ PaperLib.LinearPMap.range T ≠ ⊤ ∧
        T.moorePenrose = T := by
  let P : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := rankOneProjFinTwo
  let T : EuclideanSpace 𝕜 (Fin 2) →ₗ.[𝕜] EuclideanSpace 𝕜 (Fin 2) := P.toLinearMap.toPMap ⊤
  have hcl : T.IsClosed := by
    rw [LinearPMap.IsClosed]
    have hgraph : (T.graph : Set (EuclideanSpace 𝕜 (Fin 2) × EuclideanSpace 𝕜 (Fin 2))) =
        {p | p.2 = P p.1} := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, mem_graph_iff, LinearMap.toPMap_domain, LinearMap.toPMap_apply,
        ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq, T]
      refine ⟨?_, fun h ↦ ⟨⟨x, trivial⟩, rfl, h.symm⟩⟩
      rintro ⟨⟨x', _⟩, hx, hy⟩
      have hxx' : x = x' := hx.symm
      subst hxx'
      exact hy.symm
    rw [hgraph]
    exact isClosed_eq continuous_snd (P.continuous.comp continuous_fst)
  have hd : Dense (T.domain : Set (EuclideanSpace 𝕜 (Fin 2))) := by
    rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ
  have hker_iff : ∀ x : EuclideanSpace 𝕜 (Fin 2), x ∈ T.ker ↔ x 0 = 0 := fun x ↦ by
    simp only [mem_ker_iff, LinearMap.toPMap_domain, LinearMap.toPMap_apply,
      ContinuousLinearMap.coe_coe, T, P]
    refine ⟨?_, fun h0 ↦ ⟨⟨x, trivial⟩, rfl, ?_⟩⟩
    · rintro ⟨⟨x', _⟩, hx, hy⟩
      have hxx' : x = x' := hx
      subst hxx'
      simpa only [rankOneProjFinTwo_apply_zero, PiLp.zero_apply] using
        congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) hy
    · ext i
      fin_cases i
      · simp [rankOneProjFinTwo_apply_zero, h0]
      · simp [rankOneProjFinTwo_apply_one]
  have hrng_iff :
      ∀ y : EuclideanSpace 𝕜 (Fin 2), y ∈ PaperLib.LinearPMap.range T ↔ y 1 = 0 := fun y ↦ by
    simp only [PaperLib.LinearPMap.mem_range, T, P]
    refine ⟨?_, fun hy1 ↦ ⟨⟨y, trivial⟩, ?_⟩⟩
    · rintro ⟨⟨x, _⟩, rfl⟩
      exact rankOneProjFinTwo_apply_one x
    · ext i
      fin_cases i
      · exact rankOneProjFinTwo_apply_zero y
      · simp [rankOneProjFinTwo_apply_one, hy1]
  have hker_ne_bot : T.ker ≠ ⊥ := fun hbot ↦ by
    have hmem : WithLp.toLp 2 ![(0 : 𝕜), 1] ∈ T.ker := (hker_iff _).mpr (by simp)
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 1) hmem
  have hrng_ne_bot : PaperLib.LinearPMap.range T ≠ ⊥ := fun hbot ↦ by
    have hmem : WithLp.toLp 2 ![(1 : 𝕜), 0] ∈ PaperLib.LinearPMap.range T :=
      (hrng_iff _).mpr (by simp)
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) hmem
  have hrng_ne_top : PaperLib.LinearPMap.range T ≠ ⊤ := fun htop ↦ by
    have hmem : WithLp.toLp 2 ![(0 : 𝕜), 1] ∈ PaperLib.LinearPMap.range T := by rw [htop]; trivial
    rw [hrng_iff] at hmem
    simp at hmem
  have hmp : T.moorePenrose = T := by
    refine (eq_moorePenrose_of_domain_eq hcl hd ?_ ?_ ?_ ?_).symm
    · rw [LinearMap.toPMap_domain, eq_comm, eq_top_iff]
      intro y _
      have hy1 : y - P y ∈ (PaperLib.LinearPMap.range T)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro z hz
        have hz1 : z 1 = 0 := (hrng_iff z).mp hz
        rw [finTwo_inner_eq]
        simp [P, rankOneProjFinTwo_apply_zero, hz1]
      have hy0 : P y ∈ PaperLib.LinearPMap.range T :=
        (hrng_iff (P y)).mpr (rankOneProjFinTwo_apply_one y)
      rw [← add_sub_cancel (P y) y]
      exact Submodule.add_mem_sup hy0 hy1
    · rw [LinearMap.toPMap_domain]; exact le_top
    · intro y
      have hPy_mem :
          P (y : EuclideanSpace 𝕜 (Fin 2)) ∈ (PaperLib.LinearPMap.range T).topologicalClosure :=
        (PaperLib.LinearPMap.range T).le_topologicalClosure
          ((hrng_iff (P (y : EuclideanSpace 𝕜 (Fin 2)))).mpr (rankOneProjFinTwo_apply_one _))
      have horth : (y : EuclideanSpace 𝕜 (Fin 2)) - P (y : EuclideanSpace 𝕜 (Fin 2)) ∈
          (PaperLib.LinearPMap.range T).topologicalClosureᗮ := by
        rw [← Submodule.orthogonal_orthogonal_eq_closure,
          (PaperLib.LinearPMap.range T)ᗮ.orthogonal_orthogonal, Submodule.mem_orthogonal]
        intro z hz
        have hz1 : z 1 = 0 := (hrng_iff z).mp hz
        rw [finTwo_inner_eq]
        simp [P, rankOneProjFinTwo_apply_zero, hz1]
      have hproj :
          (PaperLib.LinearPMap.range T).topologicalClosure.starProjection
              (y : EuclideanSpace 𝕜 (Fin 2)) =
            P (y : EuclideanSpace 𝕜 (Fin 2)) :=
        Submodule.eq_starProjection_of_mem_orthogonal hPy_mem horth
      rw [hproj]
      ext i
      fin_cases i
      · exact rankOneProjFinTwo_apply_zero _
      · exact rankOneProjFinTwo_apply_one _
    · intro y
      rw [Submodule.mem_orthogonal]
      intro k hk
      have hk0 : k 0 = 0 := (hker_iff k).mp hk
      have hTy1 : (T y : EuclideanSpace 𝕜 (Fin 2)) 1 = 0 :=
        rankOneProjFinTwo_apply_one (y : EuclideanSpace 𝕜 (Fin 2))
      rw [finTwo_inner_eq, hk0, hTy1]
      simp
  exact ⟨T, hcl, hd, hker_ne_bot, hrng_ne_bot, hrng_ne_top, hmp⟩

end Witnesses

end LinearPMap
