module

public import PaperLib.RingTheory.LocallyFiniteDerivation.Basic
public import PaperLib.RingTheory.LocallyFiniteDerivation.Isotropy
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative

import PaperLib.RingTheory.LocallyFiniteDerivation.Jordan
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.JordanChevalley.TensorProduct

/-!
# Multiplicative Jordan–Chevalley Decomposition for Locally Finite Automorphisms

This module constructs the canonical global multiplicative Jordan–Chevalley decomposition
`φ = φ.lfSemisimplePart hφ * φ.lfUnipotentPart hφ` of a locally finite `K`-algebra automorphism `φ`
on a commutative `K`-algebra `A` over a perfect field `K`:

1. **Locally semisimple automorphisms (`AlgEquiv.IsLocallySemisimple`)**: characterization via
   restrictions to finite-dimensional `φ`-stable subspaces and equivalence with global
   semisimplicity over algebraically closed fields.
2. **Canonical multiplicative Jordan–Chevalley factors (`AlgEquiv.lfSemisimplePart`,
   `AlgEquiv.lfUnipotentPart`)**: compatible assembly of `LinearMap.GeneralLinearGroup` Jordan
   factors across finite-dimensional stable subspaces, multiplicativity via tensor products,
   unipotence of `φ_u`, local (and over `IsAlgClosed K`, global) semisimplicity of `φ_s`,
   commutativity, uniqueness, conjugation equivariance, and isotropy containment.

## Main declarations

- `AlgEquiv.IsLocallySemisimple`, `AlgEquiv.isLocallySemisimple_def`,
  `AlgEquiv.IsSemisimple.isLocallySemisimple`,
  `AlgEquiv.isLocallySemisimple_iff_isSemisimple`.
- `AlgEquiv.lfSemisimplePart`, `AlgEquiv.lfUnipotentPart`,
  `AlgEquiv.lfSemisimplePart_mul_lfUnipotentPart`, `AlgEquiv.lfUnipotentPart_mul_lfSemisimplePart`,
  `AlgEquiv.commute_lfSemisimplePart_lfUnipotentPart`, `AlgEquiv.isUnipotent_lfUnipotentPart`,
  `AlgEquiv.isLocallySemisimple_lfSemisimplePart`,
  `AlgEquiv.isSemisimple_lfSemisimplePart_of_isAlgClosed`,
  `AlgEquiv.eq_lfSemisimplePart_and_lfUnipotentPart`,
  `AlgEquiv.lfSemisimplePart_conj`, `AlgEquiv.lfUnipotentPart_conj`,
  `AlgEquiv.isotropySubgroup_le_isotropySubgroup_lfSemisimplePart`,
  `AlgEquiv.isotropySubgroup_le_isotropySubgroup_lfUnipotentPart`.

## References

* Luis Cid, Marcelo Veloso, *On isotropy group of locally finite derivations on
  $\mathbb{K}[X,Y]$*, arXiv:2603.23709 (2026) (source licensed under CC BY 4.0).
-/

open scoped TensorProduct

namespace AlgEquiv

section LocallySemisimple

public section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A `K`-algebra automorphism `φ` of `A` is *locally semisimple* if `φ` is locally finite and its
restriction to every finite-dimensional `φ`-stable subspace is semisimple. -/
@[expose] def IsLocallySemisimple (φ : A ≃ₐ[K] A) : Prop :=
  φ.IsLocallyFinite ∧
    ∀ (V : Submodule K A) [Module.Finite K V] (hV : ∀ x ∈ V, φ x ∈ V),
      Module.End.IsSemisimple (φ.toLinearMap.restrict hV)

theorem isLocallySemisimple_def (φ : A ≃ₐ[K] A) :
    φ.IsLocallySemisimple ↔
      φ.IsLocallyFinite ∧
        ∀ (V : Submodule K A) [Module.Finite K V] (hV : ∀ x ∈ V, φ x ∈ V),
          Module.End.IsSemisimple (φ.toLinearMap.restrict hV) := Iff.rfl

theorem IsSemisimple.isLocallySemisimple {φ : A ≃ₐ[K] A} (hφ : φ.IsSemisimple) :
    φ.IsLocallySemisimple :=
  ⟨hφ.isLocallyFinite, fun V _ hV ↦ hφ.restrict_isSemisimple V hV⟩

theorem isLocallySemisimple_iff_isSemisimple [IsAlgClosed K] (φ : A ≃ₐ[K] A) :
    φ.IsLocallySemisimple ↔ φ.IsSemisimple :=
  (φ.isSemisimple_iff_isLocallyFinite_and_forall_submodule).symm

end

end LocallySemisimple

section MultiplicativeJordan

public section

variable {K A : Type*} [Field K] [PerfectField K] [CommRing A] [Algebra K A]

/-- Restrict an algebra automorphism `φ` to a finite-dimensional `φ`-stable subspace as an
element of `LinearMap.GeneralLinearGroup K V`. -/
noncomputable def restrictGL (φ : A ≃ₐ[K] A) {V : Submodule K A} [Module.Finite K V]
    (hV : ∀ x ∈ V, φ x ∈ V) : LinearMap.GeneralLinearGroup K V :=
  let f : V →ₗ[K] V := φ.toLinearMap.restrict hV
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (φ.injective (congrArg Subtype.val h))
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofBijective f ⟨hinj, LinearMap.surjective_of_injective hinj⟩)

omit [PerfectField K] in
@[simp]
theorem coe_restrictGL_apply (φ : A ≃ₐ[K] A) {V : Submodule K A} [Module.Finite K V]
    (hV : ∀ x ∈ V, φ x ∈ V) (x : V) :
    (((restrictGL φ hV : LinearMap.GeneralLinearGroup K V) : Module.End K V) x : A) = φ x.val := by
  rw [restrictGL, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv]
  rfl

private lemma restrictGL_semisimplePart_eq_of_mem {φ : A ≃ₐ[K] A}
    {V W : Submodule K A} [Module.Finite K V] [Module.Finite K W]
    (hV : ∀ x ∈ V, φ x ∈ V) (hW : ∀ x ∈ W, φ x ∈ W) {a : A} (haV : a ∈ V) (haW : a ∈ W) :
    (((LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hV) :
        LinearMap.GeneralLinearGroup K V) : Module.End K V) ⟨a, haV⟩ : A) =
      (((LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hW) :
        LinearMap.GeneralLinearGroup K W) : Module.End K W) ⟨a, haW⟩ : A) := by
  let U : Submodule K A := V ⊔ W
  have hU : ∀ x ∈ U, φ x ∈ U := fun x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hV v hv))
      (Submodule.mem_sup_right (hW w hw))
  let iV : V →ₗ[K] U := Submodule.inclusion le_sup_left
  let iW : W →ₗ[K] U := Submodule.inclusion le_sup_right
  have hiV : iV.comp (restrictGL φ hV : Module.End K V) =
      (restrictGL φ hU : Module.End K U).comp iV := LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have hiW : iW.comp (restrictGL φ hW : Module.End K W) =
      (restrictGL φ hU : Module.End K U).comp iW := LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have h1 := LinearMap.congr_fun
    (LinearMap.GeneralLinearGroup.comp_semisimplePart_eq_of_comp_eq iV _ _ hiV) ⟨a, haV⟩
  have h2 := LinearMap.congr_fun
    (LinearMap.GeneralLinearGroup.comp_semisimplePart_eq_of_comp_eq iW _ _ hiW) ⟨a, haW⟩
  exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm

/-- Pointwise evaluation of the canonical semisimple part of a locally finite automorphism `φ`. -/
private noncomputable def lfSemisimplePartFun (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite)
    (a : A) : A :=
  have : Module.Finite K (φ.orbitSubmodule a) := hφ a
  (((LinearMap.GeneralLinearGroup.semisimplePart
      (restrictGL φ fun _ hx ↦ φ.map_mem_orbitSubmodule hx) :
        LinearMap.GeneralLinearGroup K (φ.orbitSubmodule a)) :
      Module.End K (φ.orbitSubmodule a)) ⟨a, φ.self_mem_orbitSubmodule a⟩ : A)

private lemma lfSemisimplePartFun_eq_restrict {φ : A ≃ₐ[K] A} (hφ : φ.IsLocallyFinite)
    {V : Submodule K A} [Module.Finite K V] (hV : ∀ x ∈ V, φ x ∈ V) {a : A} (ha : a ∈ V) :
    lfSemisimplePartFun φ hφ a =
      (((LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hV) :
        LinearMap.GeneralLinearGroup K V) : Module.End K V) ⟨a, ha⟩ : A) := by
  have : Module.Finite K (φ.orbitSubmodule a) := hφ a
  exact restrictGL_semisimplePart_eq_of_mem _ hV (φ.self_mem_orbitSubmodule a) ha

private noncomputable def lfSemisimplePartAlgHom (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    A →ₐ[K] A where
  toFun := lfSemisimplePartFun φ hφ
  map_one' := by
    let V : Submodule K A := K ∙ 1
    have hV : ∀ x ∈ V, φ x ∈ V := fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul, map_one]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
    rw [lfSemisimplePartFun_eq_restrict hφ hV (Submodule.mem_span_singleton_self 1)]
    have hone : restrictGL φ hV = 1 := Units.ext (LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      change φ (c • 1) = c • 1
      rw [map_smul, map_one]))
    rw [hone, LinearMap.GeneralLinearGroup.semisimplePart_eq_self
      LinearMap.GeneralLinearGroup.isSemisimple_one]
    rfl
  map_mul' a b := by
    let V := φ.orbitSubmodule a
    let W := φ.orbitSubmodule b
    have : Module.Finite K V := hφ a
    have : Module.Finite K W := hφ b
    have hV : ∀ x ∈ V, φ x ∈ V := fun _ hx ↦ φ.map_mem_orbitSubmodule hx
    have hW : ∀ x ∈ W, φ x ∈ W := fun _ hx ↦ φ.map_mem_orbitSubmodule hx
    let m : V ⊗[K] W →ₗ[K] A :=
      TensorProduct.lift
        { toFun := fun v ↦
            { toFun := fun w ↦ v.val * w.val
              map_add' := fun _ _ ↦ by simp [mul_add]
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext; simp [add_mul]
          map_smul' := fun _ _ ↦ by ext; simp }
    let U : Submodule K A := LinearMap.range m
    have : Module.Finite K U := Module.Finite.range m
    have hU : ∀ x ∈ U, φ x ∈ U := fun x hx ↦ by
      rcases hx with ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul v w =>
        refine ⟨⟨φ v.val, hV v.val v.property⟩ ⊗ₜ[K] ⟨φ w.val, hW w.val w.property⟩, ?_⟩
        simp [m, map_mul]
      | add _ _ hz₁ hz₂ => rw [map_add, map_add]; exact Submodule.add_mem _ hz₁ hz₂
    let m' : V ⊗[K] W →ₗ[K] U := m.rangeRestrict
    have hinter : m'.comp ((LinearMap.GeneralLinearGroup.tensorProduct (restrictGL φ hV)
        (restrictGL φ hW) : LinearMap.GeneralLinearGroup K (V ⊗[K] W)) :
          Module.End K (V ⊗[K] W)) =
        ((restrictGL φ hU : LinearMap.GeneralLinearGroup K U) : Module.End K U).comp m' :=
      TensorProduct.ext' fun v w ↦ Subtype.ext (by simp [m', m, map_mul])
    have hcomp := LinearMap.congr_fun
      (LinearMap.GeneralLinearGroup.comp_semisimplePart_eq_of_comp_eq m' _ _ hinter)
      (⟨a, φ.self_mem_orbitSubmodule a⟩ ⊗ₜ[K] ⟨b, φ.self_mem_orbitSubmodule b⟩)
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.GeneralLinearGroup.semisimplePart_tensorProduct,
      LinearMap.GeneralLinearGroup.tensorProduct_tmul] at hcomp
    have hval := congrArg Subtype.val hcomp
    have hab : a * b ∈ U :=
      ⟨⟨a, φ.self_mem_orbitSubmodule a⟩ ⊗ₜ[K] ⟨b, φ.self_mem_orbitSubmodule b⟩, rfl⟩
    change lfSemisimplePartFun φ hφ a * lfSemisimplePartFun φ hφ b =
      (((LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hU) :
        LinearMap.GeneralLinearGroup K U) : Module.End K U) ⟨a * b, hab⟩ : A) at hval
    rw [hval, ← lfSemisimplePartFun_eq_restrict hφ hU hab]
  map_zero' := by
    let V : Submodule K A := ⊥
    have hV : ∀ x ∈ V, φ x ∈ V := fun x hx ↦ by
      simp only [V, Submodule.mem_bot] at hx ⊢; simp [hx]
    rw [lfSemisimplePartFun_eq_restrict hφ hV (Submodule.zero_mem V)]
    exact congrArg Subtype.val (map_zero _)
  map_add' a b := by
    let V := φ.orbitSubmodule a ⊔ φ.orbitSubmodule b
    have : Module.Finite K (φ.orbitSubmodule a) := hφ a
    have : Module.Finite K (φ.orbitSubmodule b) := hφ b
    have hV : ∀ x ∈ V, φ x ∈ V := fun x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (φ.map_mem_orbitSubmodule hu))
        (Submodule.mem_sup_right (φ.map_mem_orbitSubmodule hv))
    have ha : a ∈ V := Submodule.mem_sup_left (φ.self_mem_orbitSubmodule a)
    have hb : b ∈ V := Submodule.mem_sup_right (φ.self_mem_orbitSubmodule b)
    have hab : a + b ∈ V := Submodule.add_mem _ ha hb
    rw [lfSemisimplePartFun_eq_restrict hφ hV ha, lfSemisimplePartFun_eq_restrict hφ hV hb,
      lfSemisimplePartFun_eq_restrict hφ hV hab, ← Submodule.coe_add, ← map_add]
    rfl
  commutes' r := by
    let V : Submodule K A := K ∙ 1
    have hV : ∀ x ∈ V, φ x ∈ V := fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul, map_one]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
    have hr : algebraMap K A r ∈ V := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self 1)
    rw [lfSemisimplePartFun_eq_restrict hφ hV hr]
    have hone : restrictGL φ hV = 1 := Units.ext (LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      change φ (c • 1) = c • 1
      rw [map_smul, map_one]))
    rw [hone, LinearMap.GeneralLinearGroup.semisimplePart_eq_self
      LinearMap.GeneralLinearGroup.isSemisimple_one]
    rfl

/-- The canonical semisimple factor `φ_s` of a locally finite automorphism `φ` over a perfect
field `K`. -/
noncomputable def lfSemisimplePart (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) : A ≃ₐ[K] A :=
  AlgEquiv.ofBijective (lfSemisimplePartAlgHom φ hφ)
    ⟨fun a b hab ↦ by
      let V := φ.orbitSubmodule a ⊔ φ.orbitSubmodule b
      have : Module.Finite K (φ.orbitSubmodule a) := hφ a
      have : Module.Finite K (φ.orbitSubmodule b) := hφ b
      have hV : ∀ x ∈ V, φ x ∈ V := fun x hx ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
        rw [map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (φ.map_mem_orbitSubmodule hu))
          (Submodule.mem_sup_right (φ.map_mem_orbitSubmodule hv))
      have ha : a ∈ V := Submodule.mem_sup_left (φ.self_mem_orbitSubmodule a)
      have hb : b ∈ V := Submodule.mem_sup_right (φ.self_mem_orbitSubmodule b)
      change lfSemisimplePartFun φ hφ a = lfSemisimplePartFun φ hφ b at hab
      rw [lfSemisimplePartFun_eq_restrict hφ hV ha, lfSemisimplePartFun_eq_restrict hφ hV hb] at hab
      let g := LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hV)
      have hinj : (⟨a, ha⟩ : V) = ⟨b, hb⟩ :=
        g.toLinearEquiv.injective (Subtype.ext hab)
      exact congrArg Subtype.val hinj,
    fun b ↦ by
      have : Module.Finite K (φ.orbitSubmodule b) := hφ b
      let hV : ∀ x ∈ φ.orbitSubmodule b, φ x ∈ φ.orbitSubmodule b := fun _ hx ↦
        φ.map_mem_orbitSubmodule hx
      let g := LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hV)
      obtain ⟨⟨a, ha⟩, hga⟩ := g.toLinearEquiv.surjective ⟨b, φ.self_mem_orbitSubmodule b⟩
      refine ⟨a, ?_⟩
      change lfSemisimplePartFun φ hφ a = b
      rw [lfSemisimplePartFun_eq_restrict hφ hV ha]
      exact congrArg Subtype.val hga⟩

/-- The canonical unipotent factor `φ_u := φ_s⁻¹ * φ` of a locally finite automorphism `φ` over
a perfect field `K`. -/
noncomputable def lfUnipotentPart (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) : A ≃ₐ[K] A :=
  (φ.lfSemisimplePart hφ)⁻¹ * φ

@[simp, grind =]
theorem lfSemisimplePart_mul_lfUnipotentPart (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    φ.lfSemisimplePart hφ * φ.lfUnipotentPart hφ = φ :=
  mul_inv_cancel_left _ _

/-- On any finite-dimensional `φ`-stable subspace `V`, `φ.lfSemisimplePart hφ` restricts to
`(restrictGL φ hV).semisimplePart`. -/
theorem lfSemisimplePart_apply_eq_restrict {φ : A ≃ₐ[K] A} (hφ : φ.IsLocallyFinite)
    {V : Submodule K A} [Module.Finite K V] (hV : ∀ x ∈ V, φ x ∈ V) {a : A} (ha : a ∈ V) :
    φ.lfSemisimplePart hφ a =
      (((LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hV) :
        LinearMap.GeneralLinearGroup K V) : Module.End K V) ⟨a, ha⟩ : A) :=
  lfSemisimplePartFun_eq_restrict hφ hV ha

private lemma lfSemisimplePart_symm_apply_eq_restrict {φ : A ≃ₐ[K] A} (hφ : φ.IsLocallyFinite)
    {V : Submodule K A} [Module.Finite K V] (hV : ∀ x ∈ V, φ x ∈ V) {a : A} (ha : a ∈ V) :
    (φ.lfSemisimplePart hφ)⁻¹ a =
      ((((LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hV))⁻¹ :
        LinearMap.GeneralLinearGroup K V) : Module.End K V) ⟨a, ha⟩ : A) := by
  let g := LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hV)
  apply (φ.lfSemisimplePart hφ).injective
  change ((φ.lfSemisimplePart hφ) * (φ.lfSemisimplePart hφ)⁻¹) a =
    φ.lfSemisimplePart hφ ((g⁻¹ : LinearMap.GeneralLinearGroup K V).toLinearEquiv ⟨a, ha⟩ : A)
  rw [mul_inv_cancel, AlgEquiv.one_apply,
    lfSemisimplePart_apply_eq_restrict hφ hV (Submodule.coe_mem _)]
  exact (congrArg Subtype.val (g.toLinearEquiv.apply_symm_apply ⟨a, ha⟩)).symm

/-- On any finite-dimensional `φ`-stable subspace `V`, `φ.lfUnipotentPart hφ` restricts to
`(restrictGL φ hV).unipotentPart`. -/
theorem lfUnipotentPart_apply_eq_restrict {φ : A ≃ₐ[K] A} (hφ : φ.IsLocallyFinite)
    {V : Submodule K A} [Module.Finite K V] (hV : ∀ x ∈ V, φ x ∈ V) {a : A} (ha : a ∈ V) :
    φ.lfUnipotentPart hφ a =
      (((LinearMap.GeneralLinearGroup.unipotentPart (restrictGL φ hV) :
        LinearMap.GeneralLinearGroup K V) : Module.End K V) ⟨a, ha⟩ : A) := by
  change (φ.lfSemisimplePart hφ)⁻¹ (φ a) = _
  rw [lfSemisimplePart_symm_apply_eq_restrict hφ hV (hV a ha),
    LinearMap.GeneralLinearGroup.unipotentPart_eq_semisimplePart_inv_mul]
  rfl

/-- `φ.lfSemisimplePart hφ` and `φ.lfUnipotentPart hφ` commute. -/
theorem commute_lfSemisimplePart_lfUnipotentPart (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    Commute (φ.lfSemisimplePart hφ) (φ.lfUnipotentPart hφ) := by
  rw [commute_iff_eq]
  ext a
  have : Module.Finite K (φ.orbitSubmodule a) := hφ a
  let hV : ∀ x ∈ φ.orbitSubmodule a, φ x ∈ φ.orbitSubmodule a := fun _ hx ↦
    φ.map_mem_orbitSubmodule hx
  have ha := φ.self_mem_orbitSubmodule a
  have hsa : φ.lfSemisimplePart hφ a ∈ φ.orbitSubmodule a := by
    rw [lfSemisimplePart_apply_eq_restrict hφ hV ha]; exact Submodule.coe_mem _
  have hua : φ.lfUnipotentPart hφ a ∈ φ.orbitSubmodule a := by
    rw [lfUnipotentPart_apply_eq_restrict hφ hV ha]; exact Submodule.coe_mem _
  change φ.lfSemisimplePart hφ (φ.lfUnipotentPart hφ a) =
    φ.lfUnipotentPart hφ (φ.lfSemisimplePart hφ a)
  rw [lfSemisimplePart_apply_eq_restrict hφ hV hua, lfUnipotentPart_apply_eq_restrict hφ hV hsa]
  have h1 : (⟨φ.lfUnipotentPart hφ a, hua⟩ : φ.orbitSubmodule a) =
      (LinearMap.GeneralLinearGroup.unipotentPart (restrictGL φ hV) :
        Module.End K (φ.orbitSubmodule a)) ⟨a, ha⟩ :=
    Subtype.ext (lfUnipotentPart_apply_eq_restrict hφ hV ha)
  have h2 : (⟨φ.lfSemisimplePart hφ a, hsa⟩ : φ.orbitSubmodule a) =
      (LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hV) :
        Module.End K (φ.orbitSubmodule a)) ⟨a, ha⟩ :=
    Subtype.ext (lfSemisimplePart_apply_eq_restrict hφ hV ha)
  rw [h1, h2]
  exact congrArg Subtype.val (LinearMap.congr_fun
    (LinearMap.GeneralLinearGroup.commute_semisimplePart_unipotentPart
      (restrictGL φ hV)).units_val.eq ⟨a, ha⟩)

theorem lfUnipotentPart_mul_lfSemisimplePart (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    φ.lfUnipotentPart hφ * φ.lfSemisimplePart hφ = φ := by
  rw [(commute_lfSemisimplePart_lfUnipotentPart φ hφ).symm.eq,
    lfSemisimplePart_mul_lfUnipotentPart]

/-- `φ.lfUnipotentPart hφ` is unipotent. -/
theorem isUnipotent_lfUnipotentPart (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    (φ.lfUnipotentPart hφ).IsUnipotent := by
  intro a
  have : Module.Finite K (φ.orbitSubmodule a) := hφ a
  let hV : ∀ x ∈ φ.orbitSubmodule a, φ x ∈ φ.orbitSubmodule a := fun _ hx ↦
    φ.map_mem_orbitSubmodule hx
  obtain ⟨k, hk⟩ := (LinearMap.GeneralLinearGroup.isUnipotent_def _).mp
    (LinearMap.GeneralLinearGroup.isUnipotent_unipotentPart (restrictGL φ hV))
  refine ⟨k, ?_⟩
  have hpow : ∀ m : ℕ, ∀ x : A, (hx : x ∈ φ.orbitSubmodule a) →
      (((φ.lfUnipotentPart hφ).toLinearMap - LinearMap.id : Module.End K A) ^ m) x =
        ((((LinearMap.GeneralLinearGroup.unipotentPart (restrictGL φ hV) :
          Module.End K (φ.orbitSubmodule a)) - 1) ^ m) ⟨x, hx⟩ : A) := fun m ↦ by
    induction m with
    | zero => intro x hx; rfl
    | succ m ih =>
      intro x hx
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih x hx]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
        one_apply_eq_self]
      rw [lfUnipotentPart_apply_eq_restrict hφ hV (Submodule.coe_mem _)]
      rfl
  rw [hpow k a (φ.self_mem_orbitSubmodule a), hk, LinearMap.zero_apply, Submodule.coe_zero]

/-- `φ.lfSemisimplePart hφ` is locally semisimple over any perfect field `K`. -/
theorem isLocallySemisimple_lfSemisimplePart (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    (φ.lfSemisimplePart hφ).IsLocallySemisimple := by
  have hLF : (φ.lfSemisimplePart hφ).IsLocallyFinite := fun a ↦ by
    have : Module.Finite K (φ.orbitSubmodule a) := hφ a
    have hV : ∀ x ∈ φ.orbitSubmodule a, φ.lfSemisimplePart hφ x ∈ φ.orbitSubmodule a :=
      fun x hx ↦ by
        rw [lfSemisimplePart_apply_eq_restrict hφ (fun _ hy ↦ φ.map_mem_orbitSubmodule hy) hx]
        exact Submodule.coe_mem _
    exact Module.End.finite_orbitSubmodule_of_mem_stable hV (φ.self_mem_orbitSubmodule a)
  refine ⟨hLF, fun V _ hV ↦ ?_⟩
  obtain ⟨W, _, hVW, hW⟩ := Module.End.exists_finite_stable_sup φ.toLinearMap hφ V
  have hW_ss : Module.End.IsSemisimple
      (LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hW) : Module.End K W) :=
    (LinearMap.GeneralLinearGroup.isSemisimple_def _).mp
      (LinearMap.GeneralLinearGroup.isSemisimple_semisimplePart _)
  have hV_W : ∀ x ∈ (V.comap W.subtype),
      (LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hW) : Module.End K W) x ∈
        V.comap W.subtype := by
    intro ⟨x, hxW⟩ hxV
    rw [Submodule.mem_comap] at hxV ⊢
    change ((LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hW) :
      Module.End K W) ⟨x, hxW⟩ : A) ∈ V
    rw [← lfSemisimplePart_apply_eq_restrict hφ hW hxW]
    exact hV x hxV
  have hrest := hW_ss.restrict hV_W
  let fMap : V →ₗ[K] (V.comap W.subtype : Submodule K W) :=
    { toFun := fun v ↦ ⟨⟨v.val, hVW v.property⟩, v.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : V ≃ₗ[K] (V.comap W.subtype : Submodule K W) :=
    LinearEquiv.ofBijective fMap
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.val.val) h),
       fun ⟨⟨y, _⟩, hy⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  refine (e.isSemisimple_iff _ _ ?_).mpr hrest
  apply LinearMap.ext
  rintro ⟨v, hv⟩
  apply Subtype.ext
  apply Subtype.ext
  change φ.lfSemisimplePart hφ v =
    ((LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hW) :
      Module.End K W) ⟨v, hVW hv⟩ : A)
  exact lfSemisimplePart_apply_eq_restrict hφ hW (hVW hv)

/-- Over an algebraically closed field `K`, `φ.lfSemisimplePart hφ` is globally semisimple. -/
theorem isSemisimple_lfSemisimplePart_of_isAlgClosed [IsAlgClosed K]
    (φ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    (φ.lfSemisimplePart hφ).IsSemisimple :=
  (isLocallySemisimple_iff_isSemisimple _).mp (isLocallySemisimple_lfSemisimplePart φ hφ)

/-- Uniqueness of the multiplicative Jordan–Chevalley decomposition for locally finite
automorphisms. -/
theorem eq_lfSemisimplePart_and_lfUnipotentPart {φ S U : A ≃ₐ[K] A}
    (hφ : φ.IsLocallyFinite) (hmul : S * U = φ)
    (hS : S.IsLocallySemisimple) (hU : U.IsUnipotent) (hSU : Commute S U) :
    S = φ.lfSemisimplePart hφ ∧ U = φ.lfUnipotentPart hφ := by
  have hSS : S = φ.lfSemisimplePart hφ := by
    ext a
    let T : Module.End K A := U.toLinearMap - LinearMap.id
    have hcomm : ∀ x : A, S.toLinearMap (T x) = T (S.toLinearMap x) := fun x ↦ by
      have hc := DFunLike.congr_fun hSU.eq x
      simp only [T, LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
        map_sub]
      change S (U x) - S x = U (S x) - S x
      have hc' : S (U x) = U (S x) := hc
      rw [hc']
    have hTg : ∀ b : A, ∃ n : ℕ, (T ^ n) b = 0 := fun b ↦ hU b
    obtain ⟨W, _, haW, hSW, hTW⟩ :=
      Module.End.exists_joint_stable_finite_submodule hS.1 hTg hcomm a
    have hSW' : ∀ x ∈ W, S x ∈ W := hSW
    have hUW : ∀ x ∈ W, U x ∈ W := fun x hx ↦ by
      have heq : U x = T x + x := by simp [T]
      rw [heq]; exact Submodule.add_mem _ (hTW x hx) hx
    have hφW : ∀ x ∈ W, φ x ∈ W := fun x hx ↦ by
      rw [← hmul]; exact hSW' _ (hUW x hx)
    have hUnip : LinearMap.GeneralLinearGroup.IsUnipotent (restrictGL U hUW) := by
      rw [LinearMap.GeneralLinearGroup.isUnipotent_def]
      exact Module.End.isNilpotent_restrict_of_forall_pow_eq_zero hTW hTg
    have hSSW : LinearMap.GeneralLinearGroup.IsSemisimple (restrictGL S hSW') := by
      rw [LinearMap.GeneralLinearGroup.isSemisimple_def]
      exact hS.2 W hSW'
    have hC : Commute (restrictGL S hSW') (restrictGL U hUW) :=
      Units.ext (LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (DFunLike.congr_fun hSU.eq x))
    have hMul : restrictGL φ hφW = restrictGL S hSW' * restrictGL U hUW :=
      Units.ext (LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (by
        change φ x = S (U x); rw [← hmul]; rfl))
    have hjd := (LinearMap.GeneralLinearGroup.eq_jordanDecomposition_iff
      (restrictGL φ hφW) (restrictGL S hSW') (restrictGL U hUW)).mpr
        ⟨hSSW, hUnip, hC, hMul⟩
    have hs_eq : LinearMap.GeneralLinearGroup.semisimplePart (restrictGL φ hφW) =
        restrictGL S hSW' := by
      rw [LinearMap.GeneralLinearGroup.semisimplePart_def, ← hjd]
    rw [lfSemisimplePart_apply_eq_restrict hφ hφW haW, hs_eq]
    rfl
  refine ⟨hSS, ?_⟩
  rw [lfUnipotentPart, ← hSS, ← hmul, inv_mul_cancel_left]

theorem eq_lfSemisimplePart_and_lfUnipotentPart_of_isSemisimple {φ S U : A ≃ₐ[K] A}
    (hφ : φ.IsLocallyFinite) (hmul : S * U = φ)
    (hS : S.IsSemisimple) (hU : U.IsUnipotent) (hSU : Commute S U) :
    S = φ.lfSemisimplePart hφ ∧ U = φ.lfUnipotentPart hφ :=
  eq_lfSemisimplePart_and_lfUnipotentPart hφ hmul hS.isLocallySemisimple hU hSU

/-- Conjugation equivariance of the multiplicative Jordan–Chevalley decomposition. -/
theorem lfSemisimplePart_conj (φ σ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    (σ * φ * σ⁻¹).lfSemisimplePart ((isLocallyFinite_conj_iff φ σ).mpr hφ) =
      σ * φ.lfSemisimplePart hφ * σ⁻¹ := by
  have hmul : (σ * φ.lfSemisimplePart hφ * σ⁻¹) * (σ * φ.lfUnipotentPart hφ * σ⁻¹) =
      σ * φ * σ⁻¹ := by
    calc (σ * φ.lfSemisimplePart hφ * σ⁻¹) * (σ * φ.lfUnipotentPart hφ * σ⁻¹) =
          σ * (φ.lfSemisimplePart hφ * φ.lfUnipotentPart hφ) * σ⁻¹ := by group
      _ = σ * φ * σ⁻¹ := by rw [lfSemisimplePart_mul_lfUnipotentPart]
  have hS : (σ * φ.lfSemisimplePart hφ * σ⁻¹).IsLocallySemisimple := by
    refine ⟨(isLocallyFinite_conj_iff _ σ).mpr (isLocallySemisimple_lfSemisimplePart φ hφ).1,
      fun V _ hV ↦ ?_⟩
    let W := V.map σ⁻¹.toLinearMap
    have : Module.Finite K W := inferInstance
    have hW : ∀ x ∈ W, φ.lfSemisimplePart hφ x ∈ W := fun x hx ↦ by
      rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
      refine ⟨(σ * φ.lfSemisimplePart hφ * σ⁻¹) v, hV _ hv, ?_⟩
      change σ⁻¹ (σ (φ.lfSemisimplePart hφ (σ⁻¹ v))) = _
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rfl
    let e : W ≃ₗ[K] V :=
      LinearEquiv.ofLinearMap
        (LinearMap.codRestrict V (σ.toLinearEquiv.toLinearMap.comp W.subtype) fun ⟨x, hx⟩ ↦ by
          rcases Submodule.mem_map.mp hx with ⟨v, hv, rfl⟩
          change (σ * σ⁻¹) v ∈ V
          rw [mul_inv_cancel, AlgEquiv.one_apply]
          exact hv)
        (LinearMap.codRestrict W (σ⁻¹.toLinearEquiv.toLinearMap.comp V.subtype) fun x ↦
          Submodule.mem_map_of_mem x.property)
        (LinearMap.ext fun ⟨v, _⟩ ↦ Subtype.ext (by
          change (σ * σ⁻¹) v = v; rw [mul_inv_cancel, AlgEquiv.one_apply]))
        (LinearMap.ext fun ⟨w, _⟩ ↦ Subtype.ext (by
          change (σ⁻¹ * σ) w = w; rw [inv_mul_cancel, AlgEquiv.one_apply]))
    refine (e.isSemisimple_iff _ _ ?_).mp ((isLocallySemisimple_lfSemisimplePart φ hφ).2 W hW)
    apply LinearMap.ext
    rintro ⟨w, _⟩
    apply Subtype.ext
    change σ (φ.lfSemisimplePart hφ w) = (σ * φ.lfSemisimplePart hφ * σ⁻¹) (σ w)
    have heq : (σ * φ.lfSemisimplePart hφ * σ⁻¹) (σ w) =
        σ (φ.lfSemisimplePart hφ ((σ⁻¹ * σ) w)) := rfl
    rw [heq, inv_mul_cancel, AlgEquiv.one_apply]
  have hU : (σ * φ.lfUnipotentPart hφ * σ⁻¹).IsUnipotent :=
    (isUnipotent_conj_iff _ σ).mpr (isUnipotent_lfUnipotentPart φ hφ)
  have hC : Commute (σ * φ.lfSemisimplePart hφ * σ⁻¹) (σ * φ.lfUnipotentPart hφ * σ⁻¹) := by
    rw [commute_iff_eq]
    calc (σ * φ.lfSemisimplePart hφ * σ⁻¹) * (σ * φ.lfUnipotentPart hφ * σ⁻¹) =
          σ * (φ.lfSemisimplePart hφ * φ.lfUnipotentPart hφ) * σ⁻¹ := by group
      _ = σ * (φ.lfUnipotentPart hφ * φ.lfSemisimplePart hφ) * σ⁻¹ := by
          rw [(commute_lfSemisimplePart_lfUnipotentPart φ hφ).eq]
      _ = (σ * φ.lfUnipotentPart hφ * σ⁻¹) * (σ * φ.lfSemisimplePart hφ * σ⁻¹) := by group
  exact (eq_lfSemisimplePart_and_lfUnipotentPart
    ((isLocallyFinite_conj_iff φ σ).mpr hφ) hmul hS hU hC).1.symm

theorem lfUnipotentPart_conj (φ σ : A ≃ₐ[K] A) (hφ : φ.IsLocallyFinite) :
    (σ * φ * σ⁻¹).lfUnipotentPart ((isLocallyFinite_conj_iff φ σ).mpr hφ) =
      σ * φ.lfUnipotentPart hφ * σ⁻¹ := by
  rw [lfUnipotentPart, lfSemisimplePart_conj φ σ hφ, lfUnipotentPart]
  group

theorem isotropySubgroup_le_isotropySubgroup_lfSemisimplePart (φ : A ≃ₐ[K] A)
    (hφ : φ.IsLocallyFinite) :
    φ.isotropySubgroup ≤ (φ.lfSemisimplePart hφ).isotropySubgroup := fun σ hσ ↦ by
  rw [mem_isotropySubgroup_iff_conj] at hσ ⊢
  have hconj := lfSemisimplePart_conj φ σ hφ
  have h1 : (σ * φ * σ⁻¹).lfSemisimplePart ((isLocallyFinite_conj_iff φ σ).mpr hφ) =
      φ.lfSemisimplePart hφ := by
    congr 1
  exact hconj.symm.trans h1

theorem isotropySubgroup_le_isotropySubgroup_lfUnipotentPart (φ : A ≃ₐ[K] A)
    (hφ : φ.IsLocallyFinite) :
    φ.isotropySubgroup ≤ (φ.lfUnipotentPart hφ).isotropySubgroup := fun σ hσ ↦ by
  rw [mem_isotropySubgroup_iff_conj] at hσ ⊢
  have hconj := lfUnipotentPart_conj φ σ hφ
  have h1 : (σ * φ * σ⁻¹).lfUnipotentPart ((isLocallyFinite_conj_iff φ σ).mpr hφ) =
      φ.lfUnipotentPart hφ := by
    congr 1
  exact hconj.symm.trans h1

end

end MultiplicativeJordan

end AlgEquiv
