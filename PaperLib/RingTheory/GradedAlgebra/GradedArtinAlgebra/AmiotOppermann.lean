module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Indecomposable
public import TauCeti.Algebra.Homology.TotallyAcyclic.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.DualNumber.Grading

/-!
# Grading Automorphisms, Twist Functors, and the Amiot–Oppermann Gradability Criterion

For an internally `ℤ`-graded `k`-algebra `Λ = ⨁_{i ∈ ℤ} 𝒜 i` over a field `k`, each `s : kˣ`
induces a `k`-algebra automorphism `gradingAut 𝒜 s : Λ ≃ₐ[k] Λ` scaling `𝒜 i` by `s ^ i`.
Restricting scalars yields the exact twist autoequivalence `twistFunctor 𝒜 s` on `ModuleCat Λ`
(restricting to `FGModuleCat Λ`), preserving finite generation, projectivity, indecomposability,
and `TauCeti.IsGorensteinProjective`. Over an algebraically closed field `k`, a finitely generated
module `M` over a finite-dimensional `ℤ`-graded `k`-algebra is gradable iff infinitely many twists
`(twistFunctor 𝒜 s).obj M` are isomorphic to `M`.

## Main definitions

* `PaperLib.GradedModuleCat.gradingAut`: the `k`-algebra automorphism `α_s : Λ ≃ₐ[k] Λ` scaling
  each homogeneous component `𝒜 i` by `s ^ i`.
* `PaperLib.GradedModuleCat.twistFunctor`, `PaperLib.GradedModuleCat.twistEquivalence`,
  `PaperLib.GradedModuleCat.twistFGFunctor`, `PaperLib.GradedModuleCat.twistFGEquivalence`:
  scalar-twist autoequivalences on `ModuleCat Λ` and `FGModuleCat Λ`.
* `PaperLib.GradedModuleCat.twistFunctorCompIso`, `PaperLib.GradedModuleCat.twistFunctorCompObjIso`,
  `PaperLib.GradedModuleCat.twistFunctorToModuleCatIso`: composition of scalar twists and
  canonical twist-invariance of graded modules.

## Main results

* `PaperLib.GradedModuleCat.isGorensteinProjective_twistFunctor_obj_iff`: twist invariance of
  Gorenstein-projectivity.
* `PaperLib.GradedModuleCat.exists_gradedModule_of_infinite_twist_iso`,
  `PaperLib.GradedModuleCat.exists_gradedModule_of_infinite_twist_pair`,
  `PaperLib.GradedModuleCat.exists_gradedModule_iff_infinite_twist_iso`: characteristic-free
  Amiot–Oppermann gradability criteria.

Companion LaTeX exposition:.

## References

* C. Amiot and S. Oppermann, *The image of the derived category in the cluster category*, Int.
  Math. Res. Not. IMRN (2013), no. 4, 733–760, DOI `10.1093/imrn/rns010`.
* C. Amiot and S. Oppermann, *Cluster equivalence and graded derived equivalence*, Doc. Math. 19
  (2014), 1155–1206, DOI `10.4171/dm/478`.
* R. Gordon and E. L. Green, *Graded Artin algebras*, J. Algebra 76 (1982), no. 1, 111–137, DOI
  `10.1016/0021-8693(82)90240-x`.
-/

public section

namespace PaperLib.GradedModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.GradedModuleCat

universe u

/-! ### Part 1: Grading automorphisms and module twist functors -/

section Twist

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]
variable (𝒜 : ℤ → Submodule k Λ) [GradedAlgebra 𝒜]

private noncomputable def gradingScale {M : Type u} [AddCommGroup M] [Module k M]
    (ℳ : ℤ → Submodule k M) [DirectSum.Decomposition ℳ] (s : kˣ) : M →ₗ[k] M :=
  (DirectSum.toModule k ℤ M fun i ↦ ((s ^ i : kˣ) : k) • (ℳ i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℳ).toLinearMap

private lemma gradingScale_apply {M : Type u} [AddCommGroup M] [Module k M]
    (ℳ : ℤ → Submodule k M) [DirectSum.Decomposition ℳ] {i : ℤ} {x : M} (hx : x ∈ ℳ i)
    (s : kˣ) : gradingScale ℳ s x = (s ^ i : kˣ) • x := by
  simp only [gradingScale, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem ℳ hx,
    ← DirectSum.lof_eq_of k ℤ (fun j ↦ ℳ j), DirectSum.toModule_lof]; rfl

private lemma gradingScale_comp {M : Type u} [AddCommGroup M] [Module k M]
    (ℳ : ℤ → Submodule k M) [DirectSum.Decomposition ℳ] (s t : kˣ) :
    gradingScale ℳ s ∘ₗ gradingScale ℳ t = gradingScale ℳ (s * t) := by
  refine DirectSum.decompose_lhom_ext ℳ fun i ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
  have htx : gradingScale ℳ t x ∈ ℳ i :=
    (gradingScale_apply ℳ hx t).symm ▸ (ℳ i).smul_mem ((t ^ i : kˣ) : k) hx
  simp only [LinearMap.comp_apply, Submodule.coe_subtype]
  rw [gradingScale_apply ℳ htx, gradingScale_apply ℳ hx, gradingScale_apply ℳ hx, smul_smul,
    mul_zpow]

private lemma gradingScale_one {M : Type u} [AddCommGroup M] [Module k M]
    (ℳ : ℤ → Submodule k M) [DirectSum.Decomposition ℳ] :
    gradingScale ℳ (1 : kˣ) = LinearMap.id :=
  DirectSum.decompose_lhom_ext ℳ fun _ ↦ LinearMap.ext fun ⟨_, hx⟩ ↦ by
    simp [gradingScale_apply ℳ hx]

/-- The grading `k`-algebra automorphism `α_s : Λ ≃ₐ[k] Λ` associated to `s : kˣ`, acting on each
homogeneous piece `𝒜 i` as scalar multiplication by `s ^ i`. -/
noncomputable def gradingAut (s : kˣ) : Λ ≃ₐ[k] Λ :=
  have hid (u v : kˣ) (h : u * v = 1) (a : Λ) : gradingScale 𝒜 u (gradingScale 𝒜 v a) = a := by
    simpa [h, gradingScale_one] using LinearMap.congr_fun (gradingScale_comp 𝒜 u v) a
  AlgEquiv.ofLinearEquiv
    { gradingScale 𝒜 s with
      invFun := gradingScale 𝒜 s⁻¹
      left_inv := hid s⁻¹ s (inv_mul_cancel s), right_inv := hid s s⁻¹ (mul_inv_cancel s) }
    (fun a b ↦ by
      change gradingScale 𝒜 s (a * b) = gradingScale 𝒜 s a * gradingScale 𝒜 s b
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp | add _ _ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
      | @homogeneous i a =>
        induction b using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp | add _ _ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
        | @homogeneous j b =>
          rw [gradingScale_apply 𝒜 (SetLike.GradedMul.mul_mem a.property b.property) s,
            gradingScale_apply 𝒜 a.property s, gradingScale_apply 𝒜 b.property s]
          change ((s ^ (i + j) : kˣ) : k) • ((a : Λ) * (b : Λ)) =
            (((s ^ i : kˣ) : k) • (a : Λ)) * (((s ^ j : kˣ) : k) • (b : Λ))
          rw [smul_mul_smul_comm, zpow_add, Units.val_mul])

/-- Explicit formula for `gradingAut` via `DirectSum.toModule` and `DirectSum.decompose`. -/
theorem gradingAut_def (s : kˣ) (a : Λ) :
    gradingAut 𝒜 s a = DirectSum.toModule k ℤ Λ
      (fun i ↦ ((s ^ i : kˣ) : k) • (𝒜 i).subtype) (DirectSum.decompose 𝒜 a) := (rfl)

theorem gradingAut_apply_of_mem {i : ℤ} {a : Λ} (ha : a ∈ 𝒜 i) (s : kˣ) :
    gradingAut 𝒜 s a = (s ^ i : kˣ) • a := gradingScale_apply 𝒜 ha s

@[simp, grind =] theorem gradingAut_one : gradingAut 𝒜 (1 : kˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun a ↦ LinearMap.congr_fun (gradingScale_one 𝒜) a

@[simp, grind =] theorem gradingAut_mul (s t : kˣ) :
    gradingAut 𝒜 (s * t) = (gradingAut 𝒜 t).trans (gradingAut 𝒜 s) :=
  AlgEquiv.ext fun a ↦ (LinearMap.congr_fun (gradingScale_comp 𝒜 s t) a).symm

@[simp, grind =] theorem gradingAut_symm (s : kˣ) : (gradingAut 𝒜 s).symm = gradingAut 𝒜 s⁻¹ :=
  AlgEquiv.ext fun _ ↦ (rfl)

@[simp] theorem gradingAut_mem_iff {i : ℤ} {a : Λ} (s : kˣ) :
    gradingAut 𝒜 s a ∈ 𝒜 i ↔ a ∈ 𝒜 i :=
  have hfwd (u : kˣ) {x : Λ} (hx : x ∈ 𝒜 i) : gradingAut 𝒜 u x ∈ 𝒜 i :=
    (gradingAut_apply_of_mem 𝒜 hx u).symm ▸ (𝒜 i).smul_mem ((u ^ i : kˣ) : k) hx
  ⟨fun h ↦ by simpa [← gradingAut_symm] using hfwd s⁻¹ h, hfwd s⟩

/-- The module twist endofunctor `T_s : ModuleCat Λ ⥤ ModuleCat Λ` (`M ↦ ˢM`), restricting scalars
along `gradingAut 𝒜 s`. -/
@[expose] noncomputable def twistFunctor (s : kˣ) : ModuleCat.{u} Λ ⥤ ModuleCat.{u} Λ :=
  ModuleCat.restrictScalars (gradingAut 𝒜 s : Λ →+* Λ)

/-- Unfolded definition of `twistFunctor` as `ModuleCat.restrictScalars`. -/
theorem twistFunctor_def (s : kˣ) :
    twistFunctor 𝒜 s = ModuleCat.restrictScalars (gradingAut 𝒜 s : Λ →+* Λ) := rfl

@[simp] theorem twistFunctor_map_apply {M N : ModuleCat.{u} Λ} (s : kˣ) (f : M ⟶ N)
    (x : (twistFunctor 𝒜 s).obj M) : (twistFunctor 𝒜 s).map f x = f (show M from x) := rfl

theorem twistFunctor_smul_def (s : kˣ) {M : ModuleCat.{u} Λ} (a : Λ)
    (m : (twistFunctor 𝒜 s).obj M) : a • m = gradingAut 𝒜 s a • (show M from m) := rfl

/-- Additivity of `twistFunctor 𝒜 s`. -/
instance instAdditiveTwistFunctor (s : kˣ) : (twistFunctor 𝒜 s).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u} (gradingAut 𝒜 s : Λ →+* Λ)).Additive

/-- `k`-linearity of `twistFunctor 𝒜 s`. -/
instance instLinearTwistFunctor (s : kˣ) : (twistFunctor 𝒜 s).Linear k where
  map_smul {M _} f c := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    change algebraMap k Λ c • f.hom (show M from x) =
      gradingAut 𝒜 s (algebraMap k Λ c) • f.hom (show M from x)
    rw [AlgEquiv.commutes]

/-- Natural isomorphism `twistFunctor 𝒜 t ⋙ twistFunctor 𝒜 s ≅ twistFunctor 𝒜 (t * s)`. -/
@[expose] noncomputable def twistFunctorCompIso (s t : kˣ) :
    twistFunctor 𝒜 t ⋙ twistFunctor 𝒜 s ≅ twistFunctor 𝒜 (t * s) :=
  (ModuleCat.restrictScalarsComp' (gradingAut 𝒜 s : Λ →+* Λ) (gradingAut 𝒜 t : Λ →+* Λ)
    (gradingAut 𝒜 (t * s) : Λ →+* Λ) (by ext; simp)).symm

/-- Iterated module twists compose in reverse-scalar order:
`(twistFunctor 𝒜 s).obj ((twistFunctor 𝒜 t).obj M) ≅ (twistFunctor 𝒜 (t * s)).obj M`. -/
@[expose] noncomputable def twistFunctorCompObjIso (s t : kˣ) (M : ModuleCat.{u} Λ) :
    (twistFunctor 𝒜 s).obj ((twistFunctor 𝒜 t).obj M) ≅ (twistFunctor 𝒜 (t * s)).obj M :=
  (twistFunctorCompIso 𝒜 s t).app M

@[simp] theorem twistFunctorCompObjIso_hom_apply (s t : kˣ) (M : ModuleCat.{u} Λ) (x : M) :
    (twistFunctorCompObjIso 𝒜 s t M).hom x = x := rfl

@[simp] theorem twistFunctorCompObjIso_inv_apply (s t : kˣ) (M : ModuleCat.{u} Λ) (x : M) :
    (twistFunctorCompObjIso 𝒜 s t M).inv x = x := rfl

/-- The module twist autoequivalence `ModuleCat Λ ≌ ModuleCat Λ` with functor `twistFunctor 𝒜 s`
and quasi-inverse `twistFunctor 𝒜 s⁻¹`. -/
@[expose] noncomputable def twistEquivalence (s : kˣ) : ModuleCat.{u} Λ ≌ ModuleCat.{u} Λ where
  functor := twistFunctor 𝒜 s
  inverse := twistFunctor 𝒜 s⁻¹
  unitIso := (ModuleCat.restrictScalarsId' (RingHom.id Λ) rfl).symm ≪≫
    ModuleCat.restrictScalarsComp' (gradingAut 𝒜 s⁻¹ : Λ →+* Λ) (gradingAut 𝒜 s : Λ →+* Λ)
      (RingHom.id Λ) (by ext a; simp [← gradingAut_symm])
  counitIso := (ModuleCat.restrictScalarsComp' (gradingAut 𝒜 s : Λ →+* Λ)
      (gradingAut 𝒜 s⁻¹ : Λ →+* Λ) (RingHom.id Λ) (by ext a; simp [← gradingAut_symm])).symm ≪≫
    ModuleCat.restrictScalarsId' (RingHom.id Λ) rfl
  functor_unitIso_comp _ := by ext; rfl

@[simp] theorem twistEquivalence_functor (s : kˣ) :
    (twistEquivalence 𝒜 s).functor = twistFunctor 𝒜 s := rfl

@[simp] theorem twistEquivalence_inverse (s : kˣ) :
    (twistEquivalence 𝒜 s).inverse = twistFunctor 𝒜 s⁻¹ := rfl

/-- `twistFunctor 𝒜 s` is an equivalence of categories (hence exact). -/
noncomputable instance instIsEquivalenceTwistFunctor (s : kˣ) :
    (twistFunctor 𝒜 s).IsEquivalence := (twistEquivalence 𝒜 s).isEquivalence_functor

/-- Exactness (preservation of finite limits) of `twistFunctor 𝒜 s`. -/
noncomputable instance instPreservesFiniteLimitsTwistFunctor (s : kˣ) :
    PreservesFiniteLimits (twistFunctor 𝒜 s) := inferInstance

/-- Exactness (preservation of finite colimits) of `twistFunctor 𝒜 s`. -/
noncomputable instance instPreservesFiniteColimitsTwistFunctor (s : kˣ) :
    PreservesFiniteColimits (twistFunctor 𝒜 s) := inferInstance

/-- Twisting preserves and reflects finite generation over `Λ`. -/
theorem finite_twistFunctor_obj_iff (s : kˣ) (M : ModuleCat.{u} Λ) :
    Module.Finite Λ ((twistFunctor 𝒜 s).obj M) ↔ Module.Finite Λ M :=
  (gradingAut 𝒜 s).toRingHom.finite_restrictScalars_iff (gradingAut 𝒜 s).surjective M

/-- `twistFunctor 𝒜 s` preserves `Module.Finite Λ`. -/
instance instFiniteTwistFunctorObj (s : kˣ) (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    Module.Finite Λ ((twistFunctor 𝒜 s).obj M) := (finite_twistFunctor_obj_iff 𝒜 s M).mpr ‹_›

@[simp] theorem isFG_twistFunctor_obj_iff (s : kˣ) (M : ModuleCat.{u} Λ) :
    ModuleCat.isFG Λ ((twistFunctor 𝒜 s).obj M) ↔ ModuleCat.isFG Λ M :=
  (gradingAut 𝒜 s).toRingHom.isFG_restrictScalars_iff (gradingAut 𝒜 s).surjective M

/-- The twist endofunctor restricted to finitely generated `Λ`-modules `FGModuleCat Λ`. -/
@[expose] noncomputable def twistFGFunctor (s : kˣ) : FGModuleCat.{u} Λ ⥤ FGModuleCat.{u} Λ :=
  (ModuleCat.isFG Λ).lift ((ModuleCat.isFG Λ).ι ⋙ twistFunctor 𝒜 s) fun M ↦
    (isFG_twistFunctor_obj_iff 𝒜 s M.obj).mpr M.property

@[simp] theorem twistFGFunctor_obj_obj (s : kˣ) (M : FGModuleCat.{u} Λ) :
    ((twistFGFunctor 𝒜 s).obj M).obj = (twistFunctor 𝒜 s).obj M.obj := rfl

/-- Additivity of `twistFGFunctor 𝒜 s`. -/
noncomputable instance instAdditiveTwistFGFunctor (s : kˣ) : (twistFGFunctor 𝒜 s).Additive := by
  unfold twistFGFunctor; infer_instance

/-- The twist autoequivalence on `FGModuleCat Λ` with quasi-inverse `twistFGFunctor 𝒜 s⁻¹`. -/
@[expose] noncomputable def twistFGEquivalence (s : kˣ) :
    FGModuleCat.{u} Λ ≌ FGModuleCat.{u} Λ :=
  let mk {X Y : FGModuleCat.{u} Λ} (e : X.obj ≅ Y.obj) : X ≅ Y :=
    ⟨ObjectProperty.homMk e.hom, ObjectProperty.homMk e.inv,
      ObjectProperty.hom_ext _ e.hom_inv_id, ObjectProperty.hom_ext _ e.inv_hom_id⟩
  { functor := twistFGFunctor 𝒜 s, inverse := twistFGFunctor 𝒜 s⁻¹
    unitIso := NatIso.ofComponents (fun M ↦ mk ((twistEquivalence 𝒜 s).unitIso.app M.obj))
      fun _ ↦ by ext; rfl
    counitIso := NatIso.ofComponents (fun M ↦ mk ((twistEquivalence 𝒜 s).counitIso.app M.obj))
      fun _ ↦ by ext; rfl
    functor_unitIso_comp := fun _ ↦ by ext; rfl }

@[simp] theorem twistFGEquivalence_functor (s : kˣ) :
    (twistFGEquivalence 𝒜 s).functor = twistFGFunctor 𝒜 s := rfl

@[simp] theorem twistFGEquivalence_inverse (s : kˣ) :
    (twistFGEquivalence 𝒜 s).inverse = twistFGFunctor 𝒜 s⁻¹ := rfl

/-- `twistFGFunctor 𝒜 s` is an equivalence of categories. -/
noncomputable instance instIsEquivalenceTwistFGFunctor (s : kˣ) :
    (twistFGFunctor 𝒜 s).IsEquivalence := (twistFGEquivalence 𝒜 s).isEquivalence_functor

/-- Twisting preserves and reflects categorical projectivity in `ModuleCat Λ`. -/
theorem projective_twistFunctor_obj_iff (s : kˣ) (M : ModuleCat.{u} Λ) :
    Projective ((twistFunctor 𝒜 s).obj M) ↔ Projective M := by
  have h : Module.Projective Λ ((twistFunctor 𝒜 s).obj M) ↔ Module.Projective Λ M :=
    (gradingAut 𝒜 s).toRingEquiv.projective_restrictScalars_iff M
  exact ⟨fun _ ↦ have := h.mp (ModuleCat.projective_of_module_projective _);
      ModuleCat.projective_of_categoryTheory_projective M,
    fun _ ↦ have := h.mpr (ModuleCat.projective_of_module_projective M);
      ModuleCat.projective_of_categoryTheory_projective _⟩

/-- `twistFunctor 𝒜 s` preserves `Projective`. -/
instance instProjectiveTwistFunctorObj (s : kˣ) (M : ModuleCat.{u} Λ) [Projective M] :
    Projective ((twistFunctor 𝒜 s).obj M) := (projective_twistFunctor_obj_iff 𝒜 s M).mpr ‹_›

/-- Twisting preserves and reflects categorical indecomposability in `ModuleCat Λ`. -/
@[simp] theorem indecomposable_twistFunctor_obj_iff (s : kˣ) (M : ModuleCat.{u} Λ) :
    Indecomposable ((twistFunctor 𝒜 s).obj M) ↔ Indecomposable M :=
  ⟨fun h ↦ (Functor.indecomposable_obj_of_map_bijective (twistFunctor 𝒜 s⁻¹) h
      ((twistEquivalence 𝒜 s).fullyFaithfulInverse.map_bijective _ _)).of_iso
        ((twistEquivalence 𝒜 s).unitIso.app M).symm,
    fun h ↦ Functor.indecomposable_obj_of_map_bijective (twistFunctor 𝒜 s) h
      ((twistEquivalence 𝒜 s).fullyFaithfulFunctor.map_bijective _ _)⟩

@[simp] theorem isIndecomposableModule_twistFunctor_obj_iff (s : kˣ) (M : ModuleCat.{u} Λ) :
    TauCeti.IsIndecomposableModule Λ ((twistFunctor 𝒜 s).obj M) ↔
      TauCeti.IsIndecomposableModule Λ M := by
  rw [← TauCeti.indecomposable_iff_isIndecomposableModule,
    ← TauCeti.indecomposable_iff_isIndecomposableModule, indecomposable_twistFunctor_obj_iff]

/-- Twisting preserves and reflects Gorenstein-projective modules
(`TauCeti.IsGorensteinProjective`). -/
@[simp] theorem isGorensteinProjective_twistFunctor_obj_iff (s : kˣ) (M : ModuleCat.{u} Λ) :
    TauCeti.IsGorensteinProjective Λ ((twistFunctor 𝒜 s).obj M) ↔
      TauCeti.IsGorensteinProjective Λ M := by
  have hfwd (u : kˣ) {N : ModuleCat.{u} Λ} (hN : TauCeti.IsGorensteinProjective Λ N) :
      TauCeti.IsGorensteinProjective Λ ((twistFunctor 𝒜 u).obj N) := by
    obtain ⟨P, hP, ⟨e⟩⟩ := (TauCeti.isGorensteinProjective_iff N).mp hN
    let F := twistFunctor 𝒜 u; let L₀ := ModuleCat.of Λ Λ
    let ι : F.obj L₀ ≅ L₀ := ModuleCat.restrictScalarsIsoOfEquiv (gradingAut 𝒜 u).toRingEquiv
    have hFF : F.FullyFaithful := (twistEquivalence 𝒜 u).fullyFaithfulFunctor
    let mkH {A B : ModuleCat.{u} Λ} (f : A →ₗ[Λ] B) : A ⟶ B := ConcreteCategory.ofHom f
    refine (TauCeti.isGorensteinProjective_iff _).mpr
      ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
       { finite := fun n ↦ have := hP.finite n; inferInstanceAs (Module.Finite Λ (F.obj _))
         projective := fun n ↦ have := hP.projective n; inferInstanceAs (Projective (F.obj _))
         acyclic := fun n ↦ by
           have hn := hP.acyclic n
           rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
             ShortComplex.moduleCat_exact_iff] at hn ⊢; exact hn
         exact_dual := fun i j k hij hjk ψ ↦ by
           let ψh : F.obj (P.X j) ⟶ L₀ := mkH ψ
           let φh : P.X j ⟶ L₀ := hFF.preimage (ψh ≫ ι.inv)
           have hφψ : F.map φh ≫ ι.hom = ψh := by
             rw [hFF.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
           have hzero : F.map (P.d i j) ≫ ψh = 0 ↔ P.d i j ≫ φh = 0 := by
             rw [← hφψ, ← Category.assoc, ← F.map_comp, ← cancel_mono ι.inv, Category.assoc,
               Iso.hom_inv_id, Category.comp_id, zero_comp, ← F.map_zero]
             exact ⟨fun h ↦ hFF.map_injective h, fun h ↦ congrArg F.map h⟩
           have hlcomp : LinearMap.lcomp Λᵐᵒᵖ Λ (F.map (P.d i j)).hom ψ = 0 ↔
               LinearMap.lcomp Λᵐᵒᵖ Λ (P.d i j).hom φh.hom = 0 :=
             Iff.trans ⟨fun h ↦ ModuleCat.hom_ext h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩
               (hzero.trans ⟨fun h ↦ congrArg ModuleCat.Hom.hom h, fun h ↦ ModuleCat.hom_ext h⟩)
           change LinearMap.lcomp Λᵐᵒᵖ Λ (F.map (P.d i j)).hom ψ = 0 ↔
             ψ ∈ Set.range (LinearMap.lcomp Λᵐᵒᵖ Λ (F.map (P.d j k)).hom)
           rw [hlcomp, hP.exact_dual i j k hij hjk φh.hom]
           refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨(F.map (mkH θ) ≫ ι.hom).hom,
               congrArg ModuleCat.Hom.hom (show F.map (P.d j k) ≫ _ = ψh by
                 rw [← Category.assoc, ← F.map_comp,
                   show P.d j k ≫ mkH θ = φh from ModuleCat.hom_ext hθ, hφψ])⟩,
             fun ⟨θ, hθ⟩ ↦ ⟨(hFF.preimage (mkH θ ≫ ι.inv)).hom,
               congrArg ModuleCat.Hom.hom (hFF.map_injective (by
                 change F.map (P.d j k ≫ hFF.preimage (mkH θ ≫ ι.inv)) = F.map φh
                 rw [F.map_comp, hFF.map_preimage, hFF.map_preimage, ← Category.assoc]
                 exact congrArg (· ≫ ι.inv) (ModuleCat.hom_ext hθ)))⟩⟩ },
       ⟨(P.sc 0).mapCyclesIso F ≪≫ F.mapIso e⟩⟩
  exact ⟨fun h ↦ (TauCeti.IsGorensteinProjective Λ).prop_of_iso
    ((twistEquivalence 𝒜 s).unitIso.app M).symm (hfwd s⁻¹ h), hfwd s⟩

/-- Every graded `𝒜`-module `X` is canonically isomorphic, after forgetting the grading, to its
twist `(twistFunctor 𝒜 s).obj (toModuleCat.obj X)` via scaling degree `p` by `s ^ (-p)`. -/
noncomputable def twistFunctorToModuleCatIso (s : kˣ) (X : GradedModuleCat.{u} 𝒜) :
    (twistFunctor 𝒜 s).obj (toModuleCat.obj X) ≅ toModuleCat.obj X := by
  let σ : kˣ → X →ₗ[k] X := gradingScale X.grading.piece
  have hsmul (u : kˣ) (a : Λ) (x : X) : σ u⁻¹ (gradingAut 𝒜 u a • x) = a • σ u⁻¹ x := by
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp | add _ _ ih₁ ih₂ => simp [add_smul, ih₁, ih₂]
    | @homogeneous i a =>
      induction x using DirectSum.Decomposition.inductionOn X.grading.piece with
      | zero => simp | add _ _ ih₁ ih₂ => simp [smul_add, ih₁, ih₂]
      | @homogeneous p x =>
        rw [gradingAut_apply_of_mem 𝒜 a.property u]
        change σ u⁻¹ ((((u ^ i : kˣ) : k) • (a : Λ)) • (x : X)) = (a : Λ) • σ u⁻¹ x
        rw [smul_assoc, map_smul,
          gradingScale_apply _ (SetLike.GradedSMul.smul_mem a.property x.property),
          gradingScale_apply _ x.property, Units.smul_def, Units.smul_def, smul_smul,
            ← Units.val_mul,
          inv_zpow', inv_zpow', ← zpow_add, vadd_eq_add, show i + -(i + p) = -p by omega,
          ← algebraMap_smul Λ ((u ^ (-p) : kˣ) : k), ← algebraMap_smul Λ ((u ^ (-p) : kˣ) : k),
          ← mul_smul, ← mul_smul, Algebra.commutes]
  have hid (u v : kˣ) (h : u * v = 1) (x : X) : σ u (σ v x) = x :=
    (LinearMap.congr_fun (gradingScale_comp X.grading.piece u v) x).trans
      (by rw [h]; exact LinearMap.congr_fun (gradingScale_one X.grading.piece) x)
  exact
    { hom := ConcreteCategory.ofHom (C := ModuleCat Λ)
        (X := (twistFunctor 𝒜 s).obj (toModuleCat.obj X)) (Y := toModuleCat.obj X)
        ⟨⟨fun x ↦ σ s⁻¹ (show X from x), fun x y ↦ map_add (σ s⁻¹) (show X from x)
          (show X from y)⟩, fun a x ↦ hsmul s a (show X from x)⟩
      inv := ConcreteCategory.ofHom (C := ModuleCat Λ)
        (X := toModuleCat.obj X) (Y := (twistFunctor 𝒜 s).obj (toModuleCat.obj X))
        ⟨⟨fun x ↦ (show (twistFunctor 𝒜 s).obj (toModuleCat.obj X) from σ s x),
          fun x y ↦ map_add (σ s) x y⟩, fun a x ↦ by
            have h := hsmul s⁻¹ (gradingAut 𝒜 s a) x
            rwa [inv_inv, ← gradingAut_symm, AlgEquiv.symm_apply_apply] at h⟩
      hom_inv_id := by ext x; exact hid s s⁻¹ (mul_inv_cancel s) (show X from x)
      inv_hom_id := by ext x; exact hid s⁻¹ s (inv_mul_cancel s) x }

/-- `twistFunctorToModuleCatIso` agrees on underlying maps with scaling degree `p` by `s ^ (-p)`. -/
theorem twistFunctorToModuleCatIso_def (s : kˣ) (X : GradedModuleCat.{u} 𝒜) (x : X) :
    (twistFunctorToModuleCatIso 𝒜 s X).hom
        (show (twistFunctor 𝒜 s).obj (toModuleCat.obj X) from x) =
      (DirectSum.toModule k ℤ X fun i ↦ ((s ^ (-i) : kˣ) : k) • (X.grading.piece i).subtype)
        ((DirectSum.decomposeLinearEquiv X.grading.piece) x) := by
  change gradingScale X.grading.piece s⁻¹ x = _
  simp [gradingScale, inv_zpow']

/-- On a homogeneous element `x` of degree `p`, `(twistFunctorToModuleCatIso 𝒜 s X).hom` scales
`x` by `s ^ (-p)`. -/
theorem twistFunctorToModuleCatIso_hom_apply (s : kˣ) (X : GradedModuleCat.{u} 𝒜)
    {p : ℤ} {x : X} (hx : x ∈ X.grading.piece p) :
    (twistFunctorToModuleCatIso 𝒜 s X).hom
        (show (twistFunctor 𝒜 s).obj (toModuleCat.obj X) from x) =
      (s ^ (-p) : kˣ) • x := by
  change gradingScale X.grading.piece s⁻¹ x = (s ^ (-p) : kˣ) • x
  rw [gradingScale_apply _ hx, inv_zpow']

/-- On a homogeneous element `x` of degree `p`, `(twistFunctorToModuleCatIso 𝒜 s X).inv` scales
`x` by `s ^ p`. -/
theorem twistFunctorToModuleCatIso_inv_apply (s : kˣ) (X : GradedModuleCat.{u} 𝒜)
    {p : ℤ} {x : X} (hx : x ∈ X.grading.piece p) :
    (show X from (twistFunctorToModuleCatIso 𝒜 s X).inv x) = (s ^ p : kˣ) • x :=
  gradingScale_apply _ hx s

end Twist

/-! ### Part 2: Elementary characteristic-free proof of Amiot–Oppermann -/

section AmiotOppermann

open scoped ModuleCat

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] (𝒜 : ℤ → Submodule k Λ)
variable [IsAlgClosed k] [FiniteDimensional k Λ] [GradedAlgebra 𝒜]

/-- **Amiot–Oppermann gradability criterion** (characteristic-free): over an algebraically closed
field `k`, if `Λ` is a finite-dimensional `ℤ`-graded `k`-algebra and `M` is a finitely generated
`Λ`-module such that `{s : kˣ | Nonempty ((twistFunctor 𝒜 s).obj M ≅ M)}` is infinite, then `M`
admits the structure of a finitely generated graded `𝒜`-module isomorphic to `M`. -/
theorem exists_gradedModule_of_infinite_twist_iso
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M]
    (hM : {s : kˣ | Nonempty ((twistFunctor 𝒜 s).obj M ≅ M)}.Infinite) :
    ∃ X : GradedModuleCat.{u} 𝒜, Module.Finite Λ X ∧ Nonempty (toModuleCat.obj X ≅ M) := by
  classical
  have hconc (hann : ∀ i : ℤ, i ≠ 0 → ∀ a ∈ 𝒜 i, ∀ v : M, a • v = 0) :
      ∃ X : GradedModuleCat.{u} 𝒜, Module.Finite Λ X ∧ Nonempty (toModuleCat.obj X ≅ M) := by
    let p₀ : ℤ → Submodule k M := fun p ↦ if p = 0 then ⊤ else ⊥
    have hindep : iSupIndep p₀ := iSupIndep_def.mpr fun i ↦ by
      by_cases hi : i = 0
      · subst hi; rw [iSup_eq_bot.mpr fun j ↦ iSup_eq_bot.mpr fun hj ↦ by simp [p₀, hj]]
        exact disjoint_bot_right
      · simp [p₀, hi]
    have hsmul : SetLike.GradedSMul 𝒜 p₀ := ⟨fun {i p} a v ha hv ↦ by
      rw [vadd_eq_add]; by_cases hp : p = 0
      · subst hp; by_cases hi : i = 0
        · subst hi; simp [p₀]
        · rw [add_zero, hann i hi a ha v]; exact (p₀ i).zero_mem
      · rw [show v = 0 by simpa [p₀, hp] using hv, smul_zero]; exact (p₀ (i + p)).zero_mem⟩
    exact ⟨{ carrier := M, grading := ⟨p₀,
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep
        (top_unique (le_iSup_of_le 0 (by simp [p₀])))⟩ }, ‹_›,
      ⟨(LinearEquiv.refl Λ M).toModuleIso⟩⟩
  have : FiniteDimensional k M := Module.Finite.trans Λ M
  let d : ℕ := Module.finrank k M
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · have : Subsingleton M := Module.finrank_zero_iff.mp hd0
    exact hconc fun _ _ _ _ _ ↦ Subsingleton.elim _ _
  have h𝒜_fin : {i : ℤ | 𝒜 i ≠ ⊥}.Finite := by
    simpa using (InternalGrading.ofDecomposition 𝒜).finite_piece_ne_bot
  let L : ℕ := h𝒜_fin.toFinset.sup Int.natAbs
  have h𝒜_vanish (i : ℤ) (hi : L < i.natAbs) : 𝒜 i = ⊥ := by
    by_contra hne; exact hi.not_ge (Finset.le_sup (f := Int.natAbs) (h𝒜_fin.mem_toFinset.mpr hne))
  rcases Nat.eq_zero_or_pos L with hL0 | _
  · exact hconc fun i hi a ha _ ↦ by
      rw [show a = 0 by simpa [h𝒜_vanish i (hL0 ▸ Int.natAbs_pos.mpr hi)] using ha, zero_smul]
  have hbad_fin : {s : kˣ | ∃ r ∈ Finset.Icc 1 (2 * d * L), s ^ r = 1}.Finite := by
    rw [show {s : kˣ | ∃ r ∈ Finset.Icc 1 (2 * d * L), s ^ r = 1} =
        ⋃ r ∈ Finset.Icc 1 (2 * d * L), {s : kˣ | s ^ r = 1} by ext; simp]
    refine (Finset.finite_toSet _).biUnion fun r hr ↦ Set.Finite.of_finite_image (f := Units.val)
      ((Polynomial.nthRootsFinset r (1 : k)).finite_toSet.subset ?_) (fun _ _ _ _ h ↦ Units.ext h)
    rintro _ ⟨s, hs : s ^ r = 1, rfl⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by grind) (1 : k),
      ← Units.val_pow_eq_pow_val, hs, Units.val_one]
  obtain ⟨s, ⟨e⟩, hs_not_root⟩ := (hM.sdiff hbad_fin).nonempty
  have hs (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * d * L) : s ^ r ≠ 1 :=
    fun hsr ↦ hs_not_root ⟨r, Finset.mem_Icc.mpr ⟨hr1, hr2⟩, hsr⟩
  let h : M →ₛₗ[(gradingAut 𝒜 s : Λ →+* Λ)] M :=
    ((gradingAut 𝒜 s : Λ →+* Λ).restrictScalarsSemilinearMap M).comp e.inv.hom
  have happly (x : M) : h x = (show M from e.inv x) :=
    RingHom.restrictScalarsSemilinearMap_apply (gradingAut 𝒜 s : Λ →+* Λ) M (e.inv x)
  let g : M ≃ₗ[k] M :=
    { toFun := h, invFun := fun y ↦ e.hom (show (twistFunctor 𝒜 s).obj M from y)
      map_add' := h.map_add
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]; rw [← algebraMap_smul Λ c v, h.map_smulₛₗ]
        change gradingAut 𝒜 s (algebraMap k Λ c) • h v = c • h v
        rw [(gradingAut 𝒜 s).commutes c, algebraMap_smul]
      left_inv := fun x ↦ by
        change e.hom (show (twistFunctor 𝒜 s).obj M from h x) = x; rw [happly]
        exact congrArg (fun f : M ⟶ M ↦ f x) e.inv_hom_id
      right_inv := fun y ↦ by
        change h (e.hom (show (twistFunctor 𝒜 s).obj M from y)) = y; rw [happly]
        let z : (twistFunctor 𝒜 s).obj M := y
        exact congrArg (fun f : (twistFunctor 𝒜 s).obj M ⟶ (twistFunctor 𝒜 s).obj M ↦
          (show M from f z)) e.hom_inv_id }
  let f : Module.End k M := g.toLinearMap
  have hshift {i : ℤ} {a : Λ} (ha : a ∈ 𝒜 i) {μ : k} {v : M} (hv : v ∈ f.maxGenEigenspace μ) :
      a • v ∈ f.maxGenEigenspace (((s ^ i : kˣ) : k) * μ) := by
    have hg (w : M) : g (a • w) = ((s ^ i : kˣ) : k) • (a • g w) := by
      change h (a • w) = _; rw [h.map_smulₛₗ]
      change gradingAut 𝒜 s a • h w = ((s ^ i : kˣ) : k) • (a • h w)
      rw [gradingAut_apply_of_mem 𝒜 ha s, Units.smul_def, Algebra.smul_def, mul_smul,
        algebraMap_smul]
    have hstep (w : M) : (f - (((s ^ i : kˣ) : k) * μ) • 1) (a • w) =
        ((s ^ i : kˣ) : k) • (a • ((f - μ • 1) w)) := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id,
        LinearMap.id_apply, f, LinearEquiv.coe_toLinearMap, hg w]
      rw [mul_smul, show μ • (a • w) = a • (μ • w) by
        rw [← algebraMap_smul Λ μ (a • w), ← algebraMap_smul Λ μ w, ← mul_smul, ← mul_smul,
          Algebra.commutes], smul_sub, smul_sub]
    have hpow (m : ℕ) (w : M) : ((f - (((s ^ i : kˣ) : k) * μ) • 1) ^ m) (a • w) =
        (((s ^ i : kˣ) : k) ^ m) • (a • (((f - μ • 1) ^ m) w)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ' _ m, pow_succ' (f - μ • 1) m, mul_apply_eq_comp, mul_apply_eq_comp, ih,
          map_smul, hstep, smul_smul, ← pow_succ]
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace f μ v).mp hv
    exact (Module.End.mem_maxGenEigenspace f _ (a • v)).mpr
      ⟨m, by rw [hpow m v, hm, smul_zero, smul_zero]⟩
  have hInt : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.independent_maxGenEigenspace f) (Module.End.iSup_maxGenEigenspace_eq_top f)
  let F : Finset k := f.charpoly.roots.toFinset.filter fun μ ↦ f.maxGenEigenspace μ ≠ ⊥
  have hmemF (μ : k) : μ ∈ F ↔ f.maxGenEigenspace μ ≠ ⊥ := by
    simp only [F, Finset.mem_filter, and_iff_right_iff_imp]; intro hne
    have : Nontrivial (f.maxGenEigenspace μ) := Submodule.nontrivial_iff_ne_bot.mpr hne
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by
      rw [Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
      exact Module.finrank_pos))
  have h0_not_mem : (0 : k) ∉ F := by
    rw [hmemF]; intro hne; obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace f 0 v).mp hv
    simp only [zero_smul, sub_zero, pow_apply_eq_iterate] at hm
    exact hv0 (g.injective.iterate m (hm.trans (by simp)))
  have hcardF : F.card ≤ d := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq f.charpoly_natDegree))
  let step (u v : F) : Prop := ∃ i : ℤ, i.natAbs ≤ L ∧ (v : k) = (s ^ i : kˣ) • (u : k)
  let setoidF : Setoid F := ⟨Relation.ReflTransGen step, ⟨fun _ ↦ .refl, fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hyz ih =>
      obtain ⟨i, hi, huv⟩ := hyz
      exact (Relation.ReflTransGen.single ⟨-i, by simpa using hi, by
        rw [huv, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]⟩).trans ih,
    fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  let rep (x : F) : F := Quotient.out (Quotient.mk setoidF x)
  have hwalk {x y : F} (hxy : Relation.ReflTransGen step x y) :
      ∃ m : ℤ, m.natAbs ≤ (d - 1) * L ∧ (y : k) = (s ^ m : kˣ) • (x : k) := by
    have hch_ex : ∃ l : List F, (x :: l).IsChain step ∧ (x :: l).Nodup ∧
        (x :: l).getLast (List.cons_ne_nil x l) = y := by
      induction hxy with
      | refl => exact ⟨[], .singleton x, List.nodup_singleton x, rfl⟩
      | @tail y z _ hyz ih =>
        obtain ⟨l, hch, hnd, hlast⟩ := ih
        by_cases hz : z ∈ x :: l
        · rcases List.mem_cons.mp hz with rfl | hzl
          · exact ⟨[], .singleton z, List.nodup_singleton z, rfl⟩
          · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hzl
            rw [show x :: (l₁ ++ z :: l₂) = (x :: (l₁ ++ [z])) ++ l₂ by simp] at hch hnd
            exact ⟨l₁ ++ [z], (List.isChain_append.mp hch).1, (List.nodup_append.mp hnd).1, by simp⟩
        · refine ⟨l ++ [z], List.isChain_append.mpr ⟨hch, .singleton z, fun a ha b hb ↦ by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x l), Option.mem_some_iff,
              hlast] at ha; rw [List.head?_cons, Option.mem_some_iff] at hb
            exact ha ▸ hb ▸ hyz⟩, ?_, by simp⟩
          rw [← List.cons_append, List.nodup_append]
          exact ⟨hnd, List.nodup_singleton z, fun u hu v hv huv ↦ by
            rw [List.mem_singleton] at hv; subst hv huv; exact hz hu⟩
    obtain ⟨l, hch, hnd, hlast⟩ := hch_ex
    have hpow : ∀ (a : F) (t : List F), (a :: t).IsChain step →
        ∃ m : ℤ, m.natAbs ≤ t.length * L ∧
          (((a :: t).getLast (List.cons_ne_nil a t) : F) : k) = (s ^ m : kˣ) • (a : k) := by
      intro a t; induction t generalizing a with
      | nil => intro _; exact ⟨0, by simp, by simp⟩
      | cons z t' ih =>
        intro ht; rw [List.isChain_cons_cons] at ht
        obtain ⟨⟨i, hi, hza⟩, ht'⟩ := ht; obtain ⟨m', hm', hl⟩ := ih z ht'
        exact ⟨m' + i, (Int.natAbs_add_le m' i).trans
            ((Nat.add_le_add hm' hi).trans_eq (by simp [Nat.succ_mul])),
          by simp only [List.getLast_cons_cons]; rw [hl, hza, smul_smul, ← zpow_add]⟩
    obtain ⟨m, hm, hm_eq⟩ := hpow x l hch; rw [hlast] at hm_eq
    have hlen : l.length + 1 ≤ d := (List.toFinset_card_of_nodup hnd).symm.trans_le
      ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_coe F) |>.trans hcardF)
    exact ⟨m, hm.trans (Nat.mul_le_mul_right L (by omega)), hm_eq⟩
  have hexists (x : F) := hwalk (Quotient.exact (Quotient.out_eq (Quotient.mk setoidF x)))
  let degF (x : F) : ℤ := (hexists x).choose
  have hdegF_step (x y : F) {i : ℤ} (hi : i.natAbs ≤ L) (hyx : (y : k) = (s ^ i : kˣ) • (x : k)) :
      degF y = i + degF x := by
    have hrep : rep y = rep x :=
      congrArg Quotient.out (Quotient.sound (Relation.ReflTransGen.single ⟨i, hi, hyx⟩)).symm
    have hmul : ((s ^ degF y : kˣ) : k) * (rep x : k) =
        ((s ^ (i + degF x) : kˣ) : k) * (rep x : k) := by
      change (s ^ degF y : kˣ) • (rep x : k) = (s ^ (i + degF x) : kˣ) • (rep x : k)
      rw [← hrep, ← (hexists y).choose_spec.2, hyx, (hexists x).choose_spec.2, smul_smul,
        ← zpow_add, hrep]
    have hzpow : s ^ (degF y - (i + degF x)) = 1 := by
      rw [zpow_sub, Units.ext (mul_right_cancel₀ (fun h ↦ h0_not_mem (h ▸ (rep x).property)) hmul),
        mul_inv_cancel]
    have habs : (degF y - (i + degF x)).natAbs ≤ 2 * d * L := calc
      _ ≤ (degF y).natAbs + (i.natAbs + (degF x).natAbs) :=
        (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_left (Int.natAbs_add_le _ _) _)
      _ ≤ (d - 1) * L + (L + (d - 1) * L) :=
        Nat.add_le_add (hexists y).choose_spec.1 (Nat.add_le_add hi (hexists x).choose_spec.1)
      _ ≤ 2 * d * L := by nlinarith [Nat.sub_add_cancel hd]
    let m := degF y - (i + degF x)
    suffices hm0 : m = 0 from sub_eq_zero.mp hm0
    rcases lt_trichotomy m 0 with hneg | hm0 | hpos
    · exact (hs m.natAbs (Int.natAbs_pos.mpr hneg.ne) habs (by
        rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, zpow_neg, hzpow, inv_one])).elim
    · exact hm0
    · exact (hs m.natAbs (Int.natAbs_pos.mpr hpos.ne') habs (by
        rw [← zpow_natCast, Int.natAbs_of_nonneg hpos.le, hzpow])).elim
  let deg (μ : k) : ℤ := if h : μ ∈ F then degF ⟨μ, h⟩ else 0
  let piece (p : ℤ) : Submodule k M := ⨆ (μ : k) (_ : deg μ = p), f.maxGenEigenspace μ
  have hsmul : SetLike.GradedSMul 𝒜 piece := ⟨fun {i p} a v ha hv ↦ by
    rw [vadd_eq_add]
    refine Submodule.iSup_induction (fun μ ↦ ⨆ (_ : deg μ = p), f.maxGenEigenspace μ)
      (motive := fun w ↦ a • w ∈ piece (i + p)) hv (fun μ w hw ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by simpa [smul_add] using (piece (i + p)).add_mem h₁ h₂)
    refine Submodule.iSup_induction (fun _ : deg μ = p ↦ f.maxGenEigenspace μ)
      (motive := fun w ↦ a • w ∈ piece (i + p)) hw (fun hdeg w hwμ ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by simpa [smul_add] using (piece (i + p)).add_mem h₁ h₂)
    by_cases hμF : μ ∈ F
    · by_cases hiL : i.natAbs ≤ L
      · let ν : k := ((s ^ i : kˣ) : k) * μ
        have haw : a • w ∈ f.maxGenEigenspace ν := hshift ha hwμ
        by_cases hνF : ν ∈ F
        · have hdegν : deg ν = i + p := by
            simp only [deg, hνF, ↓reduceDIte]
            rw [hdegF_step ⟨μ, hμF⟩ ⟨ν, hνF⟩ hiL rfl, show degF ⟨μ, hμF⟩ = p by
              simpa [deg, hμF] using hdeg]
          exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hdegν haw)
        · rw [show a • w = 0 by simpa [not_imp_comm.mp (hmemF ν).mpr hνF] using haw]; simp
      · rw [show a = 0 by simpa [h𝒜_vanish i (Nat.lt_of_not_ge hiL)] using ha, zero_smul]; simp
    · rw [show w = 0 by simpa [not_imp_comm.mp (hmemF μ).mpr hμF] using hwμ, smul_zero]; simp⟩
  exact ⟨⟨M, ⟨piece, hInt.iSup_fiber deg⟩⟩, ‹_›, ⟨(LinearEquiv.refl Λ M).toModuleIso⟩⟩

/-- Pairwise twist form of Amiot–Oppermann: if `(twistFunctor 𝒜 α).obj M ≅ (twistFunctor 𝒜 β).obj M`
for some `α : kˣ` and infinitely many `β : kˣ`, then `M` is gradable. -/
theorem exists_gradedModule_of_infinite_twist_pair (M : ModuleCat.{u} Λ) [Module.Finite Λ M]
    (hM : ∃ α : kˣ,
      {β : kˣ | Nonempty ((twistFunctor 𝒜 α).obj M ≅ (twistFunctor 𝒜 β).obj M)}.Infinite) :
    ∃ X : GradedModuleCat.{u} 𝒜, Module.Finite Λ X ∧ Nonempty (toModuleCat.obj X ≅ M) := by
  obtain ⟨α, hβ⟩ := hM
  refine exists_gradedModule_of_infinite_twist_iso 𝒜 M
    ((hβ.image (fun _ _ _ _ h ↦ mul_left_injective α⁻¹ h)).mono ?_)
  rintro _ ⟨β, ⟨e⟩, rfl⟩
  exact ⟨(twistFunctorCompObjIso 𝒜 α⁻¹ β M).symm ≪≫ (twistFunctor 𝒜 α⁻¹).mapIso e.symm ≪≫
    ((twistEquivalence 𝒜 α).unitIso.app M).symm⟩

/-- Over an algebraically closed field `k`, a finitely generated module `M` over a
finite-dimensional `ℤ`-graded `k`-algebra `Λ` is gradable iff infinitely many twists are `≅ M`. -/
theorem exists_gradedModule_iff_infinite_twist_iso (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    (∃ X : GradedModuleCat.{u} 𝒜, Module.Finite Λ X ∧ Nonempty (toModuleCat.obj X ≅ M)) ↔
      {s : kˣ | Nonempty ((twistFunctor 𝒜 s).obj M ≅ M)}.Infinite := by
  refine ⟨fun ⟨X, _, ⟨e⟩⟩ ↦ ?_, exists_gradedModule_of_infinite_twist_iso 𝒜 M⟩
  rw [show {s : kˣ | Nonempty ((twistFunctor 𝒜 s).obj M ≅ M)} = Set.univ from
    Set.eq_univ_of_forall fun s ↦
      ⟨(twistFunctor 𝒜 s).mapIso e.symm ≪≫ twistFunctorToModuleCatIso 𝒜 s X ≪≫ e⟩]
  exact Set.Infinite.of_image Units.val (by
    rw [show Units.val '' (Set.univ : Set kˣ) = Set.univ \ ({0} : Set k) by
      ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩]
    exact Set.infinite_univ.sdiff (Set.finite_singleton 0))

end AmiotOppermann

/-! ### Concrete `[Nontrivial]` witness -/

section Witnesses

attribute [local instance] TauCeti.dualNumberIntegerGradedAlgebra

/-- Concrete `[Nontrivial]` witness over `DualNumber (AlgebraicClosure ℚ)` (`k[ε]/(ε²)` with
`deg 1 = 0`, `deg ε = 2`): `gradingAut` acts non-trivially (`s = 2` scales `ε` by `4`), while the
regular module has an infinite twist stabilizer and is Gorenstein-projective and gradable. -/
private theorem exists_nontrivial_gradable_dualNumber_witness :
    let Λ := DualNumber (AlgebraicClosure ℚ)
    let 𝒜 := TauCeti.dualNumberIntegerGrade (AlgebraicClosure ℚ)
    let M : ModuleCat.{0} Λ := ModuleCat.of Λ Λ
    Nontrivial M ∧ (∃ s : (AlgebraicClosure ℚ)ˣ, gradingAut 𝒜 s ≠ AlgEquiv.refl) ∧
      TauCeti.IsGorensteinProjective Λ M ∧
      {s : (AlgebraicClosure ℚ)ˣ | Nonempty ((twistFunctor 𝒜 s).obj M ≅ M)}.Infinite ∧
      ∃ X : GradedModuleCat.{0} 𝒜, Module.Finite Λ X ∧ Nonempty (toModuleCat.obj X ≅ M) := by
  intro Λ 𝒜 M
  have hinf : {s : (AlgebraicClosure ℚ)ˣ | Nonempty ((twistFunctor 𝒜 s).obj M ≅ M)}.Infinite := by
    rw [← exists_gradedModule_iff_infinite_twist_iso 𝒜 M]
    exact ⟨TauCeti.GradedModuleCat.regular, inferInstanceAs (Module.Finite Λ Λ), ⟨Iso.refl M⟩⟩
  have haut : ∃ s : (AlgebraicClosure ℚ)ˣ, gradingAut 𝒜 s ≠ AlgEquiv.refl := by
    refine ⟨Units.mk0 2 two_ne_zero, fun h ↦ ?_⟩
    have hsnd := congrArg TrivSqZeroExt.snd (AlgEquiv.congr_fun h DualNumber.eps)
    rw [gradingAut_apply_of_mem 𝒜 (TauCeti.eps_mem_dualNumberIntegerGrade_two _) _,
      AlgEquiv.coe_refl, id_eq] at hsnd
    simp only [Units.smul_def, zpow_two, DualNumber.snd_eps, TrivSqZeroExt.snd_smul, smul_eq_mul,
      mul_one] at hsnd; norm_num [Units.val_mk0] at hsnd
  exact ⟨inferInstanceAs (Nontrivial Λ), haut, TauCeti.isGorensteinProjective_of_projective M,
    hinf, exists_gradedModule_of_infinite_twist_iso 𝒜 M hinf⟩

end Witnesses

end PaperLib.GradedModuleCat
