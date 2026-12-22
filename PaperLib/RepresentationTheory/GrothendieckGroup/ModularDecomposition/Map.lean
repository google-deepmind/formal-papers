module

public import PaperLib.RepresentationTheory.GrothendieckGroup.ModularDecomposition.Lattice
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring

import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Finrank
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Projection
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
import TauCeti.RepresentationTheory.Induction.BaseChange
import TauCeti.RepresentationTheory.Lattice

/-!
# Brauer's Decomposition Homomorphism and Decomposition Matrix

Let $(K, R, k)$ be a modular system consisting of a discrete valuation ring $R$, its fraction field
$K$, and a residue field $k$ equipped with a surjective ring homomorphism $R \to k$ whose kernel is
the maximal ideal $\mathfrak{m}_R$ of $R$. Building on
`PaperLib.RepresentationTheory.GrothendieckGroup.ModularDecomposition.Lattice`, this module
constructs:

1. **Brauer's decomposition ring homomorphism**: the unital ring homomorphism
   $d : G_0(K[G]) \to+* G_0(k[G])$ characterized on lattices by $d([V]) = [k \otimes_R L]$,
   commuting with virtual dimension (`finrankK0`), subgroup restriction (`resK0`), subgroup
   induction (`indK0`), and permutation classes (`permK0`).
2. **Brauer's decomposition matrix**: the nonnegative Jordan–Hölder decomposition matrix
   $D \in \mathrm{Mat}_{J \times I}(\mathbb{Z})$ expressing $d([V_r])$ in any exhaustive basis of
   modular simple classes.

## Main declarations

- `TauCeti.decompositionMapK0`, `TauCeti.decompositionMapK0_of_lattice`,
  `TauCeti.decompositionMapK0_fdRepK0RingEquiv_of`
- `TauCeti.finrankK0_decompositionMapK0`, `TauCeti.decompositionMapK0_resK0`,
  `TauCeti.decompositionMapK0_indK0`, `TauCeti.decompositionMapK0_permK0`
- `TauCeti.decompositionMatrix`, `TauCeti.decompositionMatrix_apply`,
  `TauCeti.decompositionMatrix_nonneg`, `TauCeti.decompositionMapK0_of_eq_sum`
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Function TensorProduct
open _root_.Representation (IntertwiningMap)
open scoped _root_.MonoidAlgebra Pointwise Matrix ModuleCat.Algebra

universe u

section DecompositionMap

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Group G] [Finite G]

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Finite G] in
private noncomputable def modRedK0 {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W]
    (ρ : _root_.Representation R G W) : ExactK0 (finiteModulesExactStructure k[G]) :=
  ExactK0.of (asModuleFG (_root_.Representation.baseChange k ρ))

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Group G] [Finite G] in
private lemma lTensor_injective_of_projective_quotient {L₁ L₂ L₃ : Type u}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    [AddCommGroup L₃] [Module R L₃] [Module.Projective R L₃]
    {f : L₁ →ₗ[R] L₂} {g : L₂ →ₗ[R] L₃}
    (hf : Injective f) (hfg : Exact f g) (hg : Surjective g) :
    Injective (f.lTensor k) := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hmem (x : L₂) : x - σ (g x) ∈ LinearMap.range f := by
    refine (hfg _).mp ?_
    rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
  let π : L₂ →ₗ[R] LinearMap.range f :=
    (LinearMap.id - σ ∘ₗ g).codRestrict (LinearMap.range f) hmem
  let τ : L₂ →ₗ[R] L₁ := (LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ π
  have hτ : τ ∘ₗ f = LinearMap.id := LinearMap.ext fun x ↦ hf <| by
    have hx : g (f x) = 0 := hfg.apply_apply_eq_zero x
    simp [τ, π, hx]
  have hlt : τ.lTensor k ∘ₗ f.lTensor k = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hτ, LinearMap.lTensor_id]
  exact HasLeftInverse.injective ⟨τ.lTensor k, fun z ↦ LinearMap.congr_fun hlt z⟩

section ChosenLattice
/-- Local `R`-module structure on an `FDRep K H` carrier via `algebraMap R K`. -/
local instance instModuleRFDRep {H : Type u} [Group H] (V : FDRep K H) : Module R V :=
  Module.compHom V (algebraMap R K)

/-- Local scalar tower `IsScalarTower R K V` on an `FDRep K H` carrier. -/
local instance instIsScalarTowerRKFDRep {H : Type u} [Group H] (V : FDRep K H) :
    IsScalarTower R K V :=
  IsScalarTower.of_compHom R K V

private noncomputable def fdRepChosenLattice (V : FDRep K G) :
    Subrepresentation (_root_.Representation.restrictScalars R V.ρ) :=
  (exists_stableLattice_of_finiteDimensional (R := R) V.ρ).choose

private lemma fdRepChosenLattice_spec (V : FDRep K G) :
    (fdRepChosenLattice (R := R) V).toSubmodule.IsLattice K ∧
      Module.Finite R (fdRepChosenLattice (R := R) V).toSubmodule ∧
      Module.Free R (fdRepChosenLattice (R := R) V).toSubmodule ∧
      Nonempty ((_root_.Representation.baseChange K
        (fdRepChosenLattice (R := R) V).toRepresentation).Equiv V.ρ) :=
  (exists_stableLattice_of_finiteDimensional (R := R) V.ρ).choose_spec

private lemma exists_free_lattice_equiv (V : FDRep K G) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (_ : Module.Finite R L)
      (_ : Module.Free R L) (_ : Module.IsTorsionFree R L) (ρL : _root_.Representation R G L),
      Nonempty ((_root_.Representation.baseChange K ρL).Equiv V.ρ) := by
  obtain ⟨-, hfin, hfree, ⟨eV⟩⟩ := fdRepChosenLattice_spec (R := R) V
  let L := fdRepChosenLattice (R := R) V
  let _ : Module.Finite R L.toSubmodule := hfin
  let _ : Module.Free R L.toSubmodule := hfree
  exact ⟨L.toSubmodule, inferInstance, inferInstance, hfin, hfree, inferInstance,
    L.toRepresentation, ⟨eV⟩⟩

private noncomputable def fdRepReductionObj (V : FDRep K G) :
    ExactK0 (finiteModulesExactStructure k[G]) := by
  let _ : Module.Finite R (fdRepChosenLattice (R := R) V).toSubmodule :=
    (fdRepChosenLattice_spec (R := R) V).2.1
  exact modRedK0 (k := k) (fdRepChosenLattice (R := R) V).toRepresentation

private lemma fdRepReductionObj_eq_of_equiv
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (V : FDRep K G) {L : Type u} [AddCommGroup L] [Module R L]
    [Module.Finite R L] [Module.IsTorsionFree R L] (ρL : _root_.Representation R G L)
    (e : (_root_.Representation.baseChange K ρL).Equiv V.ρ) :
    fdRepReductionObj (R := R) (k := k) V =
      ExactK0.of (asModuleFG (_root_.Representation.baseChange k ρL)) := by
  obtain ⟨-, hfin, -, ⟨e₀⟩⟩ := fdRepChosenLattice_spec (R := R) V
  let _ : Module.Finite R (fdRepChosenLattice (R := R) V).toSubmodule := hfin
  have : Module.IsTorsionFree R V := .trans_faithfulSMul R K V
  exact dvr_baseChange_exactK0_eq_of_equiv_baseChange (K := K) hπ_surj hπ_ker (e₀.trans e.symm)

private lemma fdRepReductionObj_shortExact
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {S : ShortComplex (FDRep K G)} (hS : S.ShortExact) :
    fdRepReductionObj (R := R) (k := k) S.X₂ =
      fdRepReductionObj (R := R) (k := k) S.X₁ +
        fdRepReductionObj (R := R) (k := k) S.X₃ := by
  let V₁ := S.X₁
  let V₂ := S.X₂
  let V₃ := S.X₃
  let Fforget : FDRep K G ⥤ ModuleCat.{u} K :=
    Action.forget (FGModuleCat K) G ⋙ forget₂ (FGModuleCat K) (ModuleCat K)
  have hmod := hS.map_of_exact Fforget
  let fK : V₁ →ₗ[K] V₂ := S.f.hom.hom.hom
  let gK : V₂ →ₗ[K] V₃ := S.g.hom.hom.hom
  have hf_inj : Injective fK := hmod.moduleCat_injective_f
  have hg_surj : Surjective gK := hmod.moduleCat_surjective_g
  have hfg_ex : Exact fK gK :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hmod.exact
  have : Module.IsTorsionFree R V₁ := .trans_faithfulSMul R K V₁
  have : Module.IsTorsionFree R V₂ := .trans_faithfulSMul R K V₂
  have : Module.IsTorsionFree R V₃ := .trans_faithfulSMul R K V₃
  let L₂ := fdRepChosenLattice (R := R) V₂
  obtain ⟨hlat₂, hfin₂, hfree₂, ⟨e₂⟩⟩ := fdRepChosenLattice_spec (R := R) V₂
  let _ : L₂.toSubmodule.IsLattice K := hlat₂
  let _ : Module.Finite R L₂.toSubmodule := hfin₂
  let _ : Module.Free R L₂.toSubmodule := hfree₂
  have hfull₂ : L₂.toSubmodule.IsFullLattice K :=
    Submodule.IsFullLattice.of_finrank_le K L₂.toSubmodule <| by
      rw [← e₂.toLinearEquiv.finrank_eq, Module.finrank_baseChange]
  let _ : L₂.toSubmodule.IsFullLattice K := hfull₂
  -- Induced subrepresentation L₁ = comap fK L₂ and image L₃ = map gK L₂
  let fR : V₁ →ₗ[R] V₂ := fK.restrictScalars R
  let gR : V₂ →ₗ[R] V₃ := gK.restrictScalars R
  have hf_comm (γ : G) (v : V₁) : fK (V₁.ρ γ v) = V₂.ρ γ (fK v) :=
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm S.f γ) v
  have hg_comm (γ : G) (v : V₂) : gK (V₂.ρ γ v) = V₃.ρ γ (gK v) :=
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm S.g γ) v
  let L₁ : Subrepresentation (_root_.Representation.restrictScalars R V₁.ρ) :=
    { toSubmodule := L₂.toSubmodule.comap fR
      apply_mem_toSubmodule := fun γ x hx ↦ by
        rw [Submodule.mem_comap, LinearMap.restrictScalars_apply] at hx
        rw [Submodule.mem_comap, _root_.Representation.restrictScalars_apply,
          LinearMap.restrictScalars_apply, hf_comm]
        simpa using L₂.apply_mem_toSubmodule γ hx }
  let L₃ : Subrepresentation (_root_.Representation.restrictScalars R V₃.ρ) :=
    { toSubmodule := L₂.toSubmodule.map gR
      apply_mem_toSubmodule := fun γ z hz ↦ by
        rcases Submodule.mem_map.mp hz with ⟨y, hy, rfl⟩
        rw [_root_.Representation.restrictScalars_apply, LinearMap.restrictScalars_apply]
        have h₂ : V₂.ρ γ y ∈ L₂.toSubmodule := by
          simpa using L₂.apply_mem_toSubmodule γ hy
        exact Submodule.mem_map.mpr ⟨V₂.ρ γ y, h₂, by
          rw [LinearMap.restrictScalars_apply, hg_comm]⟩ }
  have hfull₃ : L₃.toSubmodule.IsFullLattice K :=
    Submodule.isFullLattice_map L₂.toSubmodule gK hg_surj
  let _ : L₃.toSubmodule.IsFullLattice K := hfull₃
  have hfin₃ : Module.Finite R L₃.toSubmodule :=
    Submodule.IsLattice.finite K L₃.toSubmodule
  let _ : Module.Finite R L₃.toSubmodule := hfin₃
  have hfree₃ : Module.Free R L₃.toSubmodule := Module.free_of_finite_type_torsion_free'
  let _ : Module.Free R L₃.toSubmodule := hfree₃
  have hfull₁ : L₁.toSubmodule.IsFullLattice K :=
    Submodule.isFullLattice_comap L₂.toSubmodule fK hf_inj
  let _ : L₁.toSubmodule.IsFullLattice K := hfull₁
  have hfin₁ : Module.Finite R L₁.toSubmodule :=
    Submodule.IsLattice.finite K L₁.toSubmodule
  let _ : Module.Finite R L₁.toSubmodule := hfin₁
  have hfree₁ : Module.Free R L₁.toSubmodule := Module.free_of_finite_type_torsion_free'
  let _ : Module.Free R L₁.toSubmodule := hfree₁
  -- Intertwining maps on the lattices L₁ → L₂ → L₃
  let φ : IntertwiningMap L₁.toRepresentation L₂.toRepresentation :=
    { toLinearMap := (fR.comp L₁.toSubmodule.subtype).codRestrict L₂.toSubmodule
        fun x ↦ Submodule.mem_comap.mp x.property
      isIntertwining' := fun γ ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        simpa [fR, Subrepresentation.toRepresentation_apply] using hf_comm γ x.val }
  let ψ : IntertwiningMap L₂.toRepresentation L₃.toRepresentation :=
    { toLinearMap := (gR.comp L₂.toSubmodule.subtype).codRestrict L₃.toSubmodule
        fun x ↦ Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩
      isIntertwining' := fun γ ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        simpa [gR, Subrepresentation.toRepresentation_apply] using hg_comm γ x.val }
  have hφ_inj : Injective φ := fun a b hab ↦
    Subtype.ext (hf_inj (congrArg Subtype.val hab))
  have hψ_surj : Surjective ψ := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hφψ_ex : Exact φ ψ := fun x ↦ by
    constructor
    · intro hx
      have hg0 : gK x.val = 0 := congrArg Subtype.val hx
      obtain ⟨v₁, hv₁⟩ := (hfg_ex x.val).mp hg0
      have hv₁_mem : v₁ ∈ L₁.toSubmodule := by
        change fK v₁ ∈ L₂.toSubmodule
        rw [hv₁]
        exact x.property
      exact ⟨⟨v₁, hv₁_mem⟩, Subtype.ext hv₁⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (hfg_ex.apply_apply_eq_zero y.val)
  -- Since L₃ is free over R, 0 → k ⊗ L₁ → k ⊗ L₂ → k ⊗ L₃ → 0 is exact.
  let φk := IntertwiningMap.equivLinearMapAsModule _ _ (φ.baseChange k)
  let ψk := IntertwiningMap.equivLinearMapAsModule _ _ (ψ.baseChange k)
  have hφk_inj : Injective φk := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact lTensor_injective_of_projective_quotient hφ_inj hφψ_ex hψ_surj
  have hψk_surj : Surjective ψk := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact LinearMap.lTensor_surjective k hψ_surj
  have hφψk_ex : Exact φk ψk := by
    rw [IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact lTensor_exact k hφψ_ex hψ_surj
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k L₁.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k L₂.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k L₃.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  rw [fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker V₁ L₁.toRepresentation
      L₁.rationalizationEquiv,
    fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker V₃ L₃.toRepresentation
      L₃.rationalizationEquiv]
  change modRedK0 (k := k) L₂.toRepresentation = _
  rw [modRedK0, exactK0_of_eq_range_add_range k[G]
      (M := (_root_.Representation.baseChange k L₁.toRepresentation).asModule)
      (N := (_root_.Representation.baseChange k L₂.toRepresentation).asModule)
      (P := (_root_.Representation.baseChange k L₃.toRepresentation).asModule) hφψk_ex,
    exactK0_of_range_of_injective k[G]
      (M := (_root_.Representation.baseChange k L₁.toRepresentation).asModule)
      (N := (_root_.Representation.baseChange k L₂.toRepresentation).asModule) hφk_inj,
    exactK0_of_range_of_surjective k[G]
      (M := (_root_.Representation.baseChange k L₂.toRepresentation).asModule)
      (N := (_root_.Representation.baseChange k L₃.toRepresentation).asModule) hψk_surj]

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Group G] [Finite G] in
private noncomputable def baseChangeTprodEquiv {A : Type u} [CommRing A] [Algebra R A]
    {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : _root_.Representation R G V) (σ : _root_.Representation R G W) :
    (_root_.Representation.baseChange A (ρ.tprod σ)).Equiv
      ((_root_.Representation.baseChange A ρ).tprod (_root_.Representation.baseChange A σ)) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.distribBaseChange R A V W
  isIntertwining' g := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a z
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      simp [_root_.Representation.tprod_apply, LinearMap.baseChange_tmul,
        TensorProduct.map_tmul, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

omit [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Group G] [Finite G] in
private noncomputable def baseChangeTrivialEquiv {A : Type u} [CommRing A] [Algebra R A] :
    (_root_.Representation.baseChange A (_root_.Representation.trivial R G R)).Equiv
      (_root_.Representation.trivial A G A) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.rid R A A
  isIntertwining' g := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a r
    simp

private lemma fdRepReductionObj_tensorUnit
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorUnit (FDRep K G)) = 1 := by
  rw [exactK0_one_eq_of_trivial]
  have : Module.IsTorsionFree R R := inferInstance
  let _ : Module.Finite k[G]
      (_root_.Representation.baseChange k (_root_.Representation.trivial R G R)).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.trivial k G k).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let htriv : (_root_.Representation.baseChange K
      (_root_.Representation.trivial R G R)).Equiv
      (MonoidalCategoryStruct.tensorUnit (FDRep K G)).ρ :=
    { toLinearEquiv := TensorProduct.AlgebraTensorModule.rid R K K
      isIntertwining' := fun g ↦ by
        rw [FDRep.tensorUnit_ρ]
        exact baseChangeTrivialEquiv.isIntertwining' g }
  rw [fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker
    (MonoidalCategoryStruct.tensorUnit (FDRep K G))
    (_root_.Representation.trivial R G R) htriv]
  let ek1 : (_root_.Representation.baseChange k
      (_root_.Representation.trivial R G R)).asModule ≃ₗ[k[G]]
      (_root_.Representation.trivial k G k).asModule :=
    Representation.asModuleLinearEquivOfEquiv baseChangeTrivialEquiv
  exact ExactK0.of_congr (LinearEquiv.toFGModuleCatIso ek1)

private lemma fdRepReductionObj_tensorObj
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (X Y : FDRep K G) :
    fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorObj X Y) =
      fdRepReductionObj (R := R) (k := k) X * fdRepReductionObj (R := R) (k := k) Y := by
  obtain ⟨LX, _, _, _, _, _, ρX, ⟨eX⟩⟩ := exists_free_lattice_equiv (R := R) X
  obtain ⟨LY, _, _, _, _, _, ρY, ⟨eY⟩⟩ := exists_free_lattice_equiv (R := R) Y
  let bXY := (Module.Free.chooseBasis R LX).tensorProduct (Module.Free.chooseBasis R LY)
  let _ : Module.Free R (LX ⊗[R] LY) := .of_basis bXY
  let _ : Module.Finite R (LX ⊗[R] LY) := .of_basis bXY
  have : Module.IsTorsionFree R (LX ⊗[R] LY) := inferInstance
  let eXY : (_root_.Representation.baseChange K (ρX.tprod ρY)).Equiv
      (MonoidalCategoryStruct.tensorObj X Y).ρ :=
    baseChangeTprodEquiv ρX ρY |>.trans
      { toLinearEquiv := TensorProduct.congr eX.toLinearEquiv eY.toLinearEquiv
        isIntertwining' := fun g ↦ by
          apply TensorProduct.ext'
          intro u v
          rw [LinearMap.comp_apply, LinearMap.comp_apply, FDRep.tensor_ρ,
            _root_.Representation.tprod_apply]
          change TensorProduct.map eX.toLinearMap eY.toLinearMap
              (_root_.Representation.baseChange K ρX g u ⊗ₜ[K]
                _root_.Representation.baseChange K ρY g v) =
            TensorProduct.map (X.ρ g) (Y.ρ g) (eX u ⊗ₜ[K] eY v)
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
          congr 1
          · exact IntertwiningMap.isIntertwining _ _ eX.toIntertwiningMap g u
          · exact IntertwiningMap.isIntertwining _ _ eY.toIntertwiningMap g v }
  let WX : FDRep R G := FDRep.of ρX
  let WY : FDRep R G := FDRep.of ρY
  let iso_k : FDRep.of (_root_.Representation.baseChange k
      (MonoidalCategoryStruct.tensorObj WX WY).ρ) ≅
      MonoidalCategoryStruct.tensorObj
        (FDRep.of (_root_.Representation.baseChange k WX.ρ))
        (FDRep.of (_root_.Representation.baseChange k WY.ρ)) :=
    baseChangeFDRepTensorIso k WX WY
  have hXY_eq : fdRepReductionObj (R := R) (k := k) (MonoidalCategoryStruct.tensorObj X Y) =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of (_root_.Representation.baseChange k
        (MonoidalCategoryStruct.tensorObj WX WY).ρ))) := by
    rw [fdRepK0RingEquiv_of]
    exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker _ (ρX.tprod ρY) eXY
  have hX_eq : fdRepReductionObj (R := R) (k := k) X =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of (_root_.Representation.baseChange k WX.ρ))) := by
    rw [fdRepK0RingEquiv_of]
    exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker X ρX eX
  have hY_eq : fdRepReductionObj (R := R) (k := k) Y =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of (_root_.Representation.baseChange k WY.ρ))) := by
    rw [fdRepK0RingEquiv_of]
    exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker Y ρY eY
  rw [hXY_eq, hX_eq, hY_eq, ← map_mul, ExactK0.of_mul_of]
  exact congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr iso_k)

private noncomputable def decompositionMapFDRep
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    ExactK0.{u} (ExactStructure.abelian (FDRep K G)) →+*
      ExactK0 (finiteModulesExactStructure k[G]) :=
  ExactK0.liftRingHom
    { obj := fdRepReductionObj (R := R) (k := k)
      map_conflation := fun {S} hS ↦
        fdRepReductionObj_shortExact hπ_surj hπ_ker
          ((ExactStructure.abelian_conflation S).mp hS) }
    (fdRepReductionObj_tensorUnit (K := K) hπ_surj hπ_ker)
    (fdRepReductionObj_tensorObj (K := K) hπ_surj hπ_ker)

/-- **Brauer's modular decomposition ring homomorphism** $d : G_0(K[G]) \to+* G_0(k[G])$ attached to
a modular system $(K, R, k)$ where $R$ is a discrete valuation ring with fraction field $K$ and $k$
is a residue field with surjective structure map $R \to k$ of kernel $\mathfrak{m}_R$. -/
noncomputable def decompositionMapK0
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    ExactK0 (finiteModulesExactStructure K[G]) →+*
      ExactK0 (finiteModulesExactStructure k[G]) :=
  (decompositionMapFDRep (R := R) hπ_surj hπ_ker).comp (fdRepK0RingEquiv K G).symm.toRingHom

private lemma exactK0_of_asModuleFG_eq_fdRep {F M W : Type u} [Field F] [Group M] [Finite M]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (ρ : _root_.Representation F M W) :
    (ExactK0.of (asModuleFG ρ) : ExactK0 (finiteModulesExactStructure F[M])) =
      fdRepK0RingEquiv F M (ExactK0.of (FDRep.of ρ)) := by
  rw [fdRepK0RingEquiv_of]; rfl

/-- Defining characterization of `TauCeti.decompositionMapK0` via any $G$-stable $R$-lattice: if $L$
is a finitely generated torsion-free $R$-representation of $G$ whose $K$-scalar extension is
equivalent to $V$, then $d([V]) = [k \otimes_R L]$ in $G_0(k[G])$. -/
theorem decompositionMapK0_of_lattice
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : _root_.Representation K G V)
    {L : Type u} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.IsTorsionFree R L]
    (ρL : _root_.Representation R G L)
    (e : (_root_.Representation.baseChange K ρL).Equiv ρ) :
    decompositionMapK0 hπ_surj hπ_ker (ExactK0.of (asModuleFG ρ)) =
      ExactK0.of (asModuleFG (_root_.Representation.baseChange k ρL)) := by
  rw [exactK0_of_asModuleFG_eq_fdRep, decompositionMapK0, RingHom.comp_apply,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply,
    decompositionMapFDRep, ExactK0.liftRingHom_of]
  exact fdRepReductionObj_eq_of_equiv hπ_surj hπ_ker (FDRep.of ρ) ρL e

/-- Explicit equation for `TauCeti.decompositionMapK0` via `TauCeti.fdRepK0RingEquiv`. -/
theorem decompositionMapK0_fdRepK0RingEquiv_of
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (V : FDRep K G)
    {L : Type u} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.IsTorsionFree R L]
    (ρL : _root_.Representation R G L)
    (e : (_root_.Representation.baseChange K ρL).Equiv V.ρ) :
    decompositionMapK0 hπ_surj hπ_ker (fdRepK0RingEquiv K G (ExactK0.of V)) =
      ExactK0.of (asModuleFG (_root_.Representation.baseChange k ρL)) := by
  rw [fdRepK0RingEquiv_of]
  exact decompositionMapK0_of_lattice hπ_surj hπ_ker V.ρ ρL e

/-- **Brauer's decomposition map preserves dimension.** -/
@[simp]
theorem finrankK0_decompositionMapK0
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (x : ExactK0 (finiteModulesExactStructure K[G])) :
    finrankK0 k k[G] (decompositionMapK0 hπ_surj hπ_ker x) = finrankK0 K K[G] x := by
  let _ := Fintype.ofFinite G
  refine DFunLike.congr_fun (hom_ext_fdRep
    (F := (finrankK0 k k[G]).comp (decompositionMapK0 hπ_surj hπ_ker).toAddMonoidHom)
    (F' := finrankK0 K K[G]) fun V ↦ ?_) x
  change finrankK0 k k[G] (decompositionMapK0 hπ_surj hπ_ker _) = finrankK0 K K[G] _
  obtain ⟨L, _, _, _, _, _, ρL, ⟨eV⟩⟩ := exists_free_lattice_equiv (R := R) V
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k ρL).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  rw [← fdRepK0RingEquiv_of, decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker V ρL eV,
    finrankK0_of, finrankK0_fdRepK0RingEquiv_of,
    _root_.Representation.finrank_moduleCat_asModule, Module.finrank_baseChange,
    ← eV.toLinearEquiv.finrank_eq, Module.finrank_baseChange]

/-- **Brauer's decomposition map commutes with restriction** along any group homomorphism. -/
@[simp]
theorem decompositionMapK0_resK0 {H : Type u} [Group H] [Finite H]
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (φ : H →* G) (x : ExactK0 (finiteModulesExactStructure K[G])) :
    decompositionMapK0 (G := H) hπ_surj hπ_ker (resK0 K φ x) =
      resK0 k φ (decompositionMapK0 (G := G) hπ_surj hπ_ker x) := by
  refine DFunLike.congr_fun (hom_ext_fdRep
    (F := (decompositionMapK0 (G := H) hπ_surj hπ_ker).toAddMonoidHom.comp (resK0 K φ))
    (F' := (resK0 k φ).comp (decompositionMapK0 (G := G) hπ_surj hπ_ker).toAddMonoidHom)
    fun V ↦ ?_) x
  change decompositionMapK0 (G := H) hπ_surj hπ_ker (resK0 K φ _) =
    resK0 k φ (decompositionMapK0 (G := G) hπ_surj hπ_ker _)
  obtain ⟨L, _, _, _, _, _, ρL, ⟨eV⟩⟩ := exists_free_lattice_equiv (R := R) V
  let ρLφ : _root_.Representation R H L := ρL.comp φ
  let W : FDRep K H := (Action.res (FGModuleCat K) φ).obj V
  let eVφ : (_root_.Representation.baseChange K ρLφ).Equiv W.ρ :=
    { toLinearEquiv := eV.toLinearEquiv
      isIntertwining' := fun h ↦ by
        change eV.toLinearMap ∘ₗ (_root_.Representation.baseChange K ρLφ h) =
          V.ρ (φ h) ∘ₗ eV.toLinearMap
        rw [_root_.Representation.baseChange_comp]
        exact eV.isIntertwining' (φ h) }
  rw [← fdRepK0RingEquiv_of, resK0_fdRepK0RingEquiv_of,
    decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker W ρLφ eVφ,
    decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker V ρL eV]
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k ρL).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[H] (_root_.Representation.baseChange k ρLφ).asModule :=
    Module.Finite.of_restrictScalars_finite k k[H] _
  let _ : Module.Finite k[H] (_root_.Representation.asModule
      ((_root_.Representation.baseChange k ρL).comp φ)) :=
    Module.Finite.of_restrictScalars_finite k k[H] _
  change ExactK0.of (asModuleFG _) =
    resK0 k φ (ExactK0.of (FGModuleCat.of k[G]
      (_root_.Representation.baseChange k ρL).asModule))
  rw [resK0_of_asModule]
  let er : (_root_.Representation.baseChange k ρLφ).Equiv
      ((_root_.Representation.baseChange k ρL).comp φ) :=
    { toLinearEquiv := .refl k _
      isIntertwining' := fun h ↦ by
        rw [_root_.Representation.baseChange_comp]
        rfl }
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv er).toFGModuleCatIso

/-- **Brauer's decomposition map commutes with induction** from any subgroup. -/
@[simp]
theorem decompositionMapK0_indK0 (S : Subgroup G)
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (x : ExactK0 (finiteModulesExactStructure K[S])) :
    decompositionMapK0 (G := G) hπ_surj hπ_ker (indK0 K S x) =
      indK0 k S (decompositionMapK0 (G := S) hπ_surj hπ_ker x) := by
  classical
  refine DFunLike.congr_fun (hom_ext_fdRep
    (F := (decompositionMapK0 (G := G) hπ_surj hπ_ker).toAddMonoidHom.comp (indK0 K S))
    (F' := (indK0 k S).comp (decompositionMapK0 (G := S) hπ_surj hπ_ker).toAddMonoidHom)
    fun V ↦ ?_) x
  change decompositionMapK0 (G := G) hπ_surj hπ_ker (indK0 K S _) =
    indK0 k S (decompositionMapK0 (G := S) hπ_surj hπ_ker _)
  obtain ⟨L, _, _, _, _, _, ρL, ⟨eV⟩⟩ := exists_free_lattice_equiv (R := R) V
  let repL : Rep R S := Rep.of ρL
  let indL : Rep R G := Rep.ind S.subtype repL
  let _ := Fintype.ofFinite (Quotient (QuotientGroup.rightRel S))
  let bL := Module.Free.chooseBasis R L
  let eCoset : indL ≃ₗ[R] (Quotient (QuotientGroup.rightRel S) → L) :=
    (_root_.Representation.equivOfIso (Rep.indCoindIso repL)).toLinearEquiv.trans
      (TauCeti.Rep.coindSubtypeEquivPi repL)
  let ePi : (Quotient (QuotientGroup.rightRel S) → L) ≃ₗ[R]
      (Quotient (QuotientGroup.rightRel S) × _ → R) :=
    (LinearEquiv.piCongrRight fun _ ↦ bL.equivFun).trans (LinearEquiv.curry R R _ _).symm
  let bInd := (Pi.basisFun R (Quotient (QuotientGroup.rightRel S) × _)).map
    (eCoset.trans ePi).symm
  let _ : Module.Finite R indL := .of_basis bInd
  let _ : Module.Free R indL := .of_basis bInd
  have : Module.IsTorsionFree R indL := inferInstance
  let iso_repV : Rep.of (_root_.Representation.baseChange K repL.ρ) ≅
      (forget₂ (FDRep K S) (Rep K S)).obj V :=
    Rep.mkIso eV
  let eIndK : (_root_.Representation.baseChange K indL.ρ).Equiv (indFDRep V).ρ :=
    (Rep.indBaseChangeEquiv (A := K) repL).trans <|
      (_root_.Representation.equivOfIso
        ((Rep.indFunctor K S.subtype).mapIso iso_repV)).trans
        (indFDRepForgetEquiv V).symm
  let W_k : FDRep k S := FDRep.of (_root_.Representation.baseChange k ρL)
  let eIndk : (_root_.Representation.baseChange k indL.ρ).Equiv (indFDRep W_k).ρ :=
    (Rep.indBaseChangeEquiv (A := k) repL).trans (indFDRepForgetEquiv W_k).symm
  rw [← fdRepK0RingEquiv_of, indK0_fdRepK0RingEquiv_of,
    decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker (indFDRep V) indL.ρ eIndK,
    decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker V ρL eV]
  let _ : Module.Finite k[S] (_root_.Representation.baseChange k ρL).asModule :=
    Module.Finite.of_restrictScalars_finite k k[S] _
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k indL.ρ).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  rw [exactK0_of_asModuleFG_eq_fdRep (_root_.Representation.baseChange k ρL),
    exactK0_of_asModuleFG_eq_fdRep (_root_.Representation.baseChange k indL.ρ),
    indK0_fdRepK0RingEquiv_of]
  refine congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr ?_)
  exact eIndk.toLinearEquiv.toFDRepIso fun g z ↦ by
    rw [FDRep.of_ρ']
    exact IntertwiningMap.isIntertwining _ _ eIndk.toIntertwiningMap g z

/-- **Brauer's decomposition map preserves permutation classes.** -/
@[simp]
theorem decompositionMapK0_permK0
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (X : Type u) [MulAction G X] [Finite X] :
    decompositionMapK0 hπ_surj hπ_ker (permK0 K G X) = permK0 k G X := by
  let _ := Fintype.ofFinite X
  let bX := MonoidAlgebra.basis X R
  let _ : Module.Finite R R[X] := .of_basis bX
  let _ : Module.Free R R[X] := .of_basis bX
  have : Module.IsTorsionFree R R[X] := inferInstance
  have hperm : permK0 K G X = ExactK0.of (asModuleFG (_root_.Representation.ofMulAction K G X)) :=
    permK0_def K X
  rw [hperm, decompositionMapK0_of_lattice hπ_surj hπ_ker
    (_root_.Representation.ofMulAction K G X) (_root_.Representation.ofMulAction R G X)
    (baseChangeOfMulActionEquiv R K G X)]
  exact (permK0_eq_of_equiv k X _ (baseChangeOfMulActionEquiv R k G X).symm).symm

section DecompositionMatrix

variable {J I : Type*}
variable (V : J → FGModuleCat.{u} K[G])
variable (S : I → FGModuleCat.{u} k[G])

/-- **Brauer's decomposition matrix** $D \in \mathrm{Mat}_{J \times I}(\mathbb{Z})$ attached to an
indexed family $V : J \to \mathrm{FGModuleCat}\,K[G]$ of ordinary modules and an indexed family
$S : I \to \mathrm{FGModuleCat}\,k[G]$ of modular modules: the $(r, i)$ entry is the
Jordan--Hölder coordinate of $S_i$ in $d([V_r])$. -/
noncomputable def decompositionMatrix
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    Matrix J I ℤ :=
  Matrix.of fun r i ↦
    @jordanHolderCoordinate k[G] _ (IsArtinianRing.of_finite k k[G]) (S i) _ _
      (decompositionMapK0 hπ_surj hπ_ker (ExactK0.of (V r)))

/-- Entry `(r, i)` of `TauCeti.decompositionMatrix` is the `S i`-multiplicity of `d([V r])`. -/
@[simp]
theorem decompositionMatrix_apply [IsArtinianRing k[G]]
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (r : J) (i : I) :
    decompositionMatrix V S hπ_surj hπ_ker r i =
      jordanHolderCoordinate k[G] (S i)
        (decompositionMapK0 hπ_surj hπ_ker (ExactK0.of (V r))) := by
  change @jordanHolderCoordinate k[G] _ (IsArtinianRing.of_finite k k[G]) (S i) _ _ _ =
    @jordanHolderCoordinate k[G] _ _ (S i) _ _ _
  congr!

/-- Every entry of the decomposition matrix is nonnegative, being the Jordan--Hölder multiplicity
of $S_i$ in the modular reduction of an $R$-lattice in $V_r$. -/
theorem decompositionMatrix_nonneg
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (r : J) (i : I) :
    0 ≤ decompositionMatrix V S hπ_surj hπ_ker r i := by
  let _ := Fintype.ofFinite G
  let _ : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  rw [decompositionMatrix_apply]
  let _ := Module.restrictScalars K K[G] (V r).obj
  have := IsScalarTower.restrictScalars K K[G] (V r).obj
  have : Module.Finite K[G] (V r).obj := (V r).property
  have : Module.Finite K (V r).obj := .trans K[G] (V r).obj
  let ρ := _root_.Representation.ofModule' (k := K) (G := G) (V r).obj
  let Wobj : FDRep K G := FDRep.of ρ
  let _ : Module.Finite K[G] (_root_.Representation.asModule Wobj.ρ) :=
    Module.Finite.of_restrictScalars_finite K K[G] _
  have hWobj : fdRepK0RingEquiv K G (ExactK0.of Wobj) = ExactK0.of (V r) := by
    rw [fdRepK0RingEquiv_of]
    let eW0 : _root_.Representation.asModule Wobj.ρ ≃ₗ[K[G]] (V r).obj :=
      Representation.ofModule'AsModuleEquiv (V r).obj
    exact ExactK0.of_congr (LinearEquiv.toFGModuleCatIso eW0)
  rw [← hWobj]
  obtain ⟨L, _, _, _, _, _, ρL, ⟨eW⟩⟩ := exists_free_lattice_equiv (R := R) Wobj
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k ρL).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  rw [decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker Wobj ρL eW,
    jordanHolderCoordinate_of]
  exact Nat.cast_nonneg _

/-- **Expansion of $d([V_r])$ in the modular simple-class basis.** -/
theorem decompositionMapK0_of_eq_sum [Fintype I] [∀ i, IsSimpleModule k[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (r : J) :
    decompositionMapK0 hπ_surj hπ_ker (ExactK0.of (V r)) =
      ∑ i, decompositionMatrix V S hπ_surj hπ_ker r i • ExactK0.of (S i) := by
  classical
  let _ := Fintype.ofFinite G
  let _ : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  have h := (bS.sum_repr (decompositionMapK0 hπ_surj hπ_ker (ExactK0.of (V r)))).symm
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [simpleClassBasis_repr_apply, simpleClassBasis_apply, decompositionMatrix_apply]

end DecompositionMatrix

end ChosenLattice

end DecompositionMap

end TauCeti
