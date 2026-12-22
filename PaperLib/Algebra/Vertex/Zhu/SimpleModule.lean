module

public import PaperLib.Algebra.Vertex.Zhu.Induction
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Simple Quotient of Zhu's Induced Formal Vertex Module

Given a grading-restricted formal vertex algebra `A : FormalVertexAxioms K V` over a
characteristic-zero field `K` and a left `ZhuAlgebra hgr`-module `Z`, constructs the maximal
graded formal vertex submodule `inducedMaxGradedSubmodule hgr Z` of `InducedModule hgr Z` having
trivial intersection with degree `0`, forms the quotient module `simpleInducedModule hgr Z`, and
proves Zhu's correspondence for irreducible `ℕ`-gradable modules (Zhu 1996, §2.2; Dong--Li--Mason
1998, Theorem 6.2):

1. **Maximal graded submodule avoiding degree `0`**: `inducedMaxGradedSubmodule hgr Z` is a graded
   formal vertex submodule of `inducedModule hgr Z` intersecting `inducedModuleGrad hgr Z 0`
   trivially and containing every graded formal vertex submodule with that property.
2. **Simple-quotient module `simpleInducedModule hgr Z`**: The quotient
   `InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z` inherits an `ℕ`-gradable formal vertex
   module structure whose degree-`0` piece is `ZhuAlgebra hgr`-equivariantly isomorphic to `Z` and
   generates the module; when `IsSimpleModule (ZhuAlgebra hgr) Z`, every graded vertex submodule is
   either `⊥` or `⊤`.
3. **Conformal `L(0)`-eigenspaces and full irreducibility**: Whenever `zhuMk hgr ω` acts by a scalar
   `c₀ : K` on `Z`, the conformal operator `L(0) = ω_{(1)}` acts as `c₀ + d` on degree `d`, forcing
   every vertex submodule to be graded and yielding `(simpleInducedModule hgr Z).IsIrreducible`.
4. **Dixmier's lemma and unconditional irreducibility**: Over any uncountable algebraically closed
   field `K` of characteristic zero (in particular `K = ℂ`), grading-restrictedness forces
   `Module.rank K Z ≤ ℵ₀` for every simple `ZhuAlgebra hgr`-module `Z`, so every central element of
   `ZhuAlgebra hgr` acts by a scalar on `Z`. In particular, for any grading-restricted conformal
   vertex algebra over `ℂ` and any simple `ZhuAlgebra hgr`-module `Z`, `simpleInducedModule hgr Z`
   is an irreducible `ℕ`-gradable formal vertex module whose top level realizes `Z`.

## Main declarations

- `TauCeti.FormalVertexAxioms.inducedMaxGradedSubmodule`,
  `isSubmodule_inducedMaxGradedSubmodule`, `isGradedSubmodule_inducedMaxGradedSubmodule`,
  `inducedMaxGradedSubmodule_inf_grad_zero`, `le_inducedMaxGradedSubmodule`
- `TauCeti.FormalVertexAxioms.simpleInducedModule`, `simpleInducedModuleGrad`,
  `simpleInducedModule_isNatGradable`, `simpleInducedTopIncl`, `simpleInducedTopIncl_injective`,
  `range_simpleInducedTopIncl`, `moduleZeroMode_simpleInducedTopIncl`, `simpleInducedTopToSingular`,
  `generatedSubmodule_simpleInducedModuleGrad_zero`,
  `simpleInducedModule_eq_bot_or_eq_top_of_isGradedSubmodule`
- `TauCeti.FormalVertexAxioms.ncoeff_one_conformal_inducedModuleGrad`,
  `ncoeff_one_conformal_simpleInducedModuleGrad`,
  `simpleInducedModule_isIrreducible_of_conformal_scalar`
- `TauCeti.FormalVertexAxioms.exists_central_smul_eq_of_isSimpleModule_of_isAlgClosed`,
  `simpleInducedModule_isIrreducible_of_isAlgClosed`, `simpleInducedModule_isIrreducible_complex`
- `TauCeti.FormalVertexAxioms.simpleInducedModule_zero_derivation_complex_witness`

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.FormalVertexAxioms

open Finset PaperLib.Algebra.Vertex TauCeti VertexAlgebra VertexOperator
open scoped DirectSum VertexOperator

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Maximal Graded Submodule Avoiding Degree `0` -/

private lemma isSubmodule_sSup {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {A' : FormalVertexAxioms R V} [AddCommGroup M] [Module R M] {W : FormalVertexModule A' M}
    {S : Set (Submodule R M)} (hS : ∀ U ∈ S, W.IsSubmodule U) : W.IsSubmodule (sSup S) := by
  rw [FormalVertexModule.isSubmodule_iff]
  intro a x hx n
  rw [sSup_eq_iSup'] at hx ⊢
  exact Submodule.iSup_induction (p := fun U : S ↦ (U : Submodule R M))
    (motive := fun y ↦ ((W.field a)[[n]]) y ∈ ⨆ U : S, (U : Submodule R M)) hx
    (fun U y hy ↦ Submodule.mem_iSup_of_mem U ((hS U.val U.property).ncoeff_mem a hy n))
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)

private lemma isGradedSubmodule_sSup {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {grad : ℕ → Submodule K M} {S : Set (Submodule K M)}
    (hS : ∀ U ∈ S, Submodule.IsGradedSubmodule grad U) :
    Submodule.IsGradedSubmodule grad (sSup S) := by
  rw [Submodule.isGradedSubmodule_def]
  refine sSup_le fun U hU ↦ ?_
  have hUgr : U ≤ ⨆ n : ℕ, U ⊓ grad n := (Submodule.isGradedSubmodule_def grad U) ▸ hS U hU
  exact hUgr.trans (iSup_mono fun n ↦ inf_le_inf_right (grad n) (le_sSup hU))

section MaxGradedSubmodule

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
  (hgr : A.IsGradingRestricted L0 weight) (Z : Type*)
  [AddCommGroup Z] [Module K Z] [Module (VertexAlgebra.ZhuAlgebra hgr) Z]
  [IsScalarTower K (VertexAlgebra.ZhuAlgebra hgr) Z]

/-- The sum of all graded formal vertex submodules of `inducedModule hgr Z` intersecting the
degree-`0` subspace `inducedModuleGrad hgr Z 0` trivially. -/
def inducedMaxGradedSubmodule : Submodule K (InducedModule hgr Z) :=
  sSup { U : Submodule K (InducedModule hgr Z) |
    (inducedModule hgr Z).IsSubmodule U ∧
      Submodule.IsGradedSubmodule (inducedModuleGrad hgr Z) U ∧
      U ⊓ inducedModuleGrad hgr Z 0 = ⊥ }

/-- Definitional formula for `inducedMaxGradedSubmodule hgr Z`. -/
lemma inducedMaxGradedSubmodule_def :
    inducedMaxGradedSubmodule hgr Z =
      sSup { U : Submodule K (InducedModule hgr Z) |
        (inducedModule hgr Z).IsSubmodule U ∧
          Submodule.IsGradedSubmodule (inducedModuleGrad hgr Z) U ∧
          U ⊓ inducedModuleGrad hgr Z 0 = ⊥ } := by rfl

/-- `inducedMaxGradedSubmodule hgr Z` is a formal vertex submodule of `inducedModule hgr Z`. -/
theorem isSubmodule_inducedMaxGradedSubmodule :
    (inducedModule hgr Z).IsSubmodule (inducedMaxGradedSubmodule hgr Z) :=
  isSubmodule_sSup fun _ hU ↦ hU.1

/-- `inducedMaxGradedSubmodule hgr Z` is graded with respect to `inducedModuleGrad hgr Z`. -/
theorem isGradedSubmodule_inducedMaxGradedSubmodule :
    Submodule.IsGradedSubmodule (inducedModuleGrad hgr Z)
      (inducedMaxGradedSubmodule hgr Z) :=
  isGradedSubmodule_sSup fun _ hU ↦ hU.2.1

/-- `inducedMaxGradedSubmodule hgr Z` has trivial intersection with `inducedModuleGrad hgr Z 0`. -/
theorem inducedMaxGradedSubmodule_inf_grad_zero :
    inducedMaxGradedSubmodule hgr Z ⊓ inducedModuleGrad hgr Z 0 = ⊥ := by
  classical
  let _ : DirectSum.Decomposition (inducedModuleGrad hgr Z) :=
    (inducedModule_isNatGradable hgr Z).isInternal.chooseDecomposition
  let proj0 : InducedModule hgr Z →ₗ[K] InducedModule hgr Z :=
    (inducedModuleGrad hgr Z 0).subtype ∘ₗ
      DirectSum.component K ℕ (fun d ↦ inducedModuleGrad hgr Z d) 0 ∘ₗ
      (DirectSum.decomposeLinearEquiv (inducedModuleGrad hgr Z)).toLinearMap
  have hle_ker : inducedMaxGradedSubmodule hgr Z ≤ LinearMap.ker proj0 := by
    refine sSup_le fun U hU x hx ↦ ?_
    rw [LinearMap.mem_ker]
    have hmemU : proj0 x ∈ U :=
      Submodule.isGradedSubmodule_iff_decomposeLinearEquiv.mp hU.2.1 x hx 0
    have hmem0 : proj0 x ∈ inducedModuleGrad hgr Z 0 :=
      (DirectSum.decomposeLinearEquiv (inducedModuleGrad hgr Z) x 0).property
    have hbot : proj0 x ∈ U ⊓ inducedModuleGrad hgr Z 0 := ⟨hmemU, hmem0⟩
    rwa [hU.2.2, Submodule.mem_bot] at hbot
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hproj_eq : proj0 x = x := by
    change ((DirectSum.decomposeLinearEquiv (inducedModuleGrad hgr Z) x 0 :
      inducedModuleGrad hgr Z 0) : InducedModule hgr Z) = x
    rw [DirectSum.decomposeLinearEquiv_apply_coe (inducedModuleGrad hgr Z) 0 ⟨x, hx.2⟩,
      DirectSum.lof_eq_of, DirectSum.of_eq_same]
  have hproj0 : proj0 x = 0 := LinearMap.mem_ker.mp (hle_ker hx.1)
  exact (Submodule.mem_bot K).mpr (hproj_eq.symm.trans hproj0)

/-- Maximality of `inducedMaxGradedSubmodule hgr Z` among graded formal vertex submodules avoiding
degree `0`. -/
theorem le_inducedMaxGradedSubmodule {U : Submodule K (InducedModule hgr Z)}
    (hUsub : (inducedModule hgr Z).IsSubmodule U)
    (hUgr : Submodule.IsGradedSubmodule (inducedModuleGrad hgr Z) U)
    (hU0 : U ⊓ inducedModuleGrad hgr Z 0 = ⊥) : U ≤ inducedMaxGradedSubmodule hgr Z :=
  le_sSup ⟨hUsub, hUgr, hU0⟩

end MaxGradedSubmodule

/-! ### 2. Simple-Quotient Module `simpleInducedModule` and Graded Irreducibility -/

section SimpleQuotient

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
  (hgr : A.IsGradingRestricted L0 weight) (Z : Type*)
  [AddCommGroup Z] [Module K Z] [Module (VertexAlgebra.ZhuAlgebra hgr) Z]
  [IsScalarTower K (VertexAlgebra.ZhuAlgebra hgr) Z]

/-- Zhu's simple-quotient formal vertex module $L(Z) = M(Z) / J(Z)$ obtained by quotienting
`inducedModule hgr Z` by `inducedMaxGradedSubmodule hgr Z`. -/
def simpleInducedModule :
    FormalVertexModule A (InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z) :=
  (isSubmodule_inducedMaxGradedSubmodule hgr Z).quotient

/-- Definitional formula for `simpleInducedModule hgr Z`. -/
lemma simpleInducedModule_def :
    simpleInducedModule hgr Z = (isSubmodule_inducedMaxGradedSubmodule hgr Z).quotient := by rfl

/-- The canonical `ℕ`-grading on `simpleInducedModule hgr Z` descended from
`inducedModuleGrad hgr Z`. -/
def simpleInducedModuleGrad (d : ℕ) :
    Submodule K (InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z) :=
  (inducedModuleGrad hgr Z d).map (inducedMaxGradedSubmodule hgr Z).mkQ

/-- Definitional formula for `simpleInducedModuleGrad hgr Z`. -/
lemma simpleInducedModuleGrad_def (d : ℕ) :
    simpleInducedModuleGrad hgr Z d =
      (inducedModuleGrad hgr Z d).map (inducedMaxGradedSubmodule hgr Z).mkQ := by rfl

/-- `simpleInducedModule hgr Z` is `ℕ`-gradable with respect to `weight` and
`simpleInducedModuleGrad hgr Z`. -/
theorem simpleInducedModule_isNatGradable :
    VertexAlgebra.IsNatGradable (simpleInducedModule hgr Z) weight
      (simpleInducedModuleGrad hgr Z) :=
  (inducedModule_isNatGradable hgr Z).quotient
    (isSubmodule_inducedMaxGradedSubmodule hgr Z)
    (isGradedSubmodule_inducedMaxGradedSubmodule hgr Z)

/-- Canonical `K`-linear top-level inclusion of `Z` into `simpleInducedModule hgr Z`. -/
def simpleInducedTopIncl :
    Z →ₗ[K] (InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z) :=
  (inducedMaxGradedSubmodule hgr Z).mkQ.comp (inducedModuleTopIncl hgr Z)

/-- Definitional formula for `simpleInducedTopIncl hgr Z`. -/
lemma simpleInducedTopIncl_def (z : Z) :
    simpleInducedTopIncl hgr Z z =
      Submodule.Quotient.mk (inducedModuleTopIncl hgr Z z) := by rfl

/-- `simpleInducedTopIncl hgr Z` is injective. -/
theorem simpleInducedTopIncl_injective : Function.Injective (simpleInducedTopIncl hgr Z) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker, simpleInducedTopIncl_def, Submodule.Quotient.mk_eq_zero] at hz
  have hmem : inducedModuleTopIncl hgr Z z ∈
      inducedMaxGradedSubmodule hgr Z ⊓ inducedModuleGrad hgr Z 0 :=
    ⟨hz, inducedModuleTopIncl_mem_grad_zero hgr Z z⟩
  rw [inducedMaxGradedSubmodule_inf_grad_zero, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot K).mpr
    (inducedModuleTopIncl_injective hgr Z (hmem.trans (map_zero _).symm))

/-- The range of `simpleInducedTopIncl hgr Z` equals `simpleInducedModuleGrad hgr Z 0`. -/
theorem range_simpleInducedTopIncl :
    LinearMap.range (simpleInducedTopIncl hgr Z) = simpleInducedModuleGrad hgr Z 0 := by
  rw [simpleInducedTopIncl, LinearMap.range_comp, range_inducedModuleTopIncl,
    simpleInducedModuleGrad]

/-- Every vector `simpleInducedTopIncl hgr Z z` lies in `simpleInducedModuleGrad hgr Z 0`. -/
theorem simpleInducedTopIncl_mem_grad_zero (z : Z) :
    simpleInducedTopIncl hgr Z z ∈ simpleInducedModuleGrad hgr Z 0 := by
  rw [← range_simpleInducedTopIncl]; exact LinearMap.mem_range_self _ z

/-- The degree-`0` subspace `simpleInducedModuleGrad hgr Z 0` lies inside the singular subspace of
`simpleInducedModule hgr Z`. -/
theorem simpleInducedModuleGrad_zero_le_singularSubmodule :
    simpleInducedModuleGrad hgr Z 0 ≤
      VertexAlgebra.singularSubmodule (simpleInducedModule hgr Z) weight := by
  intro q hq
  rw [VertexAlgebra.mem_singularSubmodule_iff]
  intro k v hv m hm
  exact ((simpleInducedModule_isNatGradable hgr Z).ncoeff_mem hv hq m).1 (by omega)

/-- Every top-level vector `simpleInducedTopIncl hgr Z z` is singular in
`simpleInducedModule hgr Z`. -/
theorem simpleInducedTopIncl_mem_singularSubmodule (z : Z) :
    simpleInducedTopIncl hgr Z z ∈
      VertexAlgebra.singularSubmodule (simpleInducedModule hgr Z) weight :=
  simpleInducedModuleGrad_zero_le_singularSubmodule hgr Z
    (simpleInducedTopIncl_mem_grad_zero hgr Z z)

/-- Zero modes on `simpleInducedModule hgr Z` restrict on `simpleInducedTopIncl hgr Z` to the
`ZhuAlgebra hgr`-module action on `Z`. -/
theorem moduleZeroMode_simpleInducedTopIncl (a : V) (z : Z) :
    VertexAlgebra.moduleZeroMode (simpleInducedModule hgr Z) hgr a
        (simpleInducedTopIncl hgr Z z) =
      simpleInducedTopIncl hgr Z (VertexAlgebra.zhuMk hgr a • z) := by
  have hmkQ : ∀ (v : V) (u : InducedModule hgr Z),
      VertexAlgebra.moduleZeroMode (simpleInducedModule hgr Z) hgr v
          ((inducedMaxGradedSubmodule hgr Z).mkQ u) =
        (inducedMaxGradedSubmodule hgr Z).mkQ
          (VertexAlgebra.moduleZeroMode (inducedModule hgr Z) hgr v u) := by
    intro v u
    have hvtop : v ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
    refine Submodule.iSup_induction (p := weight)
      (motive := fun x ↦ VertexAlgebra.moduleZeroMode (simpleInducedModule hgr Z) hgr x
          ((inducedMaxGradedSubmodule hgr Z).mkQ u) =
        (inducedMaxGradedSubmodule hgr Z).mkQ
          (VertexAlgebra.moduleZeroMode (inducedModule hgr Z) hgr x u))
      hvtop (fun k x hx ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add,
        h₁, h₂])
    rw [VertexAlgebra.moduleZeroMode_of_mem_weight (simpleInducedModule hgr Z) hgr hx,
      VertexAlgebra.moduleZeroMode_of_mem_weight (inducedModule hgr Z) hgr hx]
    exact (isSubmodule_inducedMaxGradedSubmodule hgr Z).ncoeff_quotient_field_mk x (k - 1) u
  rw [simpleInducedTopIncl_def]
  change VertexAlgebra.moduleZeroMode (simpleInducedModule hgr Z) hgr a
      ((inducedMaxGradedSubmodule hgr Z).mkQ (inducedModuleTopIncl hgr Z z)) =
    (inducedMaxGradedSubmodule hgr Z).mkQ
      (inducedModuleTopIncl hgr Z (VertexAlgebra.zhuMk hgr a • z))
  rw [hmkQ, moduleZeroMode_inducedModuleTopIncl]

/-- Intertwining of `VertexAlgebra.zhuActionHom (simpleInducedModule hgr Z) hgr` with the
`ZhuAlgebra hgr`-action on `Z` along `simpleInducedTopIncl hgr Z`. -/
theorem zhuActionHom_simpleInducedTopIncl (x : VertexAlgebra.ZhuAlgebra hgr) (z : Z) :
    ((VertexAlgebra.zhuActionHom (simpleInducedModule hgr Z) hgr x
        ⟨simpleInducedTopIncl hgr Z z,
          simpleInducedTopIncl_mem_singularSubmodule hgr Z z⟩ :
        VertexAlgebra.singularSubmodule (simpleInducedModule hgr Z) weight) :
        InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z) =
      simpleInducedTopIncl hgr Z (x • z) := by
  obtain ⟨a, rfl⟩ := VertexAlgebra.zhuMk_surjective hgr x
  rw [VertexAlgebra.zhuActionHom_zhuMk_apply (simpleInducedModule hgr Z)]
  exact moduleZeroMode_simpleInducedTopIncl hgr Z a z

/-- Canonical injective `ZhuAlgebra hgr`-linear embedding of `Z` into the singular subspace of
`simpleInducedModule hgr Z`. -/
def simpleInducedTopToSingular :
    Z →ₗ[VertexAlgebra.ZhuAlgebra hgr]
      VertexAlgebra.singularSubmodule (simpleInducedModule hgr Z) weight where
  toFun z := ⟨simpleInducedTopIncl hgr Z z, simpleInducedTopIncl_mem_singularSubmodule hgr Z z⟩
  map_add' z₁ z₂ := Subtype.ext (map_add (simpleInducedTopIncl hgr Z) z₁ z₂)
  map_smul' x z := Subtype.ext <| by
    change simpleInducedTopIncl hgr Z (x • z) =
      ((VertexAlgebra.zhuActionHom (simpleInducedModule hgr Z) hgr x
        ⟨simpleInducedTopIncl hgr Z z,
          simpleInducedTopIncl_mem_singularSubmodule hgr Z z⟩ :
        VertexAlgebra.singularSubmodule (simpleInducedModule hgr Z) weight) :
        InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z)
    exact (zhuActionHom_simpleInducedTopIncl hgr Z x z).symm

/-- Coercion of `simpleInducedTopToSingular hgr Z z` equals `simpleInducedTopIncl hgr Z z`. -/
@[simp, grind =]
theorem coe_simpleInducedTopToSingular (z : Z) :
    (simpleInducedTopToSingular hgr Z z :
      InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z) =
      simpleInducedTopIncl hgr Z z := by rfl

/-- `simpleInducedTopToSingular hgr Z` is injective. -/
theorem simpleInducedTopToSingular_injective :
    Function.Injective (simpleInducedTopToSingular hgr Z) := fun _ _ h ↦
  simpleInducedTopIncl_injective hgr Z (congrArg Subtype.val h)

/-- `simpleInducedModule hgr Z` is generated by its degree-`0` subspace
`simpleInducedModuleGrad hgr Z 0`. -/
theorem generatedSubmodule_simpleInducedModuleGrad_zero :
    VertexAlgebra.generatedSubmodule (simpleInducedModule hgr Z)
      (simpleInducedModuleGrad hgr Z 0 :
        Set (InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z)) = ⊤ := by
  let q := (isSubmodule_inducedMaxGradedSubmodule hgr Z).mkHom
  have hmap := VertexAlgebra.map_generatedSubmodule q
    (inducedModuleGrad hgr Z 0 : Set (InducedModule hgr Z))
  have himg : q '' (inducedModuleGrad hgr Z 0 : Set (InducedModule hgr Z)) =
      (simpleInducedModuleGrad hgr Z 0 : Set _) := by
    ext y; simp [simpleInducedModuleGrad, q]
  rw [simpleInducedModule_def, ← himg, ← hmap, generatedSubmodule_inducedModuleGrad_zero,
    Submodule.map_top, LinearMap.range_eq_top]
  exact (isSubmodule_inducedMaxGradedSubmodule hgr Z).mkHom_surjective

/-- **Graded irreducibility of `simpleInducedModule hgr Z`**: when `Z` is a simple
`ZhuAlgebra hgr`-module, every graded formal vertex submodule of `simpleInducedModule hgr Z` is
either `⊥` or `⊤`. -/
theorem simpleInducedModule_eq_bot_or_eq_top_of_isGradedSubmodule
    [IsSimpleModule (VertexAlgebra.ZhuAlgebra hgr) Z]
    {U : Submodule K (InducedModule hgr Z ⧸ inducedMaxGradedSubmodule hgr Z)}
    (hUsub : (simpleInducedModule hgr Z).IsSubmodule U)
    (hUgr : Submodule.IsGradedSubmodule (simpleInducedModuleGrad hgr Z) U) :
    U = ⊥ ∨ U = ⊤ := by
  let J := inducedMaxGradedSubmodule hgr Z
  let q := (isSubmodule_inducedMaxGradedSubmodule hgr Z).mkHom
  let U' : Submodule K (InducedModule hgr Z) := U.comap J.mkQ
  have hJ_le : J ≤ U' := fun x hx ↦ by
    change J.mkQ x ∈ U
    change Submodule.Quotient.mk x ∈ U
    rw [(Submodule.Quotient.mk_eq_zero J).mpr hx]; exact U.zero_mem
  have hU'sub : (inducedModule hgr Z).IsSubmodule U' := by
    rw [simpleInducedModule_def] at hUsub
    change (inducedModule hgr Z).IsSubmodule (U.comap J.mkQ)
    rw [← (isSubmodule_inducedMaxGradedSubmodule hgr Z).mkHom_def]
    exact q.isSubmodule_comap hUsub
  have hU'gr : Submodule.IsGradedSubmodule (inducedModuleGrad hgr Z) U' := by
    rw [Submodule.isGradedSubmodule_def] at hUgr ⊢
    intro x hx
    have hqx : J.mkQ x ∈ ⨆ d : ℕ, U ⊓ simpleInducedModuleGrad hgr Z d := hUgr hx
    have hlift : ∃ y ∈ ⨆ d : ℕ, U' ⊓ inducedModuleGrad hgr Z d, J.mkQ y = J.mkQ x := by
      refine Submodule.iSup_induction
        (p := fun d ↦ U ⊓ simpleInducedModuleGrad hgr Z d)
        (motive := fun w ↦ ∃ y ∈ ⨆ d : ℕ, U' ⊓ inducedModuleGrad hgr Z d, J.mkQ y = w)
        hqx ?_ ⟨0, Submodule.zero_mem _, map_zero _⟩
        (fun _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦
          ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, h₁, h₂]⟩)
      intro d w hw
      obtain ⟨y, hy_grad, hy_eq⟩ := Submodule.mem_map.mp hw.2
      refine ⟨y, Submodule.mem_iSup_of_mem d ⟨?_, hy_grad⟩, hy_eq⟩
      change J.mkQ y ∈ U; rw [hy_eq]; exact hw.1
    obtain ⟨y, hy, hyx⟩ := hlift
    have hxyJ : x - y ∈ J :=
      (Submodule.Quotient.mk_eq_zero J).mp (by
        change J.mkQ (x - y) = 0; rw [map_sub, hyx, sub_self])
    have hJ_gr : J ≤ ⨆ d : ℕ, U' ⊓ inducedModuleGrad hgr Z d :=
      ((Submodule.isGradedSubmodule_def _ J) ▸
        isGradedSubmodule_inducedMaxGradedSubmodule hgr Z).trans
          (iSup_mono fun d ↦ inf_le_inf_right _ hJ_le)
    rw [show x = (x - y) + y by abel]
    exact Submodule.add_mem _ (hJ_gr hxyJ) hy
  let S : Submodule (VertexAlgebra.ZhuAlgebra hgr) Z :=
    { carrier := { z : Z | inducedModuleTopIncl hgr Z z ∈ U' }
      zero_mem' := by simp [U'.zero_mem]
      add_mem' := fun {z₁ z₂} h₁ h₂ ↦ by
        change inducedModuleTopIncl hgr Z (z₁ + z₂) ∈ U'
        rw [map_add]; exact U'.add_mem h₁ h₂
      smul_mem' := fun r {z} hz ↦ by
        obtain ⟨a, rfl⟩ := VertexAlgebra.zhuMk_surjective hgr r
        change inducedModuleTopIncl hgr Z (VertexAlgebra.zhuMk hgr a • z) ∈ U'
        rw [← moduleZeroMode_inducedModuleTopIncl hgr Z a z]
        have hatop : a ∈ ⨆ k : ℤ, weight k := by rw [hgr.isInternal.submodule_iSup_eq_top]; trivial
        exact Submodule.iSup_induction (p := weight)
          (motive := fun v ↦ VertexAlgebra.moduleZeroMode (inducedModule hgr Z) hgr v
            (inducedModuleTopIncl hgr Z z) ∈ U') hatop
          (fun k v hv ↦ by
            rw [VertexAlgebra.moduleZeroMode_of_mem_weight (inducedModule hgr Z) hgr hv]
            exact hU'sub.ncoeff_mem v hz (k - 1))
          (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact U'.add_mem h₁ h₂) }
  rcases eq_bot_or_eq_top S with hS | hS
  · left
    have hU'0 : U' ⊓ inducedModuleGrad hgr Z 0 = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
      have hy0 := hy.2
      rw [← range_inducedModuleTopIncl] at hy0
      obtain ⟨z, rfl⟩ := hy0
      have hz0 : z = 0 := (Submodule.mem_bot (VertexAlgebra.ZhuAlgebra hgr)).mp (hS ▸ hy.1)
      rw [hz0, map_zero]; exact Submodule.zero_mem _
    have hU'le : U' ≤ J := le_inducedMaxGradedSubmodule hgr Z hU'sub hU'gr hU'0
    refine eq_bot_iff.mpr fun w hw ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J w
    exact (Submodule.mem_bot K).mpr ((Submodule.Quotient.mk_eq_zero J).mpr (hU'le hw))
  · right
    have hgrad0 : (inducedModuleGrad hgr Z 0 : Set (InducedModule hgr Z)) ⊆ (U' : Set _) := by
      intro y hy
      rw [SetLike.mem_coe, ← range_inducedModuleTopIncl] at hy
      obtain ⟨z, rfl⟩ := hy
      exact (SetLike.ext_iff.mp hS z).mpr trivial
    have hU'top : U' = ⊤ := eq_top_iff.mpr <| by
      rw [← generatedSubmodule_inducedModuleGrad_zero hgr Z]
      exact (VertexAlgebra.generatedSubmodule_le_iff hU'sub).mpr hgrad0
    refine eq_top_iff.mpr fun w _ ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J w
    exact (SetLike.ext_iff.mp hU'top x).mpr trivial

end SimpleQuotient

/-! ### 3. Conformal `L(0)`-Eigenspace Action and Irreducibility -/

private lemma commutator_L0_ncoeff_vertexModule {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    {M : Type*} [AddCommGroup M] [Module K M] (W : FormalVertexModule A M)
    {k : ℤ} {v : V} (hv : v ∈ weight k) (r : ℤ) (x : M) :
    ((W.field ω)[[1]]) (((W.field v)[[r]]) x) - ((W.field v)[[r]]) (((W.field ω)[[1]]) x) =
      ((k - r - 1 : ℤ) : K) • ((W.field v)[[r]]) x := by
  have hcomm := LinearMap.congr_fun (W.lie_ncoeff_natCast ω v 1 r) x
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, Nat.cast_one,
    LinearMap.sum_apply, sum_range_succ, sum_range_one] at hcomm
  simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, one_smul,
    sub_zero, add_sub_cancel_left, hω.ncoeff_zero_eq_translation, W.ncoeff_field_translation,
    LinearMap.smul_apply] at hcomm
  have hv1 : ((A.field ω)[[1]]) v = (k : K) • v := by
    simpa [FormalVertexAxioms.virasoroMode_apply] using hgr.eigenspace k hv
  rw [hv1, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul K, ← add_smul] at hcomm
  rw [hcomm]; congr 1; push_cast; ring

section ConformalIrreducibility

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {ω : V} {c : K} {weight : ℤ → Submodule K V}
  (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
  (Z : Type*) [AddCommGroup Z] [Module K Z] [Module (VertexAlgebra.ZhuAlgebra hgr) Z]
  [IsScalarTower K (VertexAlgebra.ZhuAlgebra hgr) Z]

include hω

/-- If `zhuMk hgr ω` acts as the scalar `c₀ : K` on `Z`, then `L(0) = ω_{(1)}` acts as `c₀ + d` on
`inducedModuleGrad hgr Z d` for every `d : ℕ`. -/
theorem ncoeff_one_conformal_inducedModuleGrad {c₀ : K}
    (hc₀ : ∀ z : Z, VertexAlgebra.zhuMk hgr ω • z = c₀ • z) (d : ℕ) :
    ∀ {u : InducedModule hgr Z}, u ∈ inducedModuleGrad hgr Z d →
      (((inducedModule hgr Z).field ω)[[1]]) u = (c₀ + (d : K)) • u := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u hu
    cases d with
    | zero =>
      rw [← range_inducedModuleTopIncl] at hu
      obtain ⟨z, rfl⟩ := hu
      rw [← VertexAlgebra.moduleZeroMode_conformal (inducedModule hgr Z) hω hgr,
        moduleZeroMode_inducedModuleTopIncl, hc₀ z, map_smul, Nat.cast_zero, add_zero]
    | succ d₀ =>
      let E : Submodule K (InducedModule hgr Z) :=
        Module.End.eigenspace (((inducedModule hgr Z).field ω)[[1]]) (c₀ + ((d₀ + 1 : ℕ) : K))
      have hle : inducedModuleGrad hgr Z (d₀ + 1) ≤ E := by
        rw [inducedModuleGrad_def, Submodule.map_le_iff_le_comap]
        refine (VertexAlgebra.vermaGrad_succ_le_span hgr Z (Nat.succ_pos d₀)).trans
          (Submodule.span_le.mpr ?_)
        rintro _ ⟨q, a, r, d', v', ha, hd', hdeg, hv', rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, Module.End.mem_eigenspace_iff,
          ← VertexAlgebra.ncoeff_vermaField, ← ncoeff_inducedModuleField_mk, ← inducedModule_field]
        have hcomm := commutator_L0_ncoeff_vertexModule hω hgr (inducedModule hgr Z) ha r
          (inducedModuleMk hgr Z v')
        have hv'_ind : inducedModuleMk hgr Z v' ∈ inducedModuleGrad hgr Z d' := by
          rw [inducedModuleGrad_def]; exact Submodule.mem_map_of_mem hv'
        have hih := ih d' hd' hv'_ind
        rw [hih, map_smul] at hcomm
        have heq := eq_add_of_sub_eq hcomm
        rw [heq, ← add_smul]
        congr 1
        have hcast : ((q - r - 1 : ℤ) : K) + (c₀ + (d' : K)) = c₀ + ((d₀ + 1 : ℕ) : K) := by
          have hz : (q - r - 1 : ℤ) + (d' : ℤ) = ((d₀ + 1 : ℕ) : ℤ) := by omega
          have hK : ((q - r - 1 : ℤ) : K) + (d' : K) = ((d₀ + 1 : ℕ) : K) := by
            exact_mod_cast hz
          linear_combination hK
        exact hcast
      exact Module.End.mem_eigenspace_iff.mp (hle hu)

/-- If `zhuMk hgr ω` acts as the scalar `c₀ : K` on `Z`, then `L(0) = ω_{(1)}` acts as `c₀ + d` on
`simpleInducedModuleGrad hgr Z d` for every `d : ℕ`. -/
theorem ncoeff_one_conformal_simpleInducedModuleGrad {c₀ : K}
    (hc₀ : ∀ z : Z, VertexAlgebra.zhuMk hgr ω • z = c₀ • z) (d : ℕ) {w : InducedModule hgr Z ⧸
      inducedMaxGradedSubmodule hgr Z} (hw : w ∈ simpleInducedModuleGrad hgr Z d) :
    (((simpleInducedModule hgr Z).field ω)[[1]]) w = (c₀ + (d : K)) • w := by
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
  change (((isSubmodule_inducedMaxGradedSubmodule hgr Z).quotient.field ω)[[1]])
      (Submodule.Quotient.mk u) = _
  rw [(isSubmodule_inducedMaxGradedSubmodule hgr Z).ncoeff_quotient_field_mk,
    ncoeff_one_conformal_inducedModuleGrad hω hgr Z hc₀ d hu]
  exact Submodule.Quotient.mk_smul (inducedMaxGradedSubmodule hgr Z) _ u

/-- **Full irreducibility of `simpleInducedModule hgr Z` under scalar `L(0)` action**: if `Z` is a
simple `ZhuAlgebra hgr`-module on which `zhuMk hgr ω` acts by a scalar `c₀ : K`, then
`simpleInducedModule hgr Z` is irreducible as a formal vertex module. -/
theorem simpleInducedModule_isIrreducible_of_conformal_scalar
    [IsSimpleModule (VertexAlgebra.ZhuAlgebra hgr) Z] {c₀ : K}
    (hc₀ : ∀ z : Z, VertexAlgebra.zhuMk hgr ω • z = c₀ • z) :
    (simpleInducedModule hgr Z).IsIrreducible := by
  have : Nontrivial Z := IsSimpleModule.nontrivial (VertexAlgebra.ZhuAlgebra hgr) Z
  rw [FormalVertexModule.isIrreducible_iff]
  refine ⟨?_, fun U hU ↦ ?_⟩
  · obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne Z
    exact ⟨⟨simpleInducedTopIncl hgr Z z₁, simpleInducedTopIncl hgr Z z₂,
      fun h ↦ hne (simpleInducedTopIncl_injective hgr Z h)⟩⟩
  · have hUgr : Submodule.IsGradedSubmodule (simpleInducedModuleGrad hgr Z) U :=
      (simpleInducedModule_isNatGradable hgr Z).isGradedSubmodule_of_eigenspace
        (((simpleInducedModule hgr Z).field ω)[[1]]) c₀
        (fun d _ hu ↦ ncoeff_one_conformal_simpleInducedModuleGrad hω hgr Z hc₀ d hu)
        (fun _ hu ↦ hU.ncoeff_mem ω hu 1)
    exact simpleInducedModule_eq_bot_or_eq_top_of_isGradedSubmodule hgr Z hU hUgr

end ConformalIrreducibility

/-! ### 4. Dixmier's Lemma and Unconditional Zhu Simple-Module Theorem -/

section DixmierAndComplex

private lemma rank_le_aleph0_of_isSimpleModule_zhuAlgebra
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
    (hgr : A.IsGradingRestricted L0 weight) (Z : Type*) [AddCommGroup Z] [Module K Z]
    [Module (VertexAlgebra.ZhuAlgebra hgr) Z] [IsScalarTower K (VertexAlgebra.ZhuAlgebra hgr) Z]
    [IsSimpleModule (VertexAlgebra.ZhuAlgebra hgr) Z] :
    Module.rank K Z ≤ Cardinal.aleph0 := by
  classical
  have : Nontrivial Z := IsSimpleModule.nontrivial (VertexAlgebra.ZhuAlgebra hgr) Z
  have hfg : ∀ k : ℤ, ∃ F : Finset V, weight k ≤ Submodule.span K (F : Set V) := fun k ↦ by
    have _ : Module.Finite K (weight k) := hgr.finiteDim k
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := weight k)
    refine ⟨s.image Subtype.val, fun x hx ↦ ?_⟩
    have hx' : (⟨x, hx⟩ : weight k) ∈ Submodule.span K (s : Set (weight k)) := by
      rw [hs]; trivial
    have hmap := Submodule.mem_map_of_mem (f := (weight k).subtype) hx'
    rwa [Submodule.map_span, ← Finset.coe_image] at hmap
  choose F hF using hfg
  let S : Set V := ⋃ k : ℤ, (F k : Set V)
  have hS_cnt : S.Countable := Set.countable_iUnion fun k ↦ (F k).countable_toSet
  have hS_span : Submodule.span K S = ⊤ := eq_top_iff.mpr <| by
    rw [← hgr.isInternal.submodule_iSup_eq_top]
    exact iSup_le fun k ↦ (hF k).trans (Submodule.span_mono (Set.subset_iUnion (fun k ↦
      (F k : Set V)) k))
  obtain ⟨z₁, hz₁⟩ := exists_ne (0 : Z)
  have hsurj_zhu :
      Function.Surjective (LinearMap.toSpanSingleton (VertexAlgebra.ZhuAlgebra hgr) Z z₁) :=
    (isSimpleModule_iff_toSpanSingleton_surjective.mp inferInstance).2 z₁ hz₁
  let f : V →ₗ[K] Z :=
    ((LinearMap.toSpanSingleton (VertexAlgebra.ZhuAlgebra hgr) Z z₁).restrictScalars K).comp
      (VertexAlgebra.zhuMk hgr)
  have hf_surj : Function.Surjective f := hsurj_zhu.comp (VertexAlgebra.zhuMk_surjective hgr)
  have hfS_span : Submodule.span K (f '' S) = ⊤ := by
    rw [← Submodule.map_span, hS_span, Submodule.map_top, LinearMap.range_eq_top.mpr hf_surj]
  have hrk_top : Module.rank K Z = Module.rank K (⊤ : Submodule K Z) :=
    (LinearEquiv.rank_eq (Submodule.topEquiv (R := K) (M := Z))).symm
  rw [hrk_top, ← hfS_span]
  exact (rank_span_le (f '' S)).trans (Cardinal.mk_le_aleph0_iff.mpr (hS_cnt.image f).to_subtype)

private lemma aeval_bijective_of_sub_smul_bijective {K Z : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup Z] [Module K Z] {T : Module.End K Z}
    (hbij : ∀ μ : K, Function.Bijective (T - μ • (1 : Module.End K Z))) :
    ∀ P : Polynomial K, P ≠ 0 → Function.Bijective (Polynomial.aeval T P) := by
  intro P
  induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    intro hP0
    cases d with
    | zero =>
      have hPC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
      have ha0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP0 (by rw [hPC, h0, map_zero])
      rw [hPC, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(P.coeff 0)⁻¹ • y, ?_⟩⟩
      · simp only [LinearMap.smul_apply, one_apply_eq_self] at h
        exact smul_right_injective Z ha0 h
      · simp only [LinearMap.smul_apply, one_apply_eq_self, smul_inv_smul₀ ha0]
    | succ d' =>
      have hdeg_ne : P.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hP0, hdeg]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d')
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root P hdeg_ne
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
      have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hPQ, h0, mul_zero])
      have hQdeg : Q.natDegree = d' := by
        have hlin : (Polynomial.X - Polynomial.C μ).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C μ
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hQ0
        rw [← hPQ, hdeg, hlin] at hmul; omega
      have hlin_eq : Polynomial.aeval T (Polynomial.X - Polynomial.C μ) =
          T - μ • (1 : Module.End K Z) := by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [hPQ, map_mul, hlin_eq]
      exact (hbij μ).comp (ih d' (Nat.lt_succ_self d') Q hQdeg hQ0)

/-- **Dixmier's lemma for grading-restricted Zhu algebras**: over any uncountable algebraically
closed field `K` of characteristic zero, every central element `z₀` of `ZhuAlgebra hgr` acts by a
scalar `c₀ : K` on every simple `ZhuAlgebra hgr`-module `Z`. -/
theorem exists_central_smul_eq_of_isSimpleModule_of_isAlgClosed.{uK, uV, uZ}
    {K : Type uK} [Field K] [CharZero K] [IsAlgClosed K]
    (hK_unc : Cardinal.aleph0 < Cardinal.mk K)
    {V : Type uV} [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V}
    {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted L0 weight)
    (Z : Type uZ) [AddCommGroup Z] [Module K Z] [Module (VertexAlgebra.ZhuAlgebra hgr) Z]
    [IsScalarTower K (VertexAlgebra.ZhuAlgebra hgr) Z]
      [IsSimpleModule (VertexAlgebra.ZhuAlgebra hgr) Z]
    {z₀ : VertexAlgebra.ZhuAlgebra hgr} (hz₀ : ∀ x : VertexAlgebra.ZhuAlgebra hgr, z₀ * x =
      x * z₀) :
    ∃ c₀ : K, ∀ z : Z, z₀ • z = c₀ • z := by
  classical
  have : Nontrivial Z := IsSimpleModule.nontrivial (VertexAlgebra.ZhuAlgebra hgr) Z
  let T : Z →ₗ[VertexAlgebra.ZhuAlgebra hgr] Z :=
    { toFun := fun z ↦ z₀ • z
      map_add' := fun x y ↦ smul_add z₀ x y
      map_smul' := fun x z ↦ by
        simp only [RingHom.id_apply, ← mul_smul, hz₀ x] }
  let TK : Module.End K Z := T.restrictScalars K
  by_contra hno
  push Not at hno
  have hbij : ∀ μ : K, Function.Bijective (TK - μ • (1 : Module.End K Z)) := by
    intro μ
    let fμ : Z →ₗ[VertexAlgebra.ZhuAlgebra hgr] Z :=
      { toFun := fun z ↦ z₀ • z - μ • z
        map_add' := fun x y ↦ by simp only [smul_add]; abel
        map_smul' := fun r z ↦ by
          simp only [RingHom.id_apply, smul_sub]
          have h1 : z₀ • r • z = r • z₀ • z := by rw [← mul_smul, hz₀ r, mul_smul]
          have h2 : μ • r • z = r • μ • z := by
            rw [← algebraMap_smul (VertexAlgebra.ZhuAlgebra hgr) μ (r • z),
              ← algebraMap_smul (VertexAlgebra.ZhuAlgebra hgr) μ z, ← mul_smul, ← mul_smul,
                Algebra.commutes]
          rw [h1, h2] }
    have hfμ_ne : fμ ≠ 0 := fun h0 ↦ by
      obtain ⟨z, hz⟩ := hno μ
      have hfz := LinearMap.congr_fun h0 z
      simp only [fμ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, sub_eq_zero] at hfz
      exact hz hfz
    have hker : LinearMap.ker fμ = ⊥ :=
      (eq_bot_or_eq_top (LinearMap.ker fμ)).resolve_right fun htop ↦
        hfμ_ne (LinearMap.ext fun z ↦ LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top))
    have hrange : LinearMap.range fμ = ⊤ :=
      (eq_bot_or_eq_top (LinearMap.range fμ)).resolve_left fun hbot ↦
        hfμ_ne (LinearMap.ext fun z ↦ (Submodule.mem_bot (VertexAlgebra.ZhuAlgebra hgr)).mp
          (hbot ▸ LinearMap.mem_range_self fμ z))
    have hEq : (TK - μ • (1 : Module.End K Z) : Module.End K Z) =
        fμ.restrictScalars K := LinearMap.ext fun z ↦ rfl
    rw [hEq]
    change Function.Bijective fμ
    exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩
  obtain ⟨z₁, hz₁⟩ := exists_ne (0 : Z)
  let w : K → Z := fun μ ↦
    (LinearEquiv.ofBijective (TK - μ • (1 : Module.End K Z)) (hbij μ)).symm z₁
  have hw_eq : ∀ μ : K, (TK - μ • (1 : Module.End K Z)) (w μ) = z₁ := fun μ ↦
    (LinearEquiv.ofBijective (TK - μ • (1 : Module.End K Z)) (hbij μ)).apply_symm_apply z₁
  have hw_ind : LinearIndependent K w := by
    rw [linearIndependent_iff']
    intro s g hsum μ hμ
    let Q : Polynomial K := ∏ ν ∈ s, (Polynomial.X - Polynomial.C ν)
    let Q_of (ν : K) : Polynomial K := ∏ η ∈ s.erase ν, (Polynomial.X - Polynomial.C η)
    let P : Polynomial K := ∑ ν ∈ s, Polynomial.C (g ν) * Q_of ν
    have hQ_fac : ∀ ν ∈ s, Q = Q_of ν * (Polynomial.X - Polynomial.C ν) := fun ν hν ↦ by
      rw [mul_comm]; exact (Finset.mul_prod_erase s _ hν).symm
    have hPz₁ : Polynomial.aeval TK P z₁ = 0 := by
      have h0 : Polynomial.aeval TK Q (∑ ν ∈ s, g ν • w ν) = 0 := by rw [hsum, map_zero]
      rw [map_sum] at h0
      have hterm : ∀ ν ∈ s, Polynomial.aeval TK Q (g ν • w ν) =
          Polynomial.aeval TK (Polynomial.C (g ν) * Q_of ν) z₁ :=
        fun ν hν ↦ by
          rw [map_smul, hQ_fac ν hν, map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, hw_eq ν, map_mul,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
            LinearMap.smul_apply, one_apply_eq_self]
      rw [Finset.sum_congr rfl hterm] at h0
      simpa only [P, map_sum, LinearMap.sum_apply] using h0
    have hP0 : P = 0 := by
      by_contra hPne
      exact hz₁ ((aeval_bijective_of_sub_smul_bijective hbij P hPne).1 (by rw [hPz₁, map_zero]))
    have heval : Polynomial.eval μ P = 0 := by rw [hP0, Polynomial.eval_zero]
    have heval_eq : Polynomial.eval μ P = ∑ ν ∈ s, g ν * ∏ η ∈ s.erase ν, (μ - η) := by
      change Polynomial.evalRingHom μ P = _
      simp only [P, Q_of, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [heval_eq] at heval
    have hsingle : (∑ ν ∈ s, g ν * ∏ η ∈ s.erase ν, (μ - η)) =
        g μ * ∏ η ∈ s.erase μ, (μ - η) := by
      rw [← Finset.add_sum_erase _ _ hμ]
      have hrest : ∑ ν ∈ s.erase μ, g ν * ∏ η ∈ s.erase ν, (μ - η) = 0 :=
        Finset.sum_eq_zero fun ν hν ↦ by
          have hμν : μ ∈ s.erase ν := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hν).1.symm, hμ⟩
          rw [Finset.prod_eq_zero hμν (sub_self μ), mul_zero]
      rw [hrest, add_zero]
    rw [hsingle] at heval
    have hprod_ne : ∏ η ∈ s.erase μ, (μ - η) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun η hη ↦ sub_ne_zero.mpr (Finset.mem_erase.mp hη).1.symm
    exact (mul_eq_zero.mp heval).resolve_right hprod_ne
  have hle_rk : Cardinal.lift.{uZ} (Cardinal.mk K) ≤ Cardinal.lift.{uK} (Module.rank K Z) :=
    hw_ind.cardinal_lift_le_rank
  have hrk_le : Cardinal.lift.{uK} (Module.rank K Z) ≤ Cardinal.aleph0 := by
    simpa only [Cardinal.lift_aleph0] using
      Cardinal.lift_le.{uK}.mpr (rank_le_aleph0_of_isSimpleModule_zhuAlgebra hgr Z)
  have hlt : Cardinal.aleph0 < Cardinal.lift.{uZ} (Cardinal.mk K) := by
    rw [← Cardinal.lift_aleph0.{uZ, uK}]
    exact Cardinal.lift_lt.mpr hK_unc
  exact not_lt_of_ge (hle_rk.trans hrk_le) hlt

/-- **Zhu's simple-module theorem over uncountable algebraically closed fields**: for any
grading-restricted conformal vertex algebra `A` over an uncountable algebraically closed field `K`
of characteristic zero and any simple `ZhuAlgebra hgr`-module `Z`, `simpleInducedModule hgr Z` is
irreducible as a formal vertex module. -/
theorem simpleInducedModule_isIrreducible_of_isAlgClosed.{uK, uV, uZ}
    {K : Type uK} [Field K] [CharZero K] [IsAlgClosed K]
    (hK_unc : Cardinal.aleph0 < Cardinal.mk K)
    {V : Type uV} [AddCommGroup V] [Module K V] {A : FormalVertexAxioms K V} {ω : V} {c : K}
    {weight : ℤ → Submodule K V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (Z : Type uZ) [AddCommGroup Z] [Module K Z] [Module (VertexAlgebra.ZhuAlgebra hgr) Z]
    [IsScalarTower K (VertexAlgebra.ZhuAlgebra hgr) Z]
      [IsSimpleModule (VertexAlgebra.ZhuAlgebra hgr) Z] :
    (simpleInducedModule hgr Z).IsIrreducible := by
  obtain ⟨c₀, hc₀⟩ := exists_central_smul_eq_of_isSimpleModule_of_isAlgClosed hK_unc hgr Z
    (fun x ↦ VertexAlgebra.zhuMk_conformal_comm hω hgr x)
  exact simpleInducedModule_isIrreducible_of_conformal_scalar hω hgr Z hc₀

/-- **Zhu's simple-module theorem over `ℂ`**: for any grading-restricted conformal vertex algebra
`A` over `ℂ` and any simple `ZhuAlgebra hgr`-module `Z`, `simpleInducedModule hgr Z` is an
irreducible `ℕ`-gradable formal vertex module whose top level realizes `Z`. -/
theorem simpleInducedModule_isIrreducible_complex.{uV, uZ}
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {A : FormalVertexAxioms ℂ V} {ω : V} {c : ℂ}
    {weight : ℤ → Submodule ℂ V} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (Z : Type uZ) [AddCommGroup Z] [Module ℂ Z] [Module (VertexAlgebra.ZhuAlgebra hgr) Z]
    [IsScalarTower ℂ (VertexAlgebra.ZhuAlgebra hgr) Z]
      [IsSimpleModule (VertexAlgebra.ZhuAlgebra hgr) Z] :
    (simpleInducedModule hgr Z).IsIrreducible :=
  simpleInducedModule_isIrreducible_of_isAlgClosed
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) hω hgr Z

end DixmierAndComplex

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

private lemma simpleInducedModule_zero_derivation_complex_aux
    (L0 : Module.End ℂ ℂ)
    (hL0 : L0 = ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).virasoroMode (0 : ℂ) 0)
    (hgr : ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).IsGradingRestricted L0
      (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥))
    (hsimple : IsSimpleModule (VertexAlgebra.ZhuAlgebra hgr) (VertexAlgebra.ZhuAlgebra hgr)) :
    VertexAlgebra.IsNatGradable (simpleInducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥)
        (simpleInducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr)) ∧
      (simpleInducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsIrreducible := by
  subst hL0
  have hω : ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).IsConformalVector (0 : ℂ) 0 :=
    VertexAlgebra.isVacuumLike_zero_derivation_complex.1
  exact ⟨simpleInducedModule_isNatGradable hgr (VertexAlgebra.ZhuAlgebra hgr),
    simpleInducedModule_isIrreducible_complex hω hgr (VertexAlgebra.ZhuAlgebra hgr)⟩

/-- **Non-vacuity witness on $(\mathbb{C}, 0)$**: for the trivial complex VOA with conformal vector
`0` and simple `A(ℂ)`-module `Z = A(ℂ) ≃ₐ[ℂ] ℂ`,
`simpleInducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)` is
both `ℕ`-gradable and strictly irreducible. -/
theorem simpleInducedModule_zero_derivation_complex_witness :
    let hgr := isGradingRestricted_zero_derivation_complex.1
    VertexAlgebra.IsNatGradable (simpleInducedModule hgr (VertexAlgebra.ZhuAlgebra hgr))
        (fun n : ℤ ↦ if n = 0 then (⊤ : Submodule ℂ ℂ) else ⊥)
        (simpleInducedModuleGrad hgr (VertexAlgebra.ZhuAlgebra hgr)) ∧
      (simpleInducedModule hgr (VertexAlgebra.ZhuAlgebra hgr)).IsIrreducible := by
  intro hgr
  have hsimple : IsSimpleModule (VertexAlgebra.ZhuAlgebra hgr) (VertexAlgebra.ZhuAlgebra hgr) := by
    rw [isSimpleModule_self_iff_isUnit]
    refine ⟨⟨⟨1, 0, fun h ↦ one_ne_zero (by
      have h' := congrArg VertexAlgebra.zhuAlgebraZeroDerivationComplexEquiv h
      rwa [map_one, map_zero] at h')⟩⟩, fun x hx ↦ ?_⟩
    have hx' : VertexAlgebra.zhuAlgebraZeroDerivationComplexEquiv x ≠ 0 := fun h0 ↦
      hx (VertexAlgebra.zhuAlgebraZeroDerivationComplexEquiv.injective (h0.trans (map_zero _).symm))
    exact isUnit_iff_exists.mpr
      ⟨VertexAlgebra.zhuAlgebraZeroDerivationComplexEquiv.symm
          (VertexAlgebra.zhuAlgebraZeroDerivationComplexEquiv x)⁻¹,
        VertexAlgebra.zhuAlgebraZeroDerivationComplexEquiv.injective
          (by simp [mul_inv_cancel₀ hx']),
        VertexAlgebra.zhuAlgebraZeroDerivationComplexEquiv.injective
          (by simp [inv_mul_cancel₀ hx'])⟩
  have hL0 : (0 : Module.End ℂ ℂ) =
      ((0 : Derivation ℂ ℂ ℂ).formalVertexAxioms).virasoroMode (0 : ℂ) 0 :=
    LinearMap.ext fun _ ↦ by simp
  exact simpleInducedModule_zero_derivation_complex_aux 0 hL0 hgr hsimple

end Witness

end TauCeti.FormalVertexAxioms
